//! Shared block rendering with dialect-specific scalar and scan syntax.
use crate::plan::*;
use std::{collections::BTreeMap, fmt::Write};
fn quote(name: &str) -> String {
    format!("\"{}\"", name.replace('"', "\"\""))
}
pub fn emit(plan: &SqlPlan) -> String {
    Renderer::new(plan, false).plan(plan)
}
pub fn postgres(plan: &SqlPlan) -> String {
    Renderer::new(plan, true).plan(plan)
}
pub fn bounded(plan: &SqlPlan, limit: usize) -> Result<String, String> {
    if limit < 2 {
        return Err(String::from("compound-limit"));
    }
    let mut renderer = Renderer::new(plan, false);
    renderer.limit = limit;
    for cte in &plan.ctes {
        if let Query::Union { arms, .. } = renderer.relation(cte.body) {
            if arms.len() > limit
                && renderer
                    .recursive_start(arms, &cte.name)
                    .is_some_and(|start| start == 0 || arms.len() - start >= limit)
            {
                return Err(String::from("compound-recursion"));
            }
        }
    }
    Ok(renderer.plan(plan))
}
/// Collect only the origins referenced by the rendered statement. Public
/// structured plans already carry numbered binds, including fragment offsets.
pub(crate) fn template(plan: &SqlPlan, profile: DialectProfile) -> (String, Vec<Origin>) {
    let mut renderer = Renderer::new(plan, profile.array_scans);
    renderer.binds = Some(BindOrder::default());
    let sql = renderer.plan(plan);
    let order = renderer.binds.unwrap().order;
    let origins = order
        .into_iter()
        .map(|index| plan.origins[index - 1].clone())
        .collect();
    (sql, origins)
}

#[derive(Default)]
struct BindOrder {
    positions: BTreeMap<usize, usize>,
    order: Vec<usize>,
}

struct Renderer<'a> {
    nodes: &'a [Tree],
    limit: usize,
    pg: bool,
    binds: Option<BindOrder>,
    out: String,
    uses: BTreeMap<Node, usize>,
    mapped: BTreeMap<Node, String>,
    counting: bool,
}
impl<'a> Renderer<'a> {
    fn new(plan: &'a SqlPlan, pg: bool) -> Self {
        Self {
            nodes: &plan.nodes,
            pg,
            limit: usize::MAX,
            binds: None,
            out: String::new(),
            uses: BTreeMap::new(),
            mapped: BTreeMap::new(),
            counting: false,
        }
    }

    fn bind(&mut self, index: usize) -> usize {
        let Some(binds) = &mut self.binds else {
            return index;
        };
        if let Some(position) = binds.positions.get(&index) {
            return *position;
        }
        binds.order.push(index);
        let position = binds.order.len();
        binds.positions.insert(index, position);
        position
    }

    /// Render the arena in output order, assigning each surviving bind
    /// its first-use position while appending to a single statement buffer.
    fn plan(&mut self, plan: &SqlPlan) -> String {
        if plan.share_tables {
            self.share_sources(plan);
        }
        if !plan.ctes.is_empty() || !self.mapped.is_empty() {
            self.out.push_str(if plan.recursive {
                "WITH RECURSIVE "
            } else {
                "WITH "
            });
            for (query, name) in self.mapped.clone() {
                self.out.push_str(&quote(&name));
                self.out.push_str(" AS NOT MATERIALIZED (");
                self.query(query);
                self.out.push_str("), ");
            }
            if plan.ctes.is_empty() {
                self.out.truncate(self.out.len() - 2);
            }
            for (i, cte) in plan.ctes.iter().enumerate() {
                if i > 0 {
                    self.out.push_str(", ");
                }
                self.out.push_str(&quote(&cte.name));
                if !cte.columns.is_empty() {
                    self.out.push('(');
                    for (j, name) in cte.columns.iter().enumerate() {
                        if j > 0 {
                            self.out.push_str(", ");
                        }
                        self.out.push_str(&quote(name));
                    }
                    self.out.push(')');
                }
                self.out.push_str(" AS");
                if cte.name.starts_with("verdict_proof_goals_") {
                    self.out.push_str(" MATERIALIZED");
                } else if !cte.name.starts_with("verdict_walk_") {
                    self.out.push_str(" NOT MATERIALIZED");
                }
                self.out.push_str(" (");
                self.cte_body(cte);
                self.out.push(')');
            }
            self.out.push(' ');
        }
        self.query(plan.body);
        std::mem::take(&mut self.out)
    }
    /// Count reachable uses in rendering order. A mapping union is a single
    /// logical input with a reusable projection.
    fn share_sources(&mut self, plan: &SqlPlan) {
        self.counting = true;
        let mut reserved = std::collections::BTreeSet::new();
        for node in self.nodes {
            if let Tree::Query(Query::Select(row)) = node {
                for join in &row.from {
                    if let Source::Table(table) = &join.source {
                        reserved.insert(table.rsplit('.').next().unwrap().to_ascii_lowercase());
                    }
                }
            }
        }
        let mut serial = 0;
        let mut name = || loop {
            let name = format!("mapped_source_{serial}");
            serial += 1;
            if reserved.insert(name.clone()) {
                break name;
            }
        };
        for cte in &plan.ctes {
            self.query(cte.body);
        }
        self.query(plan.body);
        for query in &plan.mapped_sources {
            let count = self.uses.get(query).copied().unwrap_or(0);
            if count > 1 && (count > 4 || matches!(self.relation(*query), Query::Union { .. })) {
                self.mapped.insert(*query, name());
            }
        }
        self.counting = false;
        self.out.clear();
        if self.binds.is_some() {
            self.binds = Some(BindOrder::default());
        }
    }

    fn recursive_start(&self, arms: &[Node], name: &str) -> Option<usize> {
        arms.iter().position(
            |arm| matches!(self.relation(*arm), Query::Select(block) if block.scan_position(name).is_some()),
        )
    }
    /// SQLite requires each recursive reference at the top level of its arm.
    fn cte_body(&mut self, cte: &CTE) {
        if let Query::Union { arms, all } = self.relation(cte.body) {
            if arms.len() > self.limit {
                if let Some(start) = self.recursive_start(arms, &cte.name) {
                    self.out.push_str("SELECT * FROM (");
                    self.compound(&arms[..start], *all);
                    self.out.push(')');
                    self.out.push_str(separator(*all));
                    self.compound(&arms[start..], *all);
                    return;
                }
            }
        }
        self.query(cte.body);
    }
    fn compound(&mut self, arms: &[Node], all: bool) {
        let size = arms.len().div_ceil(self.limit);
        if size <= 1 {
            for (i, arm) in arms.iter().enumerate() {
                if i > 0 {
                    self.out.push_str(separator(all));
                }
                self.query(*arm);
            }
            return;
        }
        for (i, chunk) in arms.chunks(size).enumerate() {
            if i > 0 {
                self.out.push_str(separator(all));
            }
            self.out.push_str("SELECT * FROM (");
            self.compound(chunk, all);
            self.out.push(')');
        }
    }
    fn relation(&self, id: Node) -> &'a Query<Node> {
        let Tree::Query(query) = &self.nodes[id.0 as usize] else {
            unreachable!()
        };
        query
    }

    fn scalar(&self, id: Node) -> &'a Expr {
        let Tree::Expr(expr) = &self.nodes[id.0 as usize] else {
            unreachable!()
        };
        expr
    }

    fn query(&mut self, id: Node) {
        match self.relation(id) {
            Query::Union { all, arms } => self.compound(arms, *all),
            Query::Values(rows) => {
                self.out.push_str("VALUES ");
                for (i, row) in rows.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(", ");
                    }
                    self.out.push('(');
                    self.list(row, ", ");
                    self.out.push(')');
                }
            }
            Query::Select(block) => {
                self.out.push_str(if block.distinct {
                    "SELECT DISTINCT "
                } else {
                    "SELECT "
                });
                for (i, (value, name)) in block.projection.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(", ");
                    }
                    self.expr(*value);
                    if !name.is_empty() {
                        self.out.push_str(" AS ");
                        self.out.push_str(&quote(name));
                    }
                }
                for (i, join) in block.from.iter().enumerate() {
                    self.out.push_str(if i == 0 {
                        " FROM "
                    } else if self.pg && join.on.is_empty() {
                        " CROSS JOIN "
                    } else {
                        " JOIN "
                    });
                    self.source(&join.source);
                    if !join.alias.is_empty() {
                        self.out.push_str(" AS ");
                        self.out.push_str(&quote(&join.alias));
                    }
                    if let Source::Unnest(items) = &join.source {
                        self.out.push('(');
                        for i in 0..items.len() {
                            if i > 0 {
                                self.out.push_str(", ");
                            }
                            write!(self.out, "c{i}").unwrap();
                        }
                        self.out.push(')');
                    }
                    if !join.on.is_empty() {
                        self.out.push_str(" ON ");
                        self.list(&join.on, " AND ");
                    }
                }
                if !block.tests.is_empty() {
                    self.out.push_str(" WHERE ");
                    self.list(&block.tests, " AND ");
                }
                if let Some(n) = block.limit {
                    write!(self.out, " LIMIT {n}").unwrap();
                }
            }
        }
    }

    fn source(&mut self, source: &Source<Node>) {
        if self.counting
            && let Source::Derived(query) = source
        {
            *self.uses.entry(*query).or_default() += 1;
        }
        match source {
            Source::Derived(query) if self.mapped.contains_key(query) => {
                self.out.push_str(&quote(&self.mapped[query]))
            }
            Source::Table(name) if self.pg => self.out.push_str(&crate::postgres::relation(name)),
            Source::Table(name) => self.out.push_str(&quote(name)),
            Source::Derived(query) | Source::Lateral(query) => {
                let lateral = matches!(source, Source::Lateral(_));
                if lateral {
                    self.out.push_str("LATERAL ");
                }
                self.out.push('(');
                self.query(*query);
                if lateral && matches!(self.relation(*query), Query::Select(_)) {
                    self.out.push_str(" OFFSET 0");
                }
                self.out.push(')');
            }
            Source::Unnest(items) => self.tuple("unnest", items, ", "),
            Source::JsonEach(value) => self.wrap("json_each(", *value, ")"),
        }
    }

    fn list(&mut self, items: &[Node], sep: &str) {
        for (i, id) in items.iter().enumerate() {
            if i > 0 {
                self.out.push_str(sep);
            }
            self.expr(*id);
        }
    }

    fn tuple(&mut self, name: &str, items: &[Node], sep: &str) {
        self.out.push_str(name);
        self.out.push('(');
        self.list(items, sep);
        self.out.push(')');
    }

    fn wrap(&mut self, prefix: &str, id: Node, suffix: &str) {
        self.out.push_str(prefix);
        self.expr(id);
        self.out.push_str(suffix);
    }

    fn expr(&mut self, id: Node) {
        match self.scalar(id) {
            Expr::Negate(e) => self.wrap("-", *e, ""),
            Expr::Tag(s) | Expr::Text(s) => self.text(s),
            Expr::Column(a, n) if a.is_empty() => self.out.push_str(&quote(n)),
            Expr::Column(a, n) if n == "*" => write!(self.out, "{}.*", quote(a)).unwrap(),
            Expr::Column(a, n) | Expr::NativeColumn(a, n) => {
                write!(self.out, "{}.{}", quote(a), quote(n)).unwrap()
            }
            Expr::Boolean(v) if self.pg => write!(self.out, "{v}").unwrap(),
            Expr::Boolean(v) => write!(self.out, "{}", i64::from(*v)).unwrap(),
            Expr::TypedBind(i, ty, array) => {
                let index = self.bind(*i);
                write!(self.out, "${index}::{ty}").unwrap();
                if *array {
                    self.out.push_str("[]");
                }
            }
            Expr::Native(e, ty)
                if ty == "uuid"
                    && matches!(self.scalar(*e), Expr::Text(_) | Expr::TypedBind(..)) =>
            {
                self.wrap(
                    "CASE WHEN ",
                    *e,
                    r#" COLLATE "C" ~ '^[0-9a-f]{8}(-[0-9a-f]{4}){3}-[0-9a-f]{12}$' THEN ("#,
                );
                self.wrap("", *e, ")::uuid END");
            }
            Expr::Native(e, ty)
                if ty == "uuid" && matches!(self.scalar(*e), Expr::NativeColumn(..)) =>
            {
                self.expr(*e)
            }
            Expr::Native(e, ty) => {
                self.wrap("(", *e, ")::");
                self.out.push_str(ty);
            }
            Expr::Epoch(e, ms) => {
                self.wrap("FLOOR(EXTRACT(EPOCH FROM ", *e, ")");
                if *ms {
                    self.out.push_str(" * 1000");
                }
                self.out.push_str(")::bigint");
            }
            Expr::Bind(i) => {
                let index = self.bind(*i);
                write!(self.out, "?{index}").unwrap();
            }
            Expr::Integer(n) if self.pg => write!(self.out, "({n})::bigint").unwrap(),
            Expr::Integer(n) => write!(self.out, "{n}").unwrap(),
            Expr::Null => self.out.push_str("NULL"),
            Expr::True => self.out.push_str("TRUE"),
            Expr::False => self.out.push_str("FALSE"),
            Expr::Star => self.out.push('*'),
            Expr::Compare(l, op @ (Comparison::Lt | Comparison::Gt), r)
                if self.pg
                    && matches!(self.scalar(*l), Expr::Epoch(..))
                    && matches!(
                        self.scalar(*r),
                        Expr::Integer(_) | Expr::TypedBind(_, _, false)
                    ) =>
            {
                let Expr::Epoch(column, ms) = self.scalar(*l) else {
                    unreachable!()
                };
                self.epoch_range(*column, *op, *r, *ms);
            }
            Expr::Compare(l, op, r) => {
                self.expr(*l);
                self.out.push_str(match op {
                    Comparison::Eq => " = ",
                    Comparison::Ne => " <> ",
                    Comparison::Gt => " > ",
                    Comparison::Ge => " >= ",
                    Comparison::Lt => " < ",
                    Comparison::Le => " <= ",
                });
                self.expr(*r);
            }
            Expr::And(items) => self.tuple("", items, " AND "),
            Expr::Or(items) => self.tuple("", items, " OR "),
            Expr::Not(item) => self.wrap("NOT (", *item, ")"),
            Expr::IsNull(item) => self.wrap("", *item, " IS NULL"),
            Expr::In(item, values) => {
                self.expr(*item);
                self.tuple(" IN ", values, ", ");
            }
            Expr::Exists(q) => {
                self.out.push_str("EXISTS (");
                self.query(*q);
                self.out.push(')');
            }
            Expr::Collate(item)
                if self.pg && matches!(self.scalar(*item), Expr::Native(..) | Expr::Collate(_)) =>
            {
                self.expr(*item)
            }
            Expr::Collate(item) => self.wrap(
                "",
                *item,
                if self.pg {
                    r#" COLLATE "C""#
                } else {
                    " COLLATE BINARY"
                },
            ),
            Expr::Cast(item, storage) => {
                self.wrap("CAST(", *item, " AS ");
                self.out.push_str(match storage {
                    Storage::Text => "TEXT)",
                    Storage::Integer => "INTEGER)",
                    Storage::Real => "REAL)",
                });
            }
            Expr::JsonArray(items) => self.tuple(
                if self.pg {
                    "jsonb_build_array"
                } else {
                    "json_array"
                },
                items,
                ", ",
            ),
            Expr::Premises(value) if self.pg => self.expr(*value),
            Expr::Premises(value) => self.wrap("json(", *value, ")"),
            Expr::Reference(name, key) => {
                self.out.push('(');
                self.text(&format!("{name}:"));
                self.wrap(" || CAST(", *key, " AS TEXT))");
            }
            Expr::JsonExtract(item, i) => {
                self.wrap("json_extract(", *item, "");
                write!(self.out, ", '$[{i}]')").unwrap();
            }
        }
    }

    /// Compare the indexed timestamp to the endpoints of a floored epoch
    /// unit. PostgreSQL timestamps have microsecond resolution.
    fn epoch_range(&mut self, column: Node, op: Comparison, bound: Node, ms: bool) {
        self.expr(column);
        self.out
            .push_str(if op == Comparison::Lt { " < " } else { " > " });
        self.wrap(
            "to_timestamp(LEAST(253402300800, GREATEST(-62135596801, (",
            bound,
            "::numeric / ",
        );
        self.out.push_str(if ms { "1000" } else { "1" });
        self.out.push_str("))))");
        if op == Comparison::Gt {
            self.out.push_str(if ms {
                " + INTERVAL '999 microseconds'"
            } else {
                " + INTERVAL '999999 microseconds'"
            });
        }
    }

    fn text(&mut self, value: &str) {
        let escape = self.pg && value.contains('\\');
        if escape {
            self.out.push('E');
        }
        self.out.push('\'');
        for ch in value.chars() {
            if ch == '\'' || (escape && ch == '\\') {
                self.out.push(ch);
            }
            self.out.push(ch);
        }
        self.out.push('\'');
        if self.pg {
            self.out.push_str("::text");
        }
    }
}

fn separator(all: bool) -> &'static str {
    if all { " UNION ALL " } else { " UNION " }
}
