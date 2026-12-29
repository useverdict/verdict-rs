use super::*;
impl Generator {
    pub(super) fn fragments(
        &mut self,
        name: &str,
        actor: &str,
        resource: &str,
        mut request: Request,
        arguments: &[String],
        enumerate: &str,
    ) -> Result<(), Error> {
        let result = "Result<useverdict::postgres::Statement,Error>";
        let actor_uuid = self.client.uses_uuid(actor);
        let resource_uuid = self.client.uses_uuid(resource);
        let ids = enumerate.replace("self.bindings", "self.0.bindings");
        request.args[0] = Argument::Free(actor.into());
        let pairs = self
            .statement(&request, arguments)?
            .replace("self.bindings", "self.0.bindings");
        request.args[0] = Argument::Bound(dummy(actor));
        request.args[2] = Argument::Outer(resource.into());
        request.mode = Mode::Check;
        request.correlated = true;
        request
            .outer
            .insert(2, ("__verdict_resource".into(), "__verdict_id".into()));
        let correlated = self
            .statement(&request, arguments)?
            .replace("self.bindings", "self.0.bindings");
        let keys = self
            .client
            .program()
            .definitions
            .values()
            .flat_map(|d| &d.mappings)
            .filter_map(|m| {
                let [key] = m.primary_key.as_slice() else {
                    return None;
                };
                m.columns
                    .iter()
                    .zip(&m.types)
                    .any(|((name, _), ty)| name == key && ty == resource)
                    .then(|| (m.table.clone(), key.clone()))
            })
            .collect::<BTreeSet<_>>();
        let mut roots = String::new();
        for (table, key) in keys {
            request
                .outer
                .insert(2, ("__verdict_resource".into(), key.clone()));
            let mut plan = plan::build(
                self.client.program(),
                &request,
                plan::DialectProfile::POSTGRES,
            )?;
            self.client.elide_root(
                &mut plan,
                &table,
                useverdict::Column {
                    alias: "__verdict_resource",
                    name: &key,
                    ty: resource,
                },
            )?;
            let statement = self
                .render(plan, arguments, true)?
                .replace("self.bindings", "self.0.bindings");
            writeln!(roots, "({table:?},{key:?})=>{statement}?,").unwrap();
        }
        request.args[0] = Argument::Outer(actor.into());
        request
            .outer
            .insert(0, ("__verdict_actor".into(), "__verdict_id".into()));
        request
            .outer
            .insert(2, ("__verdict_resource".into(), "__verdict_id".into()));
        let mut traversals = String::new();
        for traversal in [None, Some("actor"), Some("resource")] {
            request.traversal = traversal.map(str::to_owned);
            let statement = self
                .statement(&request, arguments)?
                .replace("self.bindings", "self.0.bindings");
            writeln!(traversals, "{traversal:?}=>{statement}?,").unwrap();
        }
        let table_body = if roots.is_empty() {
            r#"let _=(actor,resource,table); Err(Error::UnsupportedFragment("Expected a mapped primary key".into()))"#.to_owned()
        } else {
            format!(
                r#"let stmt=match (table,resource.name){{{roots}_=>return Err(Error::UnsupportedFragment("Expected a mapped primary key".into()))}};
            useverdict::aot::outer(stmt,None,resource)"#
            )
        };
        writeln!(self.fragments,r#"
        pub fn authorized_ids_{name}(&self,actor:&{actor})->{result}{{{ids}}}
        pub fn is_authorized_{name}(&self,actor:&{actor},resource:Column<'_>,correlated:bool)->{result}{{
            if correlated{{return useverdict::aot::outer({correlated}?,None,resource)}}
            let mut stmt=self.authorized_ids_{name}(actor)?;
            let operand=useverdict::aot::operand(resource,{resource_uuid},&stmt)?;
            stmt.sql=format!("{{operand}} IN ({{}})",stmt.sql);
            Ok(stmt)
        }}
        pub fn paired_membership_{name}(&self,actor:Column<'_>,resource:Column<'_>)->{result}{{
            let mut stmt={pairs}?;
            let left=useverdict::aot::operand(actor,{actor_uuid},&stmt)?;
            let right=useverdict::aot::operand(resource,{resource_uuid},&stmt)?;
            stmt.sql=format!("({{left}}, {{right}}) IN ({{}})",stmt.sql);
            Ok(stmt)
        }}
        pub fn paired_{name}(&self,actor:Column<'_>,resource:Column<'_>,traversal:Option<&str>)->{result}{{
            let stmt=match traversal{{{traversals}_=>return Err(Error::InvalidInput("Expected actor or resource traversal".into()))}};
            useverdict::aot::outer(stmt,Some(actor),resource)
        }}
        pub fn with_table_{name}(&self,actor:&{actor},resource:Column<'_>,table:&str)->{result}{{
            {table_body}
        }}
        "#).unwrap();
        Ok(())
    }
}
