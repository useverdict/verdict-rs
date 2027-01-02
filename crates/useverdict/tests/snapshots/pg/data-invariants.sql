-- self-join | params: 1
SELECT EXISTS (SELECT (1)::bigint FROM "doc_org" AS "v3" WHERE NOT ("v3"."c1" IS NULL) AND "v3"."c0" COLLATE "C" = $1::text)

-- deny | params: 1
SELECT DISTINCT 'a'::text AS "t2" FROM "admin" AS "v3" WHERE "v3"."c0" COLLATE "C" = $1::text

-- partial | params: 1
SELECT DISTINCT "v16"."t2" AS "t2" FROM (SELECT DISTINCT 'a'::text AS "t2" FROM "admin" AS "v3" WHERE "v3"."c0" COLLATE "C" = $1::text UNION SELECT DISTINCT 'a'::text AS "t2" FROM "guest" AS "v8" WHERE "v8"."c0" COLLATE "C" = $1::text) AS "v16" WHERE NOT (EXISTS (SELECT (1)::bigint FROM (SELECT $1::text AS "t0", 'read'::text AS "t1", 'a'::text AS "t2" FROM "contractor" AS "v19" WHERE "v19"."c0" COLLATE "C" = $1::text) AS "v25" WHERE ("v25"."t0" IS NULL OR "v25"."t0" COLLATE "C" = $1::text) AND ("v25"."t1" IS NULL OR "v25"."t1" COLLATE "C" = 'read'::text) AND ("v25"."t2" IS NULL OR "v25"."t2" COLLATE "C" = "v16"."t2")))

-- implication | params: 1
SELECT EXISTS (SELECT (1)::bigint FROM "member" AS "v3" WHERE "v3"."c0" COLLATE "C" = $1::text)

-- present | params: 1
SELECT EXISTS (SELECT (1)::bigint FROM "doc_org" AS "v3" WHERE NOT ("v3"."c1" IS NULL) AND "v3"."c0" COLLATE "C" = $1::text)

-- absent | params: 2
SELECT EXISTS (SELECT (1)::bigint FROM "doc_org" AS "v3" JOIN unnest($1::text[]) AS "v8"(c0) ON "v8"."c0" COLLATE "C" = "v3"."c1" COLLATE "C" WHERE "v3"."c0" COLLATE "C" = $2::text)

-- distinct-elide | params: 0
SELECT "v3"."c0" COLLATE "C" AS "t0" FROM "document" AS "v3" JOIN "link" AS "v8" ON "v8"."c1" COLLATE "C" = "v3"."c0" COLLATE "C" WHERE NOT ("v8"."c0" IS NULL)

-- duplicate-rows | params: 0
SELECT DISTINCT "v3"."c0" COLLATE "C" AS "t0" FROM "document" AS "v3" JOIN "link" AS "v8" ON "v8"."c1" COLLATE "C" = "v3"."c0" COLLATE "C" WHERE NOT ("v8"."c0" IS NULL)

-- undetermined-key | params: 0
SELECT DISTINCT "v3"."c0" COLLATE "C" AS "t0" FROM "document" AS "v3" JOIN "link" AS "v8" ON "v8"."c1" COLLATE "C" = "v3"."c0" COLLATE "C" WHERE NOT ("v8"."c0" IS NULL)
