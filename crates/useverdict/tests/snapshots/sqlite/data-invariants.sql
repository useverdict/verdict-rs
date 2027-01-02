-- self-join | params: 1
SELECT EXISTS (SELECT 1 FROM "doc_org" AS "v3" WHERE "v3"."c0" >= '' AND NOT ("v3"."c1" IS NULL) AND "v3"."c0" COLLATE BINARY = ?1)

-- deny | params: 1
SELECT DISTINCT 'a' AS "t2" FROM "admin" AS "v3" WHERE "v3"."c0" >= '' AND "v3"."c0" COLLATE BINARY = ?1

-- partial | params: 1
SELECT DISTINCT "v16"."t2" AS "t2" FROM (SELECT DISTINCT 'a' AS "t2" FROM "admin" AS "v3" WHERE "v3"."c0" >= '' AND "v3"."c0" COLLATE BINARY = ?1 UNION SELECT DISTINCT 'a' AS "t2" FROM "guest" AS "v8" WHERE "v8"."c0" >= '' AND "v8"."c0" COLLATE BINARY = ?1) AS "v16" WHERE NOT (EXISTS (SELECT 1 FROM (SELECT ?1 AS "t0", 'read' AS "t1", 'a' AS "t2" FROM "contractor" AS "v19" WHERE "v19"."c0" >= '' AND "v19"."c0" COLLATE BINARY = ?1) AS "v25" WHERE ("v25"."t0" IS NULL OR "v25"."t0" COLLATE BINARY = ?1) AND ("v25"."t1" IS NULL OR "v25"."t1" COLLATE BINARY = 'read') AND ("v25"."t2" IS NULL OR "v25"."t2" COLLATE BINARY = "v16"."t2")))

-- implication | params: 1
SELECT EXISTS (SELECT 1 FROM "member" AS "v3" WHERE "v3"."c0" >= '' AND "v3"."c0" COLLATE BINARY = ?1)

-- present | params: 1
SELECT EXISTS (SELECT 1 FROM "doc_org" AS "v3" WHERE "v3"."c0" >= '' AND NOT ("v3"."c1" IS NULL) AND "v3"."c0" COLLATE BINARY = ?1)

-- absent | params: 2
SELECT EXISTS (SELECT 1 FROM "doc_org" AS "v3" JOIN json_each(?1) AS "v8_0" ON "v8_0"."value" COLLATE BINARY = "v3"."c1" COLLATE BINARY WHERE "v3"."c0" >= '' AND "v3"."c0" COLLATE BINARY = ?2)

-- distinct-elide | params: 0
SELECT "v3"."c0" COLLATE BINARY AS "t0" FROM "document" AS "v3" JOIN "link" AS "v8" ON "v8"."c1" COLLATE BINARY = "v3"."c0" COLLATE BINARY WHERE "v3"."c0" >= '' AND NOT ("v8"."c0" IS NULL) AND "v8"."c1" >= ''

-- duplicate-rows | params: 0
SELECT DISTINCT "v3"."c0" COLLATE BINARY AS "t0" FROM "document" AS "v3" JOIN "link" AS "v8" ON "v8"."c1" COLLATE BINARY = "v3"."c0" COLLATE BINARY WHERE "v3"."c0" >= '' AND NOT ("v8"."c0" IS NULL) AND "v8"."c1" >= ''

-- undetermined-key | params: 0
SELECT DISTINCT "v3"."c0" COLLATE BINARY AS "t0" FROM "document" AS "v3" JOIN "link" AS "v8" ON "v8"."c1" COLLATE BINARY = "v3"."c0" COLLATE BINARY WHERE "v3"."c0" >= '' AND NOT ("v8"."c0" IS NULL) AND "v8"."c1" >= ''
