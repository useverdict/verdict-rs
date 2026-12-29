import { readFileSync } from 'node:fs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { checkGatedScore, checkScore, readGatedSummary, negativeScore } from './conformance-report.mjs';

const score = {passed: 0, failed: 1, signatures: {unsupported_capability: 1}};
test('gated runs require complete CLI summaries and matching failure status', () => {
  const summary = {requested: 19, completed: 19, fatal: false, issues: []};
  const result = {status: 0, stdout: JSON.stringify(summary)};
  assert.deepEqual(readGatedSummary(result, 19), summary);
  const failed = {...summary, fatal: true, issues: ['rust level1-0 req/cte failed']};
  assert.deepEqual(readGatedSummary({status: 1, stdout: JSON.stringify(failed)}, 19), failed);
  for (const change of [
    {completed: 18}, {requested: 18, completed: 18}, {fatal: true}, {issues: ['stale baseline']},
  ]) {
    assert.throws(() => readGatedSummary({...result, stdout: JSON.stringify({...summary, ...change})}, 19));
  }
  for (const change of [{signal: 'SIGKILL'}, {status: 1}, {stdout: ''}]) {
    assert.throws(() => readGatedSummary({...result, ...change}, 19));
  }
});

test('the expected outcome is exact for each seed', () => {
  checkScore('rust', score, 'unsupported_capability');
  const pass = {passed: 1, failed: 0, signatures: {}};
  checkScore('rust', pass, null);
  assert.throws(() => checkScore('rust', pass, 'unsupported_capability'));
  assert.throws(() => checkScore('rust', score, null));
  assert.throws(() => checkScore('rust', {...score, signatures: {CRASH: 1}}, 'unsupported_capability'));
});

test('negative success requires explicit rejection', () => {
  assert.equal(negativeScore({ok: true, rejected: true}).passed, 1);
  assert.throws(() => negativeScore({ok: true, rejected: false}));
  assert.throws(() => negativeScore({ok: true}));
});

test('gated scores account for every evaluated seed', () => {
  const score = {passed: 1, partial: 1, knownFailed: 2, newFailed: 1, skipped: 1};
  checkGatedScore('rust', score, 6);
  assert.throws(() => checkGatedScore('rust', score, 5));
  assert.throws(() => checkGatedScore('rust', {...score, passed: 0}, 6));
});

import * as reporter from './conformance-report.mjs';

test('repaired baseline errors disappear from smoke without losing coverage', () => {
  const make = (entries, requested) => reporter.buildConformanceReport({
    mode: 'smoke', elapsedMs: 1,
    suites: [{id: 'level1', label: 'level1', requested, completed: requested, replayedSeeds: requested - 1,
      targets: [{target: 'rust-level1', suiteId: 'level1', requested, completed: requested,
        passed: 1, newFailed: 0, knownFailed: requested - 1, skipped: 0, knownCheckCount: entries}]}],
    knownCheckFailures: entries ? {'error/UNSUPPORTED_CAPABILITY': {targets: ['rust-level1'], count: entries}} : {},
    totalKnownCheckFailures: entries,
  });
  const before = make(271, 25);
  const after = make(0, 1);
  assert.match(reporter.renderConformanceComment(after, before), /All passing \(-24 known failed; 271 known check failures fixed\)/);
  assert.match(reporter.renderConformanceComment(make(10, 5), before), /Improved \(-20 known failed; 261 known check failures fixed, 10 remaining\)/);
  assert.match(reporter.renderConformanceComment(before, after), /Regressed \(\+271 known check failures added\)/);
  assert.throws(() => reporter.parseConformanceReport({...before, totalKnownCheckFailures: 270}));
});

test('counts the checked-in baseline by suite and target without double counting AOT or scenarios', () => {
  const entries = JSON.parse(readFileSync(new URL('../conformance-baseline.json', import.meta.url)));
  const suites = [];
  for (const entry of entries) {
    const id = entry.suite + (entry.target.includes('-aot-') ? '-aot' : '');
    let suite = suites.find(s => s.id === id);
    if (!suite) {
      suite = {id, targets: []};
      suites.push(suite);
    }
    if (!suite.targets.some(t => t.target === entry.target)) suite.targets.push({target: entry.target});
  }
  const summary = reporter.summarizeBaseline(suites, entries);
  assert.equal(summary.totalKnownCheckFailures, entries.length);
  assert.equal(suites.flatMap(s => s.targets).reduce((n,t) => n + t.knownCheckCount, 0), entries.length);
});

test("counts distinct evaluated waivers and gives new issues priority", () => {
const entries = [
  ["level1-0", "error/UNSUPPORTED_CAPABILITY"],
  ["level1-1", "req/cte"],
  ["level1-1", "req/native"],
  ["level1-2", "req/cte"],
  ["level1-3", "skip-budget"],
  ["level1-9", "req/cte"],
].map(([seed_or_scenario, check_id]) => ({target: "sdk", suite: "level1", seed_or_scenario, check_id}));
const result = reporter.classifySeeds(
  {passed: 1, partial: 1, failed: 1, skipped: 2},
  "sdk", new Set(["level1-0", "level1-1", "level1-2", "level1-3", "level1-4"]),
  entries, ["sdk level1-2 req/native failed"],
);
const expected = {passed: 0, partial: 1, knownFailed: 2, newFailed: 1, skipped: 1};
assert.deepEqual(result, expected);
});

test('smoke only counts selected AOT seeds while full includes replayed seeds', () => {
  const entries = ['level2-aot-0', 'level2-aot-2', 'level2-aot-26'].map(seed_or_scenario =>
    ({seed_or_scenario, check_id: 'error/UNSUPPORTED_CAPABILITY'}));
  const count = seeds => reporter.classifySeeds(
    {passed: 0, failed: 0, skipped: seeds.length}, 'rust', new Set(seeds), entries, [],
  ).knownFailed;
  assert.equal(count(['level2-aot-0']), 1);
  assert.equal(count(entries.map(e => e.seed_or_scenario)), 3);
});
