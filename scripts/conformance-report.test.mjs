import { readFileSync } from 'node:fs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { checkGatedScore, checkScore, readGatedSummary, negativeScore } from './conformance-report.mjs';

const score = {passed: 0, failed: 1, signatures: {unsupported_capability: 1}};
test('gated runs require complete, successful CLI summaries', () => {
  const summary = {requested: 19, completed: 19, fatal: false, issues: []};
  const result = {status: 0, stdout: JSON.stringify(summary)};
  assert.deepEqual(readGatedSummary(result, 19), summary);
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

test('The CLI accounts for baselined errors separately from actual skips', () => {
  const score = {passed: 1, failed: 0, skipped: 2, partial: 0};
  checkGatedScore('rust', score, 3, 2, 0);
  assert.throws(() => checkGatedScore('rust', score, 3, 2, 1));
  assert.throws(() => checkGatedScore('rust', score, 3, 1, 0));
  assert.throws(() => checkGatedScore('rust', {...score, passed: 0}, 3, 2, 0));
});

import * as reporter from './conformance-report.mjs';

test('repaired baseline errors disappear from smoke without losing coverage', () => {
  const make = (entries, requested) => reporter.buildConformanceReport({
    mode: 'smoke', elapsedMs: 1,
    suites: [{id: 'level1', label: 'level1', requested, completed: requested, replayedSeeds: requested - 1,
      targets: [{target: 'rust-level1', suiteId: 'level1', requested, completed: requested,
        passed: 1, failed: 0, skipped: requested - 1, baselineEntries: entries}]}],
    baselineChecks: entries ? [{category: 'error/UNSUPPORTED_CAPABILITY', targets: ['rust-level1'], entries}] : [],
    totalBaselineEntries: entries,
  });
  const before = make(271, 25);
  const after = make(0, 1);
  assert.match(reporter.renderConformanceComment(after, before), /All passing \(-271 baseline entries\)/);
  assert.match(reporter.renderConformanceComment(make(10, 5), before), /Improved \(-261 baseline entries, 10 remaining\)/);
  assert.match(reporter.renderConformanceComment(before, after), /Regressed \(\+271 baseline entries\)/);
  assert.throws(() => reporter.parseConformanceReport({...before, totalBaselineEntries: 270}));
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
  assert.equal(summary.totalBaselineEntries, entries.length);
  assert.equal(suites.flatMap(s => s.targets).reduce((n,t) => n + t.baselineEntries, 0), entries.length);
});

test('smoke counts only selected baseline errors while full checks every replay', () => {
  const entries = ['level2-aot-0', 'level2-aot-2', 'level2-aot-26'].map(seed_or_scenario => ({seed_or_scenario}));
  assert.equal(reporter.expectedBaselineErrors(entries, 'smoke', 1), 1);
  assert.equal(reporter.expectedBaselineErrors(entries, 'full', 25), 3);
  assert.equal(reporter.expectedBaselineErrors(entries, 'smoke', 1, true), 3);
});
