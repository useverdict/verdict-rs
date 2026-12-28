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
