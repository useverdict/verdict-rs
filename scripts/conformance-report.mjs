import assert from 'node:assert/strict';

export function readGatedSummary(result, minimum) {
  if (result.error) throw result.error;
  assert.equal(result.signal ?? null, null);
  const summary = JSON.parse(result.stdout);
  assert.deepEqual(summary.issues, []);
  assert.equal(summary.fatal, false);
  assert.equal(result.status, 0);
  assert.ok(Number.isSafeInteger(summary.requested) && summary.requested >= minimum);
  assert.equal(summary.completed, summary.requested);
  return summary;
}

export function checkScore(target, score, expected) {
  assert.equal(score.failed, expected ? 1 : 0, target);
  assert.deepEqual(score.signatures, expected ? {[expected]: 1} : {}, target);
}

export function negativeScore(response) {
  if (response.ok === true) {
    assert.equal(response.rejected, true, response.id);
    return {passed: 1, failed: 0, signatures: {}};
  }
  assert.equal(response.ok, false);
  assert.equal(response.error.code, 'UNSUPPORTED_CAPABILITY');
  assert.equal(response.error.message, 'UNIMPLEMENTED_SLICE4');
  return {passed: 0, failed: 1, signatures: {unsupported_capability: 1}};
}

export function checkGatedScore(target, score, requested, baselined, skipped) {
  assert.equal(skipped, 0, target);
  assert.equal(score.failed, 0, target);
  assert.equal(score.partial, 0, target);
  assert.equal(score.skipped, baselined, target);
  assert.equal(score.passed, requested - baselined, target);
}
