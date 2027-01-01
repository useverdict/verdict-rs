import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { appendFileSync, mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';
import { classifySeeds, shouldFailConformance, buildConformanceReport, summarizeBaseline, renderJobSummary, checkGatedScore, checkScore, negativeScore, readGatedSummary } from './conformance-report.mjs';

const { VERDICT_CONFORMANCE_BIN: cli, CONFORMANCE_WORKER_BIN: worker,
  CONFORMANCE_OUT_DIR: outDir, CONFORMANCE_REPORT_DIR: reportDir } = process.env;
const mode = process.argv[2] ?? 'smoke';
assert.ok(['smoke', 'full'].includes(mode));
const count = mode === 'smoke' ? 25 : 250;
const manifestPath = 'conformance-targets.json';
const baselinePath = 'conformance-baseline.json';
const {targets} = JSON.parse(readFileSync(manifestPath));
const {readBaseline, scenarios, replaySeeds, generateNegativeCase, createNegativeWorker} =
  await import(pathToFileURL(process.env.CONFORMANCE_MODULE));
const baseline = readBaseline(baselinePath);
const started = performance.now();
let suiteStarted = started;
const results = new Map();

function recordTarget(id, target, requested, score) {
  const suite = results.get(id) ?? {
    id, label: id, requested, completed: requested, targets: [],
    fatal: false, exitCode: 0, diagnostics: [], elapsedMs: 0,
  };
  assert.equal(suite.requested, requested);
  suite.targets.push({...score, suiteId: id, suiteLabel: id, target, requested, completed: requested});
  suite.elapsedMs = performance.now() - suiteStarted;
  results.set(id, suite);
}
const expected = new Set();
const observed = new Set();

function key(target, suite, seed) {
  return JSON.stringify([target, suite, seed]);
}

for (const entry of baseline) {
  const id = key(entry.target, entry.suite, entry.seed_or_scenario);
  if (entry.suite !== 'negative') continue;
  assert.equal(entry.check_id, 'error/UNSUPPORTED_CAPABILITY');
  assert.equal(entry.message, 'UNIMPLEMENTED_SLICE4');
  assert.ok(!expected.has(id), id);
  expected.add(id);
}

function recordNegative(seed, score) {
  const target = 'rust-negative';
  const id = key(target, 'negative', seed);
  assert.ok(!observed.has(id), id);
  observed.add(id);
  const signature = 'unsupported_capability';
  if (score.failed !== Number(expected.has(id))) return 'newFailed';
  checkScore(id, score, expected.has(id) ? signature : null);
  // Only an exact, previously validated baseline error can be counted as known failed.
  return score.failed ? 'knownFailed' : 'passed';
}

function invoke(args) {
  const command = cli.endsWith('.js') ? [process.execPath, cli] : [cli];
  if (!args[0].endsWith('fanout')) args.push('--out-dir', outDir);
  const result = spawnSync(command[0], [...command.slice(1), ...args, '--json'], {
    encoding: "utf8", maxBuffer: 64 * 1024 * 1024, timeout: mode === "full" ? 1800000 : 300000,
  });
  if (result.error) throw result.error;
  if (result.status !== 0) console.error(result.stderr);
  return result;
}

function workerArg(name, flags) {
  return name + '="$CONFORMANCE_WORKER_BIN" ' + flags;
}

// The CLI counts every ok response as a pass, even when rejected is false.
async function runNegative() {
  suiteStarted = performance.now();
  const client = createNegativeWorker({
    name: 'rust-negative', executable: worker, args: ['--negative-stdio'],
  });
  try {
    const seeds = new Set(Array.from({length: count}, (_, i) => 'neg-' + i));
    const mutations = new Map([
      ['neg-5', 'excess-arity'], ['neg-20', 'zero-arity'], ['neg-38', 'bigint-entity'],
    ]);
    for (const seed of mutations.keys()) seeds.add(seed);
    const counts = {passed: 0, knownFailed: 0, newFailed: 0, skipped: 0};
    for (const seed of seeds) {
      const request = generateNegativeCase(seed);
      if (mutations.has(seed)) {
        assert.equal(request.mutation, mutations.get(seed), seed);
      }
      const response = await client.evaluate(request, 5000);
      counts[recordNegative(seed, negativeScore(response))]++;
    }
    recordTarget('negative', 'rust-negative', seeds.size, {
      ...counts, signatures: {},
    });
  } finally {
    await client.close();
  }
}

function runGated(suite, active) {
  suiteStarted = performance.now();
  const args = [suite.split('-')[0], '--baseline', baselinePath, '--manifest', manifestPath];
  args.push('--quality-gates', '--max-union-branches', '10', '--max-repeated-table-refs', '4', '--max-sql-bytes', '12000');
  if (!suite.startsWith('scenarios-')) args.push('--include-prove');
  if (mode === 'full') args.push('--replay-baseline');
  const isScenarioSuite = suite.startsWith('scenarios-');
  const dialect = active[0].dialect;
  const minimum = isScenarioSuite ? scenarios(dialect).length : count;
  if (!isScenarioSuite) args.push('--seeds', String(count));
  if (suite !== 'level1') args.push('--dialect', dialect, '--sql-oracle', 'blood');
  for (const {target, capability} of active) {
    if (capability.startsWith('aot-')) continue;
    args.push('--worker', workerArg(target, capability === 'inline-sql' ? '--stdio --inline-sql' : '--stdio'));
  }
  if (active.some(t => t.capability.startsWith('aot-'))) {
    args.push('--aot-worker', workerArg('rust-pg-aot', '--aot-batch'), '--aot-seeds', String(count));
  }
  const summary = readGatedSummary(invoke(args), minimum);
  assert.deepEqual(Object.keys(summary.scores).sort(), active.map(t => t.target).sort());
  for (const {target, capability} of active) {
    const score = summary.scores[target];
    const requested = capability.startsWith('aot-') ? summary.aotRequested : summary.requested;
    assert.ok(requested >= minimum);
    if (isScenarioSuite || mode === 'smoke') assert.equal(requested, minimum);
    const matches = baseline.filter(e => e.suite === suite && e.target === target);
    const aot = capability.startsWith('aot-');
    const prefix = suite.split('-')[0] + (aot ? '-aot' : '');
    const seeds = isScenarioSuite ? scenarios(dialect).map(b => b.seed)
      : Array.from({length: count}, (_, i) => prefix + '-' + i);
    const group = active.filter(t => t.capability.startsWith('aot-') === aot).map(t => t.target);
    const evaluated = new Set(mode === 'full' && !isScenarioSuite
      ? replaySeeds(baseline, suite, group, seeds, aot) : seeds);
    assert.equal(evaluated.size, requested);
    const counts = classifySeeds(score, target, evaluated, matches, summary.issues);
    checkGatedScore(target, counts, requested);
    const id = capability.startsWith('aot-') ? suite + '-aot' : suite;
    recordTarget(id, target, requested, {...counts, signatures: score.signatures});
    const campaign = results.get(id);
    campaign.replayedSeeds = requested - minimum;
    campaign.fatal = summary.fatal;
    campaign.exitCode = summary.fatal ? 1 : 0;
    campaign.diagnostics = summary.issues;
  }
}

// These campaigns report operation metrics instead of seed scores.
function runFanout(id, target, args) {
  suiteStarted = performance.now();
  const result = invoke([...args, '--worker', workerArg(target, '--stdio')]);
  const summary = JSON.parse(result.stdout);
  assert.ok(Array.isArray(summary.issues));
  const failed = summary.issues.length > 0;
  assert.equal(summary.fatal, failed);
  assert.equal(result.status, failed ? 1 : 0);
  recordTarget(id, target, 1, {
    passed: Number(!failed), newFailed: Number(failed), knownFailed: 0, skipped: 0,
    signatures: failed ? {[args[0]]: summary.issues.length} : {},
  });
  const campaign = results.get(id);
  campaign.fatal = failed;
  campaign.exitCode = result.status;
  campaign.diagnostics = summary.issues;
  console.error(id, JSON.stringify({actualRows: summary.actualRows, steps: summary.steps}));
}

const active = targets.map(t => {
  const suite = t.target === 'rust-level1' ? 'level1' : 'level2-' + t.dialect;
  const capability = t.target.endsWith('-inline') ? 'inline-sql'
    : t.target.includes('-aot-') ? t.target.split('-').slice(-2).join('-') : 'dynamic';
  return {...t, suite, capability};
}).filter(t => t.capabilities[t.capability] !== 'deferred');

const suites = new Map();
for (const target of active) {
  const group = suites.get(target.suite) ?? [];
  group.push(target);
  suites.set(target.suite, group);
}
for (const dialect of ['pg', 'sqlite']) {
  suites.set('scenarios-' + dialect, suites.get('level2-' + dialect));
}
for (const [suite, group] of suites) runGated(suite, group);
runFanout('fanout', 'rust-pg', ['fanout', '--rows', '5000', '--max-actual-rows', '50']);
runFanout('prove-fanout-pg', 'rust-pg', [
  'prove-fanout', '--dialect', 'pg', '--level', '2', '--max-actual-rows', '5000',
]);
runFanout('prove-fanout-sqlite', 'rust-sqlite', ['prove-fanout', '--dialect', 'sqlite', '--level', '2']);
runFanout('prove-fanout-level1', 'rust-level1', ['prove-fanout', '--dialect', 'sqlite', '--level', '1']);
await runNegative();
for (const entry of baseline) {
  const local = entry.suite === 'negative';
  assert.ok(local ? entry.target === 'rust-negative'
    : suites.get(entry.suite)?.some(t => t.target === entry.target), entry.target);
  if (mode === 'full' && local) {
    assert.ok(observed.has(key(entry.target, entry.suite, entry.seed_or_scenario)), entry.seed_or_scenario);
  }
}
const campaigns = [...results.values()];
const report = buildConformanceReport({
  mode, headSha: process.env.GITHUB_SHA,
  prNumber: Number(/^refs\/pull\/(\d+)\//.exec(process.env.GITHUB_REF ?? '')?.[1]) || null,
  elapsedMs: performance.now() - started,
  suites: campaigns, ...summarizeBaseline(campaigns, baseline),
});
if (process.env.GITHUB_STEP_SUMMARY) {
  appendFileSync(process.env.GITHUB_STEP_SUMMARY, renderJobSummary(report) + '\n');
}
console.log(JSON.stringify(report, null, 2));
if (reportDir) {
  mkdirSync(reportDir, {recursive: true});
  writeFileSync(join(reportDir, 'conformance-' + mode + '.json'), JSON.stringify(report, null, 2) + '\n');
}
if (shouldFailConformance(report)) process.exitCode = 1;
