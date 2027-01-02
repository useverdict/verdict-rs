#!/usr/bin/env bash
set -euo pipefail

MODE="${1:-smoke}"
case "$MODE" in
  smoke|full) ;;
  *)
    echo "Usage: $0 [smoke|full]" >&2
    exit 2
    ;;
esac

ORACLE_VERSION="0.3.0"
CONFORMANCE_VERSION="0.7.0"

ORACLE_URL="https://registry.npmjs.org/@useverdict/oracle/-/oracle-${ORACLE_VERSION}.tgz"
ORACLE_SHA512="3ef36dbf16933f149e0d5cdd1728b1cab54b4612d94d263c8d4f08ec76f8ebb4ef6182a98d679d1739842e409cc2aaf6c78c4180d5e4b387d9811c2b6667c2e6"

CONFORMANCE_URL="https://registry.npmjs.org/@useverdict/conformance/-/conformance-${CONFORMANCE_VERSION}.tgz"
CONFORMANCE_SHA512="8d2ef1ca60ff25a33603bbbda5e2f9b1ff29531d683c5a286e50b73468790b5486ce9260db12316910c4a649c44f05b3e352752d00fe1dc44465d7d63a24e199"

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CACHE_DIR="${RUNNER_TEMP:-$REPO_ROOT/target}/verdict-conformance-${CONFORMANCE_VERSION}"
ORACLE_TGZ="${CACHE_DIR}/oracle-${ORACLE_VERSION}.tgz"
CONFORMANCE_TGZ="${CACHE_DIR}/conformance-${CONFORMANCE_VERSION}.tgz"
INSTALL_STAMP="${CACHE_DIR}/.installed-${ORACLE_SHA512:0:12}-${CONFORMANCE_SHA512:0:12}"
CLI_BIN="${CACHE_DIR}/node_modules/.bin/verdict-conformance"

verify_sha512() {
  local expected="$1"
  local file="$2"
  if command -v sha512sum >/dev/null 2>&1; then
    printf '%s  %s\n' "$expected" "$file" | sha512sum -c -
  elif command -v shasum >/dev/null 2>&1; then
    printf '%s  %s\n' "$expected" "$file" | shasum -a 512 -c -
  else
    echo "Neither sha512sum nor shasum is available to verify tarball digests" >&2
    exit 1
  fi
}

run_campaigns() {
  # The PR reporter compares smoke artifacts from both branches.
  if [[ "$MODE" == full && -n "${CONFORMANCE_REPORT_DIR:-}" ]]; then
    node scripts/run-conformance.mjs smoke
  fi
  exec node scripts/run-conformance.mjs "$MODE"
}

cd "$REPO_ROOT"
cargo build --locked --package conformance-worker
export CONFORMANCE_WORKER_BIN="${CARGO_TARGET_DIR:-$REPO_ROOT/target}/debug/conformance-worker"
export CONFORMANCE_OUT_DIR="${CONFORMANCE_OUT_DIR:-$REPO_ROOT/target/conformance-reproducers}"
export VERDICT_CONFORMANCE_BIN="${VERDICT_CONFORMANCE_BIN:-$CLI_BIN}"

if [[ "$VERDICT_CONFORMANCE_BIN" != "$CLI_BIN" ]]; then
  cli_path="$(node -p 'require("node:fs").realpathSync(process.argv[1])' "$(command -v "$VERDICT_CONFORMANCE_BIN" || printf "%s" "$VERDICT_CONFORMANCE_BIN")")"
  export VERDICT_CONFORMANCE_BIN="$cli_path"
  if [[ -f "$(dirname "$cli_path")/index.js" ]]; then
    export CONFORMANCE_MODULE="$(dirname "$cli_path")/index.js"
    run_campaigns
  fi
fi

mkdir -p "$CACHE_DIR"

if [[ ! -f "$ORACLE_TGZ" ]]; then
  curl -fsSL "$ORACLE_URL" -o "${ORACLE_TGZ}.tmp"
  mv "${ORACLE_TGZ}.tmp" "$ORACLE_TGZ"
fi
if [[ ! -f "$CONFORMANCE_TGZ" ]]; then
  curl -fsSL "$CONFORMANCE_URL" -o "${CONFORMANCE_TGZ}.tmp"
  mv "${CONFORMANCE_TGZ}.tmp" "$CONFORMANCE_TGZ"
fi

verify_sha512 "$ORACLE_SHA512" "$ORACLE_TGZ"
verify_sha512 "$CONFORMANCE_SHA512" "$CONFORMANCE_TGZ"

if [[ ! -x "$CLI_BIN" || ! -f "$INSTALL_STAMP" ]]; then
  printf '{"private":true}\n' > "${CACHE_DIR}/package.json"
  (
    cd "$CACHE_DIR"
    npm install --ignore-scripts --no-audit --no-fund --offline "./oracle-${ORACLE_VERSION}.tgz" "./conformance-${CONFORMANCE_VERSION}.tgz"
  )
  touch "$INSTALL_STAMP"
fi

export CONFORMANCE_MODULE="$CACHE_DIR/node_modules/@useverdict/conformance/dist/index.js"
run_campaigns
