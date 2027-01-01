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

ORACLE_VERSION="0.2.0"
CONFORMANCE_VERSION="0.6.0"

ORACLE_URL="https://registry.npmjs.org/@useverdict/oracle/-/oracle-${ORACLE_VERSION}.tgz"
ORACLE_SHA512="14ec0be15d08336ae3533fa041d1b26b0ac5c801802784f8d9fb749152af225cc14cbc302dc0ebfa8e6d545c5b5604bf12618341b7ba81334293aaec7e2bb00b"

CONFORMANCE_URL="https://registry.npmjs.org/@useverdict/conformance/-/conformance-${CONFORMANCE_VERSION}.tgz"
CONFORMANCE_SHA512="85bfdef1e47131f26eb3aa45db860ce00811c0398d7028178dacf304faf83f53928e5168a8abb93fc582b3a7e23a3bad0a751d4842626d86232e89b1a04819a0"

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
