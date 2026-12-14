#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../formal"
unset LEAN_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
src=../supplements/return-site
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

lake env lean --version
lake build FrontierResearch.InteriorSupplyFinal FrontierResearch.DomainDescentEdge
export LEAN_PATH="$tmp"
# All generated modules stay in the same private directory. Only
# compile independent imports together and wait for both before use.
compile() {
  local name
  for name in "$@"; do
    lake env lean -R "$src" -o "$tmp/$name.olean" "$src/$name.lean" || return 1
  done
}
compile FrozenChallenge FrozenCod FrozenSupply ReturnLift ReturnEdge &
first=$!
compile ReturnPack ReturnDemand ReturnIdentity ReturnMap ReturnOnly || { wait "$first" || true; exit 1; }
wait "$first"

compile ReturnBridge ReturnRoot ReturnAudit &
second=$!
compile FrozenArrow FrozenSwitch FrozenMark FrozenProject FrozenEnv FrozenCarry \
  FrozenChain FrozenLocal FrozenRepeat FrozenPack FrozenStart || { wait "$second" || true; exit 1; }
wait "$second"
compile FrozenCase FrozenActual FrozenFinal FrozenAudit
lake env leanchecker --fresh -v FrozenFinal
