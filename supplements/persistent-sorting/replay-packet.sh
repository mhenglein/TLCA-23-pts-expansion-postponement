#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../formal"
unset LEAN_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
src=../supplements/persistent-sorting
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

lake env lean --version
lake build FrontierResearch.WrappedCalls.Frames FrontierResearch.NormalTelescope FrontierResearch.PairWitness.Stages
export LEAN_PATH="$tmp"
for name in Packet PacketLoop PacketVisits PacketOpen PacketTypes PacketControl; do
  lake env lean -R "$src" -o "$tmp/$name.olean" "$src/$name.lean"
done
lake env lean "$src/PacketAudit.lean"
lake env leanchecker --fresh -v PacketControl
