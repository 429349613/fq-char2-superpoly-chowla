#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PATH="$PWD/formal-tools/lean-4.36.0-linux/bin:$PATH" LEAN_NUM_THREADS=1
gate=formal-recovery-lean-gate.log
for ((i=0; i<150; ++i)); do
  if grep -q '^Build completed successfully' "$gate"; then break; fi
  if grep -qE '^error:|Some required targets logged failures' "$gate"; then
     echo "Build failure, audit not run"; exit 2
  fi
  sleep 4
done
grep -q '^Build completed successfully' "$gate" || { echo "No completed build within the audit wait window"; exit 3; }
mapfile -t old < <(sed -n 's/^import SuperPolyChar2.Part63//p' formal-twin-cloud/lean/SuperPolyChar2/Part63Checked.lean)
mods=("${old[@]}" MovingMangoldt MovingPrimePower MovingSingular MovingTwinAssembly MovingActualSingular RayBucketVariance)
python3 -B audit-after-recovery.py "${mods[@]}" --source formal-part63-recovery-audit.lean --log formal-part63-recovery-audit.log
