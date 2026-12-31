#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p build runs lead_audit
if [[ ${1:-} != --in-slot ]]; then
    export CPU="${CPU:-0-12,14,16,18,20,22,24,26}"
    exec bash slot.sh bash cold.sh --in-slot
fi
unset TRACE PIN
echo 0102122010 | python3 -B ../verify.py - --expected-n 10
bash compile.sh
core=$(python3 -B -c 'import os; print(min(os.sched_getaffinity(0)))')
taskset -c "$core" bash lean.sh > build/kernel.log 2>&1
python3 -B produce.py > build/produce.log
timeout 3600s python3 -u -B audit.py | tee build/cold.log
