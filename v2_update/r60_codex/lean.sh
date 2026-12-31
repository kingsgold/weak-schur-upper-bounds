set -euo pipefail
unset LEAN_NUM_THREADS
python3 -B -c "import os; print(len(os.sched_getaffinity(0)))" > build/affinity
export MIMALLOC_ARENA_RESERVE=65536 MIMALLOC_MAX_VABITS=44 MIMALLOC_RETRY_ON_OOM=0 LEAN_STACK_SIZE_KB=8192
lean --version | cut -d, -f1
timeout 90s lean -j1 -M1024 -s8192 -R ../r56_pi -o build/Bridge.olean ../r56_pi/Bridge.lean > build/bridge.log
timeout 90s lean -j1 -M1024 -s8192 -o build/Interior.olean Interior.lean > build/interior.log
cd build
for m in Bridge Interior; do timeout 90s leanchecker -v "$m"; done
