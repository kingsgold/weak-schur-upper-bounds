set -euo pipefail
unset LEAN_NUM_THREADS
python3 -B -c "import os; print(len(os.sched_getaffinity(0)))" > build/affinity
test "$(cat build/affinity)" = 1
lean --version | cut -d, -f1
timeout 90s lean -j1 -M1024 -s8192 -R ../r56_pi -o build/Bridge.olean ../r56_pi/Bridge.lean > build/bridge.log
timeout 90s lean -j1 -M1024 -s8192 -R ../r60_codex -o build/Interior.olean ../r60_codex/Interior.lean > build/interior.log
timeout 90s lean -j1 -M1024 -s8192 -o build/Boundary.olean Boundary.lean > build/boundary.log
timeout 90s lean -j1 -M1024 -s8192 -o build/Echo.olean Echo.lean > build/echo.log
cd build
for m in Bridge Interior Boundary Echo; do timeout 90s leanchecker -v "$m"; done
