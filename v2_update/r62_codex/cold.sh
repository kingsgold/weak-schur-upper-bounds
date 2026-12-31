#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
exec bash slot.sh python3 -B audit.py
