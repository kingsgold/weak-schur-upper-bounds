#!/usr/bin/env bash
set -euo pipefail
g++ -std=c++17 -O3 -Wall -Wextra -Werror -pedantic tree.cpp -o build/tree
