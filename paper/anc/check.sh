#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
mkdir -p replay
g++ -std=c++17 -O3 matroid_check.cpp -o replay/matroid_check
replay/matroid_check 6 > replay/matroid_check.txt
diff -u matroid_check.txt replay/matroid_check.txt
echo "matroid_check passed"
python3 certificates.py > replay/certificates.txt
diff -u certificates.txt replay/certificates.txt
echo "certificates passed"
