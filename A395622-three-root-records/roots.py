"""Exact scaled fractional parts of the square roots of positive nonsquares."""
import sys
from math import isqrt

for k in range(2, int(sys.argv[1]) + 1):
    r = isqrt(k)
    if r*r != k:
        print(k, isqrt(k << 120) - (r << 60))
