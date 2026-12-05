"""Independent 100-bit check of the first new record via binary nearest neighbors."""
from bisect import bisect_left, insort
from math import isqrt

q = 1 << 100
points = []
previous = 4*q
rows = []
for c in range(2, 2783):
    if isqrt(c)**2 == c:
        continue
    x = isqrt(c*q*q) % q
    if len(points) >= 2:
        best = 4*q
        for i,(u,a) in enumerate(points[:-1]):
            target = (-x-u) % q
            right = bisect_left(points, (target, -1), lo=i+1)
            # Points live on a circle modulo q. Check both sides and wraparound.
            for j in (max(i+1,right-1),min(len(points)-1,right),i+1,len(points)-1):
                diff = abs(points[j][0]-target)
                best = min(best, diff, q-diff)
        assert abs(best-previous) > 6
        if best < previous:
            rows.append(c)
            previous = best
    insort(points,(x,c))
assert rows == [5,6,8,11,17,23,31,73,108,123,219,306,399,548,765,870,925,2253,2782]
print("First new term independently certified:", rows[-1])
