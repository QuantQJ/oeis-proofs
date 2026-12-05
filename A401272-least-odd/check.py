"""Exact least odd term of OEIS A401272, using shifted subset-sum polynomials."""
from itertools import accumulate
from bisect import bisect_right

LIMIT = 159075
WIDTH = 2048
s = [0] * (LIMIT + 1)
for d in range(1, LIMIT // 2 + 1):
    for m in range(2*d, LIMIT+1, d):
        s[m] += d
rich = [i for i in range(1, LIMIT+1) if s[i] > i]
prefix = [0, *accumulate(rich)]
nmax = bisect_right(prefix, LIMIT) - 1
possible = [1] + [0]*nmax
mask = (1 << (WIDTH+1))-1
for i,x in enumerate(rich, 1):
    if x > rich[nmax-1]+WIDTH:
        break
    for j in range(min(i,nmax), 0, -1):
        shift = x-rich[j-1]
        if shift > WIDTH:
            break
        possible[j] |= (possible[j-1] << shift) & mask

def minimum(j):
    base = prefix[j]
    for t in range(min(WIDTH, LIMIT-base)+1):
        if possible[j]>>t&1 and s[base+t]>base+t:
            return base+t
    return None

values=[minimum(i) for i in range(1,nmax+1)]
assert all(v is not None for v in values)
assert prefix[nmax+1]>LIMIT
hits=[(v,n) for n,v in enumerate(values,1) if v%2]
print('cutoffs',nmax,prefix[nmax],prefix[nmax+1])
print('number of odd terms up to bound',len(hits))
print('least odd (value, index)',min(hits))
print('head',values[:10])
