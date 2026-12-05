"""Independent search using divisor factorization and decreasing largest summands."""
from bisect import bisect_right
from functools import lru_cache
from itertools import accumulate
from math import isqrt


@lru_cache(None)
def abundant(n):
    if n < 2:
        return False
    s = 1
    for d in range(2, isqrt(n)+1):
        if n % d == 0:
            s += d
            if d != n//d:
                s += n//d
    return s > n


def check():
    expected = 118965
    coins = []
    s = 0
    a = 0
    while s <= expected:
        a += 1
        if abundant(a):
            coins.append(a)
            s += a
    # For each n below this cutoff an abundant attainable sum can be found
    # within 2048 of the prefix. A summand is then at most a_n+2048.
    coins.extend(t for t in range(a+1,a+2049) if abundant(t))
    prefixes = [0, *accumulate(coins)]

    @lru_cache(None)
    def possible(n, total, count):
        if n == 0:
            return total == 0
        count = min(count, bisect_right(coins,total-prefixes[n-1]))
        if count < n or total < prefixes[n] or total > prefixes[count]-prefixes[count-n]:
            return False
        if total == prefixes[n]:
            return True
        return any(possible(n-1,total-coins[i],i) for i in range(count-1,n-2,-1))

    odd_minima = []
    for n in range(1, bisect_right(prefixes, expected)):
        v = next(v for v in range(prefixes[n],prefixes[n]+2049) if abundant(v)
                 and possible(n,v,len(coins)))
        if v % 2:
            odd_minima.append((n,v))
    assert odd_minima == [(239,expected)]
    assert prefixes[240] == 119921
    print('least odd term is a(239) = 118965; S(240) =',prefixes[240])


if __name__ == '__main__':
    check()
