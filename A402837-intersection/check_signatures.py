"""Independent exact certificate for the fourth common member of A402837 and A080259."""
from bisect import bisect_right
from functools import lru_cache
from itertools import combinations, permutations
from math import isqrt, prod

LIMIT = 70_761_600
PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29)
assert prod(PRIMES) > LIMIT


def canonical_shapes(n=1, exps=(), cap=LIMIT.bit_length()):
    """Minimum representative of each possible multiset of positive exponents."""
    if exps:
        yield n, exps
    p = PRIMES[len(exps)]
    for e in range(1, cap + 1):
        n *= p
        if n > LIMIT:
            break
        yield from canonical_shapes(n, exps + (e,), e)


@lru_cache(None)
def ways(n, minimum):
    # The singleton contributes one. Otherwise remove the first (least) factor.
    return 1 + sum(ways(n // d, d) for d in range(minimum, isqrt(n) + 1) if n % d == 0)


def is_prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def realizations(exps, high):
    # Placing the smallest exponent on the largest prime minimizes the minimum
    # possible value for fixed largest prime. Smaller primes also minimize it.
    rest = prod(p ** e for p, e in zip(PRIMES, exps[:-1]))
    primes = []
    q = 2
    while rest * q ** exps[-1] <= high:
        if is_prime(q):
            primes.append(q)
        q += 1
    for support in combinations(primes, len(exps)):
        if support == PRIMES[:len(exps)]:
            continue
        for powers in set(permutations(exps)):
            n = prod(p**e for p, e in zip(support, powers))
            if n <= high:
                yield n


def solve():
    shapes = sorted(canonical_shapes())
    best = 0
    records = []
    ties = []
    for n, exps in shapes:
        count = ways(n, 2)  # includes the singleton; same ordering for n >= 2
        if count > best:
            best = count
            records.append(n)
        if count == best:
            ties.append((n, exps, count))
    hits = []
    for n, exps, count in ties:
        j = bisect_right(records, n)
        upper = records[j] - 1 if j < len(records) else LIMIT
        for v in realizations(exps, upper):
            hits.append((v, count - 1))
    return sorted(hits)


if __name__ == '__main__':
    for hit in solve():
        print(*hit)
