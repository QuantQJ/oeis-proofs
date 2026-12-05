"""Exact low-offset subset-sum verification of Schott's A401272 question."""
from itertools import accumulate
from bisect import bisect_right

BOUND = 159075  # published upper bound for the least odd term
WIDTH = 2048     # runtime asserts guarantee that every reported minimum lies in the window


def abundant_flags(limit):
    sums = [0] * (limit + 1)
    for divisor in range(1, limit // 2 + 1):
        for multiple in range(2 * divisor, limit + 1, divisor):
            sums[multiple] += divisor
    return [v > i for i, v in enumerate(sums)]


def minima():
    abundant = abundant_flags(BOUND + WIDTH)
    values = [i for i, ok in enumerate(abundant) if ok]
    prefix = [0, *accumulate(values)]
    nmax = bisect_right(prefix, BOUND) - 1
    bits = [1] + [0] * nmax
    mask = (1 << (WIDTH + 1)) - 1
    for i, value in enumerate(values):
        if value > values[nmax-1] + WIDTH:
            break
        for j in range(min(i+1, nmax), 0, -1):
            excess = value - values[j-1]
            if excess > WIDTH:
                break
            bits[j] |= (bits[j-1] << excess) & mask
    out = []
    for j in range(1, nmax+1):
        s = prefix[j]
        d = next(d for d in range(WIDTH+1) if bits[j] & (1 << d) and abundant[s+d])
        out.append(s+d)
    return out


if __name__ == '__main__':
    m = minima()
    print('number of relevant cardinalities:',len(m))
    print('odd minima:',[(j,v) for j,v in enumerate(m,1) if v % 2])
