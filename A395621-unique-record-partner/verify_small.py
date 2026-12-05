"""Rational interval certificate for the finite part of Hasler's uniqueness question."""
from math import isqrt

LIMIT = 1600
SCALE = 1 << 64


def verify():
    # sqrt(n) * SCALE is in [roots[n], roots[n]+1).
    roots = {n: isqrt(n * SCALE**2) for n in range(2, LIMIT) if isqrt(n)**2 != n}
    record = (SCALE, SCALE)
    witnesses = []
    for k, root in roots.items():
        better = []
        for m, other_root in roots.items():
            if m >= k:
                break
            approximate = root + other_root
            nearest = (approximate + SCALE // 2) // SCALE
            error = abs(approximate - nearest * SCALE)
            assert error + 2 < SCALE // 2
            distance = (max(0, error - 2), error + 2)
            if distance[1] < record[0]:
                better.append((m, distance))
            else:
                assert distance[0] >= record[1], (k, m, record, distance)
        assert len(better) <= 1, (k, better)
        if better:
            m, record = better[0]
            witnesses.append((k, m))
    print(f"Every record has a unique partner through k = {LIMIT - 1}.")
    print(witnesses)


if __name__ == "__main__":
    verify()
