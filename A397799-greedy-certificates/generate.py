"""Exact lengths of restricted greedy Egyptian fractions by modular evaluation."""
import json
from math import gcd, prod
from pathlib import Path


def primes_through(p):
    return [u for u in range(2, p + 1) if all(u % d for d in range(2, u))]


def certificate(modulus):
    a, b = 1, 1
    previous = 1
    prefix = []
    # Past this boundary, the old denominator can never bind again.
    while b <= 2 * modulus * a or b <= previous * a:
        d = max(previous + 1, (b + a - 1) // a)
        while gcd(d, modulus) > 1:
            d += 1
        prefix.append(d)
        a, b = a * d - b, b * d
        g = gcd(a, b)
        a, b = a // g, b // g
        previous = d
        if a == 0:
            return {"prefix": prefix, "tail": [], "length": len(prefix)}

    initial_b = b
    steps = []

    def denominator_mod(m):
        # Build requested moduli back from the output, then evaluate forward.
        levels = []
        for old_a, j, g in reversed(steps):
            levels.append(m)
            m *= old_a * g
        residue = initial_b % m
        for (old_a, j, g), required in zip(steps, reversed(levels)):
            residue = (residue * (residue + j) // (old_a * g)) % required
        return residue

    while a != 1:
        residue = denominator_mod(a * modulus)
        j = (-residue) % a
        while gcd((residue + j) // a, modulus) > 1:
            j += a
        assert j > 0
        residue = denominator_mod(a * j)
        g = gcd(j, residue * ((residue + j) // a))
        steps.append((a, j, g))
        a = j // g
    return {"prefix": prefix, "tail": steps, "length": len(prefix) + len(steps) + 1}


if __name__ == '__main__':
    primes = primes_through(211)
    problems = {f"A397799({n})": prod(primes[1:n]) for n in (24, 34, 38, 46)}
    problems["A397798 variant k=4"] = 30
    problems["A397798 variant k=5"] = 210
    result = {}
    for label, modulus in problems.items():
        result[label] = {"modulus": modulus, **certificate(modulus)}
        print(label, result[label]["length"])
    Path(__file__).with_name('certificates.json').write_text(json.dumps(result, indent=2) + '\n')
