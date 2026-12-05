"""Check a modular trace forward using one sufficient modulus for every division."""
import json
from fractions import Fraction
from math import gcd, prod
from pathlib import Path


def demand(condition):
    if not condition:
        raise ValueError("inconsistent certificate")


def check(record, modulus):
    demand(record["modulus"] == modulus)
    remaining = Fraction(1)
    previous = 1
    for d in record["prefix"]:
        a, b = remaining.numerator, remaining.denominator
        least = max(previous + 1, -(-b // a))
        demand(d >= least and gcd(d, modulus) == 1)
        demand(all(gcd(v, modulus) > 1 for v in range(least, d)))
        remaining -= Fraction(1, d)
        demand(remaining >= 0)
        previous = d

    tail = record["tail"]
    if not remaining:
        demand(not tail and record["length"] == len(record["prefix"]))
        return
    a, b = remaining.numerator, remaining.denominator
    demand(b > max(previous, 2 * modulus) * a)
    demand(gcd(b, modulus) == 1)

    # Include every local test modulus and every exact division still to come.
    precision = 1
    losses = 1
    for u, j, g in tail:
        demand(u > 1 and j > 0 and g > 0)
        for required in (u * modulus, u * j):
            precision *= required // gcd(precision, required)
        losses *= u * g
    precision *= losses
    residue = b % precision
    for u, j, g in tail:
        demand(u == a and precision % (a * modulus) == 0)
        demand(precision % (a * j) == 0)
        least_offset = (-residue) % a
        demand(j >= least_offset and (j - least_offset) % a == 0)
        demand(all(gcd((residue + v) // a, modulus) > 1
                   for v in range(least_offset, j, a)))
        d = (residue + j) // a
        demand(gcd(d, modulus) == 1 and gcd(j, residue * d) == g)
        loss = a * g
        demand((residue * (residue + j)) % loss == 0)
        demand(precision % loss == 0)
        precision //= loss
        residue = (residue * (residue + j) // loss) % precision
        a = j // g
    demand(a == 1)
    demand(record["length"] == len(record["prefix"]) + len(tail) + 1)


if __name__ == '__main__':
    primes = [k for k in range(2, 212) if all(k % d for d in range(2, k))]
    targets = {f"A397799({n})": (prod(primes[1:n]), length)
               for n, length in ((24, 49), (34, 46), (38, 103), (46, 41))}
    targets["A397798 variant k=4"] = (30, 95)
    targets["A397798 variant k=5"] = (210, 283)
    records = json.loads(Path(__file__).with_name('certificates.json').read_text())
    demand(records.keys() == targets.keys())
    for name, (modulus, expected) in targets.items():
        check(records[name], modulus)
        demand(records[name]["length"] == expected)
        print(f"{name} = {expected}")
