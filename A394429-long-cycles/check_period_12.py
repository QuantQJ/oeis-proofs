"""Check the twelve decimal branches directly in affine coordinates."""
from math import gcd

word = tuple(map(int, "686666684846"))
exponent = 89136975081
denominator = 74668225967
initial = (115593297145, 491607337242)
lead, bias = initial
assert gcd(denominator, 10) == 1
residue = pow(10, exponent, 10 * denominator)
states = set()

# At each step x = (lead * 10**exponent + bias) / denominator.
for digit in word:
    assert denominator <= lead < 2 * denominator
    assert 0 <= bias and len(str(bias)) <= exponent
    assert (lead * residue + bias) % (10 * denominator) == digit * denominator
    states.add((lead, bias))
    lead, remainder = divmod((10 + digit) * lead - 10 * denominator, 10)
    assert remainder == 0
    bias, remainder = divmod((10 + digit) * bias - digit**2 * denominator, 10)
    assert remainder == 0
assert (lead, bias) == initial and len(states) == len(word)
assert all(word != word[i:] + word[:i] for i in range(1, len(word)))
print("Closed twelve-step orbit; digit word has exact period 12.")
