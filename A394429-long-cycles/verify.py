"""Certify infinite families for five exact decimal-map periods."""
from math import gcd

# The exponent E means that T = 10**E.
EXAMPLES = {
    "6666888": 74662,
    "44688488": 619983,
    "446888666": 1586745,
    "4468684888": 45724842,
    "44686688488": 1078197968,
}


def coefficients(word):
    slope, lead, bias, factor = 1, 0, 0, 1
    for b in word:
        h = 5 + b // 2
        slope *= h
        lead = h * lead + 5 * factor
        bias = h * bias + (b * b // 2) * factor
        factor *= 5
    return slope - factor, lead, bias


def demand(condition):
    if not condition:
        raise ValueError("invalid cycle certificate")


def check(text, exponent):
    word = tuple(map(int, text))
    period = len(word)
    demand(all(b in (2, 4, 6, 8) for b in word))
    demand(all(word != word[i:] + word[:i] for i in range(1, period)))
    coefficients_by_phase = [coefficients(word[i:] + word[:i]) for i in range(period)]
    for i, (d, lead, bias) in enumerate(coefficients_by_phase):
        # Each X_i = (lead_i*T+bias_i)/d has leading digit 1 once T > bias_i.
        demand(d > 0 and gcd(d, 10) == 1)
        demand(lead >= d and bias >= 0 and lead < 2 * d)
        demand(exponent >= len(str(bias)) and 2*d - lead >= 1)
        # Test integrality and prescribed last digit by a single congruence.
        demand((lead * pow(10, exponent, 10*d) + bias) % (10*d) == d * word[i])
        next_d, next_lead, next_bias = coefficients_by_phase[(i+1) % period]
        h = 5 + word[i] // 2
        demand(next_d == d)
        demand(5 * next_lead == h * lead - 5 * d)
        demand(5 * next_bias == h * bias - word[i]**2 // 2 * d)

    if period == 7:
        # Expand the actual seven integers and use the original decimal rule.
        t = 10**exponent
        values = [(l*t+c)//d for d,l,c in coefficients_by_phase]
        demand(len(set(values)) == period)
        for x, y in zip(values, values[1:] + values[:1]):
            first, rest = divmod(x, t)
            truncated, last = divmod(x, 10)
            demand(first == 1 and first * rest + truncated * last == y)
    print(period, text, exponent, *coefficients_by_phase[0])


if __name__ == "__main__":
    for digits, exponent in EXAMPLES.items():
        check(digits, exponent)
