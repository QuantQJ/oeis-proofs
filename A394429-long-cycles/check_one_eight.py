"""Replay the one-eight certificates directly from the decimal branches."""
from math import gcd


def fixed_point(word):
    # After the prefix the affine map is (A*x - L*T - C)/K.
    A, L, C, K = 1, 0, 0, 1
    for b in word:
        A, L, C, K = ((10+b)*A, (10+b)*L+10*K,
                      (10+b)*C+b*b*K, 10*K)
    return L, C, A-K


def check(j, exponent):
    word = (6,)*j + (8,)
    H = 9*8**j - 5**(j+1)
    assert gcd(10, H) == 1 and (5*pow(10, exponent, H)-24) % H == 0
    points = [fixed_point(word[r:]+word[:r]) for r in range(j+1)]
    for i, (L, C, D) in enumerate(points):
        b = word[i]
        assert D < L < 2*D and 0 <= C < 10**min(exponent, 4*len(word)+10)
        # C<T and L<=2D-1 establish the upper leading-digit bound.
        assert (L*pow(10, exponent, 10*D)+C-b*D) % (10*D) == 0
        next_L, next_C, next_D = points[(i+1) % len(word)]
        assert next_D == D
        assert 10*next_L == (10+b)*L-10*D
        assert 10*next_C == (10+b)*C-b*b*D
    if j == 1:
        T = 10**exponent
        orbit = [(L*T+C)//D for L, C, D in points]
        assert len(set(orbit)) == len(word)
        for i, x in enumerate(orbit):
            s = str(x)
            actual = int(s[0])*int(s[1:]) + int(s[-1])*int(s[:-1])
            assert actual == orbit[(i+1) % len(word)]
    print(f"exact period {len(word):2d}  E={exponent}")


if __name__ == "__main__":
    for parameters in [(1, 45), (4, 7656), (10, 197645448),
                       (13, 1459519839729), (16, 64644673759146),
                       (20, 3036637970741947726), (25, 325925927230208571855113)]:
        check(*parameters)
