"""Classify all occurrences through 2**505 by an exact terminal window."""
def weight(x):
    return bin(x).count("1")

def value_at_power(m):
    n=2**m
    window=min(n,512)
    possible={0} if n==window else set(range(2*m+3))
    for j in range(n-window+1,n+1):
        bits=weight(j)
        possible={bits+weight(v) for v in possible}
    assert len(possible)==1, (m, possible)
    return possible.pop()

exponents=[m for m in range(506) if value_at_power(m)==2]
assert exponents==[1,6,13,15,59,63,505],exponents
print(exponents)
