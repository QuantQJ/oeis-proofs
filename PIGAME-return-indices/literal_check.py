"""Check the grouped transition counts against an independent literal interpreter."""
from indices import first_index, setup

numerators = (365,29,79,679,3159,83,473,638,434,89,17,79,31,41,517,111,305,23,73,61,37,19,89,41,833,53,86,13,23,67,71,83,475,59,41,1,1,1,1,89)
denominators = (46,161,575,451,413,407,371,355,335,235,209,122,183,115,89,83,79,73,71,67,61,59,57,53,47,43,41,38,37,31,29,19,17,13,291,7,11,1024,97,1)
rules=tuple(zip(numerators,denominators))

def advance(x):
    return next(x//d*n for n,d in rules if x%d==0)

def replay(start,steps,expected,terminal=False):
    x=start
    for i in range(steps):
        if i:
            assert x & (x-1)
        x=advance(x)
    assert x==expected
    if terminal:
        assert not (x & (x-1))

for k in (0,1):
    ticks,b,c,d=setup(k)
    replay(2**k,ticks,23*3**b*5**c*7**d)
replay(1,first_index(0)[0],8,True)

for b in range(8):
    for d in range(1,6):
        for c in range(2,8):
            replay(23*3**b*5**c*7**d, d*(4+6*c)+b*(4*c-1)+4,
                   23*3**(c*d)*5**(c-1)*7**((c-1)*b))
        replay(23*3**b*5*7**d,8*d+1,41*3**b*11**d)
        q=b//d
        replay(41*3**b*11**d,2*b+q*(3+2*d)+d+2+q//10,2**(q%10),True)
print("Literal FRACTRAN initialization, loop and termination checks passed.")
