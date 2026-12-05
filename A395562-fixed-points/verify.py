"""Certify root-sum fixed points by monotone integer interval bounds."""
from math import isqrt

def iroot(x,j):
    if j==2:
        return isqrt(x)
    if x<2**j:
        return 1
    h=1<<((x.bit_length()+j-1)//j)
    while True:
        s=((j-1)*h+x//(h**(j-1)))//j
        if s>=h:
            assert h**j<=x<(h+1)**j
            return h
        h=s

def mobius(j):
    sign=1
    for p in range(2,isqrt(j)+1):
        if j%p==0:
            j//=p
            if j%p==0:
                return 0
            sign=-sign
    return -sign if j>1 else sign

def canonical(b):
    return not any(iroot(b,j)**j==b for j in range(2,b.bit_length()))

def isolate(g):
    coeffs=[(j,-mobius(j)-int(g%j==0)) for j in range(2,641)]
    coeffs=[(j,a) for j,a in coeffs if a]
    constant=1-sum(g%d==0 for d in range(2,g+1))
    def check(l,h):
        x,y=l**g,h**g
        low=high=constant
        for j,c in coeffs:
            if 2**j>y:
                break
            u,v=iroot(x,j)-1,iroot(y,j)-1
            low+=min(c*u,c*v)
            high+=max(c*u,c*v)
        if low<=0<=high:
            if l==h:
                if canonical(l):
                    yield l,g
            else:
                m=(l+h)//2
                yield from check(l,m)
                yield from check(m+1,h)
    last=iroot(2**640,g)
    l=2
    while l<=last:
        h=min(l*2-1,last)
        yield from check(l,h)
        l=h+1

if __name__=='__main__':
    solutions=[s for g in range(2,641) for s in isolate(g)]
    assert solutions==[(2,2),(3,4)]
    print("Perfect powers >1 at fixed points:",solutions)
