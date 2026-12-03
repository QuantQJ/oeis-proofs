# Power index of every solution X (X^2-1 smooth): X + Y*sqrt(D) = eps_D^k, D squarefree.
# k is found by repeated integer Chebyshev-root extraction: X = T_j(r) with r an integer > 1.
import sys
from collections import Counter, defaultdict
def primes_upto(n):
    s=bytearray([1])*(n+1); s[:2]=b'\0\0'
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
PR=primes_upto(200)
def T(j,r):
    a,b=1,r
    for _ in range(j-1): a,b=b,2*r*b-a
    return b
def root(X,j):
    lo,hi=1,int(round((2*X)**(1.0/j)))+2
    while lo<hi:
        mid=(lo+hi)//2
        if T(j,mid)<X: lo=mid+1
        else: hi=mid
    return lo if lo>1 and T(j,lo)==X else 0
def index(X):
    k=1; base=X
    for j in PR:
        if 2**(j-1) > 2*base: break
        while True:
            r=root(base,j)
            if not r: break
            base=r; k*=j
    return k,base
def gpf(n):
    g=1
    for p in PR:
        if n%p==0:
            g=p
            while n%p==0: n//=p
    assert n==1
    return g
def load(f): return [int(l) for l in open(f) if l.strip()]
odd=load('data/oddsort.txt'); even=load('data/evensort.txt'); z=load('data/all200twins.txt')
# check against Voitle's legend (all X, 83-smooth)
allX=[(X,max(gpf(X-1),gpf(X+1))) for X in odd+even]
h83=Counter(index(X)[0] for X,g in allX if g<=83)
print("all X with X^2-1 83-smooth:",sum(h83.values()),dict(sorted(h83.items())))
rows=[]
for n in z:
    X=2*n+1; k,b=index(X); rows.append((n,max(gpf(n),gpf(n+1)),k,b))
najman=set((X-1)//2 for X in odd)
print("Zenodo list",len(rows),"; its <=97 part equals Najman odd list:",set(n for n,g,k,b in rows if g<=97)==najman)
for P in (47,67,83,97,113,151,199):
    h=Counter(k for n,g,k,b in rows if g<=P); print(f"pairs p<={P}: {sum(h.values())} {dict(sorted(h.items()))}")
first={}
for n,g,k,b in rows:
    if k not in first or (g,n)<first[k][:2]: first[k]=(g,n,b)
print("first appearance of each power among pairs (complete to 97; conjecturally complete to 199):")
for k in sorted(first): g,n,b=first[k]; print(f"  k={k:2d}: limit {g:3d}  n={n}  fundamental x1={b}")
import json; json.dump(rows,open('data/pairs199_index.json','w'))
