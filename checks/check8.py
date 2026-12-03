# batch 8 checks from the definitions
import sys
from functools import lru_cache
sys.setrecursionlimit(10000)
def v2(n): return (n&-n).bit_length()-1
# A264596 from the definition: position of n in S_n (binary, least significant bit first, lexicographic)
def key(m): return bin(m)[2:][::-1]
def w_def(n): return sorted(range(n+1), key=key).index(n)
@lru_cache(None)
def w(n): return 0 if n==0 else (w(n//2) if n%2==0 else w(n//2)+n//2+1)
print("A264596 definition vs Heinz recurrence n<=600:", all(w_def(n)==w(n) for n in range(601)), [w_def(n) for n in range(12)])
W=0; bad=0
for n in range(1,1500):
    for j in range(1,n+1): W+=v2(n*n+j*j)
    bad+= (w(n)!=n*(n+3)//2-W)
print("A264596 conjecture n=1..1499 failures:", bad)
rev=lambda n:int(bin(n)[2:][::-1],2)
print("A030101 conjecture n=1..200000 failures:", sum(1 for n in range(1,200001) if rev(n)!=2*w(n)-2*w(n-(1<<(n.bit_length()-1)))-1))
# A126198 / A039671
@lru_cache(None)
def F(n,m):
    if n==0: return 1
    if n<0 or m==0: return 0
    return sum(F(n-i,m) for i in range(1,m+1))
def comps(n,k):
    c=[1]+[0]*n
    for s in range(1,n+1): c[s]=sum(c[s-p] for p in range(1,min(k,s)+1))
    return c[n]
A039671=[1,1,3,8,21,53,130,310,724,1661,3757,8398,18588,40800,88918,192592]
print("A039671 = row sums of postage array up to diagonal:", [sum(F(n,m) for m in range(n+1)) for n in range(16)]==A039671, "; = Sum_k T(n,k) n=1..15:", all(sum(comps(n,k) for k in range(1,n+1))==A039671[n] for n in range(1,16)))
# A165556: simulate the symmetric Josephus process?  explore JI via the entry's recurrences needs base values; print blocks from data formula only
# A165556 via the recurrences of the entry (base values JI(1..7) from A325594), with the size invariants used in the proof
JI={1:1,2:1,3:3,4:4,5:3,6:6,7:1}
def ji(n):
    if n in JI: return JI[n]
    q,r=divmod(n,8); a=ji(2*q); b=ji(2*q+1)
    v=[4*a-1-(a//(q+1)), 8*q+5-4*a, 4*a-3-(a//(q+2)), 8*q+7-4*a, 8*q+8-4*b+(b//(q+2)), 4*b-1, 8*q+10-4*b+(b//(q+2)), 4*b-3][r]
    JI[n]=v; return v
def M(n): return (n).bit_length()-1 if (n+1)&n else (n+1).bit_length()-2   # ceil(log2(n+1)) - 1
bad=0
for n in range(1,400001):
    v=ji(n); q=n//2; L=(n+1).bit_length()-1
    conj=(1-(-1)**(n+(n+1)*L))//2
    if v%2!=conj: bad+=1
    if M(n)%2==1:
        ok = v%2==1 and (v<=q if n%2==0 else v>=q+2)
    else:
        ok = v%2==n%2 and (v>=q+2 if n%2==0 else v<=q+1)
    if not ok or not (1<=v<=n): bad+=1
print("A165556: conjecture and invariants for n<=4*10^5: failures", bad)
