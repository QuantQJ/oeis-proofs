# batch 5, elementary checks from the definitions
from math import isqrt
# A023408 / A023402
def digs(S,K):
    N=0; out=[]
    for k in range(K):
        c=[d for d in S if (d*10**k+N)%2**(k+1)==0]; assert len(c)==1
        N+=c[0]*10**k; out.append(c[0])
    return out
a=digs((5,6),3000); b=digs((3,4),3000)
print("A023408 starts",a[:12],"A023402 starts",b[:12],"; a+b=9 for n>1 failures:",sum(1 for i in range(1,3000) if a[i]+b[i]!=9),"; n=1 sum",a[0]+b[0])
# A225004
N=3000
def nd(n):
    c=1;p=2
    while p*p<=n:
        e=0
        while n%p==0: n//=p; e+=1
        c*=e+1; p+=1
    return c*(2 if n>1 else 1)
bad=0; first=[]
for n in range(1,N+1):
    d=nd(n); best=max(k for k in range(1,n+1) if n%k==0 and nd(n*k)<2*d)
    # proof says multiplier k must divide n; cross-check with non-divisors up to 4n
    assert all(nd(n*k)>=2*d for k in range(1,min(4*n,400)+1) if n%k)
    first.append(n*best)
print("A225004 first terms",first[:12],"(all multipliers divide n, n<=%d)"%N)
# A059906
def odd_bits(n):
    r=0;i=0;n>>=1
    while n: r|=(n&1)<<i; n>>=2; i+=1
    return r
def v2(k): return (k&-k).bit_length()-1
bad1=bad2=0; s=0
for n in range(0,20000):
    if n: 
        v=v2(n); s+= (2**(v//2) if v%2==0 else 0)   # (sqrt2^v+(-sqrt2)^v)/2
    f2=-sum((-1)**k*2**(k//2)*(n>>k) for k in range(1,n+1 if n<40 else 40))
    bad1+= (n-s!=odd_bits(n)); bad2+= (f2!=odd_bits(n))
print("A059906 failures (form 1, form 2):",bad1,bad2,[odd_bits(n) for n in range(12)])
# A090996
def lead(n):
    b=bin(n)[2:]; return len(b)-len(b.lstrip('1')) if n else 0
w=lambda n: n.bit_length()-1
print("A090996 failures n=1..10^6:",sum(1 for n in range(1,10**6) if w(n+1)*(w(n+1)-w(n)+1)-w(2**(w(n+1)+1)-n-1)!=lead(n)))
# A003278, A191107, A055246, A190640
def T(m): return int(bin(m)[2:],3) if m else 0
M=4000
A003278=[1+T(n-1) for n in range(1,M+1)]
S={1}; fr=[1]
while fr:
    nx=[]
    for x in fr:
        for y in (3*x-2,3*x+1):
            if y<3**14 and y not in S: S.add(y); nx.append(y)
    fr=nx
A191107=sorted(S)[:M]
def tern(n):
    d=[]
    while n: d.append(n%3); n//=3
    return d
A190640=[n for n in range(1,3**11) if tern(n)[0]==2 and 1 not in tern(n)][:1000]
A005836=[T(m) for m in range(M)]
A055246=[1+6*t for t in A005836]
S2={1}; fr=[1]
while fr:
    nx=[]
    for x in fr:
        for y in (3*x-2,3*x+4):
            if y<3**14 and y not in S2: S2.add(y); nx.append(y)
    fr=nx
print("A003278=(A191107+2)/3:",all(3*A003278[i]-2==A191107[i] for i in range(2000)),
      "; A191107=(A055246+1)/2:",all(2*A191107[i]-1==A055246[i] for i in range(2000)),
      "; A191107(n)=A003278(2n-1):",all(A191107[n-1]==A003278[2*n-2] for n in range(1,2000)),
      "; A190640=A055246+1=2*A191107:",all(A190640[i]==A055246[i]+1==2*A191107[i] for i in range(1000)),
      "; A055246 rule 3x-2,3x+4:",sorted(S2)[:2000]==A055246[:2000],
      "; A055246 k-identity:",all((A055246[(2*n-1)*2**(k-1)-1]+2)==3**k*A055246[n-1] for n in range(1,60) for k in range(1,6)))
print("data:",A003278[:8],A191107[:8],A055246[:8],A190640[:5])
