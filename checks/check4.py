# numerical checks for the elementary items of batch 4
from math import gcd, lcm, isqrt, cos, pi
N=20000
spf=list(range(N*2+1))
for i in range(2,isqrt(2*N)+1):
    if spf[i]==i:
        for j in range(i*i,2*N+1,i):
            if spf[j]==j: spf[j]=i
def fac(n):
    f={}
    while n>1: p=spf[n]; f[p]=f.get(p,0)+1; n//=p
    return f
def carm(n):
    r=1
    for p,e in fac(n).items():
        r=lcm(r, (p-1)*p**(e-1) if (p>2 or e<3) else 2**(e-2))
    return r
def rad(n):
    r=1
    for p in fac(n): r*=p
    return r
# A173614
print("A173614 failures:", sum(1 for n in range(2,N) if lcm(*[p-1 for p in fac(n)])!=carm(rad(n))))
# A163617
a=[0]*(N+2)
for n in range(1,N+1): a[n]=2*a[n//2] if n%2==0 else 2*a[n//2]+2+(-1)**(n//2)
print("A163617 failures:", sum(1 for n in range(0,N) if a[n]!=(n^(n>>1))+(6*n+1-(-1)**n)//4), a[:8])
# A090079
def red(n):
    b=bin(n)[2:]; o=b[0]
    for c in b[1:]:
        if c!=o[-1]: o+=c
    return int(o,2)
def runs(n):
    b=bin(n)[2:]; return 1+sum(1 for i in range(1,len(b)) if b[i]!=b[i-1])
print("A090079 failures:", sum(1 for n in range(1,N) if red(n)!=(2**(runs(n)+1)+(n%2)-2)//3))
# A063956
def usp(n): return sum(p for p,e in fac(n).items() if e==1)
print("A063956 failures:", sum(1 for n in range(1,160) for m in range(1,160) if usp(n*m)!=usp(n)+usp(m)-usp(gcd(n*n,m))-usp(gcd(n,m*m))))
# A088883 / A088884
def isp(n):
    if n<2: return False
    if n%2==0: return n==2
    i=3
    while i*i<=n:
        if n%i==0: return False
        i+=2
    return True
t1=[p for p in range(2,3000) if isp(p) and isp(int(str(p)+str(p)[::-1])+2)]
t2=[p for p in range(2,3000) if isp(p) and isp(int(str(p)+str(p)[::-1])-2)]
print("A088883:",t1[:8],"not 1 mod 6:",[p for p in t1 if p%6!=1]); print("A088884:",t2[:8],"not 5 mod 6:",[p for p in t2 if p%6!=5])
# A106249
def lhp(n): return sum(1 for k in range(n) if n < 2*(2*k+1) < 3*n)
seq=[1,0,1,2,3,2,3,4,5,4,5,6,7,6,7,8,9,8,9,10,11,10,11,12,13,12,13,14,15]
print("A106249: roots of x^n+1 with Re<0 equal a(n-1), n=1..29: failures", sum(1 for n in range(1,len(seq)+1) if lhp(n)!=seq[n-1]), "; equal a(n): failures", sum(1 for n in range(1,len(seq)) if lhp(n)!=seq[n]), "; lhp(n+4)-lhp(n)=2 failures:", sum(1 for n in range(1,3000) if lhp(n+4)-lhp(n)!=2))
# A047239
g=[1,2]; sums={x+y+z for x in g for y in g for z in g}
while len(g)<400:
    m=g[-1]+1
    while m in sums: m+=1
    g.append(m); sums|={m+y+z for y in g for z in g}
print("A047239 greedy equals {1,2 mod 6}:", g==[x for x in range(1,6*200+3) if x%6 in (1,2)][:400])
# A001481
S=[n for n in range(0,40000) if all(e%2==0 for p,e in fac(n).items() if p%4==3)] if True else []
Ss=set(S); bad=[]
k=1
while 2**k<40000:
    for x in S:
        y=2**k-x
        if y>x>0 and y in Ss: bad.append((x,y))
    k+=1
print("A001481 pairs of distinct positive terms summing to 2^k (k>=1):", bad)
