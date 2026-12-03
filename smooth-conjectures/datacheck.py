# Checks on the lists of consecutive smooth pairs.
# rows: [n, limit, index, base]; limit <= 97 is the unconditional Luca-Najman list, <= 199 the Zenodo list.
import json, math, subprocess
rows=json.load(open('data/pairs199_index.json')   # written by sequence/index_lists.py)
pr=[p for p in range(2,200) if all(p%q for q in range(2,int(p**.5)+1))]
best={}
for n,lim,k,b in rows: best[lim]=max(best.get(lim,0),n)
a=[];m=0
for p in pr: m=max(m,best.get(p,0)); a.append(m)        # a[r-1] = largest pair with limit <= prime(r)
P=1; prim=[]
for p in pr: P*=p; prim.append(P)
# 1. Clements: A118478(r) > a(r) for 14 <= r <= 25, i.e. no m <= a(r) with primorial(r) | m(m+1)
for r in range(14,26):
    A=a[r-1]; T=A*(A+1)//prim[r-1]
    out=subprocess.run(['./tsieve',str(r),str(T)],capture_output=True,text=True).stdout.split('\n')
    cand=[int(l.split()[2]) for l in out if l.startswith('C')]
    sols=[]
    for t in cand:
        z=math.isqrt(4*t*prim[r-1]+1)
        if z*z==4*t*prim[r-1]+1: sols.append((z-1)//2)
    print("r=%d a(r)=%d T=%d squares:%s -> %s"%(r,A,T,sols,"A118478(r) > a(r)" if not [s for s in sols if s<=A] else "FAILS"))
# 2. a(r) < 10^r/r on the list, r = 26..46 (conditional on Zenodo completeness)
print("a(r) < 10^r/r for r=26..46:", all(a[r-1] < 10**r//r for r in range(26,47)))
print("a(r) < 2^(p_r-1)-1 for r=26..46:", all(a[r-1] < 2**(pr[r-1]-1)-1 for r in range(26,47)))
# 3. A141399: primes of k(k+1) are exactly the first r primes
def support(n):
    s=[]
    for p in pr:
        if n%p==0:
            s.append(p)
            while n%p==0: n//=p
    assert n==1; return s
T=[]
for n,lim,k,b in rows:
    s=support(n*(n+1))
    if s==pr[:len(s)]: T.append((n,len(s)))
T.sort(); print("A141399 terms in the lists:",len(T)); print(T)

# 4. U5: a(n) < 10^n/n for n <= 25 except n = 4 (unconditional list)
fails=[r for r in range(1,26) if not a[r-1]*r < 10**r]
print("U5: n <= 25 with a(n) >= 10^n/n:", fails, " closest other ratio: %.4f at n=%d" % max((a[r-1]*r/10**r, r) for r in range(1,26) if r!=4))
# 5. U2: A116486, both k and k+1 have greatest prime factor <= ceil(log2) of themselves
def gpf(n): return max(support(n)) if n>1 else 1
def logsmooth(n): return gpf(n) <= (n-1).bit_length()      # ceil(log2(n)) = (n-1).bit_length()
L=sorted((n,lim) for n,lim,k,b in rows if logsmooth(n) and logsmooth(n+1))
print("A116486 terms in the lists: %d with limit <= 97, %d with limit > 97; largest %d; largest limit used %d"
      % (len([x for x in L if x[1]<=97]), len([x for x in L if x[1]>97]), L[-1][0], max(x[1] for x in L)))
print([x[0] for x in L])
