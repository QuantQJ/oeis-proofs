# For each r: P = primorial(r), M = floor(10^r / r), T = floor(M(M+1)/P).
# Any m <= M with P | m(m+1) has m(m+1) = t*P with 1 <= t <= T.
import math
def primes(n):
    out=[];c=2
    while len(out)<n:
        if all(c%q for q in out if q*q<=c): out.append(c)
        c+=1
    return out
pr=primes(260); P=1; rows=[]
for r in range(1,261):
    P*=pr[r-1]; M=10**r//r; T=M*(M+1)//P
    rows.append((r,pr[r-1],T))
last=max(r for r,p,T in rows if T>=1)
print("last r with T>=1:",last)
for r,p,T in rows:
    if 26<=r<=last: print(r,p,T)
print("total T, r=26..last:", sum(T for r,p,T in rows if 26<=r<=last))
# analytic tail: f(r)=ln r*(1-1/ln(r ln r)) >= ln(100)/1 ... need theta(p_r) > 2 r ln 10
f=lambda r: math.log(r)*(1-1/math.log(r*math.log(r)))
print("f(230)=",f(230)," 2ln10=",2*math.log(10))
