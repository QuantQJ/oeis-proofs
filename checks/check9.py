# A190314, second conjecture of V. Yanev (Apr 14 2024)
from mpmath import mp, mpf, gamma, gammainc, hyp2f2, log, digamma, pi, e, ei, factorial, binomial, harmonic, quad, inf, exp, nsum
mp.dps=40
A=[0,1,5,38,390,5049,78960,1447886,30461872,723267369,19130274880]
for n in range(1,11):
    f=e**n*gamma(n)+mpf(n)**n*(n*hyp2f2(1,1,2,n+2,n)/(n+1)-(-1)**n*gamma(n)*gammainc(1-n,-n)+log(n)-digamma(n)-mpf(1)/n+1j*pi)
    # reduced real form used in the proof
    g=mpf(n)**n*(e**n*sum(factorial(k)/mpf(n)**(k+1) for k in range(n)) - nsum(lambda k: mpf(n)**k/(k*factorial(k)),[1,inf]) - harmonic(n) + nsum(lambda k: mpf(n)**k/(k*gamma(n+1+k)/gamma(n+1)),[1,inf]))
    print(n, A[n], mp.nstr(f,22), mp.nstr(g,22))
# identity F(x) = G(x) for non-integer x
n=5
for x in (mpf('0.7'),mpf('3.3'),mpf(11)):
    F=sum(binomial(n,k)*factorial(k-1)/x**k for k in range(1,n+1))
    G=exp(x)*sum(factorial(k)/x**(k+1) for k in range(n)) - nsum(lambda k: x**k/(k*factorial(k)),[1,inf]) - harmonic(n) + nsum(lambda k: x**k/(k*gamma(n+1+k)/gamma(n+1)),[1,inf])
    print(x, mp.nstr(F-G,5))
