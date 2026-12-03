rad(n)=factorback(factor(n)[,1]);
print("A023887 sigma_m(n) identity, n<=400, m<=6: ", !sum(n=1,400, sum(m=1,6, sigma(n,m) != sigma(n^m*rad(n)^(m-1))/sigma(rad(n)^(m-1)))));
print("A179504 n=1..300: ", !sum(n=1,300, sigma(2*n,n) != sigma(n,n)*((2^n-1)/(2^(n*(valuation(n,2)+1))-1)+2^n)));
{my(L=select(k->hammingweight(k\2)%2==0,[0..40000])); print("A006364 n=1..",#L,": ", !sum(n=1,#L, L[n] != 2*n+(-1)^(n-hammingweight(n-1))-(3+(-1)^n)/2), " ", L[1..8])}
{my(col=select(m->m%3!=2,[1..400]), bad=0); for(n=1,200, my(v=col[n]); if(v != (n-1)\2*3 + if(n%2,1,3) , bad++); for(k=1,12, if(v != (3+(2*col[n]-1)*3^k)/6, bad++); v=3*v-1)); print("A191450 rows n<=200, k<=12 (first column = numbers not 2 mod 3, row rule m -> 3m-1): failures ",bad, "; first row ", vector(6,k,(3+(2*1-1)*3^k)/6))}
C(m)=binomial(2*m,m)/(m+1);
{my(bad=0, a=Vec((1-x+2*x^2)/((1-x)*(1-2*x))+O(x^13))); for(n=0,12, my(m=1); while(valuation(C(m),2)!=n, m++); if(m!=a[n+1], bad++)); print("A095121 n=0..12: failures ",bad, "; v2(C(m)) = wt(m+1)-1 for m<=5000: ", !sum(m=1,5000, valuation(C(m),2)!=hammingweight(m+1)-1))}
{my(N=300, g=sum(k=1,N, eulerphi(k)*x^k/(1+x^(2*k)) + O(x^(N+1)))); print("A327123 n<=300: ", !sum(n=1,N, polcoeff(g,n) != sum(k=1,n, my(d=gcd(k,n)); if(d%2, (-1)^((d-1)/2), 0))))}
default(realprecision,60);
print("A352082 n=1..40: ", !sum(n=1,40, abs(sum(k=0,n\2,(n-2*k)^n) - ((1-2^n)*zeta(-n) - 2^n*zetahurwitz(-n, n/2+1))) > 1e-20*max(1,n^n)));
Bo(r,n)=sum(k=0,n, k!*stirling(n,k,2)*r^k);
print("A094420 Bo(n,n) = (1/(n+1)) Sum_j j^n (n/(n+1))^j, n=1..12: ", !sum(n=1,12, abs(Bo(n,n) - suminf(j=1, j^n*(n/(n+1.))^j)/(n+1)) > 1e-25*Bo(n,n)), " ", vector(6,n,Bo(n-1,n-1)));
{my(a=Vec(serlaplace(1/(1+2*log(1-x)+O(x^14))))); print("A088500 n=0..13: ", !sum(n=0,13, a[n+1] != sum(k=0,n, abs(stirling(n,k,1))*2^k*k!)), "; integral check n=5: ", abs(intnum(t=0,[oo,1], prod(i=0,4,2*t+i)*exp(-t)) - a[6]) < 1e-20)}
print("A227917 data vs Sum |s(n,k)| k! 2^(n-k), n=1..10: ", vector(10,n, sum(k=0,n, abs(stirling(n,k,1))*k!*2^(n-k))) == [1,4,26,232,2624,35888,575280,10569984,218911872,5044346112]);
print("A211516 n=0..3000: ", !sum(n=0,3000, my(s=sqrtint(n),t=sqrtint(2*n)); sum(w=1,t, sum(x=max(1,w^2-n),min(n,w^2-1),1)) != -(2*n+5/3)*s+s^2+2/3*s^3+(2*n+5/6)*t-t^2/2-t^3/3));
