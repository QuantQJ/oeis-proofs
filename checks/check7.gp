default(realprecision, 80);
ok(v,w)= !sum(i=1,#v, abs(v[i]-w[i]) > 1e-40*max(1,abs(w[i])));
\\ A000531
{my(d=[1,7,38,187,874,3958,17548,76627,330818,1415650,6015316,25413342]); print("A000531: closed form = data: ", vector(12,n,((2*n+1)*binomial(2*n,n)-4^n)/2)==d, "; cos-power sum: ", ok(vector(12,n,4^n*sum(k=1,n,cos(k*Pi/(2*n+1))^(2*n))), d))}
\\ A203774 / A203775
s(m)=m\2;
vv(n)=prod(j=2,n, prod(i=1,j-1, s(i)^2+s(j)^2));
{my(A=vector(7,n, sqrtint(vv(2*n)/vv(2*n-1))), B=vector(7,n, sqrtint(vv(2*n+1)/(2*vv(2*n))))); print("A203774 ",A[1..5]," = n*prod(n^2+k^2): ", A==vector(7,n,n*prod(k=1,n-1,n^2+k^2)), "; gamma form: ", ok(vector(7,n, real(gamma((1-I)*n)*gamma((1+I)*n))*sinh(n*Pi)/Pi), A)); print("A203775 ",B[1..5]," = n*A203774: ", B==vector(7,n,n*A[n]))}
\\ A075362 antidiagonal sums vs A023855
{my(bad=0); for(m=1,60, my(S=0); for(n=1,m, my(k=m+1-n); if(k>=1 && k<=n, S+=n*k)); if(S != sum(k=1,(m+1)\2,(m+1-k)*k), bad++)); print("A075362 antidiagonal sums (n+k = m+1) vs A023855 definition, m<=60: failures ",bad, "; first ", vector(8,m, sum(k=1,(m+1)\2,(m+1-k)*k)))}
\\ A040027
{my(N=30, A=x+O(x^(N+3))); for(it=1,N+3, A=intformal(exp(x+O(x^(N+3)))*A+1)); my(g=Vec(serlaplace(A'))); my(c=vector(N+2,k,sum(i=0,k-1,(-1)^i*i!))); print("A040027 ",g[1..7],": Sum A058006(k)*S2(n+1,k+1), n=0..",N,": ", !sum(n=0,N, g[n+1] != sum(k=0,n, c[k+1]*stirling(n+1,k+1,2))))}
\\ Bessel sums
{my(N=8, E=Vec(serlaplace(exp(exp(x)+exp(-x)-2+O(x^(2*N+2))))), a=vector(N,n,E[2*n+1])); print("A000807 ",a[1..4],": ", ok(vector(N,n, 2*exp(-2)*suminf(k=1,k^(2*n)*besseli(k,2))), a))}
{my(N=8, E=Vec(serlaplace(sin(sinh(x+O(x^(2*N+3)))))), a=vector(N,n,E[2*n-1])); print("A003722 ",a[1..5],": ", ok(vector(N,n, -2*suminf(k=1,(-1)^k*(2*k-1)^(2*n-1)*besseli(2*k-1,1))), a))}
{my(N=8, E=Vec(serlaplace(exp(1-cosh(x+O(x^(2*N+2)))))), a=vector(N,n,E[2*n+1])); print("A260884 ",a[1..5],": ", ok(vector(N,n, 2*exp(1)*suminf(k=1,k^(2*n)*(-1)^k*besseli(k,1))), a))}
\\ A059099, A222058, A352117
{my(N=10, a=Vec(serlaplace(exp(exp(x+O(x^(N+2)))-1)/(2-exp(x+O(x^(N+2))))))); print("A059099 ",a[1..5],": ", ok(vector(N,n, exp(1)*suminf(k=1, k^n*incgam(k+1,2)/(2^(k+1)*k!))), a[2..N+1]))}
H(k)=sum(i=1,k,1/i);
{my(N=10, a=concat(0,Vec(serlaplace(-log(2-exp(x+O(x^(N+2))))/(2-exp(x+O(x^(N+2)))))))); print("A222058 ",a[1..6],": ", ok(vector(N,n, suminf(k=1, k^n*(H(k)-log(2))/2^(k+1))), a[2..N+1]), "; n=0 term: ", abs(suminf(k=0,(H(k)-log(2))/2^(k+1)))<1e-40)}
{my(N=10, a=Vec(serlaplace(1/sqrt(2-exp(2*x+O(x^(N+2))))))); print("A352117 ",a[1..5],": ", ok(vector(N,n, suminf(k=1, 2^(n-3*k-1/2)*k^n*binomial(2*k,k))), a[2..N+1]))}
\\ A190314
print("A190314: ", vector(6,n,sum(k=1,n,(k-1)!*binomial(n,k)*n^(n-k))), " integral form n=1..8: ", ok(vector(8,n, n^n*intnum(t=0,[oo,n], ((t+1)^n-1)/t*exp(-n*t))), vector(8,n,sum(k=1,n,(k-1)!*binomial(n,k)*n^(n-k)))));
