\\ small.gp -- exact treatment of the SMALL D0 (independent script).
\\ scan(D, P, imax): all solutions (X_i, Y_i), i = 1..imax, of X^2 - D Y^2 = 1; returns the list of
\\ [D, i, v, x] with v = (X_i-1)/2 integral, v+1 = 2u^2, every prime factor of v <= P and = +-1 mod 32,
\\ v+1 P-smooth.  x = the integer >= 2 with T_8(x) = v, or 0 if there is none.
T8(x) = 128*x^8 - 256*x^6 + 160*x^4 - 32*x^2 + 1;
least(D) = { my(a0=sqrtint(D), m=0, d=1, a, k=0, p=a0, pp=1, q=1, qp=0, t, X, Y);
  if(a0^2==D, error("square"));
  a=a0;
  while(1, m=a*d-m; d=(D-m^2)/d; k++; if(d==1, break); a=(a0+m)\d; t=a*p+pp; pp=p; p=t; t=a*q+qp; qp=q; q=t);
  \\ now (p,q) = (p_{k-1}, q_{k-1}), norm (-1)^k
  if(p^2-D*q^2 != (-1)^k, error("norm"));
  if(k%2==0, X=p; Y=q, X=p^2+D*q^2; Y=2*p*q);
  if(X^2-D*Y^2 != 1, error("pell"));
  [X, Y, k] };
strip(n, P, only32) = { forprime(p=2, P, if(!only32 || p%32==1 || p%32==31, n /= p^valuation(n,p))); n };
isT8(v) = { my(x0=sqrtnint(v\128, 8)); for(x=max(2,x0-2), x0+3, if(T8(x)==v, return(x))); 0 };
scan(D, P=601, imax=310) = { my(l=least(D), X1=l[1], Y1=l[2], X, Y, t, v, res=List(), u=quadunit(4*D));
  if(norm(u)==-1, u=u^2); if(real(u)!=X1 || imag(u)!=Y1, error("quadunit mismatch ", D));
  X=X1; Y=Y1;
  for(i=1, imax,
    if(X^2-D*Y^2 != 1, error("pell power"));
    if(X%2==1, v=(X-1)/2;
      if((v+1)%2==0 && issquare((v+1)/2) && strip(v, P, 1)==1 && strip(v+1, P, 0)==1,
        listput(res, [D, i, v, isT8(v)])));
    t=X1*X+D*Y1*Y; Y=X1*Y+Y1*X; X=t);
  Vec(res) };
