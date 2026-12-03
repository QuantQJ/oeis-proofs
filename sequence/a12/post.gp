\\ Exact treatment of the D0 whose fundamental solution is small (or that the certifier could not decide).
\\ For each such D0 = 2*(subset of Q8): all solutions X_i + Y_i sqrt(D0) = eps^i, i <= 164, v = (X_i-1)/2.
\\ Candidate: v+1 = 2u^2, v built only from primes p <= 163 with p = +-1 mod 8, u 163-smooth.
\\ A power-12 pair below the 167-limit would need such a v with v = T_6(x), x >= 2.
sm163(n)={forprime(p=2,163, n\=p^valuation(n,p)); n==1};
q8(n)={forprime(p=2,163, if(p%8==1||p%8==7, n\=p^valuation(n,p))); n==1};
t6root(v)={my(lo=2,hi=sqrtnint(v,6)+2,mid); while(lo<hi, mid=(lo+hi)\2; if(polchebyshev(6,1,mid)<v, lo=mid+1, hi=mid)); if(polchebyshev(6,1,lo)==v, lo, 0)};
scan(D, B=164)={my(u=quadunit(4*D),a=real(u),b=imag(u),x1,y1,res=List());
  if(norm(u)==-1, x1=2*a^2+1; y1=2*a*b, x1=a; y1=b);
  my(x=x1,y=y1,xx);
  for(i=1,B, my(v=(x-1)/2);
    if(v>1 && issquare((v+1)/2) && q8(v) && sm163(v+1), listput(res,[D,i,v,t6root(v)]));
    xx=x1*x+D*y1*y; y=x1*y+y1*x; x=xx);
  Vec(res)};
