\\ Exact treatment of D0 = 2*(subset of the primes <= B with p = +-1 mod 32) whose least solution is small.
\\ All solutions up to index 310 (Lehmer's bound for 601 is 301). v = (X-1)/2.
\\ Candidate: v+1 = 2u^2, v built from primes = +-1 mod 32, everything B-smooth.  A power-16 pair needs v = T_8(x), x >= 2.
BB=601;
smB(n)={forprime(p=2,BB, n\=p^valuation(n,p)); n==1};
q32(n)={forprime(p=2,BB, if(p%32==1||p%32==31, n\=p^valuation(n,p))); n==1};
t8root(v)={my(lo=2,hi=sqrtnint(v,8)+2,mid); while(lo<hi, mid=(lo+hi)\2; if(polchebyshev(8,1,mid)<v, lo=mid+1, hi=mid)); if(polchebyshev(8,1,lo)==v, lo, 0)};
scan(D, B=310)={my(u=quadunit(4*D),a=real(u),b=imag(u),x1,y1,res=List());
  if(norm(u)==-1, x1=2*a^2+1; y1=2*a*b, x1=a; y1=b);
  my(x=x1,y=y1,xx);
  for(i=1,B, my(v=(x-1)/2);
    if(v>1 && issquare((v+1)/2) && q32(v) && smB(v+1), listput(res,[D,i,v,t8root(v)]));
    xx=x1*x+D*y1*y; y=x1*y+y1*x; x=xx);
  Vec(res)};
