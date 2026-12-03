\\ Exactness of a(8)=97. A power-8 pair is (x4^2-1, x4^2) with x4 = 2*x2^2-1, so (x4, x4+1) = (v, 2u^2) is itself a
\\ consecutive smooth pair, and every prime of v = T_4(x1) is +-1 mod 16.  Below 97 those primes are 17,31,47,79.
\\ So v(v+1) has squarefree part D0 = 2*(subset of {17,31,47,79}); Lehmer: index <= max(3,(89+1)/2) = 45.
Q=[17,31,47,79]; found=0;
sm(n,B)={forprime(p=2,B, n/=p^valuation(n,p)); n==1};
{for(m=0,15, my(D=2*prod(i=1,4,if(bittest(m,i-1),Q[i],1)),u=quadunit(4*D),a=real(u),b=imag(u),x1,y1);
   if(norm(u)==-1, x1=2*a^2+1; y1=2*a*b, x1=a; y1=b);
   my(x=x1,y=y1,xx);
   for(k=1,45,
     if(x%2, my(v=(x-1)/2,w=v); foreach(Q,p, w/=p^valuation(w,p));
        if(w==1 && v>1 && issquare((v+1)/2) && sm(v+1,89),
           my(r=0); for(t=2,10^6, my(c=8*t^4-8*t^2+1); if(c==v, r=t); if(c>=v, break));
           print("candidate v=",v," D0=",D," index=",k," v=T_4(x1) with x1=",r); found++));
     if(#binary(x)>10^6, break);
     xx=x1*x+D*y1*y; y=x1*y+y1*x; x=xx);
   print("D0=",D," fundamental x bits=",#binary(x1)));
 print("candidates found: ",found)}
