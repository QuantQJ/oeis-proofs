\\ One pass over squarefree D whose largest prime is the J-th prime; residue class R mod NP of the bitmask.
\\ For each D: fundamental solution of x^2 - D y^2 = 1; strip primes <= 97 from y_k; report pairs n=(x_k-1)/2.
\\ Output lines:  H D k n limit      (limit = largest prime of n(n+1));   S count maxbits ms
pr=primes(25);
strip(y)={my(g=1,v); forprime(p=2,97, v=valuation(y,p); if(v, y\=p^v; g=p)); [y,g]};
fsol(D)={my(u=quadunit(4*D),a=real(u),b=imag(u)); if(norm(u)==-1,[2*a^2+1,2*a*b],[a,b])};
run(J,R,NP,KMAX)={my(cnt=0,mb=0,t=getwalltime());
  for(m=2^(J-1),2^J-1, if(m%NP!=R, next);
    my(D=1,gD=1); for(i=1,J, if(bittest(m,i-1), D*=pr[i]; gD=pr[i]));
    my(v=fsol(D),x1=v[1],y1=v[2],s=strip(y1)); cnt++; mb=max(mb,#binary(x1));
    if(s[1]==1,
      my(x=x1,y=y1,xx);
      for(k=1,KMAX,
        if(x%2, my(q=strip(y)); if(q[1]==1, print("H ",D," ",k," ",(x-1)/2," ",max(gD,q[2]))));
        if(#binary(x)>20000, break);
        xx=x1*x+D*y1*y; y=x1*y+y1*x; x=xx)));
  print("S ",cnt," ",mb," ",getwalltime()-t)};
