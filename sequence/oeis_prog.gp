chebroot(X,j)={my(r=sqrtnint(2*X,j)\2); for(s=max(2,r-1),r+2, if(polchebyshev(j,1,s)==X, return(s))); 0};
stormerindex(x)={my(X=2*x+1,k=1,r); forprime(j=2,logint(2*X,2)+1, while(r=chebroot(X,j), X=r; k*=j)); k};
gpf(n)={my(f=factor(n)[,1]); f[#f]};
{print([stormerindex(x) | x<-[1,3,49,48,1681,9800,57121,9408,229568340458699,11309768,14177903040,4931691075,4374,2400,63927525375]]);
 \\ a(n) for n<=6 from all x <= 10^6 (illustration only; proof needs a complete list of p-smooth pairs)
 my(a=vector(6)); for(x=1,10^5, my(k=stormerindex(x)); if(k<=6, my(g=gpf(x*(x+1))); if(!a[k]||g<a[k], a[k]=g))); print(a)}
