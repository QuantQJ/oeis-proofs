\\ Consequences of Najman's complete lists (Glasnik Mat. 45 (2010), with errata): all x with x^2+1 200-smooth, all x with x^2-2 200-smooth.
gpf(n)=if(n<2,1,vecmax(factor(n)[,1]));
chebroot(X,j)={my(r=sqrtnint(2*X,j)\2); for(s=max(2,r-1),r+2, if(polchebyshev(j,1,s)==X, return(s))); 0};
index(x)={my(X=2*x+1,k=1,r); forprime(j=2,logint(2*X,2)+1, while(r=chebroot(X,j), X=r; k*=j)); k};
A=readvec("x2plus1.txt");
B=readvec("x2minus2.txt");
print("lists verified 199-smooth: ", vecmax(apply(x->gpf(x^2+1),A))<200, " ", vecmax(apply(x->gpf(abs(x^2-2)),B))<200, "  sizes ", #A, " ", #B);
{ \\ (1) pairs (t^2, t^2+1): complete for limit <= 199
  my(L=List()); foreach(A,t, if(t>=1 && gpf(t)<200, listput(L,[index(t^2), max(gpf(t),gpf(t^2+1)), t])));
  L=vecsort(Vec(L)); print("(1) pairs (t^2,t^2+1), 199-smooth: ",#L);
  my(M=Map()); foreach(L,v, if(!mapisdefined(M,v[1]) || mapget(M,v[1])[1]>v[2], mapput(M,v[1],[v[2],v[3]])));
  foreach(Vec(M), k, print("   index ",k,": least limit ",mapget(M,k)[1]," at t=",mapget(M,k)[2])); }
{ \\ (2) index divisible by 4: v = 2u^2-1, pair (v^2-1, v^2); 2v = (2u)^2 - 2
  my(L=List()); foreach(B,X, if(X%2==0 && X>=4, my(u=X/2, v=2*u^2-1, lim=max(max(gpf(u),gpf(v)),max(gpf(u-1),gpf(u+1)))); if(lim<200, listput(L,[index(v^2-1),lim,u,v]))));
  L=vecsort(Vec(L)); print("(2) pairs (v^2-1,v^2) with v=2u^2-1, 199-smooth: ",#L);
  foreach(L,v, if(v[1]>=8, print("   index ",v[1]," limit ",v[2]," u=",v[3]," v=",v[4])));
  print("   indices occurring: ",Set(apply(v->v[1],L))); }
