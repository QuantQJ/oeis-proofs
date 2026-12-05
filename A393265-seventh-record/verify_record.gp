\\ Exact least-totient record search. No data files are required.
default(factor_proven,1);
setting(k,d)={my(v=getenv(k));if(v,eval(v),d);};
lower=setting("RECORD_LOW",387383296);upper=setting("RECORD_HIGH",575651577856);
B=setting("RECORD_B",791597265/387383296);
found=0;
divisorOptions=Map();
options(n)={
  my(v);if(mapisdefined(divisorOptions,n,&v),return(v));
  my(ds=divisors(n),L=List());
  forstep(i=#ds,1,-1,my(p=ds[i]+1);if(isprime(p),listput(L,p)));
  v=Vec(L);if(#divisorOptions<300000,mapput(divisorOptions,n,v));return(v);
};
desc(rem,last,n)={
  if(found && n*rem>=found,return());if(rem==1,found=n;return());
  my(P=options(rem));for(i=1,#P,my(p=P[i]);if(p>=last,next);
    my(k=p-1,pow=p);if(p==2,k=2;pow=4);
    if(found && n*rem*pow>=found*k,next);
    while(rem%k==0,desc(rem/k,p,n*pow);k*=p;pow*=p));
};
exact(a,hint=0)={if(a==1,return(1));if(isprime(a+1),return(a+1));found=hint;desc(a,a+2,1);return(found);};
cache=Map();
minimum(a,known)={my(w);if(mapisdefined(cache,a,&w),return(w));w=exact(a,known);if(!w,error("empty prefix"));mapput(cache,a,w);return(w);};
cut(c,b,L)={my(lo=1,hi=2);if(c>=B,return(L));
 while(hi<=L && c*(hi/(hi-1))^b>B,hi*=2);
 hi=min(hi,L+1);
 while(hi-lo>1,my(mid=(hi+lo)\2);if(c*(mid/(mid-1))^b>B,lo=mid,hi=mid));
 return(lo);
};
explore(n,a,b)={
  if(mapisdefined(seen,n),return());mapput(seen,n,1);nodes++;
  if(b==0,
    if(a>lower && n>B*a && minimum(a,n)==n,listput(output,[a,n]));return());
  my(m=minimum(a,n),bound=upper\a+1,cand=Set(factor(m)[,1]~));
  if(m==n,
    my(s=cut(m/a,b,bound));if(s>=3,cand=setunion(cand,primes([3,s]))));
  for(i=1,#cand,my(p=cand[i]);if(p<=2||n%p==0||p>bound,next);
    my(v=valuation(p-1,2));if(v>b,next);
    my(an=a*(p-1),nn=n*p);while(an<=upper,explore(nn,an,b-v);an*=p;nn*=p));
};
runprefix(X)={
  seen=Map();output=List();nodes=0;
  explore(1,1,X);for(v=2,X+1,explore(2^v,2^(v-1),X-v+1));
  nodes_total+=nodes; hits_total=concat(hits_total,Vec(output));
  print("valuation ",X,", distinct prefixes ",nodes,", exact hits ",vecsort(Vec(output)));
};

run()={
  my(lo=setting("PREFIX_FROM",1),hi=setting("PREFIX_TO",logint(upper,2)));
  if(lo<1 || hi<lo || hi>logint(upper,2) || lower>=upper,error("invalid bounds"));
  hits_total=[];nodes_total=0;
  for(X=lo,hi,runprefix(X));
  if(lower==387383296 && upper==575651577856 && B==791597265/387383296 && lo==1 && hi==39,
    if(eulerphi(791597265)!=lower || eulerphi(1177105133055)!=upper || exact(lower,791597265)!=791597265 || exact(upper,1177105133055)!=1177105133055,error("endpoint verification"));
    if(vecsort(hits_total)!=[[575651577856,1177105133055]],error("seventh record mismatch")));
  print("RESULT ",[lo,hi,nodes_total,vecsort(hits_total)]);
};
iferr(run(),E,print(E);quit(1));
