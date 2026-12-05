primorialexp(n)={my(m=1,p=2);while(n,m*=p^(n%p);n=n\p;p=nextprime(p+1));m};
weight(n)={my(p=0,j=isprimepower(n,&p));if(j,p^(j-1),0)};
original(n)=sumdiv(n,d,valuation(primorialexp(n/d),2)*weight(d));
formula(n)={if(n%2==0,return(2^(valuation(n,2)-1)));my(f=factor(n));sum(i=1,matsize(f)[1],(f[i,1]^f[i,2]-1)/(f[i,1]-1))};
cutoff=19683;
high=-1;
records=List();
{for(n=1,cutoff,
  a=original(n);
  if(a!=formula(n),error("closed formula disagrees at ",n));
  if(a>high,listput(records,n);high=a);
);}
predicted=Set(concat(vector(logint(cutoff,2)+1,i,2^(i-1)),vector(logint(cutoff,3)-2,i,3^(i+2))));
if(Vec(records)!=predicted,error("record classification failed"));
print("checked ",cutoff," defining-product valuations. Strict records: ",Vec(records));
quit
