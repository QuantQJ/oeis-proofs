\\ A298211 (D=3) and A298210 (D=2): a(n) = least m>0 with n | y_m, x_m + y_m sqrt(D) = (x_1+y_1 sqrt D)^m.
rk(n,x1,y1,D)={my(x=x1%n,y=y1%n,m=1,t); while(y, t=(x1*x+D*y1*y)%n; y=(x1*y+y1*x)%n; x=t; m++); m};
a3(n)=rk(n,2,1,3);
a2(n)=rk(n,3,2,2);
print("A298211: a(19)=",a3(19)," a(11)=",a3(11)," a(209)=",a3(209),"  conjecture predicts a(19)*5=",a3(19)*5);
{my(c=0,L=List()); forprime(q=11,200, if(isprime((q-1)/2), my(p=(q-1)/2); for(k=1,400, if(a3(k*q)!=a3(k)*p, c++; if(#L<12, listput(L,[k,q])))))); print("   counterexamples [k,q] with q<200, k<=400: ",c," first: ",Vec(L))}
{my(b1=0,b2=0,b3=0,n1=0,n2=0,n3=0);
 forprime(p=2,40000, my(N=p-kronecker(p,2), a=a2(p), r=p%24);
   if(N%a, print("not divisible ",p));
   if(setsearch([2,3,5,7,11,13,19,23],r), n1++; if((N/a)%4!=2, b1++));
   if((r==7||r==23) && isprime((p-1)/2), n2++; if(N/a!=2, b2++));
   if(r==1||r==17, n3++; if((N/a)%4!=0, b3++)));
 print("A298210 primes < 40000: (i) ",n1," primes, failures ",b1,"; (ii) ",n2," safe primes, failures ",b2,"; (iii) ",n3," primes, failures ",b3)}
