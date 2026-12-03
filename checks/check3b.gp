{ \\ G. A335012
  my(bad=List());
  for(n=1,6000, my(a=#Set(vector(n,k,lift(Mod(10,9*n)^k-1)/9%n)), lp=(isprime(n) && n>5 && znorder(Mod(10,n))==n-1)); if(n==7, lp=1); if((a==n-1)!=lp, listput(bad,n)));
  print("G. A335012: n <= 6000 where (a(n) = n-1) and (n long period prime) disagree: ",Vec(bad));
}
{ \\ H. A330382 conjecture: k=(2^n-1)^3, (k-1 | 2^k-2) <=> (n(n-1) | 2^n-2), n > 2
  my(bad=List(), yes=List());
  for(n=3,4000, my(k=(2^n-1)^3, L=(Mod(2,k-1)^k==2), R=(Mod(2,n*(n-1))^n==2)); if(L, listput(yes,n)); if(L!=R, listput(bad,n)));
  print("H. A330382: n in 3..4000 with k-1 | 2^k-2: ",Vec(yes),"; disagreements: ",Vec(bad));
}
{ \\ I. A136097 general q
  my(bad=0);
  for(q=2,5, for(n=0,7, my(N=2*n+1, A=matrix(N,N,i,j,if(i>=j, prod(t=0,j-2,(q^(i-1-t)-1)/(q^(t+1)-1)), 0))^-1, c=A[2*n+1,n+1], d=(q^(n+1)-1)/(q-1)*q^(n*(n-1)/2), cat=(-1)^n*prod(t=2,n,(q^(n+t)-1)/(q^t-1)));
     if(c/d!=cat || denominator(c/d)>1, bad++)));
  print("I. A136097: central term / [(q^(n+1)-1)/(q-1) q^C(n,2)] = (-1)^n q-Catalan, q=2..5, n<=7: failures ",bad);
}
