\\ numerical checks
{ \\ A. A269454
  my(S=List(), bad=0);
  forprime(p=5,6000, if(isprime((p-1)/2) && p%8!=7, listput(S,p)));
  S=Vec(S);
  for(i=1,#S, for(j=i+1,#S, my(n=S[i]*S[j]); if(znorder(Mod(2,n))!=eulerphi(n)/2, bad++)));
  print("A. A269454: ",#S," safe primes < 6000 not = 7 mod 8 (first ",S[1..6],"), all pairs: failures ",bad);
}
{ \\ B. A343260: a(n) = 2*T_n((n+1)/2) = 1 mod n^2 for gcd(n,6)=1 ; what happens otherwise
  my(bad=0, other=List());
  for(n=1,1500, my(M=[n+1,-1;1,0], v=lift(trace(Mod(M,n^3)^n)));   \\ trace of companion matrix power = V_n(n+1,1)
     if(gcd(n,6)==1, if(v%n^2!=1%n^2, bad++), if(n>1 && v%n^2==1 && #other<12, listput(other,n))));
  print("B. A343260: a(n) = 1 mod n^2 for all n <= 1500 coprime to 6: failures ",bad,"; n not coprime to 6 with the congruence: ",Vec(other));
  print("   a(0..8) = ",vector(9,n,2*polchebyshev(n-1,1,n/2)));
}
{ \\ C. A008366
  my(bad=0, B=40000);
  for(n=1,B, my(s10=sum(k=1,n,Mod(k,n)^10), s12=sum(k=1,n,Mod(k,n)^12), t=(s10==0 && s12==0), r=(n==1 || factor(n)[1,1]>=17)); if(t!=r, bad++));
  print("C. A008366: (both power sums = 0 mod n) <=> (least prime factor >= 17), n <= ",B,": failures ",bad);
  bad=0; for(n=1,3000, forstep(m=2,24,2, my(s=sum(k=1,n,Mod(k,n)^m), r=0); fordiv(n,p, if(isprime(p) && m%(p-1)==0, r+=n/p)); if(s!=Mod(-r,n), bad++)));
  print("   lemma sum_{k<=n} k^m = -sum_{p|n, p-1|m} n/p (mod n), m even <= 24, n <= 3000: failures ",bad);
}
{ \\ D. Ramsey / A139474: M_p | y_N, N = 2^(p-1)-1, y from (3+2 sqrt 2)^N, iff M_p prime
  my(ce=List(), badprime=0);
  forprime(p=3,5000, my(M=2^p-1, w=Mod(Mod(3+2*'z,'z^2-2),M)^(2^(p-1)-1), y=polcoeff(lift(lift(w)),1), d=(y%M==0), pr=ispseudoprime(M));
     if(pr && !d, badprime++); if(!pr && d, listput(ce,p)));
  print("D. Ramsey: primes p < 5000. Mersenne primes failing divisibility: ",badprime,"; composite M_p with divisibility: ",Vec(ce));
}
cf(k)={my(a0=sqrtint(k),P=0,Q=1,a=a0,L=List()); until(Q==1, P=a*Q-P; Q=(k-P^2)/Q; a=(a0+P)\Q; listput(L,a)); Vec(L)};
{ \\ E. A380787
  my(T=List(), bad1=0, bad2=0, B=300000);
  forstep(k=3,B,2, if(!issquare(k), my(L=cf(k), l=#L, a0=sqrtint(k)); if(l%2==0 && (L[l/2]==a0 || L[l/2]==a0-1), listput(T,k); if(k%4!=3, bad1++))));
  forprime(p=3,B, if(p%4==3 && !setsearch(Set(Vec(T)),p), bad2++));
  print("E. A380787 by the Maple definition, k < ",B,": ",#T," terms, first ",Vec(T)[1..21]);
  print("   terms not = 3 mod 4: ",bad1,"; primes = 3 mod 4 that are not terms: ",bad2);
  my(odd=0); forstep(k=3,B,2, if(!issquare(k), my(L=cf(k), l=#L, a0=sqrtint(k)); if(l%2==1 && l>1 && (L[l\2]==a0 || L[l\2]==a0-1), odd++)));
  print("   odd-period k picked up by the Mathematica program's index: ",odd);
}
\\ note: L(2^n) = A001566(n-1); the entry prints A001566(n), which is an index slip
{ \\ F. A264745 row g.f.
  my(bad=0);
  for(n=1,7, my(g=x*(fibonacci(2^(n-1)+1)-fibonacci(2^(n-1)-1)*x)/(1-(fibonacci(2^n-1)+fibonacci(2^n+1))*x+x^2)+O(x^30));
     for(k=1,29, if(polcoeff(g,k)!=fibonacci(2^(n-1)*(2*k-1)+1), bad++)));
  print("F. A264745 rows 1..7, 29 terms each: failures ",bad);
}
