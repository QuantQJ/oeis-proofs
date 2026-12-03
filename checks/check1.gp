\\ robust least positive x with x^2 - D y^2 = 1: step through convergents
pell1(D)={my(a0=sqrtint(D),m=0,d=1,a=a0,p0=1,p1=a0,q0=0,q1=1,t); while(p1^2-D*q1^2!=1, m=d*a-m; d=(D-m^2)/d; a=(a0+m)\d; t=a*p1+p0; p0=p1; p1=t; t=a*q1+q0; q0=q1; q1=t); p1};
pellm1(D)={my(a0=sqrtint(D),m=0,d=1,a=a0,p0=1,p1=a0,q0=0,q1=1,t,c=0); while(p1^2-D*q1^2!=-1, if(p1^2-D*q1^2==1, return(0)); m=d*a-m; d=(D-m^2)/d; a=(a0+m)\d; t=a*p1+p0; p0=p1; p1=t; t=a*q1+q0; q0=q1; q1=t); [p1,q1]};
{ \\ item 1. A354672
  my(B=20000, S=List(), C=List());
  for(x=2,B, if(pell1(core(x^2-1))<x, listput(S,x)));
  for(k=2,B, for(m=2,100, my(v=polchebyshev(m,1,k)); if(v>B, break); listput(C,v)));
  C=Set(Vec(C)); print("item 1. A354672 up to ",B,": by definition ",#S," terms; Chebyshev set ",#C," terms; equal: ",Vec(S)==C, "; first: ",Vec(S)[1..12]);
}
{ \\ item 2. A069187
  my(B=3*10^6, S=List(), F=List([1]));
  for(k=1,B, if(core(k)==sqrtint(k-1)+1, listput(S,k)));
  for(s=1,100, my(v=s^2*(s^2+1)); if(v<=B && issquarefree(s^2+1), listput(F,v)));
  print("item 2. A069187 up to ",B,": ",Vec(S)==Vec(F)," ",#S," terms");
}
{ \\ item 8. A067873: even terms and Omega - omega
  my(L=List());
  forstep(e=2,3000,2, my(E=e^2-1, c=0); fordiv(E,d, if(d>1 && issquare(d), c++)); if(c>=2, listput(L,[e,bigomega(E)-omega(E)])));
  print("item 8. A067873 even terms with Omega-omega: ",Vec(L)[1..12]);
  print("   even terms with Omega-omega = 2 below 3000: ",[v[1] | v<-Vec(L), v[2]==2]);
}
{ \\ item 9. A055040 conjectured g.f.
  my(N=400, g=x*(x+2)*(x^2+x+1)*(x^7+x^3+1)/(x^11-x^10-x+1)+O(x^N), S=List());
  for(n=1,10^4, my(v=valuation(n,3)); if(v%2==1 && (n/3^v)%3==2, listput(S,n)));
  my(i=1); while(polcoeff(g,i)==S[i], i++); print("item 9. A055040: g.f. first disagrees at n=",i,": g.f. gives ",polcoeff(g,i),", sequence has ",S[i]);
  i=1; while(3*polcoeff(g,i)==S[i], i++); print("   3 * g.f. first disagrees at n=",i,": gives ",3*polcoeff(g,i),", sequence has ",S[i]);
}
{ \\ item 3. A399491 / A399755
  my(bad=0, T=List(), ex=List());
  for(n=1,3000, my(N=n^2+1,d=core(N),f=sqrtint(N/d), e0=pellm1(d), w=Mod(e0[1]+e0[2]*'z,'z^2-d), u=w, j=1);
     while(lift(u)!=n+f*'z, u=u*w^2; j+=2);
     my(a=polcoeff(lift(u*w^2),0));
     if((a<4*n^3+3*n)!=(j>1), bad++); if(j>1, listput(T,n));
     if(n<=40, my(m=n+1); while(!issquare(N*(m^2+1)), m++); if(m!=a, bad++; print("mismatch ",n))));
  print("item 3. A399491: formula vs brute force for n<=40 and (a(n)<4n^3+3n) <=> (j>1) for n<=3000: failures ",bad);
  print("   n with j>1: ",Vec(T));
}
carm(k)=lcm(znstar(k)[2]);
maxexp(k)=vecmax(factor(k)[,2]);
{ \\ item 6. Bala: e.g.f. G(exp(x)-1) mod k, period lambda(k) for n >= e (largest exponent in k)
  my(N=300, bad=0, Gs=[1/(1-2*'y), 1/(1-'y), 1/(1-'y-'y^3), (1+5*'y^2)/(1-3*'y+7*'y^4)]);
  for(t=1,#Gs, my(a=Vec(serlaplace(subst(Gs[t]+O('y^N),'y,exp(x+O(x^N))-1))));  \\ a[n+1] = a(n)
    for(k=2,120, my(L=carm(k), e=maxexp(k)); for(n=e,#a-1-L, if((a[n+1]-a[n+L+1])%k, bad++; break))));
  print("item 6. Bala periodicity, 4 choices of G, k=2..120, all n>=e up to ",N,": failures ",bad);
}
{ \\ item 7. A002105 reduced tangent numbers: formula, 2-adic bound, period lambda(odd part of k)
  my(N=560, M=140, T=Vec(serlaplace(tan(x+O(x^(2*N+2))))), a=vector(N,n,T[2*n-1]/2^(n-1)), bad=0, badv=0, badp=0);
  for(n=1,M, my(f=(-1)^(n-1)*sum(i=1,2*n-1,(-1)^(i-1)*2^(n-i)*i!*stirling(2*n-1,i,2))); if(f!=a[n], bad++);
     if(valuation(a[n],2) < n-1-log(n)/log(2)-1e-9, badv++));
  for(k=2,400, my(m=k/2^valuation(k,2), L=if(m==1,1,carm(m))); for(n=20,N-L, if((a[n]-a[n+L])%k, badp++; break)));
  print("item 7. A002105 first terms ",a[1..7],"; Stirling formula n<=",M,": failures ",bad,"; 2-adic bound: failures ",badv);
  print("   eventual period lambda(odd part of k), k=2..400, all n from 20 to ",N,": failures ",badp);
}
