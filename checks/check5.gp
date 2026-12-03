\\ Batch 5 checks.  (A) triangular + c = square: classes, recurrence, conjectured g.f.   (B) Lagneau root counts.
eps = 3 + sqrt(8);
reps(c) = {my(N=8*c-1, L=List(), X, t); for(m=1, floor((eps+N)/(2*sqrt(8)))+1, if(issquare(8*m^2-N,&X), foreach([X,-X], s, t = s + m*sqrt(8); if(t >= 1-1e-30 && t < eps-1e-30, listput(L,[s,m]))))); Set(Vec(L))};
\\ all k >= 0 with c + k(k+1)/2 square, k < 10^40, from the classes
terms(c) = {my(R=reps(c), L=List(), X, m, Y); foreach(R, r, [X,m]=r; for(j=0, 60, if(X>0 && m>0, listput(L,(X-1)/2)); Y=3*X+8*m; m=X+3*m; X=Y)); L=Set(Vec(L)); select(k->k<10^40, L)};
brute(c,B) = select(k->issquare(c+k*(k+1)/2), [0..B]);
G = Map();
mapput(G,3, x*(1 + 2*x + 3*x^2 - 2*x^3 - 2*x^4)/((1-x)*(x^2-2*x-1)*(x^2+2*x-1)));
mapput(G,6, x*(2 +2*x +3*x^2 -2*x^3 -3*x^4)/((1-x)* (x^2-2*x-1)* (x^2+2*x-1)));
mapput(G,8, x*(1 +6*x +3*x^2 -6*x^3 -2*x^4)/((1-x) * (x^2-2*x-1) * (x^2+2*x-1)));
mapput(G,10, x*(3 +2*x +3*x^2 -2*x^3 -4*x^4)/((1-x) * (x^2-2*x-1) * (x^2+2*x-1)));
mapput(G,13, x*(2 +6*x +3*x^2 -6*x^3 -3*x^4)/((1-x) * (x^2-2*x-1) * (x^2+2*x-1)));
mapput(G,15, x*(-1-3*x-2*x^2-5*x^3-3*x^4+5*x^5+2*x^6+3*x^7+2*x^8)/((x-1) * (x^4+2*x^2-1) * (x^4-2*x^2-1)));
mapput(G,21, x*(-5-2*x-3*x^2+2*x^3+6*x^4)/((x-1) * (x^2-2*x-1) * (x^2+2*x-1)));
mapput(G,24, x*(-1-14*x-3*x^2+14*x^3+2*x^4)/((x-1) * (x^2-2*x-1) * (x^2+2*x-1)));
mapput(G,25, x^2*(-18-3*x+18*x^2+x^3)/( (x-1) * (x^2+2*x-1) * (x^2-2*x-1)));
mapput(G,28, x*(-6-2*x-3*x^2+2*x^3+7*x^4)/((x-1) * (x^2-2*x-1) * (x^2+2*x-1)));
mapput(G,30, x*(-3-10*x-3*x^2+10*x^3+4*x^4)/((x-1) * (x^2-2*x-1) * (x^2+2*x-1)));
G2 = Map();
mapput(G2,6, ( 6 + (-1 -4*x)/(x^2+2*x-1) + (6 +13*x)/(x^2-2*x-1) + 1/(x-1) )/2);
mapput(G2,8, ( 4 + 1/(x-1) - 3/(x^2+2*x-1) + (6+15*x)/(x^2-2*x-1) )/2);
mapput(G2,10, ( 8 + (-1-6*x)/(x^2+2*x-1) + (8+17*x)/(x^2-2*x-1) + 1/(x-1) )/2);
mapput(G2,13, ( 6 + (-3-2*x)/(x^2+2*x-1) + 1/(x-1) + (8+19*x)/(x^2-2*x-1) )/2);
mapput(G2,15, ( 4 + (7+4*x+16*x^2+11*x^3)/(x^4-2*x^2-1) + 1/(x-1) + (-4-7*x-3*x^2-2*x^3)/(x^4+2*x^2-1) )/2);
mapput(G2,21, ( 12 + (12+25*x)/(x^2-2*x-1) + 1/(x-1) + (-1-10*x)/(x^2+2*x-1) )/2);
mapput(G2,24, ( 4 + 1/(x-1) + (10+27*x)/(x^2-2*x-1) + (-7+4*x)/(x^2+2*x-1) )/2);
mapput(G2,25, ( 2 + 1/(x-1) + (10+29*x)/(x^2-2*x-1) + (-9+8*x)/(x^2+2*x-1) )/2);
mapput(G2,28, ( 14 + 1/(x-1) + (14+29*x)/(x^2-2*x-1) + (-1-12*x)/(x^2+2*x-1) )/2);
mapput(G2,30, ( 8 + (-5-2*x)/(x^2+2*x-1) + (12+29*x)/(x^2-2*x-1) + 1/(x-1) )/2);
default(realprecision, 60);
{foreach(Vec(G), c,
  my(R=reps(c), r=#R, T=terms(c), B=brute(c,2*10^5), g=mapget(G,c), M=40, S, ok1, ok2, ok3, T1, okg2);
  ok1 = (select(k->k<=2*10^5, T) == B);
  T1 = if(c==25, T, select(k->k>0, T)); \\ entries start at offset 1; c=25 lists k=0 as a(1)
  S = Vec(g + O(x^(M+1))); S = concat(vector(valuation(g,x)-1), S);
  ok2 = (S == T1[1..M]);
  ok3 = !sum(n=2*r+1, #T-1, T[n] != 6*T[n-r] - T[n-2*r] + 2);
  okg2 = if(mapisdefined(G2,c), mapget(G2,c) == g, "n/a");
  print("c=",c,": classes ",r," reps ",R,"; matches brute force to 2*10^5: ",ok1,"; g.f. gives first ",M," terms: ",ok2,"; a(n)=6a(n-r)-a(n-2r)+2: ",ok3,"; second g.f. equal: ",okg2, "; first terms ", T1[1..6]))}
\\ (B) roots of x^n - x^(n-1) - ... - 1
default(realprecision, 80);
{my(bad=0, mn=1.0); for(n=1, 120, my(P=x^n-sum(i=0,n-1,x^i), z=polroots(P), l=sum(i=1,#z,real(z[i])<0), rr=sum(i=1,#z,real(z[i])>0)); mn=min(mn, vecmin(apply(w->abs(real(w)),z))); if(l != (n-1)-2*((n-1)\4) || rr != 2*((n-1)\4)+1, bad++)); print("Lagneau: left = A083219(n-1), right = A129756(n-1), n=1..120: failures ",bad,"; least |Re root| ",mn)}
