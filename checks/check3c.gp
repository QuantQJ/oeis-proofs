{ my(bad=0); for(n=0,3*10^6, my(s=sumdigits(n)); if(s==sumdigits(n+s) && n%9, bad++)); print("J. A131418: terms < 3*10^6 not divisible by 9: ",bad); }
{ my(bad=0,c=0); for(k=1,3*10^6, my(d=numdiv(k), r=factorback(factor(k)[,1])); if(r%d==0, c++; if(r!=d, bad++))); print("K. A120737: k <= 3*10^6 with d(k) | rad(k): ",c,"; of these with rad(k) != d(k): ",bad); }
{ my(bad=0); for(n=1,3000, my(c=0, f=factor(n)[,2]~); fordiv(n,x, fordiv(n/x,y, my(z=n/x/y); if(x<=y && y<=z, c++)));
     my(np=prod(i=1,#f,binomial(f[i]+2,2)), nsq=prod(i=1,#f,f[i]\2+1), ntp=prod(i=1,#f,f[i]%3==0)); if(6*c!=np+3*nsq+2*ntp, bad++)); print("L. A034836: n <= 3000 formula failures: ",bad); }
{ my(a=select(x->setsearch([0,2,5],x%8),[0..4000]), bad=0); for(n=1,#a-2, if(a[n]+a[n+1]+a[n+2]!=8*n-1, bad++)); print("M. A047618: failures ",bad); }
