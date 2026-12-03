
// Unconditional certificate that the fundamental solution of X^2 - D Y^2 = 1 has a non-601-smooth Y,
// for D = 2 * (product of a subset of the 12 primes p <= 601 with p = +-1 mod 32).
// Method: run the continued fraction of sqrt(D) over one full period with exact small-integer state,
// carrying the convergent denominators modulo p^e for every prime p <= 601.  At the end the exact
// 601-smooth part S of Y is known; Y >= Fibonacci(L) (L = period length); if S < Fibonacci(L) then Y has a
// prime factor > 601.  Since Y divides the Y of every later solution, D then yields no 601-smooth pair.
// Output per D:  S <D>  (solution < 2^120: handled exactly elsewhere)
//                X <D> <L> <log2 S>   (certified dead)       F <D> <L>  (not decided here)
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned __int128 u128;
static const uint64_t Q8[12]={31,97,127,191,193,223,257,353,383,449,479,577};
#define NM 110
static const uint64_t PP[NM]={2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601};
static const uint64_t MM[NM]={2147483648ULL,3486784401ULL,1220703125ULL,1977326743ULL,2357947691ULL,815730721ULL,410338673ULL,893871739ULL,3404825447ULL,594823321ULL,887503681ULL,2565726409ULL,115856201ULL,147008443ULL,229345007ULL,418195493ULL,714924299ULL,844596301ULL,1350125107ULL,1804229351ULL,2073071593ULL,3077056399ULL,3939040643ULL,62742241ULL,88529281ULL,104060401ULL,112550881ULL,131079601ULL,141158161ULL,163047361ULL,260144641ULL,294499921ULL,352275361ULL,373301041ULL,492884401ULL,519885601ULL,607573201ULL,705911761ULL,777796321ULL,895745041ULL,1026625681ULL,1073283121ULL,1330863361ULL,1387488001ULL,1506138481ULL,1568239201ULL,1982119441ULL,2472973441ULL,2655237841ULL,2750058481ULL,2947295521ULL,3262808641ULL,3373402561ULL,3969126001ULL,16974593ULL,18191447ULL,19465109ULL,19902511ULL,21253933ULL,22188041ULL,22665187ULL,25153757ULL,28934443ULL,30080231ULL,30664297ULL,31855013ULL,36264691ULL,38272753ULL,41781923ULL,42508549ULL,43986977ULL,46268279ULL,49430863ULL,51895117ULL,54439939ULL,56181887ULL,58863869ULL,62570773ULL,64481201ULL,68417929ULL,73560059ULL,74618461ULL,80062991ULL,81182737ULL,84604519ULL,86938307ULL,90518849ULL,95443993ULL,97972181ULL,99252847ULL,101847563ULL,109902239ULL,115501303ULL,118370771ULL,124251499ULL,127263527ULL,131872229ULL,141420761ULL,143055667ULL,158340421ULL,163667323ULL,172808693ULL,178453547ULL,184220009ULL,186169411ULL,192100033ULL,202262003ULL,208527857ULL,214921799ULL,217081801ULL};
static void pr128(u128 v){ char b[50]; int i=49; b[i]=0; if(!v) b[--i]='0'; while(v){ b[--i]='0'+(int)(v%10); v/=10;} fputs(b+i,stdout); }
static int val(uint64_t r,uint64_t p){ int v=0; while(r%p==0){ r/=p; v++; } return v; }
int main(int argc,char**argv){
  int R=atoi(argv[1]), NP=atoi(argv[2]);
  unsigned long long nS=0,nX=0,nF=0; double tot=0;
  for(unsigned mask=0; mask<4096; mask++){ if((int)(mask%NP)!=R) continue;
    u128 D=2; for(int i=0;i<12;i++) if(mask>>i&1) D*=Q8[i];
    uint64_t a0=(uint64_t)sqrtl((long double)D);
    while((u128)a0*a0>D) a0--; while((u128)(a0+1)*(a0+1)<=D) a0++;
    uint64_t q0[NM],q1[NM]; for(int j=0;j<NM;j++){ q0[j]=0; q1[j]=1; }
    u128 Q0=0,Q1=1; int big=0;
    uint64_t m=a0, dprev=1, d=(uint64_t)(D-(u128)a0*a0), a; uint64_t L=1;
    // state: m=m_1, d=d_1; convergent index 0 has q=1
    while(d!=1){
      a=(a0+m)/d;
      if(a < (1ULL<<31)){
      { uint64_t t=(a*q1[0]+q0[0])%2147483648ULL; q0[0]=q1[0]; q1[0]=t; }
      { uint64_t t=(a*q1[1]+q0[1])%3486784401ULL; q0[1]=q1[1]; q1[1]=t; }
      { uint64_t t=(a*q1[2]+q0[2])%1220703125ULL; q0[2]=q1[2]; q1[2]=t; }
      { uint64_t t=(a*q1[3]+q0[3])%1977326743ULL; q0[3]=q1[3]; q1[3]=t; }
      { uint64_t t=(a*q1[4]+q0[4])%2357947691ULL; q0[4]=q1[4]; q1[4]=t; }
      { uint64_t t=(a*q1[5]+q0[5])%815730721ULL; q0[5]=q1[5]; q1[5]=t; }
      { uint64_t t=(a*q1[6]+q0[6])%410338673ULL; q0[6]=q1[6]; q1[6]=t; }
      { uint64_t t=(a*q1[7]+q0[7])%893871739ULL; q0[7]=q1[7]; q1[7]=t; }
      { uint64_t t=(a*q1[8]+q0[8])%3404825447ULL; q0[8]=q1[8]; q1[8]=t; }
      { uint64_t t=(a*q1[9]+q0[9])%594823321ULL; q0[9]=q1[9]; q1[9]=t; }
      { uint64_t t=(a*q1[10]+q0[10])%887503681ULL; q0[10]=q1[10]; q1[10]=t; }
      { uint64_t t=(a*q1[11]+q0[11])%2565726409ULL; q0[11]=q1[11]; q1[11]=t; }
      { uint64_t t=(a*q1[12]+q0[12])%115856201ULL; q0[12]=q1[12]; q1[12]=t; }
      { uint64_t t=(a*q1[13]+q0[13])%147008443ULL; q0[13]=q1[13]; q1[13]=t; }
      { uint64_t t=(a*q1[14]+q0[14])%229345007ULL; q0[14]=q1[14]; q1[14]=t; }
      { uint64_t t=(a*q1[15]+q0[15])%418195493ULL; q0[15]=q1[15]; q1[15]=t; }
      { uint64_t t=(a*q1[16]+q0[16])%714924299ULL; q0[16]=q1[16]; q1[16]=t; }
      { uint64_t t=(a*q1[17]+q0[17])%844596301ULL; q0[17]=q1[17]; q1[17]=t; }
      { uint64_t t=(a*q1[18]+q0[18])%1350125107ULL; q0[18]=q1[18]; q1[18]=t; }
      { uint64_t t=(a*q1[19]+q0[19])%1804229351ULL; q0[19]=q1[19]; q1[19]=t; }
      { uint64_t t=(a*q1[20]+q0[20])%2073071593ULL; q0[20]=q1[20]; q1[20]=t; }
      { uint64_t t=(a*q1[21]+q0[21])%3077056399ULL; q0[21]=q1[21]; q1[21]=t; }
      { uint64_t t=(a*q1[22]+q0[22])%3939040643ULL; q0[22]=q1[22]; q1[22]=t; }
      { uint64_t t=(a*q1[23]+q0[23])%62742241ULL; q0[23]=q1[23]; q1[23]=t; }
      { uint64_t t=(a*q1[24]+q0[24])%88529281ULL; q0[24]=q1[24]; q1[24]=t; }
      { uint64_t t=(a*q1[25]+q0[25])%104060401ULL; q0[25]=q1[25]; q1[25]=t; }
      { uint64_t t=(a*q1[26]+q0[26])%112550881ULL; q0[26]=q1[26]; q1[26]=t; }
      { uint64_t t=(a*q1[27]+q0[27])%131079601ULL; q0[27]=q1[27]; q1[27]=t; }
      { uint64_t t=(a*q1[28]+q0[28])%141158161ULL; q0[28]=q1[28]; q1[28]=t; }
      { uint64_t t=(a*q1[29]+q0[29])%163047361ULL; q0[29]=q1[29]; q1[29]=t; }
      { uint64_t t=(a*q1[30]+q0[30])%260144641ULL; q0[30]=q1[30]; q1[30]=t; }
      { uint64_t t=(a*q1[31]+q0[31])%294499921ULL; q0[31]=q1[31]; q1[31]=t; }
      { uint64_t t=(a*q1[32]+q0[32])%352275361ULL; q0[32]=q1[32]; q1[32]=t; }
      { uint64_t t=(a*q1[33]+q0[33])%373301041ULL; q0[33]=q1[33]; q1[33]=t; }
      { uint64_t t=(a*q1[34]+q0[34])%492884401ULL; q0[34]=q1[34]; q1[34]=t; }
      { uint64_t t=(a*q1[35]+q0[35])%519885601ULL; q0[35]=q1[35]; q1[35]=t; }
      { uint64_t t=(a*q1[36]+q0[36])%607573201ULL; q0[36]=q1[36]; q1[36]=t; }
      { uint64_t t=(a*q1[37]+q0[37])%705911761ULL; q0[37]=q1[37]; q1[37]=t; }
      { uint64_t t=(a*q1[38]+q0[38])%777796321ULL; q0[38]=q1[38]; q1[38]=t; }
      { uint64_t t=(a*q1[39]+q0[39])%895745041ULL; q0[39]=q1[39]; q1[39]=t; }
      { uint64_t t=(a*q1[40]+q0[40])%1026625681ULL; q0[40]=q1[40]; q1[40]=t; }
      { uint64_t t=(a*q1[41]+q0[41])%1073283121ULL; q0[41]=q1[41]; q1[41]=t; }
      { uint64_t t=(a*q1[42]+q0[42])%1330863361ULL; q0[42]=q1[42]; q1[42]=t; }
      { uint64_t t=(a*q1[43]+q0[43])%1387488001ULL; q0[43]=q1[43]; q1[43]=t; }
      { uint64_t t=(a*q1[44]+q0[44])%1506138481ULL; q0[44]=q1[44]; q1[44]=t; }
      { uint64_t t=(a*q1[45]+q0[45])%1568239201ULL; q0[45]=q1[45]; q1[45]=t; }
      { uint64_t t=(a*q1[46]+q0[46])%1982119441ULL; q0[46]=q1[46]; q1[46]=t; }
      { uint64_t t=(a*q1[47]+q0[47])%2472973441ULL; q0[47]=q1[47]; q1[47]=t; }
      { uint64_t t=(a*q1[48]+q0[48])%2655237841ULL; q0[48]=q1[48]; q1[48]=t; }
      { uint64_t t=(a*q1[49]+q0[49])%2750058481ULL; q0[49]=q1[49]; q1[49]=t; }
      { uint64_t t=(a*q1[50]+q0[50])%2947295521ULL; q0[50]=q1[50]; q1[50]=t; }
      { uint64_t t=(a*q1[51]+q0[51])%3262808641ULL; q0[51]=q1[51]; q1[51]=t; }
      { uint64_t t=(a*q1[52]+q0[52])%3373402561ULL; q0[52]=q1[52]; q1[52]=t; }
      { uint64_t t=(a*q1[53]+q0[53])%3969126001ULL; q0[53]=q1[53]; q1[53]=t; }
      { uint64_t t=(a*q1[54]+q0[54])%16974593ULL; q0[54]=q1[54]; q1[54]=t; }
      { uint64_t t=(a*q1[55]+q0[55])%18191447ULL; q0[55]=q1[55]; q1[55]=t; }
      { uint64_t t=(a*q1[56]+q0[56])%19465109ULL; q0[56]=q1[56]; q1[56]=t; }
      { uint64_t t=(a*q1[57]+q0[57])%19902511ULL; q0[57]=q1[57]; q1[57]=t; }
      { uint64_t t=(a*q1[58]+q0[58])%21253933ULL; q0[58]=q1[58]; q1[58]=t; }
      { uint64_t t=(a*q1[59]+q0[59])%22188041ULL; q0[59]=q1[59]; q1[59]=t; }
      { uint64_t t=(a*q1[60]+q0[60])%22665187ULL; q0[60]=q1[60]; q1[60]=t; }
      { uint64_t t=(a*q1[61]+q0[61])%25153757ULL; q0[61]=q1[61]; q1[61]=t; }
      { uint64_t t=(a*q1[62]+q0[62])%28934443ULL; q0[62]=q1[62]; q1[62]=t; }
      { uint64_t t=(a*q1[63]+q0[63])%30080231ULL; q0[63]=q1[63]; q1[63]=t; }
      { uint64_t t=(a*q1[64]+q0[64])%30664297ULL; q0[64]=q1[64]; q1[64]=t; }
      { uint64_t t=(a*q1[65]+q0[65])%31855013ULL; q0[65]=q1[65]; q1[65]=t; }
      { uint64_t t=(a*q1[66]+q0[66])%36264691ULL; q0[66]=q1[66]; q1[66]=t; }
      { uint64_t t=(a*q1[67]+q0[67])%38272753ULL; q0[67]=q1[67]; q1[67]=t; }
      { uint64_t t=(a*q1[68]+q0[68])%41781923ULL; q0[68]=q1[68]; q1[68]=t; }
      { uint64_t t=(a*q1[69]+q0[69])%42508549ULL; q0[69]=q1[69]; q1[69]=t; }
      { uint64_t t=(a*q1[70]+q0[70])%43986977ULL; q0[70]=q1[70]; q1[70]=t; }
      { uint64_t t=(a*q1[71]+q0[71])%46268279ULL; q0[71]=q1[71]; q1[71]=t; }
      { uint64_t t=(a*q1[72]+q0[72])%49430863ULL; q0[72]=q1[72]; q1[72]=t; }
      { uint64_t t=(a*q1[73]+q0[73])%51895117ULL; q0[73]=q1[73]; q1[73]=t; }
      { uint64_t t=(a*q1[74]+q0[74])%54439939ULL; q0[74]=q1[74]; q1[74]=t; }
      { uint64_t t=(a*q1[75]+q0[75])%56181887ULL; q0[75]=q1[75]; q1[75]=t; }
      { uint64_t t=(a*q1[76]+q0[76])%58863869ULL; q0[76]=q1[76]; q1[76]=t; }
      { uint64_t t=(a*q1[77]+q0[77])%62570773ULL; q0[77]=q1[77]; q1[77]=t; }
      { uint64_t t=(a*q1[78]+q0[78])%64481201ULL; q0[78]=q1[78]; q1[78]=t; }
      { uint64_t t=(a*q1[79]+q0[79])%68417929ULL; q0[79]=q1[79]; q1[79]=t; }
      { uint64_t t=(a*q1[80]+q0[80])%73560059ULL; q0[80]=q1[80]; q1[80]=t; }
      { uint64_t t=(a*q1[81]+q0[81])%74618461ULL; q0[81]=q1[81]; q1[81]=t; }
      { uint64_t t=(a*q1[82]+q0[82])%80062991ULL; q0[82]=q1[82]; q1[82]=t; }
      { uint64_t t=(a*q1[83]+q0[83])%81182737ULL; q0[83]=q1[83]; q1[83]=t; }
      { uint64_t t=(a*q1[84]+q0[84])%84604519ULL; q0[84]=q1[84]; q1[84]=t; }
      { uint64_t t=(a*q1[85]+q0[85])%86938307ULL; q0[85]=q1[85]; q1[85]=t; }
      { uint64_t t=(a*q1[86]+q0[86])%90518849ULL; q0[86]=q1[86]; q1[86]=t; }
      { uint64_t t=(a*q1[87]+q0[87])%95443993ULL; q0[87]=q1[87]; q1[87]=t; }
      { uint64_t t=(a*q1[88]+q0[88])%97972181ULL; q0[88]=q1[88]; q1[88]=t; }
      { uint64_t t=(a*q1[89]+q0[89])%99252847ULL; q0[89]=q1[89]; q1[89]=t; }
      { uint64_t t=(a*q1[90]+q0[90])%101847563ULL; q0[90]=q1[90]; q1[90]=t; }
      { uint64_t t=(a*q1[91]+q0[91])%109902239ULL; q0[91]=q1[91]; q1[91]=t; }
      { uint64_t t=(a*q1[92]+q0[92])%115501303ULL; q0[92]=q1[92]; q1[92]=t; }
      { uint64_t t=(a*q1[93]+q0[93])%118370771ULL; q0[93]=q1[93]; q1[93]=t; }
      { uint64_t t=(a*q1[94]+q0[94])%124251499ULL; q0[94]=q1[94]; q1[94]=t; }
      { uint64_t t=(a*q1[95]+q0[95])%127263527ULL; q0[95]=q1[95]; q1[95]=t; }
      { uint64_t t=(a*q1[96]+q0[96])%131872229ULL; q0[96]=q1[96]; q1[96]=t; }
      { uint64_t t=(a*q1[97]+q0[97])%141420761ULL; q0[97]=q1[97]; q1[97]=t; }
      { uint64_t t=(a*q1[98]+q0[98])%143055667ULL; q0[98]=q1[98]; q1[98]=t; }
      { uint64_t t=(a*q1[99]+q0[99])%158340421ULL; q0[99]=q1[99]; q1[99]=t; }
      { uint64_t t=(a*q1[100]+q0[100])%163667323ULL; q0[100]=q1[100]; q1[100]=t; }
      { uint64_t t=(a*q1[101]+q0[101])%172808693ULL; q0[101]=q1[101]; q1[101]=t; }
      { uint64_t t=(a*q1[102]+q0[102])%178453547ULL; q0[102]=q1[102]; q1[102]=t; }
      { uint64_t t=(a*q1[103]+q0[103])%184220009ULL; q0[103]=q1[103]; q1[103]=t; }
      { uint64_t t=(a*q1[104]+q0[104])%186169411ULL; q0[104]=q1[104]; q1[104]=t; }
      { uint64_t t=(a*q1[105]+q0[105])%192100033ULL; q0[105]=q1[105]; q1[105]=t; }
      { uint64_t t=(a*q1[106]+q0[106])%202262003ULL; q0[106]=q1[106]; q1[106]=t; }
      { uint64_t t=(a*q1[107]+q0[107])%208527857ULL; q0[107]=q1[107]; q1[107]=t; }
      { uint64_t t=(a*q1[108]+q0[108])%214921799ULL; q0[108]=q1[108]; q1[108]=t; }
      { uint64_t t=(a*q1[109]+q0[109])%217081801ULL; q0[109]=q1[109]; q1[109]=t; }
      } else {
        for(int j=0;j<NM;j++){ uint64_t t=(uint64_t)(((u128)(a%MM[j])*q1[j]+q0[j])%MM[j]); q0[j]=q1[j]; q1[j]=t; }
      }
      if(!big){ if(Q1 > (((u128)1)<<120)/a) big=1; else { u128 T=(u128)a*Q1+Q0; Q0=Q1; Q1=T; } }
      uint64_t m2=d*a-m;
      __int128 d2=(__int128)dprev+(__int128)a*((__int128)m-(__int128)m2);
      dprev=d; d=(uint64_t)d2; m=m2; L++;
    }
    tot+=(double)L;
    if(!big){ fputs("S ",stdout); pr128(D); putchar('\n'); nS++; continue; }
    // smooth part of Y: even L -> Y=q ; odd L -> Y=2*p*q with p^2 = D q^2 - 1
    double lg=0; int flag=0;
    for(int j=0;j<NM;j++){
      uint64_t p=PP[j], M=MM[j], q=q1[j];
      if(q==0){ flag=1; break; }
      int v=val(q,p);
      if(L&1){
        uint64_t Dm=(uint64_t)(D%M); uint64_t qq=(uint64_t)(((u128)q*q)%M); uint64_t r=(uint64_t)(((u128)Dm*qq+M-1)%M);
        if(r==0){ flag=1; break; }
        int w=val(r,p); if(w&1){ flag=1; break; } v+=w/2; if(p==2) v+=1;
      }
      lg+=v*log2((double)p);
    }
    double fib=((double)L-2.0)*0.6942;   // log2 of a lower bound for the denominator
    if(flag || lg+2.0 >= fib){ printf("F "); pr128(D); printf(" %llu\n",(unsigned long long)L); nF++; }
    else { printf("X "); pr128(D); printf(" %llu %.1f\n",(unsigned long long)L,lg); nX++; }
    fflush(stdout);
  }
  printf("T small=%llu dead=%llu flagged=%llu steps=%.3e\n",nS,nX,nF,tot);
  return 0; }
