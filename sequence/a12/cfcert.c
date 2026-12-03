
// Unconditional certificate that the fundamental solution of X^2 - D Y^2 = 1 has a non-163-smooth Y,
// for D = 2 * (product of a subset of the 16 primes p <= 163 with p = +-1 mod 8).
// Method: run the continued fraction of sqrt(D) over one full period with exact small-integer state,
// carrying the convergent denominators modulo p^e for every prime p <= 163.  At the end the exact
// 163-smooth part S of Y is known; Y >= Fibonacci(L) (L = period length); if S < Fibonacci(L) then Y has a
// prime factor > 163.  Since Y divides the Y of every later solution, D then yields no 163-smooth pair.
// Output per D:  S <D>  (solution < 2^120: handled exactly elsewhere)
//                X <D> <L> <log2 S>   (certified dead)       F <D> <L>  (not decided here)
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned __int128 u128;
static const uint64_t Q8[16]={7,17,23,31,41,47,71,73,79,89,97,103,113,127,137,151};
#define NM 38
static const uint64_t PP[NM]={2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163};
static const uint64_t MM[NM]={2147483648ULL,3486784401ULL,1220703125ULL,1977326743ULL,2357947691ULL,815730721ULL,410338673ULL,893871739ULL,3404825447ULL,594823321ULL,887503681ULL,2565726409ULL,115856201ULL,147008443ULL,229345007ULL,418195493ULL,714924299ULL,844596301ULL,1350125107ULL,1804229351ULL,2073071593ULL,3077056399ULL,3939040643ULL,62742241ULL,88529281ULL,104060401ULL,112550881ULL,131079601ULL,141158161ULL,163047361ULL,260144641ULL,294499921ULL,352275361ULL,373301041ULL,492884401ULL,519885601ULL,607573201ULL,705911761ULL};
static void pr128(u128 v){ char b[50]; int i=49; b[i]=0; if(!v) b[--i]='0'; while(v){ b[--i]='0'+(int)(v%10); v/=10;} fputs(b+i,stdout); }
static int val(uint64_t r,uint64_t p){ int v=0; while(r%p==0){ r/=p; v++; } return v; }
int main(int argc,char**argv){
  int R=atoi(argv[1]), NP=atoi(argv[2]);
  unsigned long long nS=0,nX=0,nF=0; double tot=0;
  for(unsigned mask=0; mask<65536; mask++){ if((int)(mask%NP)!=R) continue;
    u128 D=2; for(int i=0;i<16;i++) if(mask>>i&1) D*=Q8[i];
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
