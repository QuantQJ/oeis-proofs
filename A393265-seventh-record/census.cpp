#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <unordered_map>
#include <utility>
#include <vector>
using U=uint64_t;
using Wide=__uint128_t;
using Factors=std::vector<std::pair<U,unsigned>>;
constexpr U lower=387383296, upper=575651577856, numerator=791597265, denominator=387383296;
bool exceeds(U n,U a){return Wide(n)*denominator>Wide(a)*numerator;}
U modpow(U a,U e,U n){
    U out=1;
    while(e){if(e&1)out=Wide(out)*a%n;a=Wide(a)*a%n;e>>=1;}
    return out;
}
std::unordered_map<U,bool> primal_memo;
bool shifted_prime(U d,unsigned j,const Factors& factors){
    const U n=(d<<j)+1;
    if(auto it=primal_memo.find(n);it!=primal_memo.end())return it->second;
    bool verdict=false;
    for(U p:{3,5,7,11,13,17,19,23,29,31,37,41,43}){
        if(n%p==0){verdict=n==p;goto done;}
    }
    {
        // Lucas' criterion with the complete, known factorization of n-1.
        std::vector<U> remaining{2};
        for(auto [p,e]:factors)if(d%p==0)remaining.push_back(p);
        for(U a=2;a<n && !remaining.empty();++a){
            if(std::gcd(a,n)!=1 || modpow(a,n-1,n)!=1)goto done;
            for(size_t k=0;k<remaining.size();){
                U g=std::gcd((modpow(a,(n-1)/remaining[k],n)+n-1)%n,n);
                if(g==1){remaining[k]=remaining.back();remaining.pop_back();}
                else if(g<n)goto done;
                else ++k;
            }
        }
        verdict=remaining.empty();
    }
done:
    if(primal_memo.size()<180000) primal_memo.emplace(n,verdict);
    return verdict;
}
struct Tally{U odd=0,range=0,prior=0,budget=0,cheap=0,exact=0,nonempty=0,over=0;};
std::vector<U> divisor_list(const Factors& f){
    std::vector<U> ds{1};
    for(auto [p,e]:f){size_t size=ds.size();U pow=1;
        for(unsigned i=1;i<=e;++i){pow*=p;for(size_t k=0;k<size;++k)ds.push_back(ds[k]*pow);}
    }
    std::sort(ds.begin(),ds.end());return ds;
}
bool independent_scan=false;
void inspect(U h,const Factors& fs,unsigned minx,unsigned maxx,Tally& c){
    ++c.odd;
    unsigned lo=minx,hi=maxx;
    while(lo<=hi && h<=(lower>>lo))++lo;
    while(hi>=lo && h>(upper>>hi))--hi;
    if(hi<lo)return;
    const U span=hi-lo+1;
    c.range+=span;
    unsigned omega=0;U budget_d=1;
    for(auto [p,e]:fs){omega+=e;for(unsigned i=0;i<e;++i)budget_d*=p-1;}
    if(!independent_scan && omega<=2){c.prior+=span;return;}
    if(!independent_scan && !exceeds(2*h,budget_d)){c.budget+=span;return;}
    // A prime 1+h*2^j supplies every exponent >=j using the power of two.
    for(unsigned j=1;j<=hi;++j){
        U r=(h<<j)+1;
        if(!exceeds(2*r,r-1) && shifted_prime(h,j,fs)){
            if(j<=lo){c.cheap+=span;return;}
            c.cheap+=hi-j+1;hi=j-1;break;
        }
    }
    auto ds=divisor_list(fs);
    size_t size=ds.size();
    std::unordered_map<U,size_t> index;
    for(size_t i=0;i<size;++i)index[ds[i]]=i;
    std::vector<U> dp((hi+1)*size,0);
    dp[0]=1;
    for(unsigned x=1;x<=hi;++x)dp[x*size]=U(1)<<(x+1);
    for(U d:ds)for(unsigned j=1;j<=hi;++j){
        if(d==1 && (j&(j-1)))continue;
        if(!shifted_prime(d,j,fs))continue;
        U r=(d<<j)+1, power=r,cost=d;
        // Descending valuation prevents taking the same prime more than once.
        for(int z=hi;z>=int(j);--z){
            U const* previous=dp.data()+(z-j)*size;
            U* current=dp.data()+z*size;
            power=r;cost=d;
            for(;;){
                for(size_t i=0;i<size && ds[i]<=h/cost;++i)if(previous[i] && h/cost%ds[i]==0){
                    U& at=current[index.at(ds[i]*cost)];
                    Wide candidate=Wide(previous[i])*power;
                    if(candidate>UINT64_MAX)throw std::overflow_error("inverse totient");
                    if(!at||candidate<at)at=candidate;
                }
                if(h/cost%r)break;
                cost*=r;power*=r;
            }
        }
    }
    for(unsigned x=lo;x<=hi;++x){
        ++c.exact;U value=dp[x*size+size-1];
        if(value){++c.nonempty;U a=h<<x;if(exceeds(value,a)){
            ++c.over;std::cout<<"HIT "<<h<<" "<<x<<" "<<a<<" "<<value<<"\n";
        }}
    }
}
int main(int argc,char** argv){
    if(argc!=5)return 2;
    independent_scan=std::getenv("FULL_DP")!=nullptr;
    U lo=std::stoull(argv[1]),hi=std::stoull(argv[2]);unsigned minx=std::stoul(argv[3]),maxx=std::stoul(argv[4]);
    if(!(lo%2) || !(hi%2) || lo>hi || hi-lo>200000 || hi>upper/2 || minx<1 || maxx>39 || minx>maxx)return 2;
    size_t len=(hi-lo)/2+1;std::vector<U> rem(len);std::vector<Factors> all(len);
    for(size_t i=0;i<len;++i)rem[i]=lo+2*i;
    U root=std::sqrt((long double)hi)+1;
    std::vector<bool> prime(root+1,true);
    for(U p=3;p<=root;p+=2)if(prime[p]){
        for(U m=p*p;m<=root;m+=2*p)prime[m]=false;
        U m=lo+(p-lo%p)%p;if(!(m&1))m+=p;
        for(;m<=hi;m+=2*p){size_t i=(m-lo)/2;unsigned e=0;while(rem[i]%p==0){++e;rem[i]/=p;}all[i].emplace_back(p,e);}
    }
    Tally t;
    for(size_t i=0;i<len;++i){if(rem[i]>1)all[i].emplace_back(rem[i],1);inspect(lo+2*i,all[i],minx,maxx,t);}
    if(t.range!=t.prior+t.budget+t.cheap+t.exact)return 3;
    std::cout<<"TOTAL "<<t.odd<<" "<<t.range<<" "<<t.prior<<" "<<t.budget<<" "<<t.cheap<<" "<<t.exact<<" "<<t.nonempty<<" "<<t.over<<"\n";
}
