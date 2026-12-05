#include <algorithm>
#include <iostream>
#include <vector>
using namespace std;
int main(int argc,char**argv){
 int bound=argc>1?stoi(argv[1]):763442;
 vector<unsigned char> power(2*bound+1);
 for(long long base=2;base*base<=2*bound;base++)
  for(long long x=base*base;x<=2*bound;x*=base)power[x]=1;
 vector<int> powers;
 for(int x=2;x<=2*bound;x++) if(power[x])powers.push_back(x);
 for(int n=1;n<=bound;n++){
  vector<int> v;
  for(auto i=upper_bound(powers.begin(),powers.end(),n); i!=powers.end()&&*i<2*n;i++)v.push_back(*i-n);
  vector<vector<int>> lower(v.size());
  bool found=false;
  for(int i=0;i<(int)v.size();i++)for(int j=0;j<i;j++){
   if(!power[v[i]+v[j]])continue;
   for(int h:lower[j]){
    if(!power[v[h]+v[i]])continue;
    for(int g:lower[h])if(power[v[g]+v[i]] &&power[v[g]+v[j]]){
     cout<<v[g]<<" "<<v[h]<<" "<<v[j]<<" "<<v[i]<<" "<<n<<endl;
     found=true;
    }
   }
   lower[i].push_back(j);
  }
  if(found)return 0;
 }
}
