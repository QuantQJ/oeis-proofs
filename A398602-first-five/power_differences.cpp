#include <algorithm>
#include <iostream>
#include <vector>

int main() {
    constexpr int limit = 763442;
    std::vector<bool> perfect(2*limit+1);
    for (int base=2; base*base<=2*limit; ++base) {
        for (int power=base*base;; power*=base) {
            perfect[power]=true;
            if (power>2*limit/base) break;
        }
    }
    std::vector<int> powers;
    for (int i=2; i<=2*limit; ++i)
        if (perfect[i]) powers.push_back(i);

    // For fixed gap d, store every smaller power u with u+d a power.
    std::vector<std::vector<int>> lower_power(limit);
    for (int u : powers) {
        for (auto it=std::upper_bound(powers.begin(),powers.end(),u);
             it!=powers.end() && *it-u<limit; ++it)
            lower_power[*it-u].push_back(u);
    }
    // x and y are the two largest entries. Their sum and gap determine them.
    for (int sum : powers) {
        for (int y=std::max(1,sum-limit); 2*y<sum; ++y) {
            int x=sum-y;
            const auto& candidates=lower_power[x-y];
            std::vector<int> common;
            for (int u : candidates) {
                int z=u-y;
                if (z>=y) break;
                if (z>0) common.push_back(z);
            }
            for (int i=0; i<(int)common.size(); ++i)
                for (int j=0; j<i; ++j) {
                    if (!perfect[common[i]+common[j]]) continue;
                    for (int k=0; k<j; ++k)
                        if (perfect[common[k]+common[i]] && perfect[common[k]+common[j]])
                            std::cout<<common[k]<<' '<<common[j]<<' '<<common[i]<<' '<<y<<' '<<x<<'\n';
                }
        }
    }
}
