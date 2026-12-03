// Enumerate primitive rays of bounded shorter side left by two analytic tests.
#define FERRERS_RANK_LIFT_LIBRARY
#include "rank_lift.cpp"
#include <fstream>

std::vector<Groups> compositions(int total) {
    std::vector<Groups> all;
    for (int a=1; a<=total-3; ++a)
        for (int b=1; b<=total-a-2; ++b)
            for (int c=1; c<=total-a-b-1; ++c)
                all.push_back({a,b,c,total-a-b-c});
    return all;
}

bool immediate_prefixes(const Groups& h, const Groups& w) {
    Rows diagram=board(h,w);
    int H=std::accumulate(h.begin(),h.end(),0), W=diagram.front().second, u=w[0];
    if (H<W) return false;
    // Minimum Ferrers vertex cover: first r rows, then the next row's columns.
    int matching=W, rows_so_far=0;
    for (auto [height,length]:diagram) {
        matching=std::min(matching,rows_so_far+length);
        rows_so_far+=height;
    }
    matching=std::min(matching,H);
    for (int j=0; j<2; ++j) {
        int t=h[0]+(j ? h[1]:0);
        if (t<=u || t>=matching) continue;
        int holes=u*(H+u-W)+(j ? std::min(u,h[1])*w[3]:0);
        if (holes<u*t) return false;
    }
    return true;
}

int main(int argc,char** argv) {
    if (argc!=3) return 2;
    int cap=std::atoi(argv[1]);
    if (cap<4 || cap>25) return 2;
    std::ofstream output(argv[2]);
    if (!output) return 2;
    long long tested=0, simple=0, by_strip=0, residual=0;
    for (int W=4; W<=cap; ++W) for (const auto& w:compositions(W)) {
        for (int H=W; H<2*W-w[0]; ++H) for (const auto& h:compositions(H)) {
            if (H==W && h>w) continue;
            int g=0;
            for (int n:h) g=std::gcd(g,n);
            for (int n:w) g=std::gcd(g,n);
            if (g>1) continue;
            ++tested;
            if (immediate_prefixes(h,w) || (H==W && immediate_prefixes(w,h))) {
                ++simple;
                continue;
            }
            if (criterion(h,w)>=0) {
                ++by_strip;
                continue;
            }
            ++residual;
            for (int n:std::min(h,w)) output<<n<<' ';
            for (int n:std::max(h,w)) output<<n<<' ';
            output<<"-1\n";
        }
    }
    std::cout<<tested<<" primitive templates: "<<simple<<" immediate, "
             <<by_strip<<" strip, "<<residual<<" for replay\n";
    return output ? 0:1;
}
