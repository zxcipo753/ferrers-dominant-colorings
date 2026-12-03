// Exact rank inequalities for adjoining a complete group of columns.
// Build with a C++17 compiler. No external libraries are required.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>

using Groups = std::array<int,4>;
using Rows = std::vector<std::pair<int,int>>; // group height, row length
using Int = long long;
struct Time { Int n, d; };
bool earlier(Time a, Time b) { return a.n*b.d < b.n*a.d; }
struct Line { Int slope, offset; };
struct Envelope {
    std::vector<Line> lines;
    std::vector<Time> starts;
    explicit Envelope(const Rows& rows) {
        std::vector<int> columns{0};
        for (auto [height, length] : rows) columns.push_back(length);
        std::map<int,Int,std::greater<int>> best;
        int height = 0;
        for (unsigned i=0; i<=rows.size(); ++i) {
            for (int c : columns) {
                Int remaining = 0;
                for (unsigned j=i; j<rows.size(); ++j)
                    remaining += Int(rows[j].first)*std::max(0,rows[j].second-c);
                auto [where, inserted] = best.emplace(height+c,remaining);
                if (!inserted) where->second = std::min(where->second,remaining);
            }
            if (i<rows.size()) height += rows[i].first;
        }
        for (auto [s,b] : best) {
            Time at{0,1};
            while (!lines.empty()) {
                auto prev=lines.back();
                at={b-prev.offset,prev.slope-s};
                if (earlier(starts.back(),at)) break;
                lines.pop_back(); starts.pop_back();
            }
            if (lines.empty()) at={0,1};
            lines.push_back({s,b}); starts.push_back(at);
        }
    }
    Int value(Time x) const { // numerator over x.d
        Int best=lines[0].slope*x.n + lines[0].offset*x.d;
        for (auto [s,b] : lines) best=std::min(best,s*x.n+b*x.d);
        return best;
    }
};
Rows board(const Groups& h, const Groups& w) {
    Rows rows;
    int length=std::accumulate(w.begin(),w.end(),0);
    for (int i=0;i<4;++i) {
        rows.push_back({h[i],length}); length-=w[3-i];
    }
    return rows;
}
bool lift(const Rows& full, const Envelope& D, int j, int u) {
    Rows core=full;
    int adjacent=4-j, size=0;
    for (int r=0;r<adjacent;++r) { core[r].second-=u; size+=core[r].first; }
    Envelope B(core);
    for (int mask=0;mask<(1<<adjacent);++mask) {
        Rows chosen;
        int count=0;
        for (int r=0;r<adjacent;++r) if (mask&(1<<r)) {
            chosen.push_back(core[r]); count+=core[r].first;
        }
        Envelope R(chosen);
        auto passes = [&](Time x) {
            return D.value(x)+R.value(x) <= B.value(x)+x.n*count+x.d*u*(size-count);
        };
        // Between these knots F_D+F_R is affine and -F_B is convex.
        for (Time x:D.starts) if (!passes(x)) return false;
        for (Time x:R.starts) if (!passes(x)) return false;
    }
    return true;
}
int direction(const Groups& h, const Groups& w) {
    Rows rows=board(h,w); Envelope D(rows);
    for (int j=0;j<4;++j) if (lift(rows,D,j,w[j])) return j;
    return -1;
}
int criterion(const Groups& h,const Groups& w) {
    int j=direction(h,w);
    if (j>=0) return j;
    j=direction(w,h);
    return j<0?-1:4+j;
}
void record(const Groups& h,const Groups& w) {
    for (int n:h) std::cout<<n<<' ';
    for (int n:w) std::cout<<n<<' ';
    std::cout<<criterion(h,w)<<'\n';
}
#ifndef FERRERS_RANK_LIFT_LIBRARY
int main(int argc,char** argv) {
    if (argc==1) {
        Groups h,w;
        while (std::cin>>h[0]) {
            for (int i=1;i<4;++i) if (!(std::cin>>h[i])) return 2;
            for (int& n:w) if (!(std::cin>>n)) return 2;
            if (*std::min_element(h.begin(),h.end())<1 || *std::min_element(w.begin(),w.end())<1) return 2;
            record(h,w);
        }
        return 0;
    }
    int cap=std::atoi(argv[1]);
    if (cap<1 || cap>8) return 2;
    std::vector<Groups> groups;
    for(int a=1;a<=cap;++a) for(int b=1;b<=cap;++b)
    for(int c=1;c<=cap;++c) for(int d=1;d<=cap;++d) groups.push_back({a,b,c,d});
    for(const auto& h:groups) for(const auto& w:groups) {
        int g=0;
        for(int v:h) g=std::gcd(g,v);
        for(int v:w) g=std::gcd(g,v);
        if(h<=w && g==1) record(h,w);
    }
}
#endif
