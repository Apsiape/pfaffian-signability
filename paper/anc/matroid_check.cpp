// Exhaustive checks for testing and signing Pfaffian pairs.
// g++ -std=c++17 -O3 -Wall -Wextra matroid_check.cpp -o matroid_check
// ./matroid_check 6  (use 5 for a shorter check)
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Bits = uint32_t;
using Count = uint64_t;
static inline int size_bits(Bits mask) { return __builtin_popcount(mask); }
static inline int first(Bits mask) { return __builtin_ctz(mask); }
static constexpr Bits bit(int i) { return Bits(1) << i; }
static inline void check(bool value, const char *message) {
    if (!value) throw logic_error(message);
}
struct Totals {
    Count inputs=0, normalized=0, positive=0, cyclic=0, choices=0;
    Count base_sign=0, other_sign=0, four_bases=0, singular=0, scopes=0;
    int max_rank=0;
};
struct Color {int tail, head[2];};
struct Arc {int u,w;};
struct Gadget {
    int n, z, r;
    vector<Color> colors;
    explicit Gadget(int n_, const vector<Bits>& adj) : n(n_) {
        // Original terminals a=0, b=1, x=2, y=3.
        int c1=n, c2=n+1, p=n+2, q=n+3;
        vector<Arc> arcs;
        for (int i=0; i<n; ++i)
            for (int j=0; j<n; ++j)
                if (adj[i] & bit(j)) arcs.push_back({i,j});
        z=n+4+int(arcs.size());
        r=z;
        colors.push_back({z,{3,c1}});
        colors.push_back({z,{2,c2}});
        colors.push_back({c1,{3,p}});
        colors.push_back({c2,{2,q}});
        colors.push_back({p,{z,0}});
        colors.push_back({q,{z,1}});
        for (int i=0; i<n; ++i) {
            if (i==2 || i==3) continue;
            Color row{i,{z,z}};
            int k=0;
            for (int j=0; j<int(arcs.size()); ++j)
                if (arcs[j].u==i) row.head[k++]=n+4+j;
            check(1<=k && k<=2, "bad out-degree");
            colors.push_back(row);
        }
        for (int i=0; i<int(arcs.size()); ++i)
            colors.push_back({n+4+i,{z,arcs[i].w}});
        check(int(colors.size())==r && r<28, "bad size");
    }
    // Exact determinant after deleting row z. Laplace-expand along
    // degree-one rows, tracking the current row and column order.
    int determinant(Bits choices) const {
        Bits inc[32]={}, leaves=0, rows=bit(r)-1, cols=rows;
        int sign=1;
        for (int i=0; i<r; ++i) {
            const auto& color=colors[i];
            inc[color.tail]|=bit(i);
            inc[color.head[(choices>>i)&1]]|=bit(i);
        }
        for (int v=0; v<r; ++v)
            if (size_bits(inc[v])==1) leaves|=bit(v);
        while (cols) {
            // Without a nonroot leaf, remaining rows are either
            // singular (zero row) or all residual arcs avoid z.
            if (!leaves) return 0;
            int v=first(leaves); leaves^=bit(v);
            int i=first(inc[v]);
            const auto& color=colors[i];
            if ((size_bits(rows&(bit(v)-1))+size_bits(cols&(bit(i)-1)))&1)
                sign=-sign;
            int w;
            if (color.tail==v) w=color.head[(choices>>i)&1];
            else {sign=-sign; w=color.tail;}
            rows^=bit(v); cols^=bit(i);
            if (w!=z) {
                inc[w]^=bit(i);
                if (!inc[w]) return 0; // now a zero row
                if (!(inc[w]&(inc[w]-1))) leaves|=bit(w);
            }
        }
        return sign;
    }
    void verify(bool linked, Totals& stats) const {
        int baseline=determinant(0);
        check(baseline!=0, "baseline singular");
        stats.max_rank=max(stats.max_rank,r);
        vector<Bits> scopes(r), unions(bit(r));
        int owner[32]; fill(begin(owner),end(owner),-1);
        vector<vector<int>> tree(r+1);
        for (int i=0;i<r;++i) {
            const auto& color=colors[i];
            scopes[i]=bit(color.tail)|bit(color.head[0])|bit(color.head[1]);
            check(size_bits(scopes[i])==3, "not ternary");
            if (i>=2) {
                check(owner[color.tail]<0, "repeated ordinary tail");
                owner[color.tail]=i;
            }
            tree[color.tail].push_back(color.head[0]);
            tree[color.head[0]].push_back(color.tail);
            check(determinant(bit(i))==baseline, "nonunit diagonal");
        }
        for (const auto& color:colors) {
            int dist[32]; fill(begin(dist),end(dist),-1);
            vector<int> queue{color.tail}; dist[color.tail]=0;
            for (size_t j=0; j<queue.size(); ++j) {
                int v=queue[j];
                for (int w:tree[v]) if (dist[w]<0) {
                    dist[w]=dist[v]+1; queue.push_back(w);
                }
            }
            int d=dist[color.head[1]];
            check(d==2 || d==3,"network column support");
        }
        Bits equations[32]={};
        bool inconsistent=false, opposite=false;
        for (Bits mask=0; mask<bit(r); ++mask) {
            if (mask && mask+1!=bit(r)) {
                unions[mask]=unions[mask&(mask-1)]|scopes[first(mask)];
                check(size_bits(unions[mask])>=size_bits(mask)+2, "expansion");
                ++stats.scopes;
            }
            int d=determinant(mask);
            ++stats.choices;
            if (!d) {++stats.singular;continue;}
            // Trace both special walks independently of the determinant.
            Bits seen=bit(z);
            int sinks[2];
            for (int j=0; j<2; ++j) {
                int u=colors[j].head[(mask>>j)&1];
                while (u!=2 && u!=3) {
                    check(!(seen&bit(u)) && owner[u]>=0,"invalid tree paths");
                    seen|=bit(u);
                    int i=owner[u];
                    u=colors[i].head[(mask>>i)&1];
                }
                sinks[j]=u;
            }
            check(sinks[0]!=sinks[1], "coincident sinks");
            check((sinks[0]==2)==(d!=baseline),"sign lemma");
            if (d==baseline) ++stats.base_sign;
            else {
                ++stats.other_sign; opposite=true;
                // Bits 0 and 1 are the two special colors. The other
                // two corners have the same sign as the baseline.
                const Bits special=bit(0)|bit(1);
                check((mask&special)==special && mask!=special,"special choices");
                Bits ordinary=mask^special;
                check(determinant(special)==baseline,"special corner");
                check(determinant(ordinary)==baseline,"ordinary corner");
                check((special^ordinary^mask)==0,"column parity");
                ++stats.four_bases;
            }
            // Relative to the baseline, the variables are the within-color
            // sign differences, whose support is precisely the switch mask.
            Bits eq=mask | (d!=baseline ? bit(r) : 0);
            while (eq) {
                int k=first(eq);
                if (k==r) {inconsistent=true;break;}
                if (!equations[k]) {equations[k]=eq;break;}
                eq^=equations[k];
            }
        }
        check(opposite==linked, "testing reduction");
        check(inconsistent==linked, "signing reduction");
    }
};
void paths(const vector<Bits>& adj,int u,int target,Bits seen,vector<Bits>& out) {
    seen|=bit(u);
    if (u==target) {out.push_back(seen);return;}
    for (Bits l=adj[u]&~seen;l;l&=l-1)
        paths(adj,first(l),target,seen,out);
}
void test(const vector<Bits>& adj, Totals& stats) {
    ++stats.inputs;
    int n=int(adj.size());
    vector<Bits> reach=adj;
    for (int k=0; k<n; ++k)
        for (int i=0;i<n;++i) if (reach[i]&bit(k)) reach[i]|=reach[k];
    if (!(reach[0]&bit(2)) || !(reach[1]&bit(3))) return;
    if ((reach[0]|reach[1]|bit(0)|bit(1))!=bit(n)-1) return;
    bool cyclic=false;
    for (int i=0;i<n;++i) {
        if (i!=2 && i!=3 && !(reach[i]&(bit(2)|bit(3)))) return;
        if (reach[i]&bit(i)) cyclic=true;
    }
    vector<Bits> p,q;
    paths(adj,0,2,0,p); paths(adj,1,3,0,q);
    bool linked=false;
    for (Bits path:p) for (Bits other:q) if (!(path&other)) linked=true;
    ++stats.normalized; stats.positive+=linked; stats.cyclic+=cyclic;
    Gadget(n,adj).verify(linked,stats);
}
void generate(vector<Bits>& adj,int u, Totals& stats) {
    int n=int(adj.size());
    if (u==n) {test(adj,stats);return;}
    if (u==2 || u==3) {generate(adj,u+1,stats);return;}
    // All normalized labeled digraphs. No arc may enter source 0 or 1.
    Bits allowed=(bit(n)-1)&~(bit(u)|bit(0)|bit(1));
    for (Bits m=allowed;m;m=(m-1)&allowed) if (size_bits(m)<=2) {
        adj[u]=m; generate(adj,u+1,stats);
    }
}
int main(int argc, char** argv) {
    int maxn=(argc==2 ? atoi(argv[1]) : 5);
    if (maxn<4 || maxn>6) throw invalid_argument("maximum order must be 4, 5 or 6");
    for (int n=4;n<=maxn;++n) {
        Totals stats;
        vector<Bits> adj(n);
        generate(adj,0,stats);
        cout<<"n="<<n<<" raw="<<stats.inputs<<" normalized="<<stats.normalized
            <<" linked="<<stats.positive<<" cyclic="<<stats.cyclic
            <<" max_rank="<<stats.max_rank<<" transversals="<<stats.choices
            <<" baseline_sign="<<stats.base_sign<<" opposite_sign="<<stats.other_sign
            <<" four_base_witnesses="<<stats.four_bases<<" singular="<<stats.singular<<" proper_families="<<stats.scopes
            <<" PASS"<<endl;
    }
}
