// Rank and support tests on the normalized EW data of orders 7,8,9.
// Use cross.py to expand the certificates first. The 417 rigidity inputs
// use the selected line as row zero. Raw files may have a different order.
// g++ -O3 -std=c++17 rank_all.cpp -o rank_all
// ./rank_all d file  (one expanded file of all inputs with d coordinates)
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <set>
#include <vector>
#include <string>
using namespace std;
using Mask=__uint128_t;
constexpr Mask bit(int i){return Mask(1)<<i;}
int first(Mask m){
    if(!m) throw runtime_error("empty bit mask");
    auto b=uint64_t(m);
    return b?__builtin_ctzll(b):64+__builtin_ctzll(uint64_t(m>>64));
}
int sizeOf(Mask m){return __builtin_popcountll(uint64_t(m))+__builtin_popcountll(uint64_t(m>>64));}
void check(bool ok){if(!ok)throw runtime_error("invalid input or rank invariant");}
// Only triangles among the selected vertices, once in increasing order.
long long triangles_on(Mask selected,const Mask *adj){
    long long t=0;
    for(Mask a=selected;a;a&=a-1){
        Mask rest=(a&(a-1))&adj[first(a)];
        for(Mask b=rest;b;b&=b-1)t+=sizeOf((b&(b-1)) & adj[first(b)]);
    }
    return t;
}
void test_triangles(){
    Mask adj[81]{};
    const Mask clique=bit(0)|bit(38)|bit(64)|bit(80);
    for(Mask a=clique;a;a&=a-1)adj[first(a)]=clique&~bit(first(a));
    check(triangles_on(clique|bit(10),adj)==4);
    check(triangles_on(clique&~bit(64),adj)==1);
    adj[38]&=~bit(80);
    adj[80]&=~bit(38);
    check(triangles_on(clique,adj)==2);
    check(triangles_on(clique&~bit(64),adj)==0);
}
constexpr int P=10000019;
int mul(int a,int b){return int(int64_t(a)*b%P);}
int inv(int a){
    int v=1;
    for(int q=P-2;q;q>>=1,a=mul(a,a))if(q&1)v=mul(a,v);
    return v;
}

struct Net {
    int n,d,N,R;
    Mask lines[45]{},avoid[81]{},nearby[81]{},friends[81][81]{};
    uint64_t inc[81]{};
    int labels[81][5]{};
    Net(int n,int d,istream& in): n(n),d(d),N(n*n),R(n*d){
        check((n==7 && d==4) || (n==8 && (d==4 || d==5)) || (n==9 && d==5));
        for(int i=0;i<N;i++){labels[i][0]=i/n;labels[i][1]=n+i%n;}
        for(int k=2;k<d;k++)for(int i=0;i<n;i++){
            string w;check(bool(in>>w) && int(w.size())==n);
            for(int j=0;j<n;j++){
                int a=w[j]-'a';check(0<=a&&a<n);
                labels[i*n+j][k]=k*n+a;
            }
        }
        for(int i=0;i<N;i++)for(int k=0;k<d;k++){
            int h=labels[i][k];lines[h]|=bit(i);inc[i]|=uint64_t(1)<<h;
        }
        for(int h=0;h<R;h++)check(sizeOf(lines[h])==n);
        for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(i!=j){
            int t=__builtin_popcountll(inc[i]&inc[j]);check(t<=1);
            if(!t)avoid[i]|=bit(j);
        }
    }

    // Full binary column rank is already a certificate. In all other
    // cases use the exact large-prime test, including the free columns.
    pair<int,Mask> kernel(Mask b)const{
        int places[20],m=0;
        uint64_t span[45]={};
        bool full=true;
        check(sizeOf(b)==(n-d)*(n-d+1));
        for(Mask q=b;q;q&=q-1){
            int x=first(q);
            places[m++]=x;
            if(!full)continue;
            uint64_t v=inc[x];
            while(v){
                int j=__builtin_ctzll(v);
                if(!span[j]){span[j]=v;break;}
                v^=span[j];
            }
            if(!v)full=false;
        }
        if(full)return {0,0};
        int A[45][20]={};
        for(int j=0;j<m;j++)for(int k=0;k<d;k++)A[labels[places[j]][k]][j]=1;
        int piv[20],rank=0;
        Mask support=0;
        for(int j=0;j<m;j++){
            int i=rank;while(i<R&&!A[i][j])++i;
            if(i==R){support|=bit(places[j]);continue;}
            if(i!=rank)swap(A[rank],A[i]);
            int u=inv(A[rank][j]);
            // Eliminate in every other row, preserving earlier free columns.
            for(int k=0;k<m;k++)A[rank][k]=mul(A[rank][k],u);
            for(int l=0;l<R;l++)if(l!=rank&&A[l][j]){
                int t=A[l][j];
                for(int k=0;k<m;k++){
                    int v=A[l][k]-mul(t,A[rank][k]);
                    A[l][k]=v<0?v+P:v;
                }
            }
            piv[rank++]=j;
        }
        for(int i=0;i<rank;i++)for(int j=0;j<m;j++)
            if(piv[i]!=j&&A[i][j]){support|=bit(places[piv[i]]);break;}
        // Any nonzero kernel vector has at least d coordinates of
        // each sign, by the zero line sums of a real component.
        check(!support || sizeOf(support)>=2*d);
        return {m-rank,support};
    }
    // An alternative invariant. Attach to each point the profiles of
    // all its partners on each line through it, using only lines in
    // that parallel class. Aggregate the labels by points and by lines.
    string signature() const {
        auto join = [](vector<string> &v) {
            sort(v.begin(),v.end());
            string r; for (const string& a:v) r+=a;
            return r;
        };
        vector<string> byPoint[81], groups;
        for(int k=0;k<d;k++){
            vector<string> group;
            for(int j=0;j<n;j++){
                Mask line=lines[k*n+j];
                vector<string> entries;
                for(Mask a=line;a;a&=a-1){
                    int x=first(a);
                    vector<string> partners;
                    for(Mask b=line^bit(x);b;b&=b-1){
                        int y=first(b);
                        Mask common=avoid[x]&avoid[y];
                        string counts(n+1,0);
                        for(int h=0;h<n;h++)
                            ++counts[sizeOf(common&lines[k*n+h])];
                        partners.push_back(counts);
                    }
                    string label=join(partners);
                    byPoint[x].push_back(label);
                    entries.push_back(label);
                }
                group.push_back(join(entries));
            }
            groups.push_back(join(group));
        }
        vector<string> points;
        for(int i=0;i<N;i++)points.push_back(join(byPoint[i]));
        return join(points)+join(groups);
    }

    // Decide extension by a classical coordinate. A candidate is a
    // transversal. Sort into classes by the point in column 0.
    bool extendible() const {
        vector<vector<Mask>> by(n);
        auto grow=[&](auto&& self,int row,uint64_t used,Mask chosen)->void{
            if(row==n){
                int y=first(chosen&lines[n])/n;
                by.at(y).push_back(chosen);
                return;
            }
            for(int j=0;j<n;j++){
                int x=row*n+j;
                if((inc[x]&used)==0)self(self,row+1,used|inc[x],chosen|bit(x));
            }
        };
        grow(grow,0,0,0);
        sort(by.begin(),by.end(),[](auto const& a,auto const& b){return a.size()<b.size();});
        auto fit=[&](auto&& self,int i,Mask used)->bool{
            if(i==n)return used==bit(N)-1;
            for(Mask t:by[i])if(!(t&used) && self(self,i+1,t|used))return true;
            return false;
        };
        return fit(fit,0,0);
    }

    // Order eight only. Generate transversals by columns, with a mask
    // of labels already seen. Each class is named by its point in row 0.
    map<int,int> partitions() const {
        check(n==8 && d==4);
        array<vector<Mask>,8> candidates;
        auto generate=[&](auto&& self,int column,uint64_t used,Mask chosen)->void{
            if(column==n){
                check(sizeOf(chosen&lines[0])==1);
                candidates.at(first(chosen&lines[0])).push_back(chosen);
                return;
            }
            for(int r=0;r<n;r++){
                int x=r*n+column;
                if(!(inc[x]&used))self(self,column+1,used|inc[x],chosen|bit(x));
            }
        };
        generate(generate,0,0,0);
        map<int,int> profile;
        int all[5]={};
        Mask tr[8]={};
        auto count=[&](){
            // Every component on two classes is 4-regular and bipartite.
            // Thus disconnectedness means exactly two distinct neighbor
            // sets, each occurring four times on the first class.
            unsigned graph[8]={};
            for(int i=0;i<8;i++)for(int j=i+1;j<8;j++){
                Mask h=tr[j]&~avoid[first(tr[i])];
                check(sizeOf(h)==4);
                bool split=true;
                for(Mask s=tr[i];s;s&=s-1){
                    Mask k=tr[j]&~avoid[first(s)];
                    check(sizeOf(k)==4);
                    if(k!=h && (k&h)) split=false;
                }
                if(split){graph[i]|=1u<<j;graph[j]|=1u<<i;}
            }
            // Count all matchings by the covered set of vertices.
            int ways[256]={1}, best=0;
            for(unsigned s=1;s<256;s++){
                int i=__builtin_ctz(s);
                unsigned other=s^(1u<<i);
                for(unsigned q=other&graph[i];q;q&=q-1)
                    ways[s]+=ways[other^(q&-q)];
                if(ways[s]){
                    int k=__builtin_popcount(s)/2;
                    all[k]+=ways[s];
                    best=max(best,k);
                }
            }
            ++profile[best];
        };
        auto cover=[&](auto&& self,int label,Mask used)->void{
            if(label==8){count();return;}
            for(Mask m:candidates.at(label))if(!(m&used)){
                tr[label]=m;
                self(self,label+1,used|m);
            }
        };
        cover(cover,0,0);
        // Independently swapping one component on each of k disjoint
        // pairs acts freely on partitions with a marked k-matching.
        for(int k=1;k<=4;k++)check(all[k]%(1<<k)==0);
        return profile;
    }

    int solve(map<int,int>& hist,long long& triangles){
        for(int h=0;h<R;h++){
            for(Mask a=lines[h];a;a&=a-1)for(Mask b=a&(a-1);b;b&=b-1){
                int x=first(a),y=first(b);
                auto [nullity,support]=kernel(avoid[x]&avoid[y]);
                // For the 417 rigidity inputs, the first row in the
                // normalized certificate must work over Q in every case.
                if (h == 0 && !(n == 8 && d == 4)) check(nullity == 0);
                ++hist[nullity];
                for(Mask q=support;q;q&=q-1){
                    int z=first(q);
                    friends[z][x]|=bit(y);
                    friends[z][y]|=bit(x);
                }
            }
        }
        for(int z=0;z<N;z++)nearby[z]=avoid[z];
        bool changed;
        do{
            changed=false;
            for(int z=0;z<N;z++)for(Mask q=nearby[z];q;q&=q-1){
                int x=first(q);
                Mask eligible=friends[z][x]&nearby[z];
                for(int k=0;k<d;k++)if(!(eligible&lines[labels[x][k]])){
                    nearby[z]&=~bit(x);
                    nearby[x]&=~bit(z);
                    changed=true;
                    break;
                }
            }
        }while(changed);
        int e=0;
        for(int z=0;z<N;z++){
            e+=sizeOf(nearby[z]);
            for(int h=0;h<R;h++)triangles+=triangles_on(lines[h]&nearby[z],friends[z]);
        }
        check(!(e%2));
        return e/2;
    }
};
void run(const string& filename,int d){
    ifstream in(filename);
    int n,m,count;
    check(bool(in>>n>>m>>count));
    string comment;getline(in,comment);
    check(d == 4 || d == 5);
    check(n==m&&count>0&&count%(d-2)==0);
    map<int,int> h,edges;
    set<string> codes;
    long long triangles=0;
    for(int j=1;j<=count/(d-2);j++){
        Net a(n,d,in);
        check(codes.insert(a.signature()).second);
        int e=a.solve(h,triangles);
        cout<<"record "<<j<<" "<<e;
        if(n==8 && d==4){
            for(auto [k,v]:a.partitions())cout<<" "<<k<<" "<<v;
        } else {
            cout<<" "<<a.extendible();
        }
        cout<<'\n';
        ++edges[e];
    }
    string extra;check(!(in>>extra));
    cout<<codes.size()<<" distinct alternative invariants\n";
    cout<<filename<<" inputs "<<count/(d-2)<<" nullities";
    for(auto [r,c]:h)cout<<' '<<r<<'='<<c;
    cout<<" edges";
    for(auto [e,c]:edges)cout<<' '<<e<<'='<<c;
    cout<<" triangles "<<triangles<<'\n';
}
int main(int argc,char** argv) try {
    check(argc==3);
    test_triangles();
    for(int i=2;i*i<=P;i++)check(P%i!=0);
    check(9765625<P); // Hadamard, (sqrt(5))^20
    run(argv[2],stoi(argv[1]));
    return 0;
} catch(const exception& e){
    cerr<<e.what()<<'\n';
    return 2;
}
