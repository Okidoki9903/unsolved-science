#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <vector>

using Q=mpq_class;
struct Line {Q m,b;};
struct Vertex {Q x,y;int a,b;};
struct Delta {int at=0, after=0;};
struct Hit {Q slope;int a,b,line=-1;};

class Envelope {
    struct Node {int sum=0,peak=0;};
    int cap=1;
    std::vector<Node> data;
    static Node combine(Node a,Node b) { return {a.sum+b.sum,std::max(a.peak,a.sum+b.peak)}; }
public:
    explicit Envelope(int n) {while(cap<n) cap*=2;data.resize(2*cap);}
    void set(int slot,Delta d) {
        int k=cap+slot;
        data[k]={d.after,std::max(d.at,d.after)};
        for(int p=k/2;p>0;p/=2) data[p]=combine(data[2*p],data[2*p+1]);
    }
    int peak() const {return std::max(0,data[1].peak);}
};

struct Part {
    // Triangle without moving line, or pair of lines for a triangle with it.
    std::array<int,5> vertices{-1,-1,-1,-1,-1};
    int a=-1,b=-1;
};
struct Group {int lo,hi;};

class Search {
    std::vector<Line> lines;
    std::vector<Vertex> points;
    std::vector<Part> parts;
    std::vector<std::vector<int>> depends;
    std::vector<bool> reversed;
    std::vector<int> order,rank;
    std::vector<Delta> deltas;
    std::vector<int> dirty,affected;
    std::vector<int> mark_vertex,mark_part;
    int stamp=0;
    int first=0;
    Envelope tree;

    void dirty_vertex(int u) {
        if(mark_vertex[u]!=stamp) { mark_vertex[u]=stamp;dirty.push_back(u); }
    }
    void add(int u,int at,int after,int sign) {
        if(u<0) throw std::runtime_error("bad event");
        deltas[u].at+=sign*at;
        deltas[u].after+=sign*after;
        dirty_vertex(u);
    }
    int lower(int a,int b) const {
        if(a<0) return b;
        if(b<0) return a;
        return rank[a]>rank[b]?a:b;
    }
    int upper(int a,int b) const {
        if(a<0) return b;
        if(b<0) return a;
        return rank[a]<rank[b]?a:b;
    }
    void contribution(int id,int sign,int parallel=-1) {
        const auto &p=parts[id];
        auto u=p.vertices;
        if(p.a<0) {
            int lo=upper(upper(u[0],u[1]),u[2]);
            int hi=lower(lower(u[0],u[1]),u[2]);
            first+=sign;
            add(lo,0,-1,sign);
            add(hi,1,1,sign);
        } else {
            if(p.a==parallel || p.b==parallel) return;
            if(reversed[p.a]) std::swap(u[1],u[2]);
            if(reversed[p.b]) std::swap(u[3],u[4]);
            int lo=lower(u[1],u[3]),hi=upper(u[2],u[4]);
            if(lo<0) first+=sign;
            else add(lo,1,1,sign);
            if(hi>=0) add(hi,0,-1,sign);
            add(u[0],-1,0,sign);
        }
    }
    void rebuild(int parallel=-1) {
        ++stamp;dirty.clear();
        first=0;
        for(auto &d:deltas) d={};
        for(int i=0;i<static_cast<int>(parts.size());++i) contribution(i,1,parallel);
        for (int i=0;i<static_cast<int>(points.size());++i) tree.set(i,deltas[order[i]]);
    }

    int exact_tied(const std::vector<Group> &groups,int forbid=-1) {
        // A forbidden event is the old line itself when slopes are equal.
        if(forbid>=0) {
            int running=first,best=first,index=0;
            for(int i=0;i<static_cast<int>(order.size());) {
                int end=i;
                if(index<static_cast<int>(groups.size()) && groups[index].lo==i) end=groups[index++].hi;
                Delta combined;
                bool allowed=true;
                for(int k=i;k<=end;++k) {
                    int u=order[k];
                    combined.at+=deltas[u].at;
                    combined.after+=deltas[u].after;
                    if(points[u].a==forbid || points[u].b==forbid) allowed=false;
                }
                if(allowed) best=std::max(best,running+combined.at);
                running+=combined.after;
                best=std::max(best,running);
                i=end+1;
            }
            return best;
        }
        for(auto g:groups) {
            Delta sum;
            for(int i=g.lo;i<=g.hi;++i) {
                const auto d=deltas[order[i]];
                sum.at+=d.at;
                sum.after+=d.after;
            }
            tree.set(g.lo,sum);
            for(int i=g.lo+1;i<=g.hi;++i) tree.set(i,{});
        }
        int answer=first+tree.peak();
        for(auto g:groups) for(int i=g.lo;i<=g.hi;++i) tree.set(i,deltas[order[i]]);
        return answer;
    }

    void reverse_groups(const std::vector<Group>& groups) {
        for(auto g:groups) {
            std::reverse(order.begin()+g.lo,order.begin()+g.hi+1);
            for(int k=g.lo;k<=g.hi;++k) rank[order[k]]=k;
        }
    }

    void transition(const std::vector<Group>& groups) {
        ++stamp; dirty.clear();affected.clear();
        for(auto g:groups) for(int k=g.lo;k<=g.hi;++k) {
            int u=order[k];
            dirty_vertex(u);
            for(int v:depends[u]) if(mark_part[v]!=stamp) {
                mark_part[v]=stamp;
                affected.push_back(v);
            }
        }
        for(int v:affected) contribution(v,-1);
        reverse_groups(groups);
        for(int v:affected) contribution(v,1);
        for(int u:dirty) tree.set(rank[u],deltas[u]);
    }

    // Reconstruct an integer/rational candidate independently of the event tree.
    void output(const Q &slope,bool vertical,int expected) const {
        std::vector<Q> values;
        for (const auto &p:points) {
            Q value;
            if(vertical) value=p.x; else value=p.y-slope*p.x;
            values.push_back(value);
        }
        std::vector<Q> events=values;
        std::sort(events.begin(),events.end());
        events.erase(std::unique(events.begin(),events.end()),events.end());
        int parallel=-1;
        for(int i=0;i<static_cast<int>(lines.size());++i) if(!vertical && lines[i].m==slope) parallel=i;
        std::vector<int> event_id(points.size());
        for(int i=0;i<static_cast<int>(points.size());++i)
            event_id[i]=std::lower_bound(events.begin(),events.end(),values[i])-events.begin();
        std::vector<Delta> d(events.size());
        int running=0;
        for(auto p:parts) {
            auto u=p.vertices;
            if(p.a<0) {
                int a=std::min({event_id[u[0]],event_id[u[1]],event_id[u[2]]});
                int b=std::max({event_id[u[0]],event_id[u[1]],event_id[u[2]]});
                ++running; --d[a].after;++d[b].at;++d[b].after;
            } else {
                if(p.a==parallel || p.b==parallel) continue;
                if(!vertical && slope>lines[p.a].m) std::swap(u[1],u[2]);
                if(!vertical && slope>lines[p.b].m) std::swap(u[3],u[4]);
                int a=-1,b=events.size();
                for(int k:{1,3}) if(u[k]>=0) a=std::max(a,event_id[u[k]]);
                for(int k:{2,4}) if(u[k]>=0) b=std::min(b,event_id[u[k]]);
                if(a<0) ++running;else {++d[a].at;++d[a].after;}
                if(b<static_cast<int>(events.size())) --d[b].after;
                --d[event_id[u[0]]].at;
            }
        }
        Q intercept=events.front()-1;
        int best=running;
        for (int i=0;i<static_cast<int>(events.size());++i) {
            if((parallel<0 || lines[parallel].b!=events[i]) && running+d[i].at>best) {
                best=running+d[i].at;
                intercept=events[i];
            }
            running+=d[i].after;
            if(running>best) {
                best=running;
                if(i+1<static_cast<int>(events.size())) intercept=(events[i]+events[i+1])/2;
                else intercept=events[i]+1;
            }
        }
        if(best!=expected) throw std::runtime_error("slope record disagrees with direct interval evaluation");
        std::cout<<"  candidate count="<<best<<" vertical="<<vertical<<" slope="<<slope<<" intercept="<<intercept<<std::endl;
    }

public:
    explicit Search(std::vector<Line> source):lines(std::move(source)),reversed(lines.size()),
        tree(lines.size()*(lines.size()-1)/2) {
        int n=lines.size();
        std::vector<std::vector<int>> incident(n);
        std::vector<std::vector<int>> rank_x(n,std::vector<int>(n,-1));
        std::vector<std::vector<int>> idx(n,std::vector<int>(n,-1));
        for(int a=0;a<n;++a) for(int b=a+1;b<n;++b) {
            Q x=(lines[b].b-lines[a].b)/(lines[a].m-lines[b].m);
            idx[a][b]=idx[b][a]=points.size();
            incident[a].push_back(points.size());
            incident[b].push_back(points.size());
            points.push_back({x,lines[a].m*x+lines[a].b,a,b});
        }
        int v=points.size();
        order.resize(v);rank.resize(v);deltas.resize(v);depends.resize(v);mark_vertex.resize(v);
        std::iota(order.begin(),order.end(),0);
        std::sort(order.begin(),order.end(),[&](int a,int b){
            if(points[a].x==points[b].x) return points[a].y<points[b].y;
            return points[a].x<points[b].x;
        });
        for(int j=0;j<v;++j) rank[order[j]]=j;
        for(int i=0;i<n;++i) {
            auto &side=incident[i];
            std::sort(side.begin(),side.end(),[&](int a,int b){return rank[a]<rank[b];});
            for(int j=0;j<static_cast<int>(side.size());++j) {
                auto p=points[side[j]];
                rank_x[i][p.a==i?p.b:p.a]=j;
                if(j && points[side[j-1]].x==p.x) throw std::runtime_error("nonsimple fixed geometry");
            }
        }
        for(int i=0;i<n;++i) for(int j=i+1;j<n;++j) {
            int a=rank_x[i][j],b=rank_x[j][i];
            parts.push_back({{idx[i][j],
                a>0?incident[i][a-1]:-1,a+1<n-1?incident[i][a+1]:-1,
                b>0?incident[j][b-1]:-1,b+1<n-1?incident[j][b+1]:-1},i,j});
        }
        for(int i=0;i<n;++i) for(int j=1;j<n-1;++j) {
            int p=incident[i][j-1],q=incident[i][j];
            int a=points[p].a==i?points[p].b:points[p].a;
            int b=points[q].a==i?points[q].b:points[q].a;
            if(i<a && i<b && std::abs(rank_x[a][i]-rank_x[a][b])==1 &&
                            std::abs(rank_x[b][i]-rank_x[b][a])==1) parts.push_back({{p,q,idx[a][b],-1,-1}});
        }
        mark_part.resize(parts.size());
        for(int k=0;k<static_cast<int>(parts.size());++k) for(int i:parts[k].vertices)
            if(i>=0) depends[i].push_back(k);
        rebuild();
    }

    void run(int baseline,int audit) {
        int v=points.size();
        std::vector<Hit> events;
        for(int a=0;a<v;++a) for(int b=a+1;b<v;++b) if(points[a].x!=points[b].x)
            events.push_back({(points[a].y-points[b].y)/(points[a].x-points[b].x),a,b,-1});
        for(int i=0;i<static_cast<int>(lines.size());++i) events.push_back({lines[i].m,-1,-1,i});
        std::sort(events.begin(),events.end(),[](const Hit &a,const Hit&b){return a.slope<b.slope;});
        long long critical=0,groups_total=0;
        int best=-1, above=baseline;
        auto score=[&](int value,const Q &m,bool vertical=false){
            best=std::max(best,value);
            if(value>above) {
                above=value;
                output(m,vertical,value);
            }
        };
        // A vertical candidate uses x as intercept and all slopes in the fixed
        // chart are finite, so its groups are simply equal x coordinates.
        std::vector<Group> vertical_groups;
        for(int i=0;i<v;) {
            int j=i+1;
            while(j<v && points[order[j]].x==points[order[i]].x) ++j;
            if(j>i+1) vertical_groups.push_back({i,j-1});
            i=j;
        }
        int vertical_score=exact_tied(vertical_groups);
        score(vertical_score,0,true);
        score(first+tree.peak(),events.front().slope-1);
        if(audit>0) {
            output(0,true,vertical_score);
            output(events.front().slope-1,false,first+tree.peak());
        }
        std::vector<int> representatives(v,-1),members,lo(v),hi(v),group_mark(v,-1);
        auto root=[&](int t) {
            while(representatives[t]!=t) t=representatives[t];
            return t;
        };
        std::vector<Group> groups;
        for(std::size_t i=0;i<events.size();) {
            std::size_t j=i;
            members.clear();groups.clear();
            int parallel=-1;
            while(j<events.size() && events[j].slope==events[i].slope) {
                auto &hit=events[j++];
                if(hit.line>=0) {
                    parallel=hit.line;
                    continue;
                }
                for(int u:{hit.a,hit.b}) if(group_mark[u]!=critical) {
                    group_mark[u]=critical;
                    representatives[u]=u;
                    members.push_back(u);
                    lo[u]=rank[u];hi[u]=rank[u];
                }
                int a=root(hit.a),b=root(hit.b);
                if(a==b) continue;
                representatives[a]=b;
                lo[b]=std::min(lo[a],lo[b]);hi[b]=std::max(hi[a],hi[b]);
            }
            for(int u:members) if(representatives[u]==u) groups.push_back({lo[u],hi[u]});
            if(parallel>=0) {
                std::sort(groups.begin(),groups.end(),[](Group a,Group b){return a.lo<b.lo;});
                rebuild(parallel);
                int exact=exact_tied(groups,parallel);
                score(exact,events[i].slope);
                if(audit>0 && critical%audit==0) output(events[i].slope,false,exact);
                reverse_groups(groups);
                reversed[parallel]=true;
                rebuild();
            } else {
                int exact=exact_tied(groups);
                score(exact,events[i].slope);
                if(audit>0 && critical%audit==0) output(events[i].slope,false,exact);
                transition(groups);
            }
            int open=first+tree.peak();
            if(open>=above+1 || (audit>0 && critical%audit==0)) {
                Q m;
                if(j<events.size()) m=(events[i].slope+events[j].slope)/2;
                else m=events[i].slope+1;
                score(open,m);
                if(audit>0 && critical%audit==0) output(m,false,open);
            } else best=std::max(best,open);
            groups_total+=groups.size();
            ++critical;
            i=j;
        }
        std::cout<<"  exact best "<<best<<" critical slopes "<<critical<<" coalescing groups "<<groups_total<<std::endl;
    }
};

int main(int argc,char **argv) {
    if(argc!=5 && argc!=6) { std::cerr<<"usage: full_replacement SLOPE_INTERCEPT_FILE BASELINE FIRST_ROW LAST_ROW [AUDIT_MODULUS]\n";return 2; }
    std::ifstream in(argv[1]);
    std::vector<Line> lines;
    std::string m,b;
    while(in>>m>>b) {Q a(m),c(b);a.canonicalize();c.canonicalize();lines.push_back({a,c});}
    int baseline=std::stoi(argv[2]);
    int audit=argc==6?std::stoi(argv[5]):0;
    for(int row=std::stoi(argv[3]);row<std::stoi(argv[4]);++row) {
        auto fixed=lines;
        fixed.erase(fixed.begin()+row);
        std::cout<<"row "<<row<<std::endl;
        Search search(fixed);
        search.run(baseline,audit);
    }
}
