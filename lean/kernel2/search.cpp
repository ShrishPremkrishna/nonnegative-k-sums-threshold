// search.cpp: the search of box.py in exact 128-bit integers, with the arithmetic of the Lean checker (Search.lean, Tie.lean): the intervals of revealed
// weights are normalised in ties too, the interval of the sum of squares is halved at its middle, and means are formed in the order of the checker (last weight outside).
// usage: search TABLE TREE key=value ...   (called by box.py CPP=1; TABLE is written by it, TREE is read back by tree.py)
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <vector>
#include <string>
#include <map>
#include <set>
#include <algorithm>
#include <chrono>
#include <numeric>
using namespace std;
typedef long long ll; typedef __int128 LL; typedef unsigned __int128 UL;
const ll S=1LL<<40, VS=1<<16;
ll P[2],Q[2],T,L1,S1n,S1d,G,I0,NZ,H,TM,jr; vector<ll> h; vector<vector<int>> W;
ll TB=2000,MAXN=1000000,TBR=20000,YB=8,TR=3; int KM=5,GEN=1,KT=8,TLEV=1,THREE=0; double PROG=10000;
chrono::steady_clock::time_point t00;
string out; 
void put(ll x){ out+=to_string(x); out+=' '; }
void pc(char c){ out+=c; out+=' '; }
ll isq(LL n){ if(n<=0) return 0; ll r=(ll)sqrtl((long double)n); while((LL)r*r>n) r--; while((LL)(r+1)*(r+1)<=n) r++; return r; }
int blen(UL v){ int b=0; while(v){b++; v>>=1;} return b; }
struct Rec{ ll m; int e; bool none; };           // the number m*2^e
Rec rec(ll t,bool up){ LL n=(LL)S*S; LL v=up? (n+t-1)/t : n/t; int e=max(0,blen(v)-16); ll m=(ll)(v>>e); if(up&&(((LL)m)<<e)!=v) m++; return {m,e,false}; }
struct Par{ int j; Rec r2,r1; };
ll rval(const Rec&r){ return r.none?0:(ll)((LL)r.m<<r.e); }
string s128(LL v){ if(v==0) return "0"; string s; while(v){ s+=char('0'+(int)(v%10)); v/=10;} reverse(s.begin(),s.end()); return s; }
inline int look(const int*row,const Par&p,LL x){  // x = offset, scale 2^80
  if(x>=0){ int sh=120-p.r2.e; LL i=(x*(p.r2.m*G))>>sh; return row[i>NZ-1-I0?NZ-1:I0+(ll)i]; }
  if(p.r1.none) return 0;
  int sh=120-p.r1.e; LL y=(-x)*(p.r1.m*G); LL d=-((-y)>>sh); return d<=I0? row[I0-(ll)d]:0;
}
inline ll mixi(ll u,ll v){ return u<=v? (u*Q[0]+v*P[0])>>40 : (u*Q[1]+v*P[1])>>40; }
Par leafpar(ll T1,ll T2,ll c){
  LL c2=min((LL)c*c,(LL)T2*S); Par p; 
  if(c2==0) p.j=H-1; else { int lo=0,hi=H-1; UL R=(UL)T1*S*S; while(lo<hi){ int m=(lo+hi+1)/2; if((UL)c2*(UL)((LL)S+(LL)h[m]*h[m])<=R) lo=m; else hi=m-1; } p.j=lo; }
  LL a=(LL)T2*S; ll th=isq(a); th+=(LL)th*th<a; ll tl=isq((LL)T1*S);
  p.r2=rec(max(th,1LL),false); if(tl) p.r1=rec(tl,true); else p.r1={0,0,true}; return p;
}
struct Wt{ int s; ll lo,hi; };
struct Res{ ll m; int si; Par p; };   // si=-9: not closed
const int NO=-9;
ll foldo(const ll*f,const vector<int>&ord,int si){ static ll g[1024]; int k=ord.size(),n=1<<k; for(int x=0;x<n;x++){ int m=0; for(int i=0;i<k;i++) if(x>>i&1) m|=1<<ord[i]; g[x]=f[m]; }
  for(int i=0,c=n;i<k;i++){ c/=2; if(ord[i]==si) for(int m=0;m<c;m++) g[m]=g[2*m+1]; else for(int m=0;m<c;m++) g[m]=mixi(g[2*m],g[2*m+1]); } return g[0]; }
Res good(const vector<Wt>&w,ll T1,ll T2,ll c){
  int k=w.size(); Par p=leafpar(T1,T2,c); const int*row=W[p.j].data(); static ll f[1024],g[1024]; int n=1<<k;
  // bit i of the index belongs to w[i]; the last weight is the outermost mean
  for(int x=0;x<n;x++){ ll A=0,Sg=0; for(int i=0;i<k;i++){ bool b=x>>i&1; ll v=b? (w[i].s?w[i].lo:-w[i].hi):(w[i].s?w[i].hi:-w[i].lo); if(b) A+=v; Sg+=v; }
    ll u=look(row,p,(LL)A*S-(LL)P[0]*Sg); f[x]=min(u,(ll)look(row,p,(LL)A*S-(LL)P[1]*Sg)); }
  auto fo=[&](int si){ memcpy(g,f,n*sizeof(ll)); int c=n; for(int i=0;i<k;i++){ c/=2; if(i==si) for(int m=0;m<c;m++) g[m]=g[2*m+1]; else for(int m=0;m<c;m++) g[m]=mixi(g[2*m],g[2*m+1]); } return g[0]; };
  ll m=fo(-1); if(m>T) return {m,0,p};
  if(k==2&&w[0].s!=w[1].s){ LL X=0; for(auto&a:w) X+=(LL)(a.s?Q[1]:P[0])*a.lo; if(((LL)(ll)((LL)P[0]*Q[1]>>40)*look(row,p,X)+(LL)P[0]*W[0][I0])>>40>T) return {m,-1,p}; }
  // three rule (THREE=1, p <= 1/3): head a, b, c > 0: the outcomes with one success give together at least 2 p q^2 W(0,0)
  if(THREE&&k==3&&w[0].s&&w[1].s&&w[2].s){ ll p1=P[0],q2=Q[1]; ll ppp=(ll)((((LL)p1*p1)>>40)*p1>>40),ppq=(ll)((((LL)p1*p1)>>40)*q2>>40),pqq=(ll)((((LL)p1*q2)>>40)*q2>>40);
    LL v=(LL)ppp*f[7]+(LL)ppq*(f[3]+f[5]+f[6])+(LL)2*pqq*W[0][I0]; if((ll)(v>>40)>T) return {(ll)(v>>40),-2,p}; }
  if(L1>0) for(int i=0;i<k;i++) if(w[i].s&&fo(i)>=VS-L1) return {m,i+1,p};
  return {m,NO,p};
}
// ---- ties
struct Fr{ ll n,d; Fr(ll a=0,ll b=1){ ll g=std::gcd(a<0?-a:a,b<0?-b:b); if(!g) g=1; if(b<0) g=-g; n=a/g; d=b/g; } bool z()const{return n==0;} };
Fr operator*(Fr a,Fr b){return Fr(a.n*b.n,a.d*b.d);} Fr operator/(Fr a,Fr b){return Fr(a.n*b.d,a.d*b.n);} Fr operator-(Fr a,Fr b){return Fr(a.n*b.d-b.n*a.d,a.d*b.d);}
typedef vector<Fr> VF; typedef vector<VF> MF;
LL fdiv(LL a,LL b){ LL q=a/b; return q-(a%b!=0&&(a<0)); } LL cdiv(LL a,LL b){ return -fdiv(-a,b); }
struct Prob{ int k,d,k0,dr=0,od=0; vector<int> sg,st,ord; MF u;   // dr: how many of the d variables (the last ones) are revealed weights; ord: bits from the innermost mean out; u: the variables in the od outer ones
  MF g; VF sig; vector<ll> v0; vector<ll> cl[2],ch[2];
  void init(){ for(int e=0;e<2;e++){ cl[e].clear(); ch[e].clear(); for(auto&gi:g) for(int j=0;j<d;j++){ LL n=(LL)gi[j].n*sig[j].d*S-(LL)P[e]*sig[j].n*gi[j].d,D=(LL)gi[j].d*sig[j].d; cl[e].push_back((ll)fdiv(n,D)); ch[e].push_back((ll)cdiv(n,D)); } } } };
struct Bx{ vector<ll> lo,hi; ll T1,T2,w; };
struct TV{ vector<ll> v; vector<pair<ll,ll>> xr; Par p; };
void tvalues(const Prob&K,const Bx&B,TV&o){
  ll w=min(B.w,isq((LL)B.T2*S)+1); o.p=leafpar(B.T1,B.T2,w); const int*row=W[o.p.j].data(); o.v=K.v0; o.xr.resize(K.st.size());
  for(size_t i=0;i<K.st.size();i++){ ll L=0,U=0; for(int e=0;e<2;e++){ LL a=0,b=0; for(int j=0;j<K.d;j++){ LL c=K.cl[e][i*K.d+j],C=K.ch[e][i*K.d+j],x[4]={c*B.lo[j],c*B.hi[j],C*B.lo[j],C*B.hi[j]}; a+=*min_element(x,x+4); b+=*max_element(x,x+4);} 
      ll a_=(ll)(a>>40),b_=(ll)(-((-b)>>40)); if(e==0){L=a_;U=b_;} else {L=min(L,a_);U=max(U,b_);} }
    o.xr[i]={L,U}; o.v[K.st[i]]=look(row,o.p,(LL)L*S); }
}
ll tgood(const Prob&K,const vector<ll>&v,int&why){ ll a=foldo(v.data(),K.ord,-1); why=NO; if(a>T){ why=0; return a; }
  if(L1>0) for(int i=0;i<K.k0;i++) if(K.sg[i]>0&&foldo(v.data(),K.ord,i)>=VS-L1){ why=i+1; return a; }
  return a; }
int express(const MF&R,MF&co,vector<int>&piv){ piv.clear(); int n=R.size(),m=R[0].size(); MF A(m,VF(n)); for(int j=0;j<m;j++) for(int i=0;i<n;i++) A[j][i]=R[i][j]; int r=0;
  for(int c=0;c<n&&r<m;c++){ int s=r; while(s<m&&A[s][c].z()) s++; if(s==m) continue; swap(A[s],A[r]); Fr f=A[r][c]; for(auto&x:A[r]) x=x/f;
    for(int o=0;o<m;o++) if(o!=r&&!A[o][c].z()){ Fr g=A[o][c]; for(int i=0;i<n;i++) A[o][i]=A[o][i]-g*A[r][i]; } piv.push_back(c); r++; }
  co.assign(n,VF(r)); for(int i=0;i<n;i++) for(int b=0;b<r;b++) co[i][b]=A[b][i]; return r; }
bool relax(const Prob&K,const vector<int>&idx,const vector<ll>&v,Prob&R,bool root){ int n=idx.size(); if(n<2) return false; bool s0=true; for(auto&x:K.sig) s0&=x.z();
  // the new variables are forms in the old ones, without p: so sigma has to be expressed as well
  MF B,c; vector<int> piv; if(!s0) B.push_back(K.sig); for(int i:idx) B.push_back(K.g[i]);
  int r=express(B,c,piv); if(r>=n||r>7||r==0||(!root&&(r>=K.d||r>TR))) return false;
  R.k=K.k; R.d=r; R.k0=K.k0; R.dr=0; R.od=K.d; R.sg=K.sg; R.ord=K.ord; R.st.clear(); R.v0=v; for(int i:idx){ R.st.push_back(K.st[i]); R.v0[K.st[i]]=0; }
  // u as the checker reads it: first the signed weights, then the variables of the outer problem
  R.u.clear(); for(int b:piv){ VF x; for(int i=0;i<K.dr;i++) x.push_back(Fr(K.sg[K.k-K.dr+i])*B[b][K.d-K.dr+i]); for(int i=0;i<K.d-K.dr;i++) x.push_back(B[b][i]); R.u.push_back(x); }
  if(s0){ R.sig=VF(r); R.g=c; } else { R.sig=c[0]; R.g=MF(c.begin()+1,c.end()); } R.init(); return true; }
Prob treveal(const Prob&K,int s){ Prob R; int h=1<<K.k; R.k=K.k+1; R.d=K.d+1; R.dr=K.dr+1; R.od=K.od; R.ord=K.ord; R.ord.insert(R.ord.begin()+K.dr,K.k); R.k0=K.k0; R.sg=K.sg; R.sg.push_back(s); for(int e=0;e<2;e++) for(size_t i=0;i<K.st.size();i++){ R.st.push_back(K.st[i]|(e?h:0)); VF g=K.g[i]; g.push_back(Fr(e?s:0)); R.g.push_back(g); }
  R.sig=K.sig; R.sig.push_back(Fr(s)); R.v0=K.v0; R.v0.insert(R.v0.end(),K.v0.begin(),K.v0.end()); R.init(); return R; }
struct Budget{}; struct Stop{}; double TMAX=0; double secs(); ll bud; struct { ll tries=0,ok=0,tnodes=0,tleaves=0,tlook=0,fail=0,maxok=0,maxk=0; double tt=0; } ts;
void putpar(const Par&p){ put(p.j); out+=s128((LL)p.r2.m<<p.r2.e)+" "; out+=(p.r1.none?string("0"):s128((LL)p.r1.m<<p.r1.e))+" "; }
bool allreal(const Prob&K,int lev); void putprob(const vector<int>&idx,const Prob&K,const Prob&R);
ll nestok=0,nesttry=0; map<string,ll> nshapes; string shape(const Prob&R){ string s; for(int x:R.sg) s+=x>0?'+':'-'; return s+"/"+to_string(R.st.size())+"/d"+to_string(R.d); }
bool tsolve(const Prob&K,Bx B,int lev){
  ts.tnodes++; bud-=1+(ll)K.st.size()*K.d/32; if(bud<0) throw Budget(); if(TMAX>0&&(ts.tnodes&63)==0&&secs()>TMAX) throw Stop(); int d=K.d;
  { ll x=S; for(int j=d-K.dr;j<d;j++) B.hi[j]=x=min(x,B.hi[j]); ll y=0; for(int j=d-1;j>=d-K.dr;j--) B.lo[j]=y=max(y,B.lo[j]); B.w=min(B.w,x); for(int j=d-K.dr;j<d;j++) if(B.lo[j]>B.hi[j]){ pc('E'); return true; } }
  LL a2=(LL)B.T2*S; ll th=isq(a2); th+=(LL)th*th<a2; ll tl=isq((LL)B.T1*S); B.w=min(B.w,th);
  TV o; int why; tvalues(K,B,o); ll a=tgood(K,o.v,why); if(why!=NO){ ts.tleaves++; ts.tlook+=K.st.size(); pc('L'); put(why); putpar(o.p); return true; }
  { ll wd=0; for(int j=0;j<d;j++) wd=max(wd,B.hi[j]-B.lo[j]); if(B.T1==0&&lev<TLEV&&wd<S/10){ vector<int> idx; for(size_t i=0;i<K.st.size();i++) if(o.xr[i].first<S>>20&&o.xr[i].second>-(S>>20)) idx.push_back(i); Prob R; if(relax(K,idx,o.v,R,false)){
      nesttry++; ll full=bud,b0=min(bud,TB); bud=b0; size_t pos=out.size(); putprob(idx,K,R); bool ok=false; try{ ok=allreal(R,lev+1); }catch(Budget&){ } bud=full-(b0-max(bud,0LL)); if(ok){ nestok++; nshapes[shape(R)]++; return true; } out.resize(pos); } } }
  Bx M=B; for(int j=0;j<d;j++) M.lo[j]=M.hi[j]=(B.lo[j]+B.hi[j])>>1; ll Tm=(B.T1+B.T2)/2; M.T1=M.T2=Tm; tvalues(K,M,o); tgood(K,o.v,why); bool pt=why!=NO;
  int best=-1; double gb=-1; ll mn=S/8192;
  for(int j=0;j<=d;j++){ ll wj=j<d?B.hi[j]-B.lo[j]:th-tl; if(wj<mn||(j==d&&(Tm<=B.T1||Tm>=B.T2))) continue; Bx C=B; if(j<d) C.lo[j]=C.hi[j]=M.lo[j]; else C.T1=C.T2=Tm;
    tvalues(K,C,o); int ok; ll aa=tgood(K,o.v,ok); double g=(double)(aa-a)/VS+(ok!=NO?.05:0)+.02*min(1.0,(double)wj/S); if(g>gb){gb=g;best=j;} }
  if((!pt||best<0)&&K.k<KT&&d<9){ ll w=B.w,w2=w-w/4; pc('R'); put(w); put(w2);
    for(int s:{1,-1}){ ll Tb=B.T2-(ll)((LL)w2*w2>>40); if(Tb<0){ pc('E'); continue; } ll Ta=max(0LL,B.T1-(ll)((LL)w*w>>40)-1); Bx C=B; C.lo.push_back(w2); C.hi.push_back(w); C.T1=Ta; C.T2=Tb; C.w=w; if(!tsolve(treveal(K,s),C,lev)) return false; }
    if(w2<(th>>10)) return false; Bx C=B; C.w=w2; return tsolve(K,C,lev); }
  if(best<0) return false; pc('H'); put(best);
  for(int hh=0;hh<2;hh++){ Bx C=B; if(best<d) (hh?C.lo:C.hi)[best]=M.lo[best]; else (hh?C.T1:C.T2)=Tm; if(!tsolve(K,C,lev)) return false; }
  return true; }
bool allreal(const Prob&K,int lev){ vector<ll> u=K.v0; for(int m:K.st) u[m]=W[0][I0]; int why; tgood(K,u,why); if(why==NO) return false; ll Y=YB*S; Bx B{vector<ll>(K.d,-Y),vector<ll>(K.d,Y),S,S,S}; if(!tsolve(K,B,lev)) return false;
  for(int b=0;b<K.d;b++) for(int s:{-1,1}){ Bx C{vector<ll>(K.d,-S),vector<ll>(K.d,S),0,S/(YB*YB),S/YB}; C.lo[b]=C.hi[b]=s*S; if(!tsolve(K,C,lev)) return false; } return true; }
void putprob(const vector<int>&,const Prob&,const Prob&R){ pc('T'); put(R.k); put(R.d); for(int x:R.sg) put(x); put(R.st.size()); for(int x:R.st) put(x); for(auto&g:R.g) for(auto&x:g){ put(x.n); put(x.d);} for(auto&x:R.sig){ put(x.n); put(x.d);} put(R.od); for(auto&g:R.u) for(auto&x:g) put(x.n); for(ll x:R.v0) put(x); }
double secs(){ return chrono::duration<double>(chrono::steady_clock::now()-t00).count(); }
map<string,ll> shapes; ll tieTryNodes=0;
bool roottie(const vector<Wt>&w,ll T1,ll T2,ll c){ int k=w.size(); Prob K; K.k=K.d=K.k0=K.dr=k; for(int i=0;i<k;i++) K.ord.push_back(i); for(auto&x:w) K.sg.push_back(x.s?1:-1); for(int m=0;m<1<<k;m++){ K.st.push_back(m); VF g; for(int i=0;i<k;i++) g.push_back(Fr(m>>i&1?K.sg[i]:0)); K.g.push_back(g);} for(int x:K.sg) K.sig.push_back(Fr(x)); K.v0.assign(1<<k,0); K.init();
  Bx B; for(auto&x:w){ B.lo.push_back(x.lo); B.hi.push_back(x.hi);} B.T1=T1;B.T2=T2;B.w=c; TV o; tvalues(K,B,o); ll wd=0; for(int j=0;j<k;j++) wd=max(wd,B.hi[j]-B.lo[j]); ll nat=2*wd+4*(isq((LL)T2*S)+1); int last=-1;
  for(int q=0;q<4;q++){ ll kap=q==0?S>>20:q==1?nat:q==2?max(nat,S/32):max(nat,S/10); vector<int> idx; for(size_t i=0;i<K.st.size();i++) if(o.xr[i].first<kap&&o.xr[i].second>-kap) idx.push_back(i); if((int)idx.size()==last) continue; last=idx.size(); Prob R; if(!relax(K,idx,o.v,R,true)) continue;
    ts.tries++; bud=TBR; size_t pos=out.size(); putprob(idx,K,R);
    bool ok=false; ll t0=ts.tnodes; double c0=secs(); try{ ok=allreal(R,1);}catch(Budget&){} ts.tt+=secs()-c0; if(ok){ ts.ok++; ts.maxok=max(ts.maxok,ts.tnodes-t0); shapes[shape(R)]++; return true; } ts.fail++; tieTryNodes+=ts.tnodes-t0; out.resize(pos); }
  return false; }
struct { ll tie=0,nodes=0,leaves=0,open=0,triple=0,empty=0,rev=0,pair=0,star=0,look=0; int kmax=0; } st;
double done=0; ll three=0; vector<string> opens; ll wst[8]; int MAXO=1000000000;
void stat(const char*w){ printf("%s nodes %lld leaves %lld open %lld ties %lld triple %lld empty %lld rev %lld star %lld pair %lld kmax %d look %lld | tie tries %lld ok %lld tnodes %lld (failed %lld, largest ok %lld, %.1fs) | done %.6f %.1fs\n",w,st.nodes,st.leaves,st.open,st.tie,st.triple,st.empty,st.rev,st.star,st.pair,st.kmax,st.look,ts.tries,ts.ok,ts.tnodes,tieTryNodes,ts.maxok,ts.tt,done,secs()); fflush(stdout); }
string show(const vector<Wt>&w,ll T1,ll T2,ll c,ll m){ char b[200]; string s; for(auto&x:w){ snprintf(b,200,"%c[%.6f,%.6f] ",x.s?'+':'-',(double)x.lo/S,(double)x.hi/S); s+=b;} snprintf(b,200,"tau2 [%.6f,%.6f] c %.6f value %.5f target %.5f",(double)T1/S,(double)T2/S,(double)c/S,(double)m/VS,(double)T/VS); return s+b; }
double TQ=1,tlast=0,MW=1./1024;
void solve(vector<Wt> w,ll T1,ll T2,ll c,double vol,double fa=1e30){   // fa: size of the node of the last failed tie try above; try again only below TQ*fa
  if(++st.nodes>MAXN||(TMAX>0&&(st.nodes&63)==0&&secs()>TMAX)) throw Stop(); if(PROG>0&&st.nodes%(ll)PROG==0){ stat("..."); }
  if((st.nodes&255)==0&&secs()-tlast>10){ tlast=secs(); stat("..."); printf("  at %s\n",show(w,T1,T2,c,0).c_str()); }
  ll x=S; for(auto&a:w) a.hi=x=min(x,a.hi); ll y=0; for(int i=w.size()-1;i>=0;i--) w[i].lo=y=max(y,w[i].lo); c=min(c,x);
  for(auto&a:w) if(a.lo>a.hi){ st.empty++; pc('e'); done+=vol; return; }
  Res r=good(w,T1,T2,c); if(r.si!=NO){ st.leaves++; st.look+=1<<(w.size()-(r.si>0)); st.pair+=r.si==-1; three+=r.si==-2; st.star+=r.si>0; st.kmax=max(st.kmax,(int)w.size()); pc('l'); put(r.si); putpar(r.p); done+=vol; return; }
  if(S1n>0){ int n=0; ll Hs=0; LL o=(LL)T2*S; for(auto&a:w){ if(!a.s&&n<3){ n++; Hs+=a.lo; } else o+=(LL)a.hi*a.hi; } if(n==3&&o*65536<=(LL)Hs*Hs*(S1n*65536/S1d)){ st.triple++; pc('t'); done+=vol; return; } }
  if(GEN){ ll thi=isq((LL)T2*S)+1,wd=0; for(auto&a:w) wd=max(wd,a.hi-a.lo); if((T1==0||(thi<S/20&&thi<16*(wd+1)))&&wd<S/7&&thi<S*3/10) { double sz=(double)wd+thi; if(sz<=TQ*fa){ if(roottie(w,T1,T2,c)){ st.tie++; done+=vol; return; } fa=sz; } } }
  vector<Wt> mid=w; for(auto&a:mid) a.lo=a.hi=(a.lo+a.hi)/2; ll Tm=(T1+T2)/2; bool pt=good(mid,Tm,Tm,c).si!=NO; int best=-1; double gb=-1,th=sqrt((double)T2/S),tl=sqrt((double)T1/S); int k=w.size();
  for(int j=0;j<=k;j++){ double wj=j<k?(double)(w[j].hi-w[j].lo)/S:th-tl; if(wj<MW) continue; Res a; if(j<k){ vector<Wt> z=w; z[j]=mid[j]; a=good(z,T1,T2,c);} else a=good(w,Tm,Tm,c); double g=(double)(a.m-r.m)/VS+(a.si!=NO?.05:0)+.02*min(1.0,wj); if(g>gb){gb=g;best=j;} }
  if((!pt||best<0)&&k<KM){ ll v=min(c,isq((LL)T2*S)+1),v2=v-v/4; st.rev++; ll Ta=max(0LL,T1-(ll)((LL)v*v>>40)-1),Tb=max(0LL,T2-(ll)((LL)v2*v2>>40)); if(v2<(isq((LL)T2*S)>>13)){ st.open++; if((int)opens.size()<12) opens.push_back(show(w,T1,T2,c,r.m)); pc('o'); if(st.open>=MAXO) throw Stop(); return; }
    pc('r'); put(v); for(int s:{1,0}){ if((LL)T2*S>=(LL)v2*v2){ vector<Wt> z=w; z.push_back({s,v2,v}); solve(z,Ta,Tb,v,vol/4,1e30);} else { pc('e'); done+=vol/4; } } solve(w,T1,T2,v2,vol/2,fa); return; }
  if(best<0){ st.open++; if((int)opens.size()<12) opens.push_back(show(w,T1,T2,c,r.m)); pc('o'); if(st.open>=MAXO) throw Stop(); return; }
  pc('h'); put(best); if(best==k){ solve(w,T1,Tm,c,vol/2,fa); solve(w,Tm,T2,c,vol/2,fa); return; }
  ll z=mid[best].lo; vector<Wt> a=w; a[best].hi=z; solve(a,T1,T2,c,vol/2,fa); a=w; a[best].lo=z; solve(a,T1,T2,c,vol/2,fa); }
int main(int n,char**v){ t00=chrono::steady_clock::now(); FILE*f=fopen(v[1],"r"); if(!f) return 2; if(fscanf(f,"%lld%lld%lld%lld%lld%lld%lld%lld%lld%lld%lld%lld",&P[0],&P[1],&T,&L1,&S1n,&S1d,&G,&I0,&NZ,&H,&TM,&jr)!=12) return 2; h.resize(H); for(auto&x:h) if(fscanf(f,"%lld",&x)!=1) return 2; W.assign(H,vector<int>(NZ)); for(auto&r:W) for(auto&x:r) if(fscanf(f,"%d",&x)!=1) return 2; fclose(f); Q[0]=S-P[0]; Q[1]=S-P[1];
  for(int i=3;i<n;i++){ string a=v[i]; size_t e=a.find('='); string k=a.substr(0,e); double x=atof(a.substr(e+1).c_str()); if(k=="MAXN") MAXN=(ll)x; if(k=="TBR") TBR=(ll)x; if(k=="YB") YB=(ll)x; if(k=="KM") KM=(int)x; if(k=="GEN") GEN=(int)x; if(k=="TLEV") TLEV=(int)x; if(k=="TB") TB=(ll)x; if(k=="TR") TR=(ll)x; if(k=="TMAX") TMAX=x; if(k=="THREE") THREE=(int)x; if(k=="KT") KT=(int)x; if(k=="TQ") TQ=x; if(k=="MW") MW=x; if(k=="PROG") PROG=x; if(k=="MAXO") MAXO=(int)x; }
  bool stop=false; try{ solve({{1,S,S}},0,TM*S,S,.5); solve({{0,S,S}},0,TM*S,S,.5); }catch(Stop&){ stop=true; }
  stat(stop?"STOPPED":st.open?"FAIL":"OK"); for(auto&s:opens) printf("open %s\n",s.c_str()); printf("three rule leaves %lld\n",three); printf("tie shapes:"); for(auto&s:shapes) printf(" %s x%lld",s.first.c_str(),s.second); printf("\nnested tries %lld ok %lld:",nesttry,nestok); for(auto&s:nshapes) printf(" %s x%lld",s.first.c_str(),s.second); printf("\n");
  if(!stop&&!st.open&&strcmp(v[2],"-")){ f=fopen(v[2],"w"); fwrite(out.data(),1,out.size(),f); fclose(f); printf("tree bytes %zu\n",out.size()); } return stop||st.open; }
