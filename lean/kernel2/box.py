# box.py: table and search for one bias box, in the integer format of the proved checker (see Format.md).
# usage: box.py P1 P2 t L1 s1 key=value ...   floats/fractions; prints sizes; with OUT=file writes the data as a pickle
import sys, math, pickle
import numpy as np
from fractions import Fraction as F
from math import isqrt
S=1<<40; VS=1<<16
def fl(x): return x.numerator*S//x.denominator
def ce(x): return -((-x.numerator*S)//x.denominator)
A=[F(a) for a in sys.argv[1:6]]; kw=dict(a.split('=') for a in sys.argv[6:])
G=int(kw.get('G',64)); ZM=int(kw.get('ZM',4)); K0=int(kw.get('K0',8)); ST=float(kw.get('ST',.1)); RM=float(kw.get('RM',12)); LP=int(kw.get('LP',5)); NB=int(kw.get('NB',99)); NMAX=int(kw.get('NMAX',400))
KM=int(kw.get('KM',5)); BEN=int(kw.get('BEN',0)); BZ=int(kw.get('BZ',1)); MAXN=int(kw.get('MAXN',20000))
P1,P2=fl(A[0]),ce(A[1]); Q1,Q2=S-P1,S-P2
T=math.floor(A[2]*VS); L1=math.floor(A[3]*VS); S1=F(A[4])
I0=ZM*G; NZ=2*I0+1
# ---- grid of h (scale 2^20), rows rho_j^2=1+h_j^2
U=1<<20
h=[k*(U//K0) for k in range(K0+1)]
while h[-1]<RM*U: h.append(int(h[-1]*(1+ST)))
H=len(h)      # rows 0..H-1, finite cells 0..H-2
rho=[math.sqrt(1+(x/U)**2) for x in h]
def rowof(x2):  # largest j with U^2+h_j^2<=x2 (x2 scale 2^40), 0 if none
    j=0
    while j+1<H and U*U+h[j+1]**2<=x2: j+=1
    return j if U*U+h[j]**2<=x2 else 0
J=[rowof(x*x) for x in h]
# ---- base in floating point with a margin (the real values are produced by the base checker)
p1,p2=P1/S,P2/S; v1,v2=p1*(1-p1),p2*(1-p2); EPS=1e-4
def errI(r,t):
    s=t/r; c=(1-math.cos(s))/s**2
    d=v2*v2*s*s/8+v2*(1-2*p1)*s/6+v2*(p1**4+(1-p1)**4)*s**3/120
    return min(d*t*t*math.exp(-v1*c*t*t*(1-1/r**2)),math.exp(-v1*c*t*t)+math.exp(-v1*t*t/2))
zg=(np.arange(NZ)-I0)/G
FM=int(kw.get('FM',1)); M=FM*LP*G; MM=1e-6
def rowk(m,n):   # r=FM*G/m; per k: (coef, A=mid of coef*exp over the box, err)
    r=FM*G/m; N=2*n; o=[]
    for k in range(1,N):
        w=2/N*(1-k/N); a=w if k%2==0 else w/math.tan(math.pi*k/N)+2/(N*N*math.sin(math.pi/N)); t=2*math.pi*k/LP; s=t/r
        lo,hi=a*math.exp(-v2*t*t/2),a*math.exp(-v1*t*t/2); c=1-math.cos(s); q4=1-4*v1+2*v1*v1
        d=v2*v2*s*s/8+v2*(1-2*p1)*s/6+v2*q4*s**3/120
        e=min(d*t*t*math.exp(-v1*c*r*r*(1-1/r**2)),math.exp(-v1*c*r*r)+math.exp(-v1*t*t/2))
        o.append((a,(lo+hi)/2,(hi-lo)/2+a*e+MM/N))
    return o
def trig(m,n):
    o=np.full(NZ,.5-1/(2*n)); 
    for k,(a,A_,e) in enumerate(rowk(m,n),1):
        t=2*math.pi*k/LP; o+=A_*(-np.cos(t*zg) if k%2==0 else np.sin(t*zg))-e
    o=o-np.exp(-2*(LP/2+zg)**2)-MM; o[zg<=-LP/2]=0
    return o
def basev(r,trows):
    b=np.where(zg>0,zg**2/(zg**2+v2),0.)
    if BEN:
        for th in np.arange(.1,6,.1):
            M=(1-p1)/r; e=th*r*0+th; b=np.maximum(b,np.where(zg>0,1-np.exp(-e*zg+v2*(np.exp(e*M)-1-e*M)/M**2)-EPS,0))
    for (rr,x) in trows:
        if rr<=r+1e-12: b=np.maximum(b,x)
    return np.maximum.accumulate(np.clip(b,0,65535/65536))
# trigonometric rows r=FM*G/m with the best admissible n (4n | M, 2n <= LP*r)
ns=[n for n in range(1,NMAX+1) if M%(4*n)==0]
def bestn(m):
    c=[n for n in ns if 2*n*m<=LP*FM*G]; return max(c,key=lambda n:trig(m,n)[I0-G//2:I0+G].clip(0).sum()) if c else None
ms=[]; m=int(FM*G/float(kw.get('BR',1.5)))
while m>=FM*G/RM:
    if bestn(m): ms.append((m,bestn(m)))
    m=min(m-1,int(m/float(kw.get('BZ',1.25))))
trows=[(FM*G/m,np.maximum.accumulate(np.clip(trig(m,n),0,1))) for m,n in ms]
base=np.array([np.minimum(np.floor(basev(r,trows)*VS),65535) for r in rho]).astype(np.int64)
import baserows
BB=baserows.Base(P1,P2,G,I0,NZ-1,LP,FM); BR,BDat=BB.rows(ms)
bi=[sum((FM*G)**2*U*U<=(U*U+x*x)*m*m for m,n in ms) for x in h]   # which base row a table row uses
base2=np.array([BR[j] for j in bi]).astype(np.int64); print('exact base below the floating one by at most',int((base-base2).max()),'above by',int((base2-base).max())); base=base2
# ---- linear bounds on rho on each cell, scale 2^40
def cell(k):
    a,b=h[k],h[k+1]
    m=(math.sqrt(a*b) if a else b/2)/U; al=int(m/math.sqrt(1+m*m)*S); be=isqrt(S*S-al*al)
    xl=S*U//b; xh=-(-S*U//a) if a else None   # reciprocals
    if a:
        f=lambda x: math.sqrt(1+(x/S)**2); de=(f(xh)-f(xl))/((xh-xl)/S); D=int(de*S); D=min(D,S-1)
        ok=lambda C,x:(C*S+D*x)**2>=S*S*(S*S+x*x)
        C=int((f(xl)-de*xl/S)*S)-4
        while not(ok(C,xl) and ok(C,xh)): C+=1
    else: # on [0,b]: rho<=ga h+de with de=1: chord
        D=S; C=int((math.sqrt(1+(b/U)**2)-1)/(b/U)*S)+2   # rho <= 1 + C h for h<=b
    return al,be,C,D,xl,xh
cells=[cell(k) for k in range(H-1)]
ii=[i-I0 for i in range(NZ)]
def shift(k,c):  # c signed scale 2^40; array of indices, -1 = value 0
    al,be,ga,de,xl,xh=cells[k]; out=[]
    for z in ii:
        a,b=(al,be) if z>=0 else (ga,de)
        y=z*b-c*G      # (zβ-c)*G scale 2^40
        if y>=0: t=z*a*S+y*xl
        elif xh is None: out.append(-1); continue
        else: t=z*a*S+y*xh
        t=(t>>80)+I0; out.append(-1 if t<0 else min(t,NZ-1))
    return np.array(out)
SH=[[shift(k,P2),shift(k,-Q2),shift(k,-P1),shift(k,Q1)] for k in range(H-1)]
W=base.copy(); 
def look(row,ix): return np.where(ix<0,0,row[np.maximum(ix,0)])
def mix(u,v): return np.minimum((u*Q1+v*P1)>>40,(u*Q2+v*P2)>>40)
def stepv(k): 
    r=W[J[k]]; s=SH[k]; return np.minimum(mix(look(r,s[0]),look(r,s[1])),mix(look(r,s[2]),look(r,s[3])))
# object-free: 16+40 bits fit in int64
for it in range(200):
    ch=0; m=W[H-1].copy()
    for k in range(H-2,-1,-1):
        u=np.maximum(base[k],stepv(k)); m=np.minimum(m,u); n=np.maximum(W[k],m); ch=max(ch,int((n-W[k]).max())); W[k]=n
    if ch<=0: break
bad=sum(int((W[k]>np.maximum(base[k],stepv(k))).sum())+int((W[k]>W[k+1]).sum()) for k in range(H-1))
need=np.array([(W[k]>stepv(k)).sum() for k in range(H-1)]+[NZ])
print('rows (m,n)',ms); print(f"table {H}x{NZ} rounds {it+1} bad {bad} W(0,0)={W[0][I0]/VS:.4f} W(last,0)={W[-1][I0]/VS:.4f} trig rows {len(trows)} base entries {need.sum()} in rows {np.nonzero(need)[0].tolist()}")
if float(kw.get('SEARCH',1))==0: sys.exit()
# ---- search
sys.setrecursionlimit(10000)
def rec(t,up):  # 16-bit-mantissa reciprocal of t, both scale 2^40
    v=S*S//t if not up else -(-S*S//t); e=max(0,v.bit_length()-16); m=v>>e
    if up and (m<<e)!=v: m+=1
    return m<<e
def lookup(row,r2,r1,P,M):
    if M<=P: return int(row[min(NZ-1,I0+((P-M)*r2*G>>120))])      # P,M scale 2^80
    if r1 is None: return 0
    d=-(-((M-P)*r1*G)>>120); return int(row[I0-d]) if d<=I0 else 0
def mixi(u,v,pp=None):
    P1,P2,Q1,Q2=pp or PP0
    return (u*Q1+v*P1)>>40 if u<=v else (u*Q2+v*P2)>>40
CPL=int(kw.get('CPL',0))
def lk2(row,r2,r1,A,Sg,pp):   # offset A - p*Sg (scale 2^40 each), worst of the two ends of p
    v=None
    for Pe in (pp or PP0)[:2]:
        x=A*S-Pe*Sg; u=lookup(row,r2,r1,max(x,0),max(-x,0)); v=u if v is None else min(v,u)
    return v
def evc(row,r2,r1,ws,A,Sg,si,pp=None):   # coupled offsets: x = sum_{B_i=1} s_i a_i - p sum s_i a_i
    if not ws: return lk2(row,r2,r1,A,Sg,pp)
    s,lo,hi=ws[0]
    v=evc(row,r2,r1,ws[1:],A+(lo if s else -hi),Sg+(lo if s else -hi),si-1,pp)
    if si==0: return v
    u=evc(row,r2,r1,ws[1:],A,Sg+(hi if s else -lo),si-1,pp)
    return mixi(u,v,pp)
def ev(row,r2,r1,ws,P,M,si,pp=None):
    if CPL: return evc(row,r2,r1,ws,P,M,si,pp)
    if not ws: return lookup(row,r2,r1,P,M)
    P1,P2,Q1,Q2=pp or PP0
    s,lo,hi=ws[0]
    v=ev(row,r2,r1,ws[1:],P+(Q2*lo if s else 0),M+(0 if s else Q1*hi),si-1,pp)
    if si==0: return v
    u=ev(row,r2,r1,ws[1:],P+(0 if s else P1*lo),M+(P2*hi if s else 0),si-1,pp)
    return mixi(u,v,pp)
rowint=[[int(x) for x in W[j]] for j in range(H)]
PP0=(P1,P2,Q1,Q2)
def leafpar(T1,T2,c):
    c2=min(c*c,T2*S); j=0
    while j+1<H and c2*(U*U+h[j+1]**2)<=T1*S*S: j+=1
    if c2==0: j=H-1
    th=isqrt(T2*S); th+=th*th<T2*S; tl=isqrt(T1*S)
    return j,rec(max(th,1),False),(rec(tl,True) if tl else None)
TIES=int(kw.get('TIES',0))
def groupings(sg):   # set partitions of the head: ungrouped indices and groups of size >=2 with both signs
    k=len(sg); out=[]
    def go(i,used,gs):
        if i==k: 
            if gs: out.append(tuple(gs))
            return
        if i in used: return go(i+1,used,gs)
        go(i+1,used,gs)
        rest=[j for j in range(i+1,k) if j not in used]
        for m in range(1,1<<len(rest)):
            G=(i,)+tuple(rest[b] for b in range(len(rest)) if m>>b&1)
            if len(set(sg[j] for j in G))==2: go(i+1,used|set(G),gs+[G])
    go(0,frozenset(),[]); return out
GCACHE={}
def gvalue(ws,T1,T2,c,gs,pp,cnt=None):
    """group rule: each group G merges onto one weight d_G=sum s_i a_i with factor p^(|G|-1) (all bits equal), the other outcomes of G keep their offsets"""
    P1,P2,Q1,Q2=pp; inG=set(i for G in gs for i in G); U=[w for i,w in enumerate(ws) if i not in inG]
    opts=[]
    for G in gs:
        g=len(G); o=[]
        for b in range(1<<g):
            bits=[(b>>t)&1 for t in range(g)]; n1=sum(bits)
            if n1==g: continue
            if n1==0: co=(Q2*(Q2**(g-1)-P2**(g-1)))>>(40*(g-1))
            else: co=(P1**n1*Q2**(g-n1))>>(40*(g-1))
            P=M=0
            for t,i in enumerate(G):
                sg,lo,hi=ws[i]
                if CPL:
                    if bits[t]: P+=lo if sg else -hi; M+=lo if sg else -hi
                    else: M+=hi if sg else -lo
                elif sg: P,M=(P+Q2*lo,M) if bits[t] else (P,M+P2*hi)
                else: P,M=(P,M+Q1*hi) if bits[t] else (P+P1*lo,M)
            o.append((co,P,M,None))
        sp=sum(ws[i][2] for i in G if ws[i][0])-sum(ws[i][1] for i in G if not ws[i][0])
        sn=sum(ws[i][2] for i in G if not ws[i][0])-sum(ws[i][1] for i in G if ws[i][0])
        o.append((P1**(g-1)>>(40*(g-2)) if g>=2 else S, 0,0, max(sp,sn,0)))
        opts.append(o)
    tot=0; nl=0
    def rec2(k,co,P,M,ds):
        nonlocal tot,nl
        if co==0: return
        if k==len(opts):
            c2=max([c]+ds); T2b=T2+sum((d*d)>>40 for d in ds)+(1 if ds else 0)
            key=(T1,T2b,c2)
            if key not in GCACHE: GCACHE[key]=leafpar(T1,T2b,c2)
            j,r2,r1=GCACHE[key]; tot+=co*ev(rowint[j],r2,r1,U,P,M,-1,pp); nl+=1<<len(U); return
        for (c1,p,m,d) in opts[k]: rec2(k+1,(co*c1)>>40,P+p,M+m,ds+([d] if d is not None else []))
    rec2(0,S,0,0,[])
    if cnt is not None: cnt[0]+=nl
    return tot>>40
def gbest(ws,T1,T2,c,pp):
    sg=tuple(w[0] for w in ws)
    if sg not in GCACHE: GCACHE[sg]=groupings(sg)
    best=(-1,None)
    for gs in GCACHE[sg]:
        v=gvalue(ws,T1,T2,c,gs,pp)
        if v>best[0]: best=(v,gs)
        if v>T: break
    return best
# ---- tie procedure (Part 8) in the integer format: homogeneous problems in variables y
GEN=int(kw.get('GEN',0)); TB=int(kw.get('TB',2000)); TBR=int(kw.get('TBR',20000)); YB=int(kw.get('YB',8)); TR=int(kw.get('TR',3)); TLEV=int(kw.get('TLEV',7))
TSIG={}
tst=dict(tries=0,ok=0,tnodes=0,tleaves=0,tlook=0)
def fdv(a,b): return a//b
def cdv(a,b): return -((-a)//b)
class Prob:
    def __init__(s,k,d,k0,sg,st,g,sig,v0):
        s.k,s.d,s.k0,s.sg,s.st,s.g,s.sig,s.v0=k,d,k0,sg,st,g,sig,v0
        s.cl=[];s.ch=[]
        for Pe in (P1,P2):
            l=[];h=[]
            for gi in s.g:
                ll=[];hh=[]
                for j in range(d):
                    q=gi[j]-F(Pe,S)*sig[j]; ll.append(fdv(q.numerator*S,q.denominator)); hh.append(cdv(q.numerator*S,q.denominator))
                l.append(ll);h.append(hh)
            s.cl.append(l);s.ch.append(h)
def trange(K,B,i):
    lo=None;hi=None
    for e in (0,1):
        a=b=0
        for j in range(K.d):
            us=(K.cl[e][i][j]*B['lo'][j],K.cl[e][i][j]*B['hi'][j],K.ch[e][i][j]*B['lo'][j],K.ch[e][i][j]*B['hi'][j]); a+=min(us); b+=max(us)
        a>>=40; b=-((-b)>>40)
        lo=a if lo is None else min(lo,a); hi=b if hi is None else max(hi,b)
    return lo,hi
def tvalues(K,B):
    w=min(B['w'],isqrt(B['T2']*S)+1); j,r2,r1=leafpar(B['T1'],B['T2'],w); row=rowint[j]
    v=list(K.v0); xr=[]
    for i,m in enumerate(K.st):
        lo,hi=trange(K,B,i); xr.append((lo,hi)); v[m]=lookup(row,r2,r1,max(lo,0)*S,max(-lo,0)*S)
    return v,xr,(j,r2,r1)
def fold(f):
    f=list(f); c=len(f)
    while c>1:
        c//=2; f=[mixi(f[m],f[m+c]) for m in range(c)]
    return f[0]
def tgood(K,v):
    a=fold(v)
    if a>T: return a,0
    if L1>0:
        for i in range(K.k0):
            if K.sg[i]>0 and fold([v[m] for m in range(1<<K.k) if m>>i&1])>=VS-L1: return a,i+1
    return a,None
def express(R):   # rows R (lists of Fractions): pivot rows and coefficients with R_i = sum_b co[i][b] R_piv[b]
    n=len(R); m=len(R[0]); A=[[R[i][j] for i in range(n)] for j in range(m)]; r=0; piv=[]
    for c in range(n):
        if r>=m: break
        s_=r
        while s_<m and A[s_][c]==0: s_+=1
        if s_==m: continue
        A[s_],A[r]=A[r],A[s_]; f=A[r][c]; A[r]=[x/f for x in A[r]]
        for o in range(m):
            if o!=r and A[o][c]!=0:
                gg=A[o][c]; A[o]=[A[o][i]-gg*A[r][i] for i in range(n)]
        piv.append(c); r+=1
    co=[[A[b][i] for b in range(r)] for i in range(n)]
    for i in range(n):
        for j in range(m): assert sum(co[i][b]*R[piv[b]][j] for b in range(r))==R[i][j]
    return co,r,piv
def relax(K,idx,v,root):
    n=len(idx)
    if n<2: return None
    s0=all(x==0 for x in K.sig)
    A=[];Bm=[]
    for i in idx:
        r=list(K.g[i]); Bm.append(r)
        A.append(r+([] if s0 else list(K.sig)))
    ca,ra,_=express(A); rb=99
    if not s0:
        cb,rb,_=express([list(K.sig)]+Bm)
    r=min(ra,rb)
    if r>=n or r>7 or r==0 or (not root and (r>=K.d or r>TR)): return None
    v0=list(v)
    for i in idx: v0[K.st[i]]=0
    if ra<=rb: g=ca; sig=[F(0)]*r
    else: sig=cb[0]; g=cb[1:]
    return Prob(K.k,r,K.k0,K.sg,[K.st[i] for i in idx],g,sig,v0)
def treveal(K,s_):
    h=1<<K.k; st=[];g=[]
    for e in (0,1):
        for i,m in enumerate(K.st): st.append(m|(h if e else 0)); g.append(list(K.g[i])+[F(s_) if e else F(0)])
    v0=K.v0+K.v0
    return Prob(K.k+1,K.d+1,K.k0,K.sg+[s_],st,g,list(K.sig)+[F(s_)],v0)
class Budget(Exception): pass
def tsolve(K,B,bud,lev):
    bud[0]-=1; tst['tnodes']+=1
    if bud[0]<0: raise Budget()
    d=K.d; th=isqrt(B['T2']*S); th+=th*th<B['T2']*S; tl=isqrt(B['T1']*S)
    B=dict(B); B['w']=min(B['w'],th)
    v,xr,par=tvalues(K,B); a,why=tgood(K,v)
    if why is not None: tst['tleaves']+=1; tst['tlook']+=len(K.st); return ('L',why,par)
    wd=max([B['hi'][j]-B['lo'][j] for j in range(d)]+[0])
    if B['T1']==0 and lev<TLEV and wd<S//10:
        t=tietry(K,B,v,xr,bud,lev,False)
        if t: return t
    Mb=dict(B); Mb['lo']=[(B['lo'][j]+B['hi'][j])//2 for j in range(d)]; Mb['hi']=list(Mb['lo'])
    tm=(tl+th)//2; Tm=min(B['T2'],max(B['T1'],(tm*tm)>>40)); Mb['T1']=Mb['T2']=Tm
    pt=tgood(K,tvalues(K,Mb)[0])[1] is not None
    best=-1; gb=-1; mn=S//8192
    for j in range(d+1):
        wj=B['hi'][j]-B['lo'][j] if j<d else th-tl
        if wj<mn or (j==d and (Tm<=B['T1'] or Tm>=B['T2'])): continue
        C=dict(B)
        if j<d: C['lo']=list(B['lo']); C['hi']=list(B['hi']); C['lo'][j]=C['hi'][j]=Mb['lo'][j]
        else: C['T1']=C['T2']=Tm
        aa,ok=tgood(K,tvalues(K,C)[0])
        g=(aa-a)/VS+(.05 if ok is not None else 0)+.02*min(1,wj/S)
        if g>gb: gb,best=g,j
    if (not pt or best<0) and K.k<8 and d<9:
        w=B['w']; w2=w-w//4; subs=[]
        for s_ in (1,-1):
            Tb=B['T2']-((w2*w2)>>40)
            if Tb<0: subs.append(('E',)); continue
            Ta=max(0,B['T1']-(-((-w*w)>>40)))
            C=dict(lo=B['lo']+[w2],hi=B['hi']+[w],T1=Ta,T2=Tb,w=w)
            t=tsolve(treveal(K,s_),C,bud,lev)
            if t is None: return None
            subs.append(t)
        if w2<(th>>10): return None
        C=dict(B); C['w']=w2; t=tsolve(K,C,bud,lev)
        if t is None: return None
        return ('R',w,w2,subs[0],subs[1],t)
    if best<0: return None
    out=[]
    for hh in (0,1):
        C=dict(B); C['lo']=list(B['lo']); C['hi']=list(B['hi'])
        if best<d: (C['lo'] if hh else C['hi'])[best]=Mb['lo'][best]
        else: C['T1' if hh else 'T2']=Tm
        t=tsolve(K,C,bud,lev)
        if t is None: return None
        out.append(t)
    return ('H',best,out[0],out[1])
def allreal(K,bud,lev):
    u=list(K.v0)
    for m in K.st: u[m]=rowint[0][I0]
    if tgood(K,u)[1] is None: return None
    Y=YB*S; B=dict(lo=[-Y]*K.d,hi=[Y]*K.d,T1=S,T2=S,w=S)
    t0=tsolve(K,B,bud,lev)
    if t0 is None: return None
    faces=[]
    for b in range(K.d):
        for s_ in (-1,1):
            B=dict(lo=[-S]*K.d,hi=[S]*K.d,T1=0,T2=S//(YB*YB),w=S//YB); B['lo'][b]=B['hi'][b]=s_*S
            t=tsolve(K,B,bud,lev)
            if t is None: return None
            faces.append(t)
    return ('A',K,t0,faces)
def tietry(K,B,v,xr,bud,lev,root):
    last=-1; n=len(K.st); wd=max([B['hi'][j]-B['lo'][j] for j in range(K.d)]+[0]); nat=2*wd+4*(isqrt(B['T2']*S)+1)
    for q in range(4 if root else 1):
        kap=[S>>20,nat,max(nat,S//32),max(nat,S//10)][q]
        idx=[i for i in range(n) if xr[i][0]<kap and xr[i][1]>-kap]
        if len(idx)==last: continue
        last=len(idx)
        R=relax(K,idx,v,root)
        if R is None: continue
        tst['tries']+=1
        b2=[min(bud[0],TBR if root else TB)]; b0=b2[0]
        try: t=allreal(R,b2,lev+1)
        except Budget: t=None
        if not root: bud[0]-=b0-b2[0]
        if t:
            tst['ok']+=1; tst['nest']=tst.get('nest',0)+(not root)
            sig=(tuple(R.sg),tuple(R.st),tuple(tuple(x) for x in R.g),tuple(R.sig))
            TSIG.setdefault(sig,[]).append((root,R.k,R.d,tuple(R.v0)))
            return ('T',[K.st[i] for i in idx],t)
    return None
def roottie(ws,T1,T2,c):
    """try a tie at a node of the main search: the head as a problem whose variables are the weights"""
    k=len(ws); sg=[1 if w[0] else -1 for w in ws]
    st=list(range(1<<k)); g=[[F(sg[i]) if m>>i&1 else F(0) for i in range(k)] for m in st]
    K=Prob(k,k,k,sg,st,g,[F(x) for x in sg],[0]*(1<<k))
    B=dict(lo=[w[1] for w in ws],hi=[w[2] for w in ws],T1=T1,T2=T2,w=c)
    v,xr,par=tvalues(K,B)
    return tietry(K,B,v,xr,[10**9],0,True)
def good(ws,T1,T2,c):
    j,r2,r1=leafpar(T1,T2,c); m=ev(rowint[j],r2,r1,ws,0,0,-1)
    if m>T: return m,0,(j,r2,r1)
    if len(ws)==2 and ws[0][0]!=ws[1][0]:   # pair rule: (a,-b,r): pq pr r (qa+pb) + p W00
        P=sum((Q2 if w[0] else P1)*w[1] for w in ws)
        if ((P1*Q2>>40)*lookup(rowint[j],r2,r1,P,0)+P1*int(W[0][I0]))>>40>T: return m,-1,(j,r2,r1)
    if L1>0:
        for i,w in enumerate(ws):
            if w[0] and ev(rowint[j],r2,r1,ws,0,0,i)>=VS-L1: return m,i+1,(j,r2,r1)
    if TIES and len(set(w[0] for w in ws))==2:
        v,gs=gbest(ws,T1,T2,c,PP0)
        if v>T: return v,('g',gs),(j,r2,r1)
        m=max(m,v)
    return m,None,(j,r2,r1)
st=dict(tie=0,group=0,nodes=0,leaves=0,open=0,triple=0,empty=0,rev=0,look=0,pair=0,kmax=0)
def norm(ws,c):
    ws=[list(w) for w in ws]; x=c0=S
    for w in ws: w[2]=x=min(x,w[2])
    y=0
    for w in reversed(ws): w[1]=y=max(y,w[1])
    return [tuple(w) for w in ws],min(c,x)
def solve(ws,T1,T2,c,dep=0):
    st['nodes']+=1
    if st['nodes']>MAXN: raise SystemExit('open: too many nodes '+str(st))
    ws,c=norm(ws,c)
    if any(w[1]>w[2] for w in ws): st['empty']+=1; return ('e',)
    m,si,par=good(ws,T1,T2,c)
    if si is not None: st['leaves']+=1; st['look']+=2**(len(ws)-(si>0)) if not isinstance(si,tuple) else 1; st['pair']+=si==-1; st['group']+=isinstance(si,tuple); st['kmax']=max(st['kmax'],len(ws)); return ('l',si,*par)
    neg=[w for w in ws if not w[0]][:3]
    if S1>0 and len(neg)==3:
        Hs=sum(w[1] for w in neg); o=T2*S+sum(w[2]**2 for w in ws)-sum(w[2]**2 for w in neg)
        if o<=S1*Hs*Hs: st['triple']+=1; return ('t',)
    if GEN:
        thi=isqrt(T2*S)+1; wdi=max(w[2]-w[1] for w in ws)
        if (T1==0 or (thi<S//20 and thi<16*(wdi+1))) and wdi<S//7 and thi<S*3//10:
            t=roottie(ws,T1,T2,c)
            if t: st['tie']+=1; return t
    mid=[(w[0],(w[1]+w[2])//2,(w[1]+w[2])//2) for w in ws]; Tm=(T1+T2)//2; pt=good(mid,Tm,Tm,c)[1] is not None
    best=-1; gb=-1
    th=math.sqrt(T2/S); tl=math.sqrt(T1/S)
    for j in range(len(ws)+1):
        wj=(ws[j][2]-ws[j][1])/S if j<len(ws) else th-tl
        if wj<1/1024: continue
        a,s2,_=good(ws[:j]+[mid[j]]+ws[j+1:],T1,T2,c) if j<len(ws) else good(ws,Tm,Tm,c)
        g=(a-m)/VS+(.05 if s2 is not None else 0)+.02*min(1,wj)
        if g>gb: gb,best=g,j
    if (not pt or best<0) and len(ws)<KM:
        w=min(c,isqrt(T2*S)+1); w2=w-w//4; st['rev']+=1
        Ta=max(0,T1-(-(-w*w>>40))); Tb=max(0,T2-(w2*w2>>40))
        if w2<(isqrt(T2*S)>>13): st['open']+=1; return ('o',)
        return ('r',w,solve(ws+[(1,w2,w)],Ta,Tb,w,dep+1) if T2*S>=w2*w2 else ('e',),solve(ws+[(0,w2,w)],Ta,Tb,w,dep+1) if T2*S>=w2*w2 else ('e',),solve(ws,T1,T2,w2,dep+1))
    if best<0: st['open']+=1; jj,a2,a1=leafpar(T1,T2,c); print('open',[ev(rowint[jj],a2,a1,ws,0,0,i)/VS for i,w in enumerate(ws) if w[0]],jj,[(w[0],w[1]/S,w[2]/S) for w in ws],T1/S,T2/S,c/S,m/VS); return ('o',)
    if best==len(ws): return ('h',best,solve(ws,T1,Tm,c,dep+1),solve(ws,Tm,T2,c,dep+1))
    x=mid[best][1]; w=ws[best]
    return ('h',best,solve(ws[:best]+[(w[0],w[1],x)]+ws[best+1:],T1,T2,c,dep+1),solve(ws[:best]+[(w[0],x,w[2])]+ws[best+1:],T1,T2,c,dep+1))
if 'PROBE' in kw:   # PROBE=w1,w2,...;T1;T2;c  (sizes as floats, sign by the sign of the number)
    a,b,cc,dd=kw['PROBE'].split(';'); ws=[(1 if float(x)>0 else 0,int(abs(float(x))*S),int(abs(float(x))*S)) for x in a.split(',')]
    m,si,par=good(ws,int(float(b)*S),int(float(cc)*S),int(float(dd)*S)); print('probe value',m,m/VS,'T',T,'closed by',si,'row',par[0]); sys.exit()
TM=int(kw.get('TM',36)); jr=rowof((1+TM)*U*U); print('root row',jr,'value',W[jr][I0]/VS,'target',T/VS,flush=True)
if W[jr][I0]<=T: sys.exit('root fails')
if 'CPP' in kw:   # CPP=binary of search.cpp: the same search in C++ (needs CPL=1 GEN=1 TLEV=1 TIES=0); OUT= keeps the tree
    import subprocess,os,tree
    f=kw['TAB']; s1=S1 if S1>0 else F(0)
    with open(f,'w') as o: o.write(' '.join(map(str,[P1,P2,T,L1,s1.numerator,s1.denominator,G,I0,NZ,H,TM,jr]+h))+'\n'+'\n'.join(' '.join(map(str,r)) for r in rowint))
    r=subprocess.run([kw['CPP'],f,f+'.tree' if 'OUT' in kw else '-']+[a for a in sys.argv[6:] if '=' in a])
    if r.returncode or 'OUT' not in kw: sys.exit(r.returncode)
    trees=tree.read(f+'.tree'); os.remove(f+'.tree'); os.remove(f)
    pickle.dump(dict(P1=P1,P2=P2,T=T,L1=L1,S1=S1,G=G,I0=I0,NZ=NZ,h=h,J=J,cells=cells,W=W,base=base,trees=trees,jr=jr,TM=TM,need=need,BB=BB,BR=BR,BDat=BDat,bi=bi,LP=LP,FM=FM,ms=ms,rho=rho),open(kw['OUT'],'wb')); sys.exit()
trees=[solve([(s,S,S)],0,TM*S,S) for s in (1,0)]
print('OK' if not st['open'] else 'FAIL',st,tst)
import collections
print('tie problems',sum(len(x) for x in TSIG.values()),'structures',len(TSIG),'distinct with v0',sum(len(set(y[3] for y in x)) for x in TSIG.values()),'(k,d) at root',collections.Counter((y[1],y[2]) for x in TSIG.values() for y in x if y[0]))
import itertools
def canon(sg,act):
    k=len(sg); best=None
    for pm in itertools.permutations(range(k)):
        a=tuple(sorted(sum(1<<pm[i] for i in range(k) if m>>i&1) for m in act)); g=tuple(sg[pm.index(i)] for i in range(k))
        key=(g,a); best=key if best is None or key<best else best
    return best
SH={}
for sgn,x in TSIG.items():
    for y in x: SH.setdefault(canon(sgn[0],sgn[1]),[0,0]); SH[canon(sgn[0],sgn[1])][0 if y[0] else 1]+=1
print('shapes up to order',len(SH),'; signs, number of active outcomes, entered at root, nested:',sorted(((k[0],len(k[1]),v[0],v[1]) for k,v in SH.items()),key=lambda z:-z[2]-z[3]))
print('SHAPES',repr({k:v for k,v in SH.items()}))
print('coefficients in the forms',sorted(set(str(c) for sg in TSIG for row in sg[2] for c in row)|set(str(c) for sg in TSIG for c in sg[3])))
for sg,x in sorted(TSIG.items(),key=lambda z:-len(z[1]))[:int(kw.get('SHOWT',0))]: print(' ',len(x),'signs',sg[0],'active',len(sg[1]),'d',len(sg[3]),'sigma',[str(a) for a in sg[3]])
if 'OUT' in kw: pickle.dump(dict(P1=P1,P2=P2,T=T,L1=L1,S1=S1,G=G,I0=I0,NZ=NZ,h=h,J=J,cells=cells,W=W,base=base,trees=trees,jr=jr,TM=TM,need=need,BB=BB,BR=BR,BDat=BDat,bi=bi,LP=LP,FM=FM,ms=ms,rho=rho),open(kw['OUT'],'wb'))
