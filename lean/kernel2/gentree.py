# gentree.py PKL NAME OUTDIR [CHUNK=6000] [FILES=1] : the search tree of one box as Lean.
# OUTDIR/TreeNAME.lean (and TreeNAME1.lean, ... when the chunks are spread over FILES files): pieces of about CHUNK nodes, each checked by one theorem, then the two first nodes.
import pickle,sys
sys.setrecursionlimit(100000)
d=pickle.load(open(sys.argv[1],'rb')); n=sys.argv[2]; out=sys.argv[3]; kw=dict(a.split('=') for a in sys.argv[4:])
CH=int(kw.get('CHUNK',6000)); NF=int(kw.get('FILES',1)); S=1<<40
S1N=max(0,int(d['S1']*65536)) if d['S1']>0 else 0   # the triple constant over 2^16
P=[]   # pieces: (state, text, list of pieces used, nodes)
def norm(ws,c):   # as `norm` of Search.lean; ws has the smallest weight first, entries (sign, lo, hi)
    o=[]; x=S
    for s,lo,hi in reversed(ws): x=min(x,hi); o.append((s,lo,x))
    o.reverse(); y=0; r=[]
    for s,lo,hi in o: y=max(y,lo); r.append((s,y,hi))
    return r,min(c,x)
def cut(l,i):
    s,lo,hi=l[i]; x=(lo+hi)//2; return l[:i]+[(s,lo,x)]+l[i+1:],l[:i]+[(s,x,hi)]+l[i+1:]
class T:   # text under construction, with the pieces and tie problems it uses
    def __init__(s,txt,sub=(),size=1,ties=()): s.txt,s.sub,s.size,s.ties=txt,list(sub),size,list(ties)
def join(head,ts):
    r=T([head])
    for t in ts:
        r.sub+=[k for k in t.sub if k not in r.sub]; r.ties+=[k for k in t.ties if k not in r.ties]; r.txt+=t.txt; r.size+=t.size
    return r
def text(t):
    f=lambda x: x if isinstance(x,str) else f'l 4 {t.sub.index(x[1])} 0 0 0' if x[0]=='p' else f'l 0 {t.ties.index(x[1])} {x[2]} {x[3]} {x[4]}'
    return ' '.join(map(f,t.txt))
def piece(st,t): P.append((st,text(t),t.sub,t.size,t.ties)); return len(P)-1
def go(t,ws,T1,T2,c):
    st=(ws,T1,T2,c); r=node(t,ws,T1,T2,c)
    if r.size<CH: return r
    k=piece(st,r); return T([('p',k)],[k])
def leaf(k,i,par): j,r2,r1=par; return T([f'l {k} {i} {j} {r2} {r1 or 0}'])
NONE=T(['l 0 0 0 0 0'])   # below a case that does not occur
def node(t,ws,T1,T2,c):
    k=len(ws)
    if t[0]=='l':
        si=t[1]; return leaf(1,0,t[2:5]) if si==0 else leaf(3,0,t[2:5]) if si==-1 else leaf(6,0,t[2:5]) if si==-2 else leaf(2,k-si,t[2:5])
    if t[0]=='h' and t[1]==k: x=(T1+T2)//2; return join('t',[go(t[2],ws,T1,x,c),go(t[3],ws,x,T2,c)])
    w0,c0=norm(ws,c)
    if t[0]=='h':
        i=k-1-t[1]; a,b=cut(w0,i); return join(f'h {i}',[go(t[2],a,T1,T2,c0),go(t[3],b,T1,T2,c0)])
    if t[0]=='r':
        w=t[1]; w2=w-w//4; Ta=max(0,T1-(w*w//S+1)); Tb=max(0,T2-w2*w2//S)
        f=lambda x,s: NONE if x[0]=='e' else go(x,[(s,w2,w)]+w0,Ta,Tb,w)
        return join(f'r {w} {w2}',[f(t[2],1),f(t[3],0),go(t[4],w0,T1,T2,w2)])
    if t[0]=='T': return enter(t,w0,T1,T2,c0,None)
    if t[0]=='t':   # the three largest negative weights; indices as `pull` counts them, each in what the ones before leave
        i,j,m=[i for i,w in enumerate(w0) if not w[0]][-3:]; H=w0[i][1]+w0[j][1]+w0[m][1]
        assert min(w0[a][1] for a in (i,j,m))>0 and (T2*S+sum(w[2]**2 for a,w in enumerate(w0) if a not in (i,j,m)))*65536<=S1N*H*H
        return T([f'l 5 {i} {j-1} {m-2} 0'])
    raise SystemExit('node '+t[0])
# ---- tie problems
from math import isqrt
Hh=[x<<20 for x in d['h']]; P1,P2=d['P1'],d['P2']; Q1,Q2=S-P1,S-P2; W00=int(d['W'][0][d['I0']]); T0,L1=d['T'],max(d['L1'],0)
def rec(t,up):
    v=S*S//t if not up else -(-S*S//t); e=max(0,v.bit_length()-16); m=v>>e
    if up and (m<<e)!=v: m+=1
    return m<<e
def leafpar(T1,T2,c):   # as in search.cpp
    c2=min(c*c,T2*S); j=0
    while j+1<len(Hh) and c2*(S*S+Hh[j+1]**2)<=T1*S*S*S: j+=1
    th=isqrt(T2*S); th+=th*th<T2*S; tl=isqrt(T1*S); return j,rec(max(th,1),False),(rec(tl,True) if tl else 0)
def mixi(u,v): return (u*Q1+v*P1)>>40 if u<=v else (u*Q2+v*P2)>>40
def val(b,i,x):   # Bs.V with the value x for every form
    if b[0]=='v': return b[1]
    if b[0]=='f': return x
    return mixi(val(b[1],0,x),val(b[2],0,x)) if i==0 else val(b[2],0,x) if i==1 else mixi(val(b[1],i-1,x),val(b[2],i-1,x))
CO={(0,0):0,(0,-1):1,(1,1):2,(1,0):3,(1,-1):4,(0,1):5,(-1,-1):6,(-1,0):7,(-1,1):8}
def form(K,m): i=K['st'].index(m); return ('f',''.join(str(CO[(g,s)]) for g,s in zip(K['g'][i],K['sig'])))
def outcomes(K,par):   # as a tree, bit 0 to the left; the last weight first
    act=set(K['st'])
    def full(bits,m):
        if not bits: return form(K,m) if m in act else ('v',K['v0'][m])
        return ('n',full(bits[1:],m),full(bits[1:],m|1<<bits[0]))
    if par is None: return full(list(range(K['k']-1,-1,-1)),0)
    bits=list(range(K['k']-1,par['k']-1,-1)); order=par['order']
    def ext(b,i,m):
        if b[0]=='v': return b
        if b[0]=='f': return full(bits,m)
        return ('n',ext(b[1],i+1,m),ext(b[2],i+1,m|1<<order[i]))
    return ext(par['bs'],0,0)
def wbs(b): return f'v {b[1]}' if b[0]=='v' else f'f {b[1]}' if b[0]=='f' else 'n '+wbs(b[1])+' '+wbs(b[2])
def size(b): return 1 if b[0]!='n' else 1+size(b[1])+size(b[2])
PR=[]; PI={}   # problems: (definition, inner problems, way for y=0, tree, faces, nodes)
def enter(t,ws,T1,T2,c,par):
    _,K,a,fs=t; K=dict(K); K['bs']=outcomes(K,par)
    if par is None: K['k0']=K['k']; K['pos']=[bool(s) and lo>0 for s,lo,hi in ws]; K['order']=list(range(K['k']-1,-1,-1))
    else: K['k0']=par['k0']; K['pos']=par['pos']; K['order']=par['order']+list(range(K['k']-1,par['k']-1,-1))
    key=repr((K['bs'],K['pos'],K['u']))
    if key not in PI:
        ways=[0]*(val(K['bs'],0,W00)>T0)+[i+1 for i,b in enumerate(K['pos']) if b and L1>0 and val(K['bs'],i+1,W00)+L1>=1<<16]
        if not ways: raise SystemExit('tie: case y=0')
        dd=K['d']; tr=[tnode(a,K,[(1,0,16*S)]*dd,[],S,S,S)]
        for b in range(dd):
            for s in (7,9): tr.append(tnode(fs[2*b+(s==9)],K,[(1,s*S,s*S) if i==b else (1,7*S,9*S) for i in range(dd)],[],0,S//64,S//8))
        inner=[]
        for x in tr: inner+=[k for k in x.ties if k not in inner]
        for x in tr: x.ties=inner
        BL=['false','true']
        df=f'⟨{dd}, bs% "{wbs(K["bs"])}", [{", ".join(BL[b] for b in K["pos"])}], [{", ".join("["+", ".join(map(str,r))+"]" for r in K["u"])}]⟩'
        PR.append((df,inner,ways[0],text(tr[0]),[(text(tr[1+2*b]),text(tr[2+2*b])) for b in range(dd)],sum(x.size for x in tr))); PI[key]=len(PR)-1
    k=PI[key]; return T([('q',k)+leafpar(T1,T2,c)],ties=[k])
def tnode(t,K,ys,ws,T1,T2,c):
    w0,c0=norm(ws,c)
    if t[0]=='L': return leaf(1 if t[1]==0 else 2+K['k0']-t[1],0,t[2:5])
    if t[0]=='H':
        b=t[1]
        if b==len(ys)+len(ws): x=(T1+T2)//2; return join('t',[tnode(t[2],K,ys,ws,T1,x,c),tnode(t[3],K,ys,ws,x,T2,c)])
        if b<len(ys): u,v=cut(ys,b); return join(f'y {b}',[tnode(t[2],K,u,ws,T1,T2,c),tnode(t[3],K,v,ws,T1,T2,c)])
        i=len(ws)-1-(b-len(ys)); u,v=cut(w0,i); return join(f'h {i}',[tnode(t[2],K,ys,u,T1,T2,c0),tnode(t[3],K,ys,v,T1,T2,c0)])
    if t[0]=='R':
        w,w2=t[1],t[2]; Ta=max(0,T1-(w*w//S+1)); Tb=max(0,T2-w2*w2//S)
        f=lambda x,s: NONE if x[0]=='E' else tnode(x,K,ys,[(s,w2,w)]+w0,Ta,Tb,w)
        return join(f'r {w} {w2}',[f(t[3],1),f(t[4],0),tnode(t[5],K,ys,w0,T1,T2,w2)])
    if t[0]=='T': return enter(t,w0,T1,T2,c0,K)
    raise SystemExit('tie node '+t[0])
roots=[]
for t,s in zip(d['trees'],(1,0)):
    st=([(s,S,S)],0,d['TM']*S,S); r=node(t,*st); roots.append(piece(st,r))
b={1:'true',0:'false'}
def nd(st): return '⟨['+', '.join(f'⟨{b[s]}, {lo}, {hi}⟩' for s,lo,hi in st[0])+f'], {st[1]}, {st[2]}, {st[3]}⟩'
def name(k): return f'(root {"true" if k==roots[0] else "false"} {d["TM"]})' if k in roots else f'n{n}{k}'
def lst(l): return '['+', '.join(l)+']'
def allp(l):   # what holds for all members of a list; a long list by hand, since simp takes quadratic time
    return 'by simp'+(f' [{", ".join(l)}]' if l else '') if len(l)<=200 else ''.join(f'List.forall_mem_cons.2 ⟨{x}, ' for x in l)+'List.forall_mem_nil _'+'⟩'*len(l)
def item(x):   # definitions, theorem, proof of the statement in terms of lists
    c,k=x
    if c=='q':
        df,inner,z,a,fs,_=PR[k]; sub=lst(f'q{n}{i}' for i in inner)
        o=[f'def q{n}{k} : Prob := {df}'],[f'noncomputable def a{n}{k} : Tr := tree% "{a}"']+[f'noncomputable def f{n}{k}{y} : Tr × Tr := (tree% "{u}", tree% "{v}")' for y,(u,v) in zip('abcdefghi',fs)]+[
          f'theorem r{n}{k} : q{n}{k}.run sc{n} {sub} {z} a{n}{k} {lst(f"f{n}{k}{y}" for y,_ in zip("abcdefghi",fs))} = true := by decide +kernel']
        return *o,f'theorem p{n}{k} : sc{n}.TieOK q{n}{k} := Prob.run_ok h{n} (by simp'+(f' [{", ".join(f"p{n}{i}" for i in inner)}]' if inner else '')+f') r{n}{k}'
    st,txt,sub,_,ties=P[k]
    return ([] if k in roots else [f'def n{n}{k} : Nd := {nd(st)}']),[f'noncomputable def t{n}{k} : Tr := tree% "{txt}"',
      f'theorem c{n}{k} : sc{n}.runT {lst(name(i) for i in sub)} {lst(f"q{n}{i}" for i in ties)} t{n}{k} {name(k)} = true := by decide +kernel'],(
      f'theorem k{n}{k} : sc{n}.Cl {name(k)} := SC.runT_ok h{n} (by simp'+(f' [{", ".join(f"k{n}{i}" for i in sub)}]' if sub else '')+') ('+allp([f"p{n}{i}" for i in ties])+f') c{n}{k}')
T_=f'tab{n}'; sc=f'def sc{n} : SC := ⟨{T_}.g, {T_}.p₁, {T_}.p₂, {T_}.h, {T_}.W, {d["T"]}, {max(d["L1"],0)}, {S1N}⟩'
IT=[('q',k) for k in range(len(PR))]+[('p',k) for k in range(len(P))]; wt=lambda x: PR[x[1]][5]*3+20 if x[0]=='q' else P[x[1]][3]
tot=sum(map(wt,IT)); fs=[[] for _ in range(NF)]; acc=0
for x in IT: fs[min(NF-1,acc*NF//tot)].append(x); acc+=wt(x)
def head(im,doc): return ''.join(f'import KSums.{i}\n' for i in im)+f'\n/-! # {doc} -/\n\nnamespace KSums\n'
gen='written by `kernel2/gentree.py`'; body=[item(x) for x in IT]; bx={x:b for x,b in zip(IT,body)}; opt='\nset_option maxRecDepth 100000\n\n'
if NF>1:
    open(f'{out}/Tree{n}0.lean','w').write(head(['TreeText',f'Data{n}'],f'The search of box {n}: constants, nodes and tie problems, {gen}')+opt+sc+'\n\n'+'\n'.join(l for b in body for l in b[0])+'\n\nend KSums\n')
    for i,f in enumerate(fs,1):
        open(f'{out}/Tree{n}{i}.lean','w').write(head([f'Tree{n}0'],f'The search tree of box {n}, part {i}, {gen}')+opt+'\n\n'.join('\n'.join(bx[x][1]) for x in f)+'\n\nend KSums\n')
    h=head(['TieSound']+[f'Tree{n}{i}' for i in range(1,NF+1)],f'The search tree of box {n}, its pieces put together, {gen}')+(opt.rstrip()+'\n' if len(PR)>500 else '')   # long lists of tie problems
else: h=head(['TieSound','TreeText',f'Data{n}'],f'The search tree of box {n}, {gen}')+opt+sc+'\n\n'+'\n\n'.join('\n'.join(b[0]+b[1]) for b in body)+'\n'
h+=f'\ntheorem h{n} : nth sc{n}.h 0 = 0 := by decide +kernel\n\ntheorem top{n} : sc{n}.top {d["TM"]} {d["jr"]} = true := by decide +kernel\n\n'+'\n'.join(b[2] for b in body)+'\n'
h+=f'\n/-- The two first nodes of box {n}. -/\ntheorem search{n} : sc{n}.Cl (root true {d["TM"]}) ∧ sc{n}.Cl (root false {d["TM"]}) := ⟨k{n}{roots[0]}, k{n}{roots[1]}⟩\n\nend KSums\n'
open(f'{out}/Tree{n}.lean','w').write(h)
print(n,'pieces',len(P),'nodes',sum(p[3] for p in P),'largest',max(p[3] for p in P),'; tie problems',len(PR),'nodes',sum(p[5] for p in PR),'largest',max([p[5] for p in PR]+[0]))
