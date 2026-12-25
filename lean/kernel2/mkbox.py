# mkbox.py NAME [OUTDIR] [ROWS=n] [NOTREE=1] [key=value for box.py] : all Lean files of one box of the cover.
# NAME: C01..C25 (bias boxes), S01..S07 (source boxes); mkbox.py list prints the list; mkbox.py cover writes KSums/CoverAll.lean.
# Files: DataNAME (numbers), RunNAME0 (small checks and base rows), RunNAME1.. (rows of the table), TreeNAME* (gentree.py), BoxNAME (the theorem).
import sys,os,pickle,subprocess
from fractions import Fraction as F
from math import isqrt
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE)
import cover
BOX=[l.split() for l in """.25 .256 128
.256 .264 128
.264 .271 128
.271 .277 128
.277 .281 128
.281 .286 128
.286 .29 128
.29 .294 128
.294 .297 128
.297 .299 128
.299 .304 256
.304 .307 256
.307 .309 256
.309 .311 256
.311 .313 256
.313 .315 256
.315 .316 256
.316 .31775 256
.31775 .318 256
.318 .32 256
.32 .322 256
.322 .325 256
.325 .326 256
.326 .331 256
.331 1/3 256""".split('\n')]
SRC=[l.split() for l in """1/3 .35
.35 .37
.37 .39
.39 .41
.41 .44
.44 .4706
.47 .5""".split('\n')]
TRI=set(range(17,26))   # boxes whose tree has triple-zone leaves
PS=F(31767221,10**8)   # just above the crossing p = (1-p)^3
kv=dict(a.split('=',1) for a in sys.argv[2:] if '=' in a); pos=[a for a in sys.argv[2:] if '=' not in a]
OUT=pos[0] if pos else HERE+'/../KSums'
q=lambda x: str(F(x)) if F(x).denominator==1 else f'{F(x).numerator} / {F(x).denominator}'
def up(x,n): return F(-((-x.numerator*10**n)//x.denominator),10**n)
def dn(x,n): return F((x.numerator*10**n)//x.denominator,10**n)
def rootup(x,n=5): r=F(isqrt(int(x*10**(2*n)))+1,10**n); assert r*r>=x; return r
def star(p2):   # B, beta and the largest L1 (four decimals) allowed by starOK_of with h = 1/4
    B=up(p2/(1-p2)+F(1,10**6),5); be=rootup(B); f=lambda L:(1+B*(1-B)/2)*(B*L)+B*(1+B)/2*be*(1-(1+B)*L/2)
    assert B*(1+B)/2*be<F(1,4) and p2<B*(1-p2); L=F(1,2)
    while f(L)>=F(1,4): L-=F(1,10**4)
    return B,be,L
HI=F(8,25); src=lambda p1: F(6,25) if p1>=HI else F(1,4)   # source bound h; from .32 on the transformed bias reaches 1/2, where 1/4 is attained
eps=lambda p1: 0 if p1>=HI else F(1,10**6)
def above(p1,p2):   # constants of starOK_above, for boxes above the crossing, with the largest L1 (four decimals)
    b=p1/(1-p1); B=up(p2/(1-p2)+eps(p1),5); L=F(1,10) if p1<HI else F(1,2); h=src(p1)
    while True:
        A=up(max(F(0),(b*L-(b-(1-p1)**2))/L)+F(1,10**6),5); be=rootup(A); f=lambda x:(1+B*(1-B)/2)*(A*x)+B*(1+B)/2*be*(1-(1+A)*x/2)
        if A<=F(1,2) and f(L)<h and f(F(0))<h: return b,A,B,be,L
        L-=F(1,10**4)
def triple(p1,p2):   # constants of tripleOK_of with the largest s1 (four decimals, at most 0.0999)
    B=up(p2/(1-p2)+eps(p1),5); x=up((1-p1)/p1+F(1,10**6),5); be=rootup(x); m=dn(p1/(1-p1)-F(1,3),6); s=F(999,10000)
    while s>0:
        u=up((1-p1)*s/((1-p1)*s+p1),6); R=m*m/(m*m+s*B*(1-B)); g=lambda u:(1+B*(1-B)/2)*(x*u)+B*(1+B)/2*be*(1-(1+x)*u/2)
        if m>0 and x*u<=F(1,4) and g(F(0))<R and g(u)<R: return B,x,be,s,u,m
        s-=F(1,10**4)
    return None
def par(name):
    i=int(name[1:]); 
    if name[0]=='S': p1,p2=map(F,SRC[i-1]); return dict(p1=p1,p2=p2,G=128,K0=16,ST=.06,t=F(1,4) if i<7 else F(6,25),L1=F(-1),s1=F(-1),GEN=0)
    p1,p2,G=BOX[i-1]; p1,p2=F(p1),F(p2); t=p2+F(1,10**8) if p2<PS else PS+F(1,10**8)
    if p1>PS: t=up((1-p1)**3,8)+F(1,10**8)
    return dict(p1=p1,p2=p2,G=int(G),t=t,L1=above(p1,p2)[4] if p1>PS else star(p2)[2],s1=triple(p1,p2)[3] if i in TRI else F(-1),TBR=1500 if i>20 else 2000 if i>17 else 3000,THREE=int(p2==F(1,3)))
def main(name):
    k=par(name); pk=f'{cover.X}/{name}.pkl'; a={x:y for x,y in k.items() if x not in('p1','p2')}; a.update({x:v for x,v in kv.items() if x not in('ROWS','NOTREE','FILES','CHUNK')})
    r=cover.run(str(k['p1']),str(k['p2']),out=pk,MAXO=1,timeout=300,**a); print({x:r.get(x) for x in('state','nodes','open','ties','nested','look','entries')})
    if r['state']!='OK': sys.exit(r['log'][-1500:])
    w=lambda f,s: open(f'{OUT}/{f}.lean','w').write(s)
    w('Data'+name,subprocess.run([sys.executable,HERE+'/gen.py',pk,name],capture_output=True,text=True,check=True).stdout)
    d=pickle.load(open(pk,'rb')); K=len(d['h'])-1; N=len(d['BR'])-1; sz=int(kv.get('ROWS',20 if k['G']==128 else 12)); T=f'tab{name}'; n=name
    w(f'Run{n}0',f'''import KSums.Data{n}

/-! # Kernel checks of table {n}: everything but the rows of the table -/

namespace KSums

set_option maxRecDepth 100000

theorem half{n} : Nat.ble (2 * {T}.p₂) SS = true := by decide +kernel
theorem small{n} : {T}.small = true := by decide +kernel
theorem bdcheck{n} : bd{n}.check {T}.g {T}.p₁ {T}.p₂ = true := by decide +kernel
theorem sinerr{n} : Nat.ble (bd{n}.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bd{n}.et = true := by decide +kernel
theorem len{n} : Nat.ble {T}.W.length ({T}.K + 1) = true := by decide +kernel
theorem cant{n} : cantRow {T}.g {T}.p₂ (nth {T}.b 0) = true := by decide +kernel
theorem pos{n} : Nat.blt 0 (nthB (bd{n}.f * {T}.g.G) br{n} 0).m = true := by decide +kernel
theorem fits{n} : bd{n}.fits {T}.g br{n} {K} {N} {T}.h {T}.bi = true := by decide +kernel
theorem baserows{n} : bd{n}.rows {T}.g {T}.p₂ br{n} {T}.b 0 {N} = true := by decide +kernel

end KSums
''')
    ch=[(a,min(sz,K-a)) for a in range(0,K,sz)]
    for i,(a,m) in enumerate(ch,1): w(f'Run{n}{i}',f'''import KSums.Data{n}

/-! # Kernel checks of table {n}: rows from {a}, {m} of them -/

namespace KSums

theorem rows{n}{i} : {T}.rows {a} {m} = true := by decide +kernel

end KSums
''')
    rc=''.join(f'    rcases Nat.lt_or_ge k {a+m} with h | h\n    · exact ⟨{a}, {m}, by omega, by omega, rows{n}{i}⟩\n' for i,(a,m) in enumerate(ch[:-1],1))+f'    exact ⟨{ch[-1][0]}, {ch[-1][1]}, by omega, by omega, rows{n}{len(ch)}⟩\n'
    side='inl' if k['G']==128 else 'inr'
    runs=f'''theorem runs{n} : Runs {T} bd{n} br{n} {N} where
  half := half{n}
  bd := bdcheck{n}
  sine := ⟨Or.{side} ⟨rfl, rfl⟩, sinerr{n}⟩
  small := small{n}
  rows := fun k hk => by
    have hk : k < {K} := hk
{rc}  len := len{n}
  cant := cant{n}
  base := fun j hj => ⟨0, {N}, by omega, by omega, baserows{n}⟩
  fits := fits{n}
  pos := pos{n}
'''
    imp='import KSums.Boxes\n'+('' if n[0]=='S' else 'import KSums.Half\n' if k['p1']<HI else 'import KSums.BoxS07\n')+''.join(f'import KSums.Run{n}{i}\n' for i in range(len(ch)+1))+f'import KSums.Tree{n}\n'
    if n[0]=='S': body=f'''/-- **Source box {n}**: every signed sum at a bias in `[{q(k['p1'])}, {q(k['p2'])}]` is nonnegative with probability at least `{k['t']}`. -/
theorem source{n} (b : ℝ) (h1 : {q(k['p1'])} ≤ b) (h2 : b ≤ {q(k['p2'])}) (l : List ℝ) : {q(k['t'])} ≤ pr b l 0 := by
  refine runs{n}.source (C := sc{n}) rfl ?_ ?_ (by linarith) (by linarith) ?_ (by linarith) rfl rfl top{n} search{n} l
  all_goals norm_num [{T}, sc{n}, SS]
  all_goals linarith
'''
    else:
        B,be,L=star(k['p2']) if k['p1']<PS else (0,0,0); ka=F(1,10**8)
        if k['s1']>0:
            B3,x,b3,s,u,m=triple(k['p1'],k['p2']); assert s==k['s1']
            tr=f'(tripleOK_of (B := {q(B3)}) (x := {q(x)}) (β := {q(b3)}) (u₁ := {q(u)}) (m := {q(m)})'+f' (by norm_num [box{n}])'*15+')'
            hs=f'(Or.inr (by norm_num [box{n}, sc{n}]))'
        else: hs='(Or.inl rfl)'; tr=f'(fun _ _ => ⟨1, one_pos, fun _ _ _ => tripleOK_neg (by norm_num [box{n}])⟩)'
        tg=f'(fun p _ h => target_lt (by norm_num [box{n}]) p h)' if k['p2']<PS else f'(fun p _ h => target_cross (c := {q(PS)}) (by norm_num [box{n}]) (by norm_num [box{n}]) p (h.trans (by norm_num [box{n}])))'
        e=f'(by norm_num [box{n}])'; e2=f'(by norm_num [box{n}, {T}, sc{n}, SS])'
        if k['p1']>PS:
            b1,A,B,be,L=above(k['p1'],k['p2']); tg=f'(fun p h h2 => target_above (by norm_num [box{n}]) p h (h2.trans (by norm_num [box{n}])))'; assert L==k['L1']
            nm=f'(by norm_num [box{n}] at h1; linarith) (by norm_num [box{n}] at h2; linarith)'; hf=f'(fun b _ h1 h2 => half_all b {nm})' if k['p1']<HI else f'(fun b _ h1 h2 => sourceS07 b {nm})'
            zone=f'''  runs{n}.boxOkStar (C := sc{n}) (X := box{n}) rfl ({q(ka)}) {e} {e} {e} {e}
    {e2} {e2}
    {hf}
    (starOK_above (b₁ := {q(b1)}) (A := {q(A)}) (B := {q(B)}) (β := {q(be)})'''+f' {e}'*15+')'
        else: zone=f'''  runs{n}.boxOk (C := sc{n}) (X := box{n}) rfl ({q(B)}) ({q(be)}) ({q(ka)}) {e} {e} rfl {e}
    {e2} {e2}
    (fun b h1 h2 => half_all b h1 (by norm_num [box{n}] at h2; linarith))
    {e} (by norm_num) (by norm_num) (by norm_num) {e} (by norm_num) {e}'''
        body=f'''/-- Biases, target, source bound, star and triple zone of box {n}. -/
noncomputable def box{n} : Box := ⟨{q(k['p1'])}, {q(k['p2'])}, {q(k['t'])}, {q(src(k['p1']))}, {q(k['L1'])}, {q(k['s1'])}⟩

/-- **Everything that `Cover` asks of the box `[{q(k['p1'])}, {q(k['p2'])}]`.** -/
theorem box{n}_ok : box{n}.Ok :=
{zone}
    {tr}
    (by norm_num) {tg}
    {e2} {e2} {hs} top{n} search{n}
'''
    w('Box'+n,f'{imp}\n/-! # Box {n}, written by `kernel2/mkbox.py` -/\n\nnamespace KSums\n\n{runs}\n{body}\nend KSums\n')
    if 'NOTREE' not in kv: print(subprocess.run([sys.executable,HERE+'/gentree.py',pk,n,OUT]+[f'{x}={kv[x]}' for x in('CHUNK','FILES') if x in kv],capture_output=True,text=True))
def coverfile():
    ns=[f'C{i:02d}' for i in range(1,len(BOX)+1)]; P=F(BOX[-1][1])
    e='cover_nil _'
    for n,b in reversed(list(zip(ns,BOX))): e=f'cover_cons (b := {q(F(b[1]))}) box{n} box{n}_ok rfl <|\n    '+e
    s=''.join(f'import KSums.Box{n}\n' for n in ns)+f'''import KSums.OfCover

/-! # The whole cover, written by `kernel2/mkbox.py cover` -/

namespace KSums

/-- **The certificate**: {len(ns)} boxes cover `[1/4, {q(P)})`. -/
theorem cover_all : Cover ({q(P)}) :=
    {e}

/-- **The threshold**, with no hypothesis left. -/
theorem threshold : Threshold := threshold_of_cover (by norm_num) (by norm_num) cover_all

/-- **The exact minimum** for `k / n` in `(1/4, {q(P)})`. -/
theorem exactMinimum : ExactMinimum ({q(P)}) := exactMinimum_of_cover (by norm_num) cover_all

/-- **Theorem A** on `[1/4, {q(P)})`. -/
theorem theoremA : TheoremA ({q(P)}) := theoremA_of_cover (by norm_num) cover_all

/-- **The lower bound of Theorem A**, for every bias in `[1/4, {q(P)})` and every finite list. -/
theorem theoremABound : TheoremABound ({q(P)}) := bound_of_core (by norm_num) (core_of_parts part1 part2 part3 cover_all) part10

end KSums
'''
    open(f'{OUT}/CoverAll.lean','w').write(s)
def halffile():
    s=''.join(f'import KSums.BoxS{i:02d}\n' for i in range(1,7))+f'''
/-! # The source bound on the whole range of transformed biases, written by `kernel2/mkbox.py half` -/

namespace KSums

theorem half_all (b : ℝ) (h1 : 1 / 3 ≤ b) (h2 : b ≤ {q(SRC[5][1])}) (l : List ℝ) : 1 / 4 ≤ pr b l 0 := by
'''
    for i,(a,b) in enumerate(SRC[:5],1): s+=f'  rcases le_total b ({q(b)}) with h | h\n  · exact sourceS{i:02d} b (by linarith) h l\n'
    s+=f'  exact sourceS06 b h h2 l\n\nend KSums\n'; open(f'{OUT}/Half.lean','w').write(s)
if __name__=='__main__':
    n=sys.argv[1]
    if n=='list':
        for i in range(1,len(SRC)+1): print(f'S{i:02d}',{a:str(b) for a,b in par(f'S{i:02d}').items()})
        for i in range(1,len(BOX)+1): print(f'C{i:02d}',{a:str(b) for a,b in par(f'C{i:02d}').items()})
    elif n=='cover': coverfile()
    elif n=='half': halffile()
    else: main(n)
