# gen.py PKL NAME : the numbers of one box as Lean definitions, KSums/DataNAME.lean on stdout
import pickle,sys
d=pickle.load(open(sys.argv[1],'rb')); n=sys.argv[2]
pk=lambda r,b=16: sum(int(v)<<(b*i) for i,v in enumerate(r))
W,h,H,B=d['W'],d['h'],len(d['h']),d['BB']; L=lambda x: '['+', '.join(map(str,x))+']'
o=['import KSums.Checks','',f'/-! # Numbers of box {n}, written by `kernel2/gen.py` -/','','namespace KSums','']
for k in range(H): o.append(f'def w{n}{k} : ℕ := 0x{pk(W[k]):x}')
for k,r in enumerate(d['BR']): o.append(f'def b{n}{k} : ℕ := 0x{pk(r):x}')
c=[]
for k in range(H-1):
    al,be,ga,de,xl,xh=d['cells'][k]; c.append('⟨%d, %d, %d, %d, %d, %d, %d, %d⟩'%(h[k]<<20,h[k+1]<<20,al,be,ga,de,xl,xh or 0))
o.append(f'def tab{n} : TabData where\n  g := ⟨{d["G"]}, {d["I0"]}, {d["NZ"]-1}⟩\n  K := {H-1}\n  p₁ := {d["P1"]}\n  p₂ := {d["P2"]}\n  h := {L(x<<20 for x in h)}\n  cell := {L(c)}\n  J := {L(d["J"])}\n  W := {L(f"w{n}{k}" for k in range(H))}\n  bi := {L(d["bi"])}\n  b := {L(f"b{n}{k}" for k in range(len(d["BR"])))}')
o.append(f'def bd{n} : BD := ⟨{B.L}, {B.f}, {B.M}, {B.q}, sinT, {B.et}, ⟨{B.V[0]}, {B.V[1]}⟩, ⟨{B.P[0]}, {B.P[1]}⟩⟩')
o.append(f'def br{n} : List BRow := [⟨{B.F}, 0, 0, [], 0, 0⟩, '+', '.join(f'⟨{m}, {nn}, {g}, {L(As)}, {SA}, {K}⟩' for m,nn,g,As,SA,K in d['BDat'])+']')
o+=['','end KSums']; s='\n'.join(o)
if '--sine' in sys.argv:
    print('import KSums.Checks\n\nnamespace KSums\n\n/-- The sine table of length 1920. -/\ndef sinT : ℕ := 0x%x\n\ntheorem sinT_ok : sinOK sinT %d %d DD %d %d %d = true := by decide +kernel\n\nend KSums'%(pk(B.T,64),B.M,B.q,B.c1,B.s0,B.e))
else: print(s.replace('import KSums.Checks','import KSums.SineData' if B.M==1920 else 'import KSums.SineDataU').replace('sinT','sinT' if B.M==1920 else 'sinU'))
