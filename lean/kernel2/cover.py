# KS_SCRATCH: folder with the binary `search` (from search.cpp), also for the pickles
# cover.py: one bias box through table and C++ search.  run(p1,p2,**kw) -> dict
import subprocess,sys,os,re,uuid
from fractions import Fraction as F
S=1<<40; X=os.environ.get('KS_SCRATCH','scratch'); HERE=os.path.dirname(os.path.abspath(__file__))
def run(p1,p2,out=None,h=F(1,4),L1=None,s1=None,t=None,timeout=60,**kw):
    k=dict(G=256,K0=32,ST=.03,FM=3,GEN=1,CPL=1,TLEV=2,TBR=3000,MAXN=3000000,PROG=0); k.update(kw); n=f'{X}/run{uuid.uuid4().hex[:12]}'
    cmd=[sys.executable,HERE+'/box.py',str(p1),str(p2),str(t),str(L1),str(s1)]+[f'{a}={b}' for a,b in k.items()]+[f'CPP={os.environ.get("KS_SEARCH",X+"/search")}',f'TAB={n}.tab']+([f'OUT={out}'] if out else [])
    try: r=subprocess.run(cmd,capture_output=True,text=True,timeout=timeout); r=r.stdout+r.stderr
    except subprocess.TimeoutExpired as e: r=(e.stdout or b'').decode()+'\nTIMEOUT'
    m=re.findall(r'^(OK|FAIL|STOPPED|\.\.\.) nodes (\d+) .*?open (\d+) ties (\d+) .*?look (\d+) .*?largest ok (\d+)',r,re.M); z=re.search(r'table (\d+)x(\d+)',r); q=re.findall(r'nested tries \d+ ok (\d+)',r)
    if os.path.exists(n+'.tab'): os.remove(n+'.tab')
    if not m: return dict(p1=p1,p2=p2,state='?',log=r[-300:])
    m=m[-1]; H,N=int(z[1]),int(z[2]); lk=int(m[4])
    return dict(p1=p1,p2=p2,state=m[0],nodes=int(m[1]),open=int(m[2]),ties=int(m[3]),nested=int(q[0]) if q else 0,look=lk,entries=H*N,cost=round((H*N*.3+lk*.35)/1000),t=str(t),L1=str(L1),s1=str(s1),log=r)
