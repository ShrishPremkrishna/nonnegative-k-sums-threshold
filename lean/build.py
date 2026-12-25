#!/usr/bin/env python3
# build.py FILE ... : builds KSums/FILE.lean and all it imports through the job queue (lc.sh), level by level; files whose .olean is newer than
# their source and their imports are skipped. Prints the time of every file built and all errors and warnings.
import re,os,subprocess,sys,time
os.chdir(os.path.dirname(os.path.abspath(__file__))); os.makedirs('.out/KSums',exist_ok=True); dep={}; lev={}
src=lambda f:f'KSums/{f}.lean'; ol=lambda f:f'.out/KSums/{f}.olean'; T=lambda x:os.path.getmtime(x) if os.path.exists(x) else 0
def go(f):
    if f in lev: return lev[f]
    dep[f]=re.findall(r'(?m)^import KSums\.(\w+)',open(src(f)).read()); lev[f]=1+max([go(d) for d in dep[f]]+[0]); return lev[f]
for f in sys.argv[1:]: go(f)
new=set(); bad=False
for k in sorted(set(lev.values())):
    todo=[f for f in sorted(lev) if lev[f]==k and (T(ol(f))<T(src(f)) or any(d in new for d in dep[f]))]
    if not todo: continue
    for f in todo:
        if os.path.exists(ol(f)): os.remove(ol(f))
    t=time.time(); subprocess.run(['./lc.sh']+todo,stdout=subprocess.DEVNULL,stdin=subprocess.DEVNULL); new|=set(todo)
    print(f'level {k}: {len(todo)} files, {time.time()-t:.0f} s: '+' '.join(todo),flush=True)
    for f in todo:
        l=open(f'.out/{f}.log').read() if os.path.exists(f'.out/{f}.log') else 'no log'
        if l.strip() or not os.path.exists(ol(f)): print('==',f,l[:3000],flush=True); bad|='error' in l or not os.path.exists(ol(f))
    if bad: sys.exit('FAIL')
print('OK')
