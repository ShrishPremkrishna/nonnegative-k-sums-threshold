# tree.py: reads the tree that search.cpp writes (preorder tokens) as the nested tuples of box.py:
# ('e',) ('t',) ('l',si,j,r2,r1) ('h',i,A,B) ('r',w,A,B,C) and a tie ('T',prob,A,[faces]) with prob a dict(k,d,sg,st,g,sig,u,v0) (u: the variables as forms in the signed weights, largest first, and the outer variables) and
# tie trees ('E',) ('L',why,j,r2,r1) ('H',i,A,B) ('R',w,w2,A,B,C).  No recursion, so the depth does not matter.
from fractions import Fraction as F
def read(fn):
    it=iter(open(fn).read().split()); n=lambda: int(next(it)); roots=[]; stack=[]   # stack entries: [head tuple, children missing, children]
    def close(t):
        while stack:
            s=stack[-1]; s[2].append(t)
            if len(s[2])<s[1]: return
            stack.pop(); h=s[0]; c=s[2]; t=h+(c[0],c[1:]) if h[0]=='T' else h+tuple(c)
        roots.append(t)
    for a in it:
        if a in ('e','t','E'): close((a,))
        elif a in ('l','L'): close((a,n(),n(),n(),n()))
        elif a in ('h','H'): stack.append([(a,n()),2,[]])
        elif a=='r': stack.append([(a,n()),3,[]])
        elif a=='R': stack.append([(a,n(),n()),3,[]])
        elif a=='T':
            k,d=n(),n(); sg=[n() for _ in range(k)]; m=n(); st=[n() for _ in range(m)]
            g=[[F(n(),n()) for _ in range(d)] for _ in range(m)]; sig=[F(n(),n()) for _ in range(d)]; od=n(); u=[[n() for _ in range(od)] for _ in range(d)]; v0=[n() for _ in range(1<<k)]
            stack.append([(a,dict(k=k,d=d,sg=sg,st=st,g=g,sig=sig,u=u,v0=v0)),1+2*d,[]])
        else: raise SystemExit('token '+a)
    assert not stack and len(roots)==2
    return roots
