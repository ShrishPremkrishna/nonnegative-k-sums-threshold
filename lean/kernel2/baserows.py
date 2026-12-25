# baserows.py: base rows in the integer arithmetic of KSums/BaseCheck.lean, term by term
from math import isqrt
DD=1<<60; SS=1<<40
piI=(3622009729038561421,3622009729038561422)
def cdiv(a,b): return -(-a//b)
def add(I,J): return (I[0]+J[0],I[1]+J[1])
def sub(I,J): return (I[0]-J[1],I[1]-J[0])
def mul(I,J):
    c=[a*b for a in I for b in J]; return (min(c)//DD,cdiv(max(c),DD))
def inv(I): return (DD*DD//I[1],cdiv(DD*DD,I[0]))
def frac(a,b): return (a*DD//b,cdiv(a*DD,b))
one=(DD,DD)
def sqr(c,n,s):
    for _ in range(n): s=s*s//DD+c
    return s
def expUp(x):
    y=x>>24; return sqr(1,24,DD+y*y//(2*DD)+1-y) if y<=DD else DD
def expLo(x): return sqr(0,24,max(0,DD-((x>>24)+1)))
def expN(I): return (expLo(max(I[1],0)),expUp(max(I[0],0)))
def cosint(M,prec=200):   # sin(2 pi j/M) for all j, exact rational arithmetic by series, scale 2^prec
    from mpmath import mp,mpf,sin,pi,floor,cos
    mp.prec=prec
    c1=int(floor((1-cos(2*pi/M))*DD+mpf(.5))); s0=int(floor(sin(2*pi/M)*DD+mpf(.5)))
    return [int(floor((sin(2*pi*j/M)+1)*DD+mpf(.5))) for j in range(M)],c1,s0
class Base:
    def __init__(s,P1,P2,G,I0,I1,L,f):
        s.P1,s.P2,s.G,s.I0,s.I1,s.L,s.f=P1,P2,G,I0,I1,L,f; s.M=f*L*G; s.q=s.M//4; assert 4*s.q==s.M
        s.T,s.c1,s.s0=cosint(s.M); s.e=3
        s.et=s.M*(2*s.e+4*6*DD//10**12)+1   # error of the table, d = 5e-12 with room
        s.V=(P1*(SS-P1)*DD//(SS*SS),cdiv(P2*(SS-P2)*DD,SS*SS)); s.P=(P1*DD//SS,cdiv(P2*DD,SS)); s.F=f*G
    def sin(s,j): x=s.T[j%s.M]; return (x-DD-s.et,x-DD+s.et)
    def cos(s,j): return s.sin(j+s.q)
    def coef(s,n,g,k):
        w=frac(2*n-k,2*n*n)
        return w if k%2==0 else add(mul(w,mul(s.cos(k*g),inv(s.sin(k*g)))),mul(frac(2,4*n*n),inv(s.sin(g))))
    def t(s,k): return mul(frac(2*k,s.L),piI)
    def gau(s,k): t=s.t(k); return expN(mul(mul(s.V,mul(t,t)),frac(1,2)))
    def dd(s,x):
        Q=sub(one,s.P); P2=mul(s.P,s.P); Q2=mul(Q,Q); x2=mul(x,x)
        return add(add(mul(mul(s.V,s.V),mul(x2,frac(1,8))),mul(mul(s.V,sub(Q,s.P)),mul(x,frac(1,6)))),mul(mul(s.V,add(mul(P2,P2),mul(Q2,Q2))),mul(mul(x2,x),frac(1,120))))
    def errU(s,m,k):
        F=s.F; t=s.t(k); a=mul(mul(s.V,sub(one,s.cos(k*m))),frac(F*F,m*m))
        return min(mul(mul(s.dd(mul(t,frac(m,F))),mul(t,t)),expN(mul(a,sub(one,frac(m*m,F*F)))))[1],add(expN(a),s.gau(k))[1])
    def row(s,m,n):   # coefficients, SA, K
        g=s.M//(4*n); As=[]; acc=0
        for k in range(1,2*n):
            C=s.coef(n,g,k); X=mul(C,s.gau(k)); A=max(0,(X[0]+X[1])//2); As.append(A)
            acc+=max(X[1]-A,A-X[0])+cdiv(max(-C[0],C[1])*s.errU(m,k),DD)
        SA=sum(As); return As,SA,DD//2-acc-(DD//(2*n)+1)-(SA*s.et//DD+1)
    def trig(s,As,SA,K,i):
        if 2*s.I0>s.L*s.G+2*i: return 0
        u=s.f*(i+s.M-s.I0); c=sum(A*s.T[(k*u+(3*s.q if k%2==0 else 0))%s.M] for k,A in enumerate(As,1))
        U=s.L*s.G+2*i-2*s.I0; return max(0,(((K*DD+c)//DD)-SA-expUp(U*U*DD//(2*s.G*s.G)))//(DD>>16))
    def cant(s,i):
        a=max(0,i-s.I0)**2; return a*SS*SS*65536//(a*SS*SS+s.P2*(SS-s.P2)*s.G**2)
    def rows(s,ms):   # rows[0] is Cantelli, rows[j] belongs to ms[j-1] and includes all before
        R=[[min(65535,s.cant(i)) for i in range(s.I1+1)]]; D=[]
        for m,n in ms:
            As,SA,K=s.row(m,n); D.append((m,n,s.M//(4*n),As,SA,K)); r=[]; x=0
            for i in range(s.I1+1): x=max(x,R[-1][i],min(65535,s.trig(As,SA,K,i))); r.append(x)
            R.append(r)
        return R,D
