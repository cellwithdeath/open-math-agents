"""Small fixed orders: exact complementary valuations, plus bounded direct witnesses.
A complete row is one finite cover of an unbounded tail, never a sample of totals."""
from math import factorial,lcm,prod,isqrt
from functools import lru_cache
from itertools import product

def vp(a,p):
 v=0
 while a%p==0:a//=p;v+=1
 return v

def data(k):
 F=factorial(k-1);div=tuple(i for i in range(1,F+1) if F%i==0);ps=tuple(p for p in range(2,k) if all(p%i for i in range(2,isqrt(p)+1)));exp=tuple(vp(F,p)+1 for p in ps);mods=tuple(p**j for p,j in zip(ps,exp));M=prod(mods);vals=tuple(tuple(vp(d,p) for p in ps) for d in div)
 small=[]
 for p,cap,Q in zip(ps,exp,mods):
    local=[]
    for r in range(Q):
        vs=[min(cap,vp(Q+r+i,p)) for i in range(k)];s=sum(vs);local.append(tuple(min(cap,s-v) for v in vs))
    small.append(local)
 return F,div,ps,mods,M,vals,small

def gaps(k,A):
 F,div,ps,mods,M,vals,small=data(k);full=(1<<len(ps))-1
 @lru_cache(None)
 def bitvec(sign):
    dp=[{} for _ in range(A+1)];dp[0][0]=1
    for i in range(k):
        opts=[]
        for d,vs in zip(div,vals):
            if d>A-k+1:break
            if any(e>s[i] for e,s in zip(vs,sign)):continue
            mask=sum((1<<j) for j,(e,s) in enumerate(zip(vs,sign)) if e==s[i]);opts.append((d,mask))
        nxt=[{} for _ in range(A+1)]
        for s,g in enumerate(dp):
            if not g:continue
            for d,m in opts:
                if s+d+k-1-i>A:break
                nd=nxt[s+d]
                for prior,v in g.items():key=prior|m;nd[key]=nd.get(key,0)|(v<<(i*d))
        dp=nxt
    return dp[A].get(full,0)
 bank=[bitvec(tuple(s[t%Q] for s,Q in zip(small,mods))) for t in range(M)];mask=(1<<A)-1;gaps=[]
 for u in range(M):
    row=0
    for j in range(k-1):row|=bank[(u-j)%M]>>(A*j)
    gaps.append(mask&~row)
 return M,gaps

def prefix(k,nlo,nhi):
 F=factorial(k);vals=[x for x in range(1,min(nhi,F)+1) if not F%x];dp={1:1};mask=(1<<(nhi+1))-1
 for _ in range(k):
    nd={}
    for P,bit in dp.items():
        for d in vals:
            q=lcm(P,d);nd[q]=nd.get(q,0)|(bit<<d)&mask
    dp=nd
 miss=[n for n in range(nlo,nhi+1) if dp.get(F,0)>>n&1==0]
 for n in miss:
    found=False
    for t in range(2,n//k+2):
        P=prod(range(t,t+k));ds=[d for d in range(1,n-k+2) if P%d==0];dp={1:1}
        for _ in range(k):
            nd={}
            for v,bit in dp.items():
                for d in ds:
                    p=lcm(v,d);nd[p]=nd.get(p,0)|(bit<<d)&((1<<(n+1))-1)
            dp=nd
        if dp.get(P,0)>>n&1:found=True;break
    if not found:return False,n
 return True,None
if __name__=='__main__':
 import sys
 k=int(sys.argv[1]);slopes=list(map(int,sys.argv[2:]));
 for A in slopes:
    M,g=gaps(k,A);count=sum(v.bit_count() for v in g);print(k,A,'period',M*A,'missing',count,flush=True)
    if not count:
        print('prefix',prefix(k,2**k-2,(k-1)*A-k*(k-1)//2),flush=True);break
