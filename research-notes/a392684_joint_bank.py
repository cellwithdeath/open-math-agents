"""Joint slope/moment digit allocation for A392684. Paper cutoff is asymptotic in
computer capacity: this demonstration instead checks real original witnesses at moderate k.
"""
from math import factorial,prod,lcm,isqrt
from functools import lru_cache
from random import Random

@lru_cache(None)
def config(k,r=None):
    h=k//2;m=(k-1)//4;r=41*k//100 if r is None else r
    bb=sorted((list(range(2,m+1))*2))[-r:];assert len(bb)==r
    W=1;ds=[]
    for b in bb:ds.append((W,b));W*=b
    slack=W//16; A=k+h-1+sum(w*(b+1)-2 for w,b in ds)+slack
    C=[factorial(i)*factorial(k-1-i) for i in range(k)];ps=[p for p in range(2,k) if all(p%i for i in range(2,isqrt(p)+1))]
    prm=[]
    for p in ps:
        q=p
        while q*p<=k:q*=p
        def part(v):
            e=1
            while v%p==0:e*=p;v//=p
            return e
        prm.append((p,q,[part(c) for c in C]))
    assert all(factorial(m)**3 and c%factorial(m)**3==0 for c in C)
    return h,ds,slack,A,C,prm

def solve(k,n,r=None,shift=0):
    h,rad,S,A,C,prm=config(k,r);a=A-shift;assert 0<=shift<=S//2
    T=(n+a//2)//a;t=T-h
    if t<1:return None
    d=[1]*k
    for p,q,cs in prm:
        i=(-t)%(q*p)
        if i>=k:i=(-t)%q
        d[i]*=cs[i]
    Y=S-shift-(sum(d)-k)
    if Y<0:return None
    free={i for i,b in enumerate(d) if b==1}
    for f in range(k-1):
        if f not in free or f+1 not in free:continue
        un=free-{f,f+1};pairs=sorted((i for i in range(h) if i in un and i+h in un),key=lambda i:abs(2*i-h),reverse=True)
        if len(pairs)<len(rad):continue
        pairs=pairs[-len(rad):];row=d.copy();u=Y;row[f],row[f+1]=h,1
        for i,(D,b) in zip(pairs,rad):
            u,y=divmod(u,b);row[i],row[i+h]=D*(b+y),D
        assert not u and sum(row)==a
        lo=sum((i-h)*v for i,v in enumerate(row));Z=n-a*T-lo
        if not 0<=Z<h*prod(b for D,b in rad):continue
        Z,v=divmod(Z,h);row[f]-=v;row[f+1]+=v
        for i,(D,b) in zip(pairs,rad):Z,z=divmod(Z,b);row[i]-=D*z;row[i+h]+=D*z
        xs=[v*(t+i) for i,v in enumerate(row)]
        assert not Z and all(c%x==0 for c,x in zip(C,row)) and len(xs)==k and min(xs)>0 and sum(xs)==n and lcm(*xs)==prod(range(t,t+k))
        return t,xs
    return None

if __name__=='__main__':
    from fractions import Fraction as F
    L=lcm(1,2,4,6,10,256);nums=[2,3,5,7,11]
    # Exact exponent for eta < 333/100 = 3.33 after the dual relaxation.
    D=lcm(256,*[p-1 for p in nums],100)
    assert (1<<(3*D//256))*prod(p**(D//(p-1)+3*D//256) for p in nums)<2**(333*D//100)
    assert (11*F(36,100)**2-F(36,100))*32>10*F(333,100)
    assert 2**(3*32)>=512*32*(8*32)**10
    rng=Random(39268412)
    for k in (65,128,192,256):
        r=k//2-len(config(k)[-1])-2;h,ds,S,A,C,prm=config(k,r);stat=0
        for _ in range(50):
            n=rng.randrange(10**90*A,10**91*A);sh=rng.randrange(S//2+1);stat+=solve(k,n,r,sh) is not None
        print('k',k,'pairs',r,'exact original witnesses',stat,'/50; no claim for failed moderate cases',flush=True)
