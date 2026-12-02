"""A392684: take the given n first. Place protected carriers, normalize the slope,
then decode the requested intercept with a long-distance digit bank. No Lean.
A None result is a failure of this sufficient method, not of the conjecture.
"""
from math import factorial, prod, lcm, isqrt
from functools import lru_cache
from random import Random
from collections import Counter

@lru_cache(None)
def cfg(k):
    h=k//2; r=h//2-1
    assert r>=2
    ps=[p for p in range(2,k) if all(p%i for i in range(2,isqrt(p)+1))]
    C=[factorial(i)*factorial(k-1-i) for i in range(k)]
    params=[]
    for p in ps:
        q=p
        while q*p<=k:q*=p
        def primary(x):
            v=1
            while x%p==0:x//=p;v*=p
            return v
        params.append((p,q,[primary(c) for c in C]))
    weights=[];W=1
    for s in range(r):
        m=h-s;weights.append((W,m));W*=m
    V=weights[-1][0]
    A=k+h-1+sum(D*(m+1)-2 for D,m in weights)+sum(D-1 for D,m in weights[:-1])+V-1
    return h,r,params,weights,W,V,A


def setup(k,T,shift=0):
    h,r,params,weights,W,V,A=cfg(k); t=T-h; A-=shift
    assert 0<=shift<V
    if t<1:return 'start'
    ds=[1]*k
    for p,q,primary in params:
        i=(-t)%(q*p)
        if i>=k:i=(-t)%q
        ds[i]*=primary[i]
    E=sum(ds)-k
    if E+shift>=V:return 'carrier mass'
    free={i for i,d in enumerate(ds) if d==1}
    if len(free)<3*r+1:return 'slot count'
    for f in sorted((i for i in free if i+1 in free),key=lambda i:abs(2*i+1-2*h)):
        unused=free-{f,f+1}; pairs=[i for i in range(h) if i in unused and i+h in unused]
        if len(pairs)<r:continue
        pairs.sort(key=lambda i:abs(2*i-h),reverse=True)
        # Pairs nearest to straddling h evenly get the largest weights.
        pairs=pairs[-r:]; unused.difference_update(pairs);unused.difference_update(i+h for i in pairs)
        tune=sorted(unused,key=lambda i:abs(i-h))[:r-1]
        if len(tune)!=r-1:continue
        row=ds.copy();U=V-1-E-shift
        for i,(D,m) in zip(tune,weights[:-1]):
            U,z=divmod(U,m);row[i]=D*(1+z)
        assert U==0
        row[f],row[f+1]=h,1
        for i,(D,m) in zip(pairs,weights):row[i],row[i+h]=D*m,D
        assert sum(row)==A
        lo=sum((i-h)*v for i,v in enumerate(row));hi=lo+h*W-1
        if lo<=-(A//2) and hi>=A-1-A//2:return row,lo,f,pairs
    return 'placement'


def witness(k,n,verify=True,shift=0):
    h,r,params,weights,W,V,A=cfg(k);A-=shift;T=(n+A//2)//A;t=T-h
    data=setup(k,T,shift)
    if isinstance(data,str):return data,None
    row,lo,f,pairs=data
    Z,v=divmod(n-A*T-lo,h);row[f]-=v;row[f+1]+=v
    for i,(D,m) in zip(pairs,weights):
        Z,z=divmod(Z,m);row[i]-=D*z;row[i+h]+=D*z
    assert Z==0
    xs=[v*(t+i) for i,v in enumerate(row)]
    if verify:
        assert len(xs)==k and min(xs)>0 and sum(xs)==n and lcm(*xs)==prod(range(t,t+k))
    return 'ok',(t,xs)

if __name__=='__main__':
    rng=Random(39268410)
    for k in (65,80,128,256):
        A=cfg(k)[-1]; counts=Counter();checks=0
        for _ in range(100):
            # The input is a preselected total, not a total synthesized from a witness.
            n=rng.randrange(10**100*A,10**101*A);state,out=witness(k,n);counts[state]+=1
            if out:
                T=out[0]+k//2
                for off in (-(A//2),0,A-1-A//2):
                    assert witness(k,A*T+off)[0]=='ok';checks+=1
        M=prod(p*q for p,q,primary in cfg(k)[2]);assert setup(k,M)=='carrier mass'
        print(k,dict(counts),'extra endpoint/center LCM checks:',checks,flush=True)

