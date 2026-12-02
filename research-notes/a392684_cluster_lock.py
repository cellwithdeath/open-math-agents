"""Exact sufficient lock certificate at a specified k, no full period materialized.
Full-site hypothesis remains necessary for this theorem, not for the OEIS problem.
"""
from math import prod,factorial,gcd,lcm,isqrt
from functools import lru_cache
from a392684_target_cells import cfg


def logp(n,p):
    e=0
    while n>=p:n//=p;e+=1
    return e


def vp(n,p):
    e=0
    while n%p==0:n//=p;e+=1
    return e


def positive_pad(total,rad,budget):
    v=total;terms=[];weight=[1]
    for i,b in enumerate(rad):
        v,z=divmod(v-1,b);terms.append((i,1+z));weight.append(weight[-1]*b)
        if v==0:break
    if v or len(terms)>budget or total<budget:return None
    while len(terms)<budget:
        for n,(i,z) in enumerate(terms):
            if z>1:
                terms[n]=(i,z-1);terms.append((i,1));break
            if i:
                terms[n]=(i-1,rad[i-1]-1);terms.append((i-1,1));break
        else:raise AssertionError
    ds=[weight[i]*a for i,a in terms];assert sum(ds)==total
    return ds


@lru_cache(None)
def certificate(k):
    h,r,params,weights,W,V,A=cfg(k);j=(k-1)//2;C=factorial(j)*factorial(k-1-j);B=2*C
    m=prod(q for p,q,primary in params);lo=A-V//2;gmin=2*k*A//m+1
    for e in range(2*k+1):
        b=1<<e;g=b*((gmin+b-1)//b); cnt=A//g-(lo-1)//g
        if cnt<8*k:continue
        if any(vp(B,p)+1+logp(h,p)>vp(m,p)+vp(g,p)+logp(cnt,p) for p,q,primary in params):continue
        K=isqrt(cnt//(4*k));rad=[]
        for p,q,primary in params:
            z=p**logp(K,p)
            if z>1:rad.append(z)
        W=1;S=0;nr=0
        for z in rad:
            S+=W*(z+1);W*=z;nr+=1
            if W>k*A+2*h+1:break
        c0=2*h*int(k%2==0);rest=C//2-int(k%2==0)-S;pairs=j-2*nr
        if W<=k*A+2*h+1 or rest<=0 or pairs<1:continue
        pads=positive_pad(rest,rad,pairs)
        if pads is None:continue
        assert all(gcd(x,y)==1 for i,x in enumerate(rad) for y in rad[:i]);assert gm_check(g,m,A,k)
        return g,m,cnt,K,rad[:nr],pads,j,B,c0,A,W
    return None


def gm_check(g,m,A,k):return g*m>2*k*A


def coefficients(k,c):
    g,m,cnt,K,rad,pads,j,B,c0,A,W=certificate(k);d=[1]*k;d[j]=B//2
    if k%2==0:d[-1]=2
    if abs(c-c0)>=W:return None
    u=abs(c-c0);D=1
    for s,b in enumerate(rad):
        u,z=divmod(u,b)
        for sign in [-1,1]:
            y=z if sign*(c-c0)>0 else 0
            d[j+sign*(2*s+1)]=D*(b-y);d[j+sign*(2*s+2)]=D*(1+y)
        D*=b
    for dist,v in enumerate(pads,2*len(rad)+1):d[j-dist]=d[j+dist]=v
    assert not u and sum(d)==B and sum((i-j)*x for i,x in enumerate(d))==c
    return d


def direct(k):
    g,m,cnt,K,rad,pads,j,B,c0,A,W=certificate(k);h=k//2
    for c in [-k*A,0,k*A]:
        ds=coefficients(k,c); T=lcm(*(p**(1+logp(h,p)) for p,_,_ in cfg(k)[2]),*(x for i,x in enumerate(ds) if i!=j))
        t=T-j;xs=[x*(t+i) for i,x in enumerate(ds)];assert min(xs)>0 and len(xs)==k and sum(xs)==B*T+c and lcm(*xs)==prod(range(t,t+k))

if __name__=='__main__':
    scanned=[];failed=[]
    for k in range(65,257):
        if certificate(k) is None:failed.append(k)
        else:scanned.append(k)
    print('integer certificate 65..256:',len(scanned),'passed; failures:',failed,flush=True)
    for k in [65,80,128,256]:
        if not certificate(k):continue
        g,m,cnt,K,rad,pads,j,B,c0,A,W=certificate(k);direct(k)
        print(k,'slope subgroup g bits',g.bit_length(),'bank radices',len(rad),'three original LCM checks',flush=True)

