"""Literal examples; not needed by the exhaustive verifier."""
from a392684_worker14_verify import *
from functools import lru_cache
import json
@lru_cache(maxsize=2)
def coarse_halves(k):
    halves=[]
    for I in (COARSE[:4],COARSE[4:]):
        ds=[[d for d in D[i] if d%H==0 and d//H<k and all(C[i]//d%p for p in PS[2:])] for i in I]
        a=[] if not halves else {}
        for tup in product(*ds):
            s=sum(tup)//H
            if s>=k:continue
            m=sum(i*d for i,d in zip(I,tup))//H
            x,y=[sum(1<<i for i,d in zip(I,tup) if C[i]//d%p) for p in (2,3)]
            if not halves:a.append((s,m,x,y,tup))
            else:a.setdefault((s,m),[]).append((x,y,tup))
        halves.append(a)
    return halves

def fine_literal(t,m):
    ds={i:[d for d in D[i] if d<H and all((t+i)%p or C[i]//d%p for p in (5,7))] for i in FINE}
    def triples(I):
        for tup in product(*(ds[i] for i in I)):
            s=sum(tup)
            if s<H:yield s,sum(i*d for i,d in zip(I,tup)),tup
    tab={(s,b):tup for s,b,tup in triples(FINE[:3])}
    for s,b,tup in triples(FINE[3:]):
        left=tab.get((H-s,m-b))
        if left:return left+tup
    raise AssertionError('fine missing')

def witness(n,k):
    L,R=coarse_halves(k);A=H*k
    for j in (6,5,7,4,8,3,9,2,10,1,11,0,12):
        t=n//A-j;P=prod(range(t,t+14));o2,o3=tab(2,t),tab(3,t);B=n-A*t
        for s,m,x,y,v in L:
            for h in range(4,9):
                target=B//H-h
                for xx,yy,w in R.get((k-1-s,target-m),()):
                    if not(o2&(x|xx) and o3&(y|yy)):continue
                    f=fine_literal(t,B-H*target);d=dict(zip(COARSE,v+w));d.update(zip(FINE,f));parts=[d[i]*(t+i) for i in range(14)]
                    assert t>0 and sum(parts)==n and lcm(*parts)==P
                    return dict(n=n,k_units=k,t=t,d=[d[i] for i in range(14)],parts=parts,product=P)
    raise AssertionError(n)
if __name__=='__main__':
    P=432*lcm(6048,8064)*H;assert __debug__
    for n,k in [(P*10**9,6048),(P*10**9+5*H+H-1,8064),(726488268,6048)]:print(json.dumps(witness(n,k)),flush=True)
