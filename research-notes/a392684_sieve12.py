"""Stream a finite all-total residue proof. Never interpret a nonempty gap
as a counterexample to A392684. All periods are exact common periods, not samples.
"""
from a392684_three_free import Three
from array import array
from math import lcm
from time import monotonic
import gc,sys

def run(a=22831):
    ts=monotonic();p=Three(0);Q=p.Q;M=p.M
    def log(*parts):print(*parts,'seconds',round(monotonic()-ts,1),flush=True)
    rows=p.compile([a,2*a],1200);bs=[p.bank(f*a,rows[f*a]) for f in (1,2)]
    period=2*a*M;remain=array('Q');masks=tuple((1<<((a-1-r)//Q+1))-1 for r in range(Q));tot=0
    for u in range(M*2):
        x=bs[0](u%M)
        if x is None:continue
        tot+=sum(z.bit_count() for z in x);q,v=divmod(u,2);y=bs[1](q)
        if y is None:continue
        for r,b in enumerate(x):
            cut,rem=divmod(a*v+r,Q);m=b&(y[rem]>>cut)
            while m:
                bit=m&-m;remain.append(a*u+r+Q*(bit.bit_length()-1));m-=bit
    assert tot%2==0;log('seed',a,tot//2,period,len(remain));del bs,rows;gc.collect()
    stages=[(1,4,10000,'diag'),(0,6,1200,'diag')]
    for e,f,cap,policy in stages:
        if not remain:break
        p=Three(e);A=f*a;P=A*M;new=lcm(P,period);K=new//period
        owners=None if policy=='all' else [(j,j) for j in range(12)]
        rows=p.compile([A],cap,owners);bank=p.bank(A,rows[A]);out=array('Q')
        # Sorting is an efficiency measure only; every surviving class is lifted.
        for lift in range(K):
            for x in remain:
                n=x+lift*period;u,r=divmod(n,A);b=bank(u%M)
                if b and b[r%Q]>>(r//Q)&1:out.append(n)
        log('filter',e,A,cap,policy,'period',new,'remaining',len(out),'first',min(out) if out else None)
        remain=array('Q',sorted(out));period=new;del bank,rows,out;gc.collect()
    if remain:print('first residual classes:',list(remain[:20]),flush=True)
    return period,remain
if __name__=='__main__':
    a=int(sys.argv[1]) if len(sys.argv)>1 else 22831
    P,miss=run(a)
    if a==22831:assert P==20712283200 and not miss
    if miss:raise SystemExit(1)
