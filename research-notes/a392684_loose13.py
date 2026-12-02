"""Parametric version of the A392684 three-exception exact tail certificate.
Exceptional slots e and m can shed a 7-factor only when their moving factor is prime to 7.
All primes >7 retain their canonical multipliers at every slot, without exception.
"""
from a392684_two_free import Portfolio,slots,divisors,reverse_bits
from functools import lru_cache
from itertools import product
from math import lcm
from time import monotonic

class Loose(Portfolio):
 def __init__(self,k,e,m=5,Q=35):
    super().__init__(k,Q,m);assert e in self.outer
    self.e=e;self.outer.remove(e);self.ob&=~(1<<e);self.M*=7
    for ix in (e,m):self.opt[ix]=[d for d in divisors(self.C[ix]) if all(self.C[ix]//d%p for p in self.ps if p>7)]
    assert (e-m)%7
 def compile(self,slopes,cap_e=1200,owners=None,pin=None):
    Q,C=self.Q,self.C;e=self.e;m,n=self.free;pin=pin or {};assert set(pin)<=set(self.free) and all(v in self.opt[i] for i,v in pin.items());cap=(max(slopes)-sum(pin.values()))//Q
    rows={a:{} for a in slopes}
    for i,j in (product(range(self.k),repeat=2) if owners is None else owners):
        ds=[[d for d in ([pin[h]] if h in pin else row) if (h!=i or C[h]//d%2) and (h!=j or C[h]//d%3)] for h,row in enumerate(self.opt)]
        if not all(ds):continue
        dp=[0]*(cap+1);dp[0]=1
        for h in self.outer:
            opts=[d//Q for d in ds[h] if d//Q<=cap];nxt=[0]*(cap+1)
            for x,b in enumerate(dp):
                if not b:continue
                for v in opts:
                    if x+v>cap:break
                    nxt[x+v]|=b<<(h*v)
            dp=nxt
        du=[[] for _ in range(Q)]
        for x in ds[e]:
            if x<=cap_e:du[x%Q].append((x,bool(C[e]//x%7),bool(C[e]//x%5)))
        for a in slopes:
            rows[a][i,j]=bits=[[[0]*Q for _ in range(4)] for _ in range(3)]
            for y,z in product(ds[m],ds[n]):
                w=a-y-z
                if w<=0:continue
                sy=bool(C[m]//y%5);sz=bool(C[n]//z%5);moment=m*y+n*z
                for x,ok7,ok5 in du[w%Q]:
                    if x>w:break
                    v=dp[(w-x)//Q]
                    if not v:continue
                    h,r=divmod(moment+e*x,Q);v<<=h
                    for group in ([0]+([1] if ok7 else [])+([2] if C[m]//y%7 else [])):
                        dst=bits[group];dst[0][r]|=v
                        if sy:dst[1][r]|=v
                        if sz:dst[2][r]|=v
                        if ok5:dst[3][r]|=v
    return rows
 def bank(self,a,rows):
    Q=self.Q;e=self.e;M=self.M;masks=tuple((1<<((a-1-r)//Q+1))-1 for r in range(Q))
    @lru_cache(None)
    def sig(x,y,z,g):
        cs=[0] if z&self.ob else [idx for idx,h in enumerate((*self.free,e),1) if z>>h&1];bb=[0]*Q
        for i,j in product(slots(x),slots(y)):
            if (i,j) not in rows:continue
            for c in cs:
                d=rows[i,j][g][c]
                for r in range(Q):bb[r]|=d[r]
        return bb
    @lru_cache(maxsize=512)
    def single(u):
        ms=list(masks)
        for j in sorted(range(self.k-1),key=lambda j:abs(2*j-self.k+1)):
            t=u-j;bb=sig(*(v[t%p] for v,p in zip(self.tabs,self.mods)),(1 if (t+e)%7==0 else 2 if (t+self.free[0])%7==0 else 0));o=j*a
            for r,x in enumerate(ms):
                if x:
                    h,s=divmod(o+r,Q);ms[r]=x&~(bb[s]>>h)
            if not any(ms):return None
        return tuple(ms)
    @lru_cache(maxsize=512)
    def both(u):
        A=single(u)
        if A is None:return None
        R=single((-u-1)%M);Z=single((-u)%M);out=[]
        for r,xx in enumerate(A):
            if not xx:out.append(0);continue
            w=(a-1-r)//Q+1;s=(a-r)%Q
            if r==0:
                yy=int(Z is not None and bool(Z[0]&1));v=w-1
                if v and R is not None:yy|=reverse_bits((R[s]>>((a-Q*v)//Q))&((1<<v)-1),v)<<1
            elif R is None:yy=0
            else:yy=reverse_bits((R[s]>>((a-r-Q*(w-1))//Q))&((1<<w)-1),w)
            out.append(xx&yy)
        return tuple(out) if any(out) else None
    return both
 def stream(self,a,fs,cap_e):
    M,Q=self.M,self.Q;ts=monotonic();ss=[a*f for f in fs];rows=self.compile(ss,cap_e);print('compiled',ss,'secs',round(monotonic()-ts,1),flush=True)
    banks=[self.bank(x,rows[x]) for x in ss];L=lcm(*fs);tot=M*L;counts=[0]*len(fs);first=[None]*len(fs);masks=tuple((1<<((a-1-r)//Q+1))-1 for r in range(Q))
    for u in range(tot):
        miss=masks
        for idx,(f,bank) in enumerate(zip(fs,banks)):
            q,z=divmod(u,f);b=bank(q%M)
            if b is None:break
            cut=z*a;miss=tuple(x&(b[(cut+r)%Q]>>((cut+r)//Q)) for r,x in enumerate(miss))
            if not any(miss):break
            counts[idx]+=sum(x.bit_count() for x in miss)
            if first[idx] is None:first[idx]=a*u+min(Q*((x&-x).bit_length()-1)+r for r,x in enumerate(miss) if x)
    for i in range(len(fs)):
        d=L//lcm(*fs[:i+1]);assert counts[i]%d==0;print(ss[i],a*tot//d,counts[i]//d,first[i],flush=True)
    print('final holes',counts[-1],'elapsed',round(monotonic()-ts,1),flush=True);return counts[-1]==0
