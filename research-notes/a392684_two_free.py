"""Exact two-free-position certificate engine for A392684. All integer operations.
Outer coefficients are multiples of Q and keep their 5-parts; primes above 5
are kept everywhere. The two adjacent free positions return the five-owner test.
"""
from math import factorial,prod,lcm,isqrt
from itertools import product
from functools import lru_cache
from time import monotonic
BYTE_REV=bytes(int(format(i,"08b")[::-1],2) for i in range(256))
def reverse_bits(x,w):
    n=(w+7)//8;return int.from_bytes(x.to_bytes(n,"little").translate(BYTE_REV),"big")>>(8*n-w)
from a392684_nine import divisors,vp,slots

class Portfolio:
 def __init__(self,k,Q,m):
    self.k=k;self.Q=Q;self.free=(m,m+1);self.outer=[i for i in range(k) if i not in self.free];self.ob=sum(1<<i for i in self.outer)
    self.C=C=[factorial(i)*factorial(k-1-i) for i in range(k)]; ps=[p for p in range(2,k) if all(p%v for v in range(2,isqrt(p)+1))];self.ps=ps
    assert ps[:3]==[2,3,5]
    self.opt=[[d for d in divisors(c) if all(c//d%p for p in ps[3:]) and (i in self.free or (c//d%5 and d%Q==0))] for i,c in enumerate(C)];assert all(self.opt)
    self.tabs=[];self.mods=[]
    for p in ps[:3]:
        P=p
        while P<k:P*=p
        self.mods.append(P);tab=[]
        for t in range(P,2*P):
            K=prod(range(t,t+k));tab.append(sum(1<<i for i,c in enumerate(C) if K//(c*(t+i))%p))
        assert all(tab);self.tabs.append(tab)
    self.M=prod(self.mods)
 def compile(self,slopes):
    k,Q,C,opt,free=self.k,self.Q,self.C,self.opt,self.free;cap=max(slopes)//Q;rows={a:{} for a in slopes}
    # i2,i3 each identifies one assigned carrier of that full canonical primary.
    for i2,i3 in product(range(k),repeat=2):
        dp=[0]*(cap+1);dp[0]=1
        for i in self.outer:
            ds=[d//Q for d in opt[i] if (i!=i2 or C[i]//d%2) and (i!=i3 or C[i]//d%3) and d//Q<=cap];nxt=[0]*(cap+1)
            for x,b in enumerate(dp):
                if not b:continue
                for d in ds:
                    if x+d>cap:break
                    nxt[x+d]|=b<<(i*d)
            dp=nxt
        m,v=free;first=[z for z in opt[m] if (m!=i2 or C[m]//z%2) and (m!=i3 or C[m]//z%3)];second=[z for z in opt[v] if (v!=i2 or C[v]//z%2) and (v!=i3 or C[v]//z%3)]
        for a in slopes:
            bits=[[0]*Q for _ in range(3)]
            for u,z in product(first,second):
                s=a-u-z
                if s<0 or s%Q:continue
                shift,rem=divmod(m*u+v*z,Q);b=dp[s//Q]<<shift;bits[0][rem]|=b
                if C[m]//u%5:bits[1][rem]|=b
                if C[v]//z%5:bits[2][rem]|=b
            rows[a][i2,i3]=bits
    return rows
 def bank(self,A,rows,reflect=True):
    k,Q=self.k,self.Q;wids=tuple((1<<((A-1-r)//Q+1))-1 for r in range(Q));order=sorted(range(k-1),key=lambda j:abs(2*j-k+1));m=self.free[0]
    @lru_cache(None)
    def sig(x,y,z):
        checks=[0] if z&self.ob else [i-m+1 for i in slots(z)];res=[0]*Q
        for i,j in product(slots(x),slots(y)):
            for c in checks:
                bb=rows[i,j][c]
                for r,v in enumerate(bb):res[r]|=v
        return res
    @lru_cache(maxsize=2048)
    def missing(u):
        gaps=list(wids)
        for j in order:
            bits=sig(*(tab[(u-j)%q] for tab,q in zip(self.tabs,self.mods)));offset=A*j
            for r,v in enumerate(gaps):
                if v:
                    cut,rem=divmod(offset+r,Q);gaps[r]=v&~(bits[rem]>>cut)
            if not any(gaps):return None
        return tuple(gaps)
    @lru_cache(maxsize=2048)
    def both(u):
        # Reflection: the reversed row at -t-(k-1) has total -n mod the
        # joint period. Keep only gaps present at both n and -n.
        orig=missing(u);rev=missing((-u-1)%self.M)
        if orig is None:return None
        zero=missing((-u)%self.M);ms=[]
        for r,x in enumerate(orig):
            if not x:ms.append(0);continue
            w=(A-1-r)//Q+1;rem=(A-r)%Q
            if r==0:
                # Lane 0 has s=0 in quotient -u, while s=Q,2Q,... use -u-1.
                y=int(zero is not None and bool(zero[0]&1));ww=w-1
                if ww and rev is not None:
                    begin=(A-Q*ww)//Q;y|=reverse_bits((rev[rem]>>begin)&((1<<ww)-1),ww)<<1
            elif rev is not None:
                begin=(A-r-Q*(w-1))//Q;y=reverse_bits((rev[rem]>>begin)&((1<<w)-1),w)
            else:y=0
            ms.append(x&y)
        return tuple(ms) if any(ms) else None
    return both if reflect else missing
 def scan(self,a,fs):
    start=monotonic();Q,M=self.Q,self.M;rows=self.compile([a*f for f in fs]);print('compiled',self.k,Q,'sec',round(monotonic()-start,1),flush=True)
    prev=None;L=1;wids=tuple((1<<((a-1-r)//Q+1))-1 for r in range(Q))
    for f in fs:
        A=a*f;miss=self.bank(A,rows[A]);LL=lcm(L,f);new={};first=None;count=0
        us=range(M*LL) if prev is None else (u+j*M*L for j in range(LL//L) for u in prev)
        for u in us:
            old=wids if prev is None else prev[u%(M*L)];q,z=divmod(u,f);bits=miss(q%M)
            if bits is None:continue
            cut=a*z;gs=tuple(x&(bits[(cut+r)%Q]>>((cut+r)//Q)) for r,x in enumerate(old))
            if any(gs):
                new[u]=gs;count+=sum(v.bit_count() for v in gs)
                minr=min(Q*((x&-x).bit_length()-1)+r for r,x in enumerate(gs) if x);nr=a*u+minr
                if first is None or nr<first:first=nr
        prev=new;L=LL;print('slope',A,'period',a*M*L,'holes',count,'first',first,'sec',round(monotonic()-start,1),flush=True)
        if not count:return True
    return False

if __name__=='__main__':
    import sys
    k,Q,m,a,*fs=map(int,sys.argv[1:]);ok=Portfolio(k,Q,m).scan(a,fs)
    if ok and k==11:
        iv=[]
        for z in ([256,81,25,7,11],[256,81,25,77]):
            assert lcm(*z)==factorial(k);s=k-len(z);iv.append((sum(z)+s,sum(z)+prod(range(k-s+1,k+1))-1))
        assert iv[0][0]==386 and iv[1][0]<=iv[0][1]+1 and iv[1][1]>=(k-1)*a*max(fs)-k*(k-1)//2
        print('order 11 finite intervals',iv,'; iff n>=386',flush=True)


