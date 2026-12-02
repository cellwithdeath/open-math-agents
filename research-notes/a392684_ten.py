"""Order ten, two exceptions to common outer coefficient divisor 5.
No conjectural steps: unsuccessful slope portfolios leave explicit holes only in this family.
"""
from math import factorial,prod,lcm
from functools import lru_cache
from itertools import product
from time import monotonic
from a392684_nine import divisors,vp,slots

k=10;C=[factorial(i)*factorial(9-i) for i in range(10)];M=16*27*25
opt=[[d for d in divisors(c) if c//d%7 and (i in (4,5) or c//d%5)] for i,c in enumerate(C)]
outer=(0,1,2,3,6,7,8,9);assert all(d%5==0 for i in outer for d in opt[i]); outerbits=sum(1<<i for i in outer)

def own(p,t):
    vs=[vp(t+i,p) for i in range(k)];return sum(1<<i for i,v in enumerate(vs) if v+vp(C[i],p)==sum(vs))

tabs=[[own(p,q+a) for a in range(q)] for p,q in [(2,16),(3,27),(5,25)]]

def compile(aa):
    cap=max(aa)//5;rows={a:{} for a in aa}
    for i2,i3 in product(range(k),repeat=2):
        dp=[0]*(cap+1);dp[0]=1
        for i in outer:
            ds=[d//5 for d in opt[i] if (i!=i2 or C[i]//d%2) and (i!=i3 or C[i]//d%3) and d//5<=cap]
            new=[0]*(cap+1)
            for x,v in enumerate(dp):
                if not v:continue
                for d in ds:
                    if x+d>cap:break
                    new[x+d]|=v<<(i*d)
            dp=new
        for a in aa:
            bits=[[0]*5 for _ in range(3)]
            for d4 in opt[4]:
                if (i2==4 and C[4]//d4%2==0) or (i3==4 and C[4]//d4%3==0):continue
                for d5 in opt[5]:
                    if (i2==5 and C[5]//d5%2==0) or (i3==5 and C[5]//d5%3==0):continue
                    s=a-d4-d5
                    if s<0 or s%5:continue
                    B=4*d4+5*d5;b,rem=divmod(B,5);v=dp[s//5]<<b
                    bits[0][rem]|=v
                    if C[4]//d4%5:bits[1][rem]|=v
                    if C[5]//d5%5:bits[2][rem]|=v
            rows[a][i2,i3]=bits
    return rows


def classbank(A,rows):
    widths=[(1<<((A-1-x)//5+1))-1 for x in range(5)]
    @lru_cache(None)
    def sig(s2,s3,s5):
        mode=[0] if s5&outerbits else [i-3 for i in slots(s5)]
        B=[0]*5
        for i in slots(s2):
            for j in slots(s3):
                for z in mode:
                    for b,v in enumerate(rows[i,j][z]):B[b]|=v
        return B
    allr=[]
    for u in range(M):
        masks=[0]*5
        for j in (4,5,3,6,2,7,1,8,0):
            t=u-j;bs=sig(tabs[0][t%16],tabs[1][t%27],tabs[2][t%25]);cut=j*A
            for r in range(5):
                start,rem=divmod(cut+r,5);masks[r]|=widths[r]&(bs[rem]>>start)
            if masks==widths:break
        allr.append(tuple(masks))
    return allr


def certified(a,scales):
    start=monotonic();aa=[a*f for f in scales];rows=compile(aa);print('compiled',aa,'sec',round(monotonic()-start,1),flush=True)
    L=1;old=None;full=[(1<<((a-1-r)//5+1))-1 for r in range(5)]
    for f,B in zip(scales,aa):
        cb=classbank(B,rows[B]);newL=lcm(L,f);out=[];missing=0;first=None
        for u in range(M*newL):
            prev=full if old is None else old[u%(M*L)]
            if prev is None:out.append(None);continue
            q,w=divmod(u,f);bs=cb[q%M];rr=a*w;ms=[]
            for r in range(5):
                shift,z=divmod(rr+r,5);ms.append(prev[r]&~(bs[z]>>shift))
            if any(ms):
                out.append(tuple(ms));missing+=sum(x.bit_count() for x in ms)
                if first is None:first=a*u+min(5*((x&-x).bit_length()-1)+r for r,x in enumerate(ms) if x)
            else:out.append(None)
        print('slope',B,'period',a*M*newL,'missing',missing,'first',first,'sec',round(monotonic()-start,1),flush=True)
        L=newL;old=out
        if missing==0:return True
    return False

if __name__=='__main__':
    import sys
    A=int(sys.argv[1]);scales=list(map(int,sys.argv[2:]))
    if certified(A,scales):
        ranges=[]
        for z in ([256,81,25,7],[256,81,175]):
            assert lcm(*z)==factorial(10)
            s=10-len(z);ranges.append((sum(z)+s,sum(z)+prod(range(11-s,11))-1))
        assert ranges[0][0]==375 and ranges[1][0]<=ranges[0][1]+1 and ranges[1][1]>=9*A*max(scales)-45
        print('finite intervals',ranges,'; k=10 covered from 375',flush=True)

