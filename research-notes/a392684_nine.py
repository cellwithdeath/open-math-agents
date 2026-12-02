"""Finite k=9 tail search. Every noncentral d_i retains every 5 and 7 factor
of C_i; hence is a multiple of 5. Scale those eight DP variables by 5.
All accepted classes are certificates in the original LCM problem.
"""
from math import factorial,prod,lcm
from itertools import product
from functools import lru_cache
from math import isqrt
from time import monotonic

C=[factorial(i)*factorial(8-i) for i in range(9)]; M=144

def divisors(c):return sorted({x for b in range(1,isqrt(c)+1) if c%b==0 for x in (b,c//b)})

def vp(x,p):
    e=0
    while x%p==0:x//=p;e+=1
    return e

def owners(p,t):
    v=[vp(t+i,p) for i in range(9)];return sum(1<<i for i in range(9) if vp(C[i],p)+v[i]==sum(v))

maps=[[owners(p,a+q) for a in range(q)] for p,q in [(2,16),(3,9)]]
raw=[list(map(int,divisors(c))) for c in C]
opt=[[d for d in ds if c//d%5 and c//d%7] for c,ds in zip(C,raw)]
assert all(d%5==0 for i in range(9) if i!=4 for d in opt[i]);assert all(576%d==0 for d in opt[4])

def slots(S):return [i for i in range(9) if S>>i&1]

def compile(slopes):
    Amax=max(slopes);cap=(Amax-1)//5;rows={a:{} for a in slopes}
    for i2,i3 in product(range(9),repeat=2):
        dp=[0]*(cap+1);dp[0]=1
        for i in (0,1,2,3,5,6,7,8):
            choices=[d//5 for d in opt[i] if (i!=i2 or C[i]//d%2) and (i!=i3 or C[i]//d%3) and d//5<=cap]
            new=[0]*(cap+1)
            for x,v in enumerate(dp):
                if not v:continue
                for d in choices:
                    if x+d>cap:break
                    new[x+d]|=v<<(i*d)
            dp=new
        for A in slopes:
            bits=0
            for d in opt[4]:
                if d>A or (A-d)%5 or i2==4 and C[4]//d%2==0 or i3==4 and C[4]//d%3==0:continue
                bits|=dp[(A-d)//5]<<(4*d//5)
            rows[A][(i2,i3)]=bits
    return rows


def classes(A,rows):
    result=[]
    for u in range(M):
        masks=[0]*5
        for j in range(8):
            t=u-j;rr=(4*A-j*A)%5;cut=(j*A+rr)//5; bits=0
            for i2 in slots(maps[0][t%16]):
                for i3 in slots(maps[1][t%9]):bits|=rows[i2,i3]
            masks[rr]|= (bits>>cut)&((1<<((A-1-rr)//5+1))-1)
        result.append(masks)
    return result


def allows(A,classes,n):
    u,r=divmod(n,A);return bool((classes[u%M][r%5]>>(r//5))&1)

def runs(A,scales):
    start=monotonic();ss=[A*f for f in scales];rows=compile(ss);prev=1;gaps=[0]
    for b in ss:
        cl=classes(b,rows[b]);new=lcm(prev,b*M)
        gaps=[n for z in gaps for n in range(z,new,prev) if not allows(b,cl,n)]
        prev=new;print('slope',b,'period',prev,'remaining',len(gaps),'first',gaps[:3],'sec',round(monotonic()-start,1),flush=True)
        if not gaps:break
    return prev,gaps

def check_literal_targets():
    # Independent of packed offset DP: recover actual multipliers by recursive
    # exact sums/moments, using complements of the actual large moving product.
    slopes=(911,1822,3644,7288,5466);seen=set()
    for n in [10**60+o for o in (0,1,13,47,580,3417,74201,120817,3148415)]+[7288*144*10**42+r for r in (0,1,4,917,3821)]:
        found=False
        for A in slopes:
            u,r=divmod(n,A)
            for j in (4,3,5,2,6,1,7,0):
                t=u-j;P=prod(range(t,t+9));opts=[]
                for i in range(9):
                    opts.append([(d,(1 if P//(d*(t+i))%2 else 0)|(2 if P//(d*(t+i))%3 else 0)) for d in opt[i] if d<=A])
                @lru_cache(None)
                def dfs(i,a,b,mask):
                    if i==9:return () if a==b==0 and mask==3 else None
                    if a<9-i or b<i*a or b>8*a:return None
                    for d,z in opts[i]:
                        if d>a-(8-i):break
                        ans=dfs(i+1,a-d,b-i*d,mask|z)
                        if ans is not None:return (d,)+ans
                    return None
                ds=dfs(0,A,A*j+r,0)
                dfs.cache_clear()
                if ds is not None:
                    xs=[d*(t+i) for i,d in enumerate(ds)];assert len(xs)==9 and min(xs)>0 and sum(xs)==n and lcm(*xs)==P
                    seen.add(A);found=True;break
            if found:break
        assert found,n
    print('14 independently recovered original integer witnesses; slopes used',sorted(seen))

if __name__=='__main__':
    import sys
    a=int(sys.argv[1]);fs=list(map(int,sys.argv[2:]));P,g=runs(a,fs)
    if not g:
        # First anchor set (four primary factors) covers [226,15340];
        # second anchor set covers [2970,184402]. General lower-bound proof in manuscript.
        mx=a*max(fs)*8-36
        L=[]
        for z in ([128,81,5,7],[128,2835]):
            assert lcm(*z)==factorial(9)
            m=9-len(z);L.append((sum(z)+m,sum(z)+prod(range(10-m,10))-1))
        assert L[0][0]==226 and L[1][0]<=L[0][1]+1 and mx<=L[1][1];print('two t=1 intervals:',L)
        print('covered complete k=9 threshold 226',flush=True)


