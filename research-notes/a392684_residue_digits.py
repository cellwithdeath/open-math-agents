"""Large modular digits for two simultaneous linear forms (slope and moment).
Every digit table consists of actual positive divisors of J, a complete residue
system for its base. Separate top lifting geometry; the search can fail safely.
"""
from math import factorial,gcd,lcm,prod,isqrt
from functools import lru_cache
from a392684_stratified import sieve,ceilq
from time import monotonic
from bisect import bisect_right

@lru_cache(16)
def digit_pool(J,limit):
    ds=[x for x in range(1,limit*48+1) if J%x==0];return ds

@lru_cache(16384)
def digit_cap(J,b,limit,stretch):
    ds=digit_pool(J,limit);hit=bytearray(b);n=0
    for x in ds:
        if x>b*stretch:return 0
        z=x%b
        if not hit[z]:hit[z]=1;n+=1
        if n==b:return x
    return 0

@lru_cache(128)
def build(lo,hi,nt=4,stretch=48,limit=12000):
    pcount=len(sieve(hi-1));h=lo//2;H=hi//2
    nr=h-pcount-2*nt-1 # one fine edge, each top pair spoils <=2 fixed adjacent edges
    if nr<1:return None
    d=(h-pcount-(H-h)-1)//2 # center may be shifted right from l//2
    if d<=0 or h-pcount<nt:return None
    C=gcd(*(factorial(i)*factorial(lo-1-i) for i in range(lo)));m=max(3,(lo-1)//4);J=lcm(*range(1,max(2*m,hi//2)+1))
    J=gcd(J,C)  # test the actual fine-digit range below
    budget=C//J;top=[]
    for x in range(m,1,-1):
        while len(top)<nt and budget%x==0:top.append(x);budget//=x
    if len(top)!=nt:return None
    candidates=[x for x in range(2,limit+1) if J%x==0 and budget%x==0];bs=[]
    for b in reversed(candidates):
        if budget%b or len(bs)==nr:continue
        x=digit_cap(J,b,limit,stretch)
        if not x:continue
        while len(bs)<nr and budget%b==0:bs.append((b,x));budget//=b
    if not bs:return None
    # Expensive digits go first. U bounds TOTAL low-digit multiplier mass;
    # the additive contribution of owners will be separate.
    bs.sort(key=lambda t:-ceilq(t[1],t[0]));R=1;U=0
    for b,v in bs:U+=2*R*v;R*=b
    top.sort();P=1;base=H+1
    if any(J%i for i in range(1,2*max(top))):
        return None
    for b in top:base+=P*(b+1);P*=b
    # The fixed-neutral top slope before tuning is C0=floor(lo/2)+1+sum D(b+1).
    # Unknown baseline outside all used slots <=k; owner excess controlled by E.
    # Match a and n-at via residue pairs mod R, leaving ordinary integral targets.
    cap=R*P//128
    # Take a common slope BAND independent of k within a bin. For the smallest
    # slope make sure the top tuning remainder >=0 even for max U and E.
    Bmin=base*R+hi+U+cap
    for den in (4,5,6,8,12,16,24,32,48,64):
        Bmax=(base-H+h)*R+R*P//den
        if 2*(d*R*P-H*(Bmax-R*P))>Bmax:break
    if Bmin>=Bmax:return None
    # At extremes, final W on one side distance >=d. All other multipliers
    # (including owners, tuning, low pairs, baseline) cost at most a-W.
    W=R*P
    if 2*(d*W-H*(Bmax-W))<=Bmax:return None
    T=cap//hi
    if T<=1:return None
    return bs,top,R,W,U,Bmin,Bmax,T,J,d

@lru_cache(64)
def check_bank(lo,hi,limit=12000):
    # One extra adjacent fine edge has coefficients h-v,1+v. Every digit
    # 1..floor(lo/2) must divide J, including in multi-order intervals.
    o=build(lo,hi,limit=limit)
    if not o:return None
    bs,top,R,W,U,A0,A,T,J,d=o
    if any(J%i for i in range(1,lo//2+1)):return None  # fine pair is R-scaled
    return o

def rescue_flex(lo,hi,A,H,X):
    # Choose K by exact integer tests rather than a single analytic exponential.
    from a392684_star import ceilq
    Mmax=128*H*hi**2*X;Gamma=ceilq(3*lo*A,Mmax)
    if Mmax>lo*A or (lo//2+1)*A<1000*H or hi*A>=factorial(lo):return False
    q=4*lo**2
    if q-1-q.bit_length()<=(2*hi*A).bit_length():return False
    Cmin=factorial((lo-1)//2)*factorial(lo//2);Cmax=factorial((hi-1)//2)*factorial(hi//2)
    for bits in (lo//8,lo//6,lo//4,lo//3,lo//2):
        if bits<1:continue
        K=1<<bits
        if Cmin<=80*hi*A*K+8*hi or Gamma<2**(hi+1)*max(hi*hi,K*K):continue
        bases=[]
        for p in sieve(lo-1):
            if p>K:break
            v=p
            while v*p<=K:v*=p
            bases.append(v)
        bases.sort(reverse=True);v=1;i=0;j=0
        for at,b in enumerate(bases,1):
            v*=b
            if not i and v>4*hi*A:i=at
            if not j and v>Cmax:j=at
            if i and j:break
        if i and j and 2*i+j<=(lo-1)//2:return True
    return False

def row(lo,hi,Z,limit=12000):
    from a392684_medium import prime_table
    from a392684_stratified import linear_clique
    from a392684_star import Pack
    from bisect import bisect_right
    o=check_bank(lo,hi,limit)
    if not o:return None
    bs,top,R,W,U,A0,A,T,J,d=o;H=2**Z;G=ceilq((hi//2+1)*A,H);X=isqrt((A-A0)//(2*G))
    if X<16 or X>2**22 or not rescue_flex(lo,hi,A,H,X):return None
    pk=Pack(lo,T,2*H,hi);b=pk.count(2*H);tab=prime_table(1<<X.bit_length());
    for div in (4,3,6,2,8,12,16):
        Y=X//div;s=bisect_right(tab,X)-bisect_right(tab,Y);L=0
        while (Y+1)**(L+1)<=2*H:L+=1
        if s>=2 and linear_clique(s,b,L) and (Y+1)**min(s,256)>128*H*hi**2:return [lo,hi,Z,b,X,Y,s,L]
    return None
def cover(lo,hi,limit=12000):
    rows=[]
    def visit(l,u):
        if u-l>=16:
            v=(l+u)//2;return visit(l,v) and visit(v+1,u)
        for z in (44,40,48,50,46,52,54,42,38,56,36):
            hit=row(l,u,z,limit)
            if hit:rows.append(hit);print('bin',*hit,flush=True);return True
        if l==u:print('insufficient',l,flush=True);return False
        v=(l+u)//2;return visit(l,v) and visit(v+1,u)
    assert visit(lo,hi);n=lo
    for l,u,*_ in rows:assert n==l;n=u+1
    assert n==hi+1;return rows

if __name__=='__main__':
 import sys
 if sys.argv[1]=='cover':
    import json
    rows=cover(int(sys.argv[2]),int(sys.argv[3]));print('PASS',len(rows),flush=True)
    if len(sys.argv)>4:
        with open(sys.argv[4],'x',encoding='utf8') as f:json.dump(rows,f,separators=(',',':'))
    sys.exit()
 for k in map(int,sys.argv[1:]):
    a=build(k,k);print('k',k,('no bank' if not a else (len(a[0]),len(a[1]),a[3].bit_length()/k, a[7].bit_length()/k,a[4]//a[2],a[-1])),flush=True)
