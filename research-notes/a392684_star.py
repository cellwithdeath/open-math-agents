"""Finite-order marker-degree bounds. Standard-library exact integer arithmetic.
Separate moving/rescue geometry checks from occupancy, so unsuccessful searches
cannot be reported as certificates. A marker > k never alters a small-prime weight.
"""
from math import factorial,gcd,lcm,prod,isqrt,comb
from functools import lru_cache
from bisect import bisect_right
from a392684_stratified import sieve,ceilq,iroot
S=4096
@lru_cache(None)
def lg(x):
    shift=max(0,x.bit_length()-40);return shift*S+((x>>shift)**S).bit_length()-1
@lru_cache(None)
def lp(p,e):return (p**(e*S)).bit_length()-1

def order(k):
    ps=sieve(k);h=k//2;r=(k-len(ps)-6)//2;C=[factorial(i)*factorial(k-1-i) for i in range(k)];common=gcd(*C);base=[]
    for m in range((k-1)//4+1,1,-1):
        D=lcm(*range(1,2*m));
        if common%D:continue
        budget=common//D;bs=[]
        for x in range(m,1,-1):
            while len(bs)<r and budget%x==0:bs.append(x);budget//=x
        if len(bs)==r and bs[0]==m:base=sorted(bs);break
    if not base:return None
    W=prod(base);D=W//base[-1];A0=k+3*(h-1);prefix=1
    for v in base:A0+=prefix*(v+1)-2;prefix*=v
    # Designate last pair first, before fine slots. Searches through disjoint
    # deleted positions meet an owner at most pi times in total. Their gap is
    # <=2d+pi, so all other long pairs can have gap at least r-1.
    d=(r-1-len(ps))//2
    if d<=0 or h+ d+len(ps)>=k or h-d-len(ps)<0:return None
    if (k//2-len(ps)-2)<3:return None
    for den in (2,3,4,6,8,12,16,32):
        smax=W//den;A=A0+smax;small=W//128
        # Choose orientation to place tuning y of last pair on closer side.
        # Worst opposing contribution on the designated pair <=near*smax+h*D.
        # Outside it there are at most 5D+E+4k units, distance at most h.
        if 2*(d*(W-smax)-h*(6*D+small+4*k))>A:break
    else:return None
    thresh=(W//128)//k # conservative lower bound on some b_i if E>floor(W/128)
    if thresh<=1:return None
    return ps,C,r,base,W,A0,A,small,thresh,den

class Pack:
 def __init__(self,k,thresh,span,upper=None):
    u=upper or k;ps=sieve(u-1);ws=[];qs=[];cs=[];low=[]
    for p in ps:
        v=0;n=u-1
        while n:n//=p;v+=n
        w=v*lg(p);low.append(w);ws.append(v*(lg(p)+1));q=p
        while q*p<=k:q*=p
        qs.append(q);cs.append(lg(q))
    # Sort by weight to strengthen the distinct-moment bounds.
    z=sorted(zip(ws,qs,cs,low),reverse=True);ws,qs,cs,low=map(list,zip(*z));self.theta=lg(thresh);self.span=span
    self.depth=min(17,len(ps));D=self.depth;U=[0]*(len(ws)+1);mu=U.copy();hi=sum(ws)
    for i in reversed(range(len(ws))):U[i]=U[i+1]+ws[i];mu[i]=mu[i+1]+ceilq(S*ws[i],qs[i])
    sub=0
    for i in range(len(ws)):U[i]=min(U[i],hi-sub);sub+=low[i]
    unit=S//32;cap=(lg(span)+2)//unit;prev=[0]*(cap+1);save={}
    for j in reversed(range(len(ws))):
        c=cs[j]//unit;w=ws[j];prev=prev[:c]+[max(prev[b],prev[b-c]+w) for b in range(c,cap+1)]
        if j<=D:save[j]=prev
    @lru_cache(4096)
    def count(span):
      def walk(i,v,t):
        u=U[i];N=v+1
        if u<t:return 0
        if v==0:return 1
        if t<=0:return N
        # Normalize the actual integral span after each required divisibility.
        price=(lg(v)+2)//unit if v>0 else 0;w=save[i][price];B=N;dd=t*t-u*w
        if dd>0:B=min(B,max(1,u//(2*t),u*(t-w)//dd))
        if B<=1:return B
        de=1
        for power in range(1,6):
            f=t-(power-1)*ws[i]
            if f<=0:break
            de*=f;B=min(B,(N*mu[i]**power+(S*u)**power)//(S**power*de))
        if B<=1 or i==D:return B
        return min(B,walk(i+1,v//qs[i],t-ws[i])+walk(i+1,v,t))
      return walk(0,span,self.theta)
    self.count=count

def probe(k,Z):
    o=order(k)
    if o is None:return False,('geometry',)
    ps,C,r,bs,W,a0,A,small,thresh,den=o;H=2**Z;h=k//2;G=ceilq((h+1)*A,H)
    # Shortest run of f for any g in [G,2G].
    width=(A-(a0+small))//(2*G);X=isqrt(width);pk=Pack(k,thresh,2*H)
    if X<=k+1:return False,('X<=k',X)
    # Concrete marker interval and degree cap: normalize by one required prime.
    from bisect import bisect_right
    # Exact sieve for moderate X; for very large X use only its last scaled subset later.
    if X>2**22:return False,('X too large',X)
    tab=sieve(X)
    best=None
    for z in (2,3,4,6,8,12,16):
        Y=max(k,X//z);s=len(tab)-bisect_right(tab,Y)
        if s<2:continue
        b=pk.count((2*H)//(Y+1));ll=0;v=1
        while v*(Y+1)<=2*H:v*=Y+1;ll+=1
        # Each point has degree <=b. A point outside the largest proper
        # block bounds its size by b*L, whereas every point must see s-1 others.
        need=1+b*(b*ll-1); tup=(s/need,z,s,need,b,ll,X)
        if best is None or tup>best:best=tup
        if s>need and (Y+1)**s>128*H*k*k:return True,tup
    return False,best
if __name__=='__main__':
 import sys
 k=int(sys.argv[1]);z1=int(sys.argv[2]);z2=int(sys.argv[3]);print('ORDER',k, 'last/radix/den',([order(k)[3][-1],order(k)[-1]] if order(k) else None),flush=True)
 for z in range(z1,z2+1,2):print(k,z,probe(k,z),flush=True)
