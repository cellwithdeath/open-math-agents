"""Conservative integer certificates for stratified packing and prime-pair locking.
All logarithm intervals use bit lengths of exact integer powers. No floating point,
no assumptions on prime independence, and no enumeration in n.
"""
from functools import lru_cache
from math import isqrt,prod,comb
from fractions import Fraction as F
from bisect import bisect_right
from time import monotonic
S=256
@lru_cache(None)
def loglo(n):return (n**S).bit_length()-1

def ceilq(a,b):return -(-a//b)
def fl(x):return x.numerator//x.denominator

def sieve(n):
    a=bytearray(b'\1')*(n+1);a[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if a[p]:a[p*p::p]=b'\0'*len(a[p*p::p])
    return [p for p,b in enumerate(a) if b]
@lru_cache(None)
def finite_pi_data():return sieve(1<<21)
PS=sieve(1024)

def iroot(n,t):
    a=0;b=1<<ceilq(n.bit_length(),t)
    while a+1<b:
        c=(a+b)//2
        if c**t<=n:a=c
        else:b=c
    return a

def linear_clique(P,s,L):
    L=max(L,1)
    if P>2*L*s:return True
    # No full block implies m<=L(s-1). For m small, all point-degrees
    # >=ceil((P-1)/(m-1)). At m large every outside degree >=m/L.
    lim=min(P-1,L*(s-1));u=isqrt(P*L)+1
    if u<=1:return False
    R=ceilq(P-1,min(max(2,lim),u)-1)
    if P*R*(R-1)<=L*s*(s-1):return False
    if lim<=u:return True
    return all((P-m)*m*(m-L)>L**3*s*(s-1) for m in (u,lim))

def hyper_lock(low,high,E,tu,b,arity,zshift=0,band_div=160):
    length=(low**(E-1)<<max(0,zshift))//(band_div<<max(0,-zshift));X=iroot(length,arity)-1
    if X<16:return False,(b,0,0,arity)
    Y=max(2,X//16);lx=loglo(X);ly=loglo(Y)
    if X<=2**21:
        tab=finite_pi_data();s=bisect_right(tab,X)-bisect_right(tab,Y)
    else:
        # log2 primorial of (Y,X] from lcm bound and theta(Y)<=2Y+log2(Y)+3.
        pbound=(X-5-2*Y)*S-(isqrt(X)+2)*(lx+1)-(ly+1);s=max(0,pbound//(lx+1))
    L=(S+E*tu+zshift*S)//ly
    g_ok=s*ly>(E+2)*tu+(zshift+7)*S # second locking tier: product >128 H k^2 suffices
    if b==0:return True,(b,s,L,arity)
    if s<arity or not g_ok:return False,(b,s,L,arity)
    j=arity//2
    if linear_clique(comb(s,j),b,comb(L,j)):return True,(b,s,L,arity)
    cap=(b-1)*comb(L,arity-1)
    a=arity-2;z=s+1
    while a+1<z:
        m=(a+z)//2
        if comb(m,arity-1)<=cap:a=m
        else:z=m
    return comb(s,arity)>b*comb(a,arity),(b,s,L,arity)

@lru_cache(None)
def radix_lower(low,high):
    m=(low-1)//4;pc=bisect_right(finite_pi_data(),high);count=(low-pc-6)//2
    bases=sorted(list(range(2,m+1))*2);assert 1<=count<=len(bases) and count-1>=high//8+pc+10 and 5*m>=high
    left={};ps=finite_pi_data()[:bisect_right(finite_pi_data(),2*m)]
    for p in ps:
        def vf(x):
            a=0
            while x:x//=p;a+=x
            return a
        def lg(x):
            a=0
            while x>=p:a+=1;x//=p
            return a
        left[p]=max(vf(low-1)-lg(low-1),vf(low//2))-lg(2*m);assert left[p]>=0
    new=[]
    for b in range(m,1,-1):
        n=b;fs=[]
        for p in ps:
            if p*p>n:break
            if n%p:continue
            e=0
            while n%p==0:n//=p;e+=1
            fs.append((p,e))
        if n>1:fs.append((n,1))
        x=min([count-len(new)]+[left[p]//e for p,e in fs]);new.extend([b]*x)
        for p,e in fs:left[p]-=e*x
        if len(new)==count:break
    a=sum(loglo(x) for x in bases[-count:]);return max(a,sum(map(loglo,new))) if len(new)==count and new[0]==m else a

def site_count(low,high,E=4,depth=14,zshift=0,tighter=False):
    tl,tu=loglo(low),loglo(high)+1
    if high<=2**21:pr=F(bisect_right(finite_pi_data(),high),low)
    else:pr=F(1,256)+F(2*S+F(tu+3*S,low),tl-8*S)
    rho=F(1,2)-pr/2-F(4,low)
    theta=fl(rho*(tl-F(2006*S,1000))-F(723*S,1000)-F(tu+6*S,low))
    if high<=65536:
        theta=max(theta,(radix_lower(low,high)-tu-6*S)//high)
    assert pr<F(6,25) and low>=1024 and theta>2*S+1
    # Symmetric last pair before any other deletions; check the worst allowed r,
    # loss from owners, and all coefficients *outside* this last pair.
    mmin=(low-1)//4;central=(rho/2-pr-F(2,low))
    if high<=65536:central=min(central,F((low-bisect_right(finite_pi_data(),high)-6)//2-2,2*high)-pr)
    # d/k >=central; residual mass outside top <= W/128+5W/mmin+4k.
    wide=central*(F(3,4)-F(1,mmin))>F(1,2)*(F(1,128)+F(5,mmin)+F(1,low))+F(1,low)
    div=6 if wide else 160
    if wide:theta-=ceilq(3*S,low)+1
    cs=[];ws=[];los=[]
    for p in PS:
        q=p
        while q*p<=low:q*=p
        w=ceilq(loglo(p)+1,p-1);cs.append(loglo(q));ws.append(w)
        los.append(max(0,loglo(p)//(p-1)-ceilq(tu+2*(loglo(p)+1),low)-1))
    tailc=tl//2;tailw=ceilq(loglo(1024)+1,1023)
    pool=tu-(7*S//5)  # ln-factorial integral gives more than 1.40 bits savings per k
    pools=[pool-sum(los[:i]) for i in range(depth+1)]
    # mu in weight-ticks divided by tick precision S; exact q bounds where available.
    qq=[]
    for p in PS:
        q=p
        while q*p<=low:q*=p
        qq.append(q)
    mu=[]
    for i in range(depth+1):
        # Tail over primes >1024 has q>=max(1024,sqrt(low)); subtract known lower masses.
        tailmass=max(0,pools[i]-sum(los[i:]));mu.append(sum(ceilq(ws[j]*S,qq[j]) for j in range(i,len(PS)))+ceilq(tailmass*S,max(1024,isqrt(low))))
    orders=[]
    for i in range(depth+1):
        ids=[j for j in range(i,len(PS)) if ws[j]*tailc>tailw*cs[j]]
        ids.sort(key=lambda j:F(ws[j],cs[j]),reverse=True);orders.append(ids)
    suffix=[]
    if tighter:
        unit=16;cap=(S+E*tu+zshift*S)//unit;cc=tailc//unit
        prev=[tailw*(b//cc) for b in range(cap+1)];save={}
        for j in reversed(range(len(PS))):
            c=cs[j]//unit;w=ws[j];prev=prev[:c]+[max(prev[b],prev[b-c]+w) for b in range(c,cap+1)]
            if j<=depth:save[j]=prev
        suffix=[save[i] for i in range(depth+1)]
    @lru_cache(None)
    def eta(i,c):
        z=0
        for j in orders[i]:
            if c<=cs[j]:return z+ceilq(ws[j]*c,cs[j])
            z+=ws[j];c-=cs[j]
        return z+ceilq(tailw*c,tailc)
    def walk(i,c,t):
        U=pools[i]
        if t>U:return 0
        if c<0:return 1
        # Upper bound on count of multiples of the already required prime powers.
        B=(1<<ceilq(c,S))+1
        if t<=0:return B
        N=B;den=1
        for power in range(1,7):
            factor=t-(power-1)*ws[i]
            if factor<=0:break
            den*=factor
            B=min(B,(N*mu[i]**power+(S*U)**power)//((S**power)*den))
        z=eta(i,c);z=min(z,suffix[i][c//unit]) if tighter else z;delta=t*t-U*z
        if delta>0:B=min(B,max(1,U//(2*t),U*(t-z)//delta))
        if B<=1 or i==depth:return B
        return min(B,walk(i+1,c-cs[i],t-ws[i])+walk(i+1,c,t))
    b=walk(0,E*tu+S+zshift*S,theta)
    for t in (2,3,4,5):
        ok,data=hyper_lock(low,high,E,tu,b,t,zshift,div)
        if ok:return True,data
    return False,(b,theta,E,0)
if __name__=='__main__':
    import sys
    es=range(int(sys.argv[1]),int(sys.argv[2]));parts=int(sys.argv[3]) if len(sys.argv)>3 else 8;E=int(sys.argv[4]) if len(sys.argv)>4 else 4;dep=int(sys.argv[5]) if len(sys.argv)>5 else 14
    t=monotonic();bad=[]
    for e in es:
        rr=[]
        for j in range(parts):
            L=(1<<e)*(parts+j)//parts;U=(1<<e)*(parts+j+1)//parts
            ok,m=site_count(L,U,E,dep);rr.append(m[0]);
            if not ok:bad.append((L,U,m))
        print(e,'max heavy sites',max(rr),'first bin',site_count(1<<e,(1<<e)*(parts+1)//parts,E,dep),'seconds',round(monotonic()-t,1),flush=True)
    print('FAIL bins',len(bad),[(x[0],x[2][:3]) for x in bad[:30]],flush=True)










