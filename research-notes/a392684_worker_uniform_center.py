"""Exact centered rescue, independent of the moving-slope bank. Use Python -B.
CLI: k A Gamma [--wide] [--N N --c c] [--period] [--best]
--selftest verifies one explicitly defined bound per k=30..96, not every A.
"""
from math import factorial, gcd, prod, isqrt
from functools import lru_cache
import argparse, json


def need(test, msg):
    if not test: raise ValueError(msg)

@lru_cache(None)
def primes(m):
    sieve=bytearray(b'\1')*(m+1)
    for p in range(2,isqrt(m)+1):
        if sieve[p]: sieve[p*p::p]=bytes((m-p*p)//p+1)
    return tuple(i for i in range(2,m+1) if sieve[i])


def power(p,m):
    x=1
    while x<=m//p:x*=p
    return x


def part(v,p):
    a=1
    while v%p==0:v//=p;a*=p
    return a


def support(q):
    return tuple(p for p in primes(q) if q%p==0)


def minexp(q,n):
    w=1;e=0
    while w<n:w*=q;e+=1
    return e,w


@lru_cache(None)
def maxsmooth(limit,q):
    # Largest prefix <= limit from fixed candidates whose factorizations are known.
    if limit<1:return 0
    best=1
    for b in (q,6,30,210,2310,30030,510510,9699690,223092870,6469693230):
        w=1
        while w<=limit//b:w*=b
        # Modest last factor improves packing without losing smoothness.
        w*=min(53,limit//w);best=max(best,w)
    return best


def bank(k,H,q,rule):
    j=(k-1)//2;h=k//2;c0=2*h*(h-j);a=q-1
    # Fine group at distances 1,2. Both sides have constant slope q+1;
    # their difference of digits gives every integer in [-(q-1),q-1].
    # With geometric weights the first opposite pair has d=3,D=1. Then radius is
    # 7*(q-1), so for d=4 the next D=q still meets the no-gap test (q>=3).
    # No parity restriction on q: balanced digits in [-a,a] have
    # positive coefficients q+/-z; 1<=coefficient/D<=2q-1.
    radius=a;D=1;high=[];slope=2*(q+1)
    for d in range(3,j+1):
        if radius>=H+abs(c0): break
        if rule==1:D=maxsmooth((2*radius+1)//(2*d),q)
        if D<1 or 2*d*D>2*radius+1:return None
        high.append((d,D));radius+=2*d*D*a;slope+=2*q*D;D*=q
    if radius<H+abs(c0):return None
    return (j,h,c0,radius,high,slope)


@lru_cache(maxsize=16000)
def padding(R,s,q,K):
    # Bijective radices, distinct primes NOT dividing q to save Gamma.
    # Every digit is <=K, and every primary power of a prefix <=K.
    if s==0:return [] if R==0 else None
    if R<s:return None
    bases=sorted((power(p,K) for p in primes(K) if q%p),reverse=True)
    v=R;terms=[];weights=[1]
    for i,b in enumerate(bases[:s]):
        v,z=divmod(v-1,b);terms.append((i,z+1));weights.append(weights[-1]*b)
        if v==0:break
    if v:return None
    while len(terms)<s:
        idx=next((j for j,(i,z) in enumerate(terms) if i or z>=2),None)
        if idx is None:return None
        i,z=terms.pop(idx)
        if z==1:i-=1;z=bases[i]
        terms.extend(((i,1),(i,z-1)))
    return [weights[i]*z for i,z in terms]


def valuations_period(k,q,Bexp,high,K,pads):
    h=k//2;j=(k-1)//2;C=factorial(j)*factorial(k-1-j)
    # H_T: enough to (1) stabilize center valuations; (2) legitimize each
    # off-center d*(T+a), by d | lcm(C_i, T) rather than d | T alone.
    # Both C_i and T divide prod(other factors) off-center, proving the lcm rule.
    # Center stabilization is needed only at p<=h, not h<p<k: the other
    # distances are p-units and C is a p-unit, but two off-center factors may
    # share p when T is nonzero mod p. Impose T=0 mod p for such p<=k-1.
    base={p:(p*power(p,h) if p<=h else p) for p in primes(k-1)}
    def impose(pos, req):
        ci=factorial(pos)*factorial(k-1-pos)
        for p,pw in req.items():
            if ci%pw:base[p]=max(base.get(p,1),pw)
    def pattern(D,cap):
        ps=primes(max(53,q,cap)); f={p:part(D,p)*power(p,cap) for p in ps if D%p==0 or p<=cap}
        need(prod(part(D,p) for p in ps)==D,'unknown prefix factor')
        return f
    for dist in (1,2):
        for sg in (-1,1):impose(j+sg*dist,pattern(1,q))
    for d,D in high:
        req=pattern(D,2*q-1)
        for sg in (-1,1):impose(j+sg*d,req)
    if k%2==0:impose(k-1,{2:2})
    # Pad prime support <=K by construction, so no huge integer is factored.
    for d,v in enumerate(pads,3+len(high)):
        fac={p:part(v,p) for p in primes(K) if v%p==0}
        need(prod(fac.values())==v,'padding not smooth')
        for sg in (-1,1):impose(j+sg*d,fac)
    period={p:w for p,w in base.items()}
    for p,w in Bexp.items():period[p]=period.get(p,1)*w
    return period


def candidate(k,H,q,bankinfo,K,bq,bp):
    j,h,c0,radius,high,s=bankinfo;C=factorial(j)*factorial(k-1-j);u=h-j
    slots=j-2-len(high); minB=C+s+2*u+2*slots
    # Smooth slope unrelated to central factorial; verify every primary below.
    # Cyclically multiply consecutive primes up to the chosen cutoff.
    if bq<0:
        pool=primes(-bq); B=1
        for p in pool:
            B*=p
            if B>=minB:break
        if B<minB:
            while B<minB:
                for p in pool:
                    B*=p
                    if B>=minB:break
        e=0;bp=pool
    else:
        base=1 if bq%2==0 else 2
        e,pe=minexp(bq,(minB+base-1)//base);B=base*pe
    R=(B-C-s-2*u)//2
    if R<slots or 2*R!=B-C-s-2*u:return None
    pads=padding(R,slots,q,K)
    if pads is None:return None
    be={p:part(B,p) for p in set(bp)|{2} if B%p==0}
    need(prod(be.values())==B,'slope factorization')
    pp=valuations_period(k,q,be,high,K,pads);gamma=max(pp.values())
    need(prod(pp.values())%B==0 and prod(pp.values())//B>j,'positive N must yield positive start')
    return dict(k=k,H=H,q=q,radius=radius,center=c0,high=high,padding=pads,B=B,period=pp,Gamma=gamma,K=K,bq=bq,be=e)


def coeffs(row,c):
    k=row['k'];j=(k-1)//2;h=k//2;q=row['q'];a=q-1
    need(abs(c)<=row['H'],'offset outside certificate');x=c-row['center'];high=row['high'];v=[1]*k;v[j]=factorial(j)*factorial(k-1-j)
    if h>j:v[-1]=2
    caps=[a]
    for d,D in high:caps.append(caps[-1]+2*d*D*a)
    for i in reversed(range(len(high))):
        d,D=high[i];step=2*d*D; z=min(a,max(-a,(x+caps[i])//step));x-=step*z
        need(abs(x)<=caps[i],'carry escape');v[j+d]=D*(q+z);v[j-d]=D*(q-z)
    need(abs(x)<=a,'fine overflow')
    for sg in (-1,1):
        z=max(0,sg*x);v[j+sg]=q-z;v[j+2*sg]=1+z
    for d,val in enumerate(row['padding'],3+len(high)):v[j+d]=v[j-d]=val
    need(sum(v)==row['B'] and sum((i-j)*b for i,b in enumerate(v))==c,'wrong moments')
    return v


def literal_equal(xs,moving):
    # Exact lcm(xs)==product(moving), in factored form. Write x_i=d_i*m_i.
    # Check x_i divides P literally
    # by stripping d_i from the other m_l; then check each full p-power of P
    # at all shared primes, obtained by factoring only pairwise differences.
    k=len(xs);ps=primes(k-1)
    for i,(x,m) in enumerate(zip(xs,moving)):
        if x%m:return False
        d=x//m
        for l,y in enumerate(moving):
            if l!=i:d//=gcd(d,y)
            if d==1:break
        if d!=1:return False
    # For p>=k only one moving factor can contain p, and x_i retains it.
    for p in ps:
        if prod(part(y,p) for y in moving)!=max(part(x,p) for x in xs):return False
    return True


def witness(row,N,c):
    need(all(N%pw==0 for pw in row['period'].values()),'N lacks a required primary');k=row['k'];j=(k-1)//2
    T=N//row['B'];need(T>j,'nonpositive start');v=coeffs(row,c)
    xs=[d*(T-j+i) for i,d in enumerate(v)]
    need(sum(xs)==N+c and len(xs)==k and min(xs)>0 and literal_equal(xs,range(T-j,T-j+k)),'literal witness failure')
    return T-j,xs


def slope_factors(q):
    rest=q;result=[];p=2
    while p*p<=rest:
        if rest%p==0:
            result.append(p)
            while rest%p==0:rest//=p
        p+=1
    if rest>1:result.append(rest)
    return tuple(result)


def fit(k,A,G,wide=False,best=False):
    need(30<=k<=96 and A>=1 and G>=1,'requires 30<=k<=96 and positive A,Gamma')
    H=(k if wide else k//2+1)*A
    # Each candidate is validated by exact universal inequalities, not sampled offsets.
    # The largest (200k) padding basis is only needed for more extreme H.
    record=None
    for K in (8192,4096,256,1024,16384,65536,200000):
        for q in (210,420,2310,8190,4095,30,60,105,6):
            for rule in (0,1):
                info=bank(k,H,q,rule)
                if info is None:continue
                for b in (-257,-97,-509,9699690,223092870,6469693230,510510,30030,2310,210,30):
                    row=candidate(k,H,q,info,K,b,(() if b<0 else slope_factors(b)))
                    if row is None:continue
                    row['rule']=rule
                    if record is None or row['Gamma']<record['Gamma']:record=row
                    if row['Gamma']<=G and not best:return row
        if best and record is not None and K==1024:break
    return record


def literal(row):
    P=prod(row['period'].values()); j=(row['k']-1)//2
    N=P*((row['B']*(j+1)+P-1)//P);H=row['H'];cs={-H,-H+1,-H//2,0,H//2,H-1,H}
    rad=row['q']-1
    for d,D in row['high']:
        step=2*d*D
        for t in (rad,step-rad,step//2):
            for y in (t-1,t,t+1):
                for sg in (1,-1):
                    c=row['center']+sg*y
                    if -H<=c<=H:cs.add(c)
        rad+=step*(row['q']-1)
    for i,c in enumerate(sorted(cs)):witness(row,N*(1+i%3),c)
    return len(cs)


def brief(row):
    return {x:row[x] for x in ('k','H','q','K','bq','be','rule','Gamma')} | {'high_pairs':len(row['high']),'pad_pairs':len(row['padding']),'limiting_prime':max(row['period'],key=row['period'].get)}

if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__);a.add_argument('k',type=int,nargs='?');a.add_argument('A',type=int,nargs='?');a.add_argument('Gamma',type=int,nargs='?');a.add_argument('--wide',action='store_true');a.add_argument('--best',action='store_true');a.add_argument('--period',action='store_true');a.add_argument('--N',type=int);a.add_argument('--c',type=int);a.add_argument('--selftest',action='store_true');a.add_argument('--literal',action='store_true');args=a.parse_args()
    if args.selftest:
        for k in range(30,97):
            row=fit(k,2**k,2**64,True);need(row is not None and row['Gamma']<=2**64,'benchmark failed at '+str(k));print(k,row['Gamma'],literal(row) if args.literal else '',flush=True)
    else:
        if None in (args.k,args.A,args.Gamma):a.error('k A Gamma required')
        row=fit(args.k,args.A,args.Gamma,args.wide,args.best)
        if row is None:print('NO CERTIFICATE FOUND');raise SystemExit(2)
        print(json.dumps(brief(row)));ok=row['Gamma']<=args.Gamma;print('PASS' if ok else 'NOT CERTIFIED AT INPUT GAMMA')
        if args.period:print(json.dumps(row,sort_keys=True))
        if args.literal:print('literal witnesses:',literal(row))
        if args.N is not None or args.c is not None:
            if args.N is None or args.c is None:a.error('supply both --N and --c')
            t,xs=witness(row,args.N,args.c);print(json.dumps({'start':t,'parts':xs}))
        if not ok:raise SystemExit(2)



