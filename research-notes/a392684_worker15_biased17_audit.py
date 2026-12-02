"""Order 17 only: independent checks. Reads exactly the 321-byte candidate JSON;
never imports the search/generator/replay code; no writes during execution."""
from math import factorial as fac,prod,lcm,gcd,comb
from pathlib import Path
from itertools import product
from collections import Counter
import hashlib,json
P=Path(__file__).with_name('a392684_biased17.json');raw=P.read_bytes()
assert __debug__ and hashlib.sha256(raw).hexdigest()=='4edfa97bc33d1d75ffa82f84f00a093fa1d901432194a7462c0035623f9259d9'
k,(high,low,R,U),(amin,A,cap,s0,s1,tl,tr,tag,wid),G,(w,L,F,b,(mass,qs)),(H,K,q,rule,cut,gamma),skip,sc,routes,exc,mults=json.loads(raw)
assert (k,tag,wid,sc,skip,exc,mults,w)==(17,1,4,1,1,1,[[3,3]],3)
C=[fac(i)*fac(16-i) for i in range(17)];h=8;ceil=lambda a,b:-(-a//b)
def pp(x,p):
    v=1
    while x%p==0:v*=p;x//=p
    return v
# Meet-in-the-middle; pair (0,16) against (14,15), disjoint from original DP order.
assert high==[0,14,15,16] and all(C[i]%R==0 for i in high)
def pairs(i,j):
    return [(x+y,i*x+j*y,x,y) for x in range(1,s1) if C[i]%(R*x)==0 for y in range(1,s1-x+1) if C[j]%(R*y)==0]
left=pairs(0,16);right={};rb=[0]*(s1+1)
for s,m,x,y in pairs(14,15):right[s,m]=(x,y);rb[s]|=1<<m
radmin=[(100000,0)]*2;bad=None;cells=0
for s in range(s0,s1+1):
    v=0
    for z,m,_,_ in left:
        if z<=s:v|=rb[s-z]<<m
    pivot=h*s;assert v>>pivot&1;dm=pivot-((~v)&((1<<pivot)-1)).bit_length();r=v>>pivot;dp=(r^(r+1)).bit_length()-2
    radmin=[min(radmin[0],(dm,s)),min(radmin[1],(dp,s))];assert dm>=tl and dp>=tr
    if bad is None and dm<tr:bad=(s,pivot-dm-1)
    cells+=tl+tr+1
print('high rectangle',cells,'min (left,right) with sums',radmin,'wrong-sign gap',bad)
M=cap+U+17;assert (amin,A)==(R*s0+M,R*s1) and (tl,tr)==(ceil(A+2*h*M,2*R),ceil((2*wid+1)*A+2*h*M,2*R))
# Construct EVERY residue representative from actual paired factorial divisibility.
reps=[];unused=[]
for route in routes:
    used=high+sum(([i,i+1] for i in route),[]);assert len(set(used))==len(used)==12;unused.append(set(range(17))-set(used));D=1;masslo=0;tab=[]
    for i,(_,base,maxd) in zip(route,low):
        digits={x%base:x for x in reversed(range(1,maxd+1)) if gcd(C[i],C[i+1])%(x*D)==0};assert len(digits)==base;tab.append(digits);masslo+=2*D*maxd;D*=base
    assert D==R and masslo==U;reps.append(tab)
# Geometry in physical coordinates around rounded midpoint y, not by inverse-mapping dx.
def placements(y,deep):
    for ir,S in enumerate(unused):
        for sg in [1,-1]:
            for a in range(5):
                e=-sg*a;delta=[e+sg*(i-h) for i in range(17)]
                if sum((y+d)%13==0 for d in delta)!=1:continue
                spare={delta[i]:i for i in S};di=spare.get(deep)
                if deep in delta and di is None:continue
                for off,tri in spare.items():
                    if (y+off)%3==0 and tri!=di:yield ir,sg,e,delta,tri,di
census=Counter();bits={}
for y,deep in product(range(39),[None,*range(-12,13)]):
    hits=list(placements(y,deep));assert hits,(y,deep)
for y in range(1248):
    deep=next((d for d in range(-12,13) if (y+d)%32==0),None);hits=list(placements(y,deep));assert hits
    census[len(hits)]+=1
    for ir,sg,e,delta,tri,di in hits:bits.setdefault((ir,sg,e,di is not None),(y,ir,sg,e,delta,tri,di))
print('geometry: 1014 abstract / 1248 actual, multiplicity',min(census),max(census),'recorded route/sign/shift/deep types',len(bits))
ps=[2,3,5,7,11];charges=[pp(fac(16),p)*(Q//p)//(3 if p==3 else 1) for Q,p in zip(qs,ps)];assert all(pp(Q,p)==Q for p,Q in zip(ps,qs));assert 32>24 and qs[0]==32 and sum(charges)==mass<=cap
# Literal tests: raw sum/moment in physical orientation, independently invert 2x2 modular system.
seen=set();nliteral=0
for y,ir,sg,e,delta,tri,di in bits.values():
    for a,r in [(amin,amin//2),(amin,-(amin//2)),(A,-(A//2)),(A,A//2-1)]:
        for z in range(100):
            mid=y+1248*(10**7+z);m=[mid+d for d in delta];P0=prod(m)
            if not any(v%Q==0 for v in m for Q in qs[1:]):break
        else:raise AssertionError('all literal windows locked')
        n=a*mid+r;assert mid==(2*n+a)//(2*a);d={i:1 for i in unused[ir]};avail=sorted(unused[ir]-{di,tri});assign={3:tri,2:di if di is not None else avail.pop()};assign.update({p:avail.pop() for p in (5,7,11)})
        for j,p in enumerate(ps):
            i=assign[p];d[i]=pp(P0,p)//pp(m[i],p);assert d[i]<=charges[j]
            if p==2 and di is not None:assert d[i]==pp(C[i],2)
        s=a-sum(d.values());target=h*a+sg*(r-a*e);v=target-sum(i*x for i,x in d.items());D=1
        for tab,i,(_,base,_) in zip(reps[ir],routes[ir],low):
            x=tab[((i+1)*s-v)%base];y2=tab[(v-i*s)%base];d[i],d[i+1]=D*x,D*y2;s,rem=divmod(s-x-y2,base);v,rem2=divmod(v-i*x-(i+1)*y2,base);assert rem==rem2==0;D*=base
        assert s0<=s<=s1 and -tl<=v-h*s<=tr
        sol=next((x,y2,right[s-z,v-m0]) for z,m0,x,y2 in left if (s-z,v-m0) in right);d.update({0:R*sol[0],16:R*sol[1],14:R*sol[2][0],15:R*sol[2][1]});xs=[d[i]*m[i] for i in range(17)];assert min(xs)>0 and sum(xs)==n and lcm(*xs)==P0;seen.add((sg,e));nliteral+=1
print('moving literals',nliteral,'sign/shift',sorted(seen),'charges',charges,'total',mass,'M',M)
Ulock=(h+wid+1)*A;V=2*Ulock;assert Ulock<=H;assert sum(1+V//(G*v) for v in qs[1:])==b
windows=[(A//(j+2)-ceil(amin,j)+1,j) for j in range(G,2*G-1)];assert min(windows)[0]>=L and ceil(amin,(2*G-2))>=F
lhs=(F*comb(F+L-1,L-1))**2;rhs=V**(3*b*b);assert lhs>rhs;assert G*(G+1)>V
print('common-f triples',len(windows),'minimum',min(windows),'F,L',F,L,'product bits',lhs.bit_length(),rhs.bit_length(),'diameter',V)
# Independent expansion of centered recipe, with explicit fixed coefficients.
Ds=[(3,60),(4,18480),(5,6126120)];pads=[1394,1591534,1130023676];B=fac(8)**2+2*(q+1)+sum(2*q*D for _,D in Ds)+2*sum(pads);req={};rad=q-1
for d,D in Ds:assert 2*d*D<=2*rad+1;rad+=2*d*D*(q-1)
assert rad>=H and q==210
for p in [2,3,5,7,11,13]:
    req[p]=p
    while req[p]<=8:req[p]*=p
def impose(i,vals):
    for v in vals:
        a=v;p=2
        while p*p<=a:
            pw=pp(a,p);a//=pw
            if C[i]%pw:req[p]=max(req.get(p,1),pw)
            p+=1
        if a>1 and C[i]%a:req[a]=max(a,req.get(a,1))
for sg in (-1,1):
    for d in (1,2):impose(h+sg*d,range(1,q+1))
    for d,D in Ds:impose(h+sg*d,(x*D for x in range(1,2*q)))
    for d,v in enumerate(pads,6):impose(h+sg*d,[v])
reqN={p:x*pp(B,p) for p,x in req.items()};rem=B//prod(pp(B,p) for p in req);p=2
while rem>1:
    x=pp(rem,p);rem//=x
    if x>1:reqN[p]=x
    p+=1
assert max(reqN.values())==gamma<=G and prod(reqN.values())//B>8
# Decode the centered block extrema by interval intersection, independently of the supplied decoder.
for c in sorted({0,-H,H,-Ulock,Ulock}):
    rad0=q-1;prior=[];d={8:fac(8)**2};r=c
    for j,D in Ds:prior.append(rad0);rad0+=2*j*D*(q-1)
    for (j,D),prev in zip(reversed(Ds),reversed(prior)):
        s=2*j*D;z=max(1-q,ceil(r-prev,s));assert z<=min(q-1,(r+prev)//s);d[8+j]=D*(q+z);d[8-j]=D*(q-z);r-=s*z
    for sg in (-1,1):
        z=max(0,sg*r);assert z<q;d[8+sg]=q-z;d[8+2*sg]=1+z
        for j,v in enumerate(pads,6):d[8+sg*j]=v
    N=prod(reqN.values());T=N//B;m=[T+i-8 for i in range(17)];xs=[d[i]*m[i] for i in range(17)];assert min(xs)>0 and sum(xs)==N+c and lcm(*xs)==prod(m)
print('center literal offsets',sorted({0,-H,H,-Ulock,Ulock}))
anchors=[32768,729,125,49,11,13,17];assert lcm(*anchors)==fac(17);first=sum(anchors)+10;end=sum(anchors)+fac(17)//fac(7)-1
assert end>14*A and first==33722
print('center B, radius, Gamma',B,rad,gamma,'prefix',first,end,'lock radius',Ulock,'PASS')

