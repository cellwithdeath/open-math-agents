"""Exhaustively check a rectangle of attainable sum and first-moment pairs in the high slots,
verify the all-n consecutive-row lock, and optionally reconstruct original integer witnesses."""
from math import factorial,prod,comb,lcm,gcd
from functools import lru_cache
from a392684_unit_witness import reps
from a392684_stratified import sieve,ceilq
from a392684_worker_uniform_center import bank,candidate,witness
from a392684_worker_uniform_lift import ranges

def pp(x,p):
 v=1
 while x%p==0:x//=p;v*=p
 return v

def mode_checks(extra,ps,qs):
 return all(p in ps and p!=2 and m>=p and pp(m,p)==m and qs[ps.index(p)]>m for p,m in extra.items())

def check(row):
 k,rec,o,G,lk,center,sh,skip=row[:8];high,low,R,U=rec;amin,A,cap,lo,hi,TL,TR,tag,width=o;w,L,F,nb,(claimed,qs)=lk;rad,K,q,rule,bq,ga=center
 ps=sieve(k-1);h=k//2;C=[factorial(i)*factorial(k-1-i) for i in range(k)]
 if skip:assert skip==ps[-1] and 2*skip>=k and 2*sh+1>k-skip;ps=ps[:-1]
 binary=len(row)>8;scale,routes=row[8:10] if binary else (1,[[i for i,b,v in low]])
 assert len(qs)==len(ps);F0=factorial(k-1);charges=[]
 for p,Q in zip(ps,qs):
    assert Q>=p and pp(Q,p)==Q;charges.append(pp(F0,p)*(Q//p) if Q!=p else 1)
 extra=dict(row[11]);assert row[10]==1 and mode_checks(extra,ps,qs);charges=[max(1,c//extra.get(p,1)) for c,p in zip(charges,ps)]
 assert sum(charges)==claimed<=cap
 if binary:assert qs[0]>2*(h+sh) and charges[0]>=pp(F0,2)
 checked=[]
 for left in routes:
  used=list(high);D=1;lowmass=0;tab=[];assert len(left)==len(low)
  for i,(_,b,v) in zip(left,low):
    v*=scale;j=i+1;used.extend((i,j));assert b>1 and gcd(C[i],C[j])%D==0;tt=reps(gcd(C[i],C[j])//D,b,v);assert all(0<x<=v and x%b==y for y,x in enumerate(tt));tab.append(tt);lowmass+=2*D*v;D*=b
  assert R==D and lowmass==scale*U and len(used)==len(set(used)) and min(used)>=0 and max(used)<k and k-len(used)>=len(ps)
  checked.append((used,tab,left))
 if binary:
    for a in range(lcm(skip or 1,qs[0],*extra.values())):placement(k,a,sh,skip,qs[0],checked,extra)
 M=cap+scale*U+k;assert amin>=R*lo+M and A<=R*hi and amin<A and lo>0 and tag==1 and sh==width and 2*R*TL>=A+2*h*M and 2*R*TR>=(2*sh+1)*A+2*h*M
 dp=[0]*(hi+1);dp[0]=1;pages=[dp];opts=[]
 for i in high:
    assert C[i]%R==0;ds=[x for x in range(1,hi+1) if (C[i]//R)%x==0];opts.append(ds);new=[0]*(hi+1)
    # Independent iteration order: divisor first, then previously attainable sum.
    for x in ds:
        sft=i*x
        for t in range(hi+1-x):
            if dp[t]:new[t+x]|=dp[t]<<sft
    dp=new;pages.append(dp)
 full=(1<<(TL+TR+1))-1
 for s in range(lo,hi+1):assert h*s>=TL and (dp[s]>>(h*s-TL))&full==full
 Ustar=(h+sh+1)*A;diam=2*Ustar;assert w>=3 and G>=w and 0<L<=(A*G-amin*(G+w-1))//(2*G*(G+w-1)) and 0<F<=ceilq(amin,2*G)
 B=sum(1+diam//(G*Q) for Q in qs[int(binary):]);assert B<=nb and (F*comb(F+L-1,L-1))**(w-1)>diam**(w*(w-1)//2*B*B) and G*comb(G+w-2,w-2)>diam
 first,ed,_=ranges(k);assert first<=2**k-2 and ed>(h+sh+2)*A and rad>=Ustar;bi=bank(k,rad,q,rule);assert bi;rr=candidate(k,rad,q,bi,K,bq,());assert rr and rr['Gamma']==ga<=G and prod(rr['period'].values())//rr['B']>(k-1)//2
 return C,ps,charges,checked,pages,opts,rr

def placement(k,mid,sh,skip,Q,checked,extra):
 from itertools import product
 h=k//2;span=h+sh;delta=(span-mid)%Q-span
 for nominal in range(sh+1):
  for sign in (1,-1):
    e=-sign*nominal
    t=mid+e-(h if sign==1 else k-1-h)
    if skip and (-t)%skip<k-skip:continue
    deep=h+sign*(delta-e) if delta<=span else -1
    for idx,(used,_,_) in enumerate(checked):
        if deep in used:continue
        dom=[[i for i in range(k) if i!=deep and i not in used and (t+(i if sign==1 else k-1-i))%m==0] for m in extra.values()]
        for pick in product(*dom):
            if len(pick)==len(set(pick)):return e,sign,idx,deep if 0<=deep<k else None,dict(zip(extra,pick))
 raise AssertionError('no joint carrier placement')

def example(row,ct,n,a):
 k,rec,o,G,lk,center,sh,skip=row[:8];high,low,R,U=rec;amin,A,cap,lo,hi,TL,TR,tag,width=o;qs=lk[-1][1];C,ps,charges,checked,pages,options,rr=ct;h=k//2;assert amin<=a<=A;mid=(2*n+a)//(2*a);binary=len(row)>8
 e,sign,idx,deep,secondary=placement(k,mid,sh,skip,qs[0],checked,dict(row[11]))
 loc=lambda i:i if sign==1 else k-1-i;t=mid+e-loc(h);assert t>0;used,tab,left=checked[idx];co=[int(i not in used) for i in range(k)];spare=[i for i in range(k) if co[i] and i!=deep and i not in secondary.values()]
 for j,(p,Q) in enumerate(zip(ps,qs)):
    if j==0 and deep is not None:i=deep;co[i]=pp(C[i],p)
    else:
        if any(x%Q==0 for x in range(t,t+k)):return
        i=secondary[p] if p in secondary else spare.pop();co[i]=prod(pp(x,p) for x in range(t,t+k))//pp(t+loc(i),p)
    assert co[i]<=charges[j]
 sx=a-sum(co);goal=n-a*t;goal=(k-1)*a-goal if sign==-1 else goal;mx=goal-sum(i*x for i,x in enumerate(co));D=1
 for i,(_,b,qi),ds in zip(left,low,tab):
    y=ds[(mx-i*sx)%b];x=ds[(sx-y)%b];co[i]=D*x;co[i+1]=D*y;sx,r=divmod(sx-x-y,b);mx,v=divmod(mx-i*x-(i+1)*y,b);assert r==v==0;D*=b
 assert D==R and lo<=sx<=hi and -TL<=mx-h*sx<=TR
 for j in reversed(range(len(high))):
    i=high[j];x=next(x for x in options[j] if sx>=x and mx>=i*x and (pages[j][sx-x]>>(mx-i*x))&1);sx-=x;mx-=i*x;co[i]=D*x
 xs=[x*(t+loc(i)) for i,x in enumerate(co)];assert sx==mx==0 and min(xs)>0 and len(xs)==k and sum(xs)==n and lcm(*xs)==prod(range(t,t+k));return e

def examples(row,c):
 k,rec,o,G,lk,center,sh,skip=row[:8];amin,A,*_=o;count=nonzero=0
 for a in (amin,(amin+A)//2,A):
  period=lcm(skip or 1,lk[-1][1][0],*(m for p,m in row[11]))
  for j in range(period):
   for off in (-(a//2),0,(a-1)//2):
    for z in range(40):
        mid=period*(451123+z)+j;e=example(row,c,a*mid+off,a)
        if e is not None:break
    else:raise AssertionError('no literal target found')
    count+=1;nonzero+=int(e!=0)
 rr=c[-1];d=(k//2+sh+1)*A
 for x in (-d,0,d):witness(rr,prod(rr['period'].values()),x)
 return count+3,nonzero

def run(rows,required,points):
 assert __debug__ and [r[0] for r in rows]==list(required)
 for row in rows:
    ctx=check(row);print('order',row[0],'G',row[3],'rescue',ctx[-1]['Gamma'],'literal',examples(row,ctx) if points else '-',flush=True)
 print('PASS exact moving, consecutive-row lock and rescue for listed orders')
