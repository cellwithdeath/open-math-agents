"""Decode the owner-pair certificate into actual summands, using unbounded Python integers."""
from a392684_owner_digits import bank,sieve
from a392684_unit_witness import lift,reps
from math import factorial,lcm,prod,gcd

def witness(lo,hi,k,n,a,lim,nt,tail,pcut):
    early,clean,top,th,R,W,amin,A,T,J,J0,d=bank(lo,hi,lim,nt,tail,pcut);assert lo<=k<=hi and amin<=a<=A
    h=k//2;hh=lo//2;t=(2*n+a)//(2*a)-h;assert t>0
    def vp(x,p):
        i=0
        while x%p==0:x//=p;i+=1
        return i
    C=[factorial(i)*factorial(k-1-i) for i in range(k)];keeper=[1]*k;reserved=set();sm=set()
    for p in sieve(k-1):
        own=max(range(k),key=lambda i:vp(t+i,p));keeper[own]*=p**vp(C[own],p);reserved.add(own)
        if p<=th:sm.add(own)
    if max(keeper)>T:return None
    co=keeper.copy();pairs=[(i,i+hh) for i in range(hh) if i not in reserved and i+hh not in reserved]
    peak=next(z for z in pairs if z[0]<=h-d and z[1]>=h+d);pairs.remove(peak);toploc=pairs[:len(top)-1]+[peak];assert len(toploc)==len(top)
    used={i for edge in toploc for i in edge};adj=[(i,i+1) for i in range(0,k-1,2) if i not in used and i+1 not in used];normal=[e for e in adj if reserved.isdisjoint(e)];fine,*low=normal[:len(clean)+1];assert len(low)==len(clean)
    used.update(i for e in [fine,*low] for i in e);extra=[e for e in adj if used.isdisjoint(e) and sm.isdisjoint(e)];extra.sort(key=lambda e:-max(keeper[i] for i in e));extra=extra[:len(early)];assert len(extra)==len(early)
    for i,j in [*toploc,fine,*extra,*low]:co[i]=co[j]=0
    sx=a-sum(co);mx=n-a*t-sum(i*c for i,c in enumerate(co));P=1
    for (i,j),(b,cap,rich),repJ in [(pair,q,J0) for pair,q in zip(extra,early)]+[(pair,q,J) for pair,q in zip(low,clean)]:
        c1,c2=keeper[i],keeper[j];assert gcd(b,c1*c2)==1
        yy=(mx-i*sx)*pow(c2,-1,b)%b
        if rich:y=lift(repJ,b,yy,lo,cap//b);x=lift(repJ,b,(sx-c2*y)*pow(c1,-1,b)%b,lo,cap//b)
        else:g=reps(repJ,b,cap);y=g[yy];x=g[(sx-c2*y)*pow(c1,-1,b)%b]
        x*=c1;y*=c2;co[i]=P*x;co[j]=P*y;P*=b;sx,rr=divmod(sx-x-y,b);mx,qq=divmod(mx-i*x-j*y,b);assert rr==qq==0
    assert P==R;bn=hh+1;v=1
    for b in top:bn+=v*(b+1);v*=b
    digits=sx-bn;assert 0<=digits<v;v=1;dy=[];i,j=fine;co[i]=R*hh;co[j]=R
    for (i,j),b in zip(toploc,top):
        digits,y=divmod(digits,b);dy.append(y);co[i]=R*v*(b+y);co[j]=R*v;v*=b
    assert digits==0;s=n-a*t-sum(i*c for i,c in enumerate(co));q,r=divmod(s,R);assert r==0 and 0<=q<hh*v
    dig,z=divmod(q,hh);i,j=fine;co[i]-=R*z;co[j]+=R*z;v=1
    for (i,j),b in zip(toploc,top):
        dig,z=divmod(dig,b);co[i]-=R*v*z;co[j]+=R*v*z;v*=b
    xs=[c*(t+i) for i,c in enumerate(co)]
    assert dig==0 and len(xs)==k and min(xs)>0 and sum(co)==a and all(ci%c==0 for ci,c in zip(C,co)) and sum(xs)==n and lcm(*xs)==prod(range(t,t+k));return t, sum(keeper[i]>1 for e in extra for i in e)


if __name__=='__main__':
 import sys,json
 with open(sys.argv[1]) as f:rows=json.load(f)
 ticks=owned=0
 for lo,hi,_,lim,nt,ta,pc,*rest in rows:
    o=bank(lo,hi,lim,nt,ta,pc)
    for k in sorted({lo,hi}):
      for a in (o[6],o[7]):
        for v in (-(a//2),(a-1)//2):
          for j in range(100):
            n=a*(15151+k//2+j)+v;w=witness(lo,hi,k,n,a,lim,nt,ta,pc)
            if w is not None:break
          else:raise AssertionError('no witness')
          ticks+=1;owned+=w[1]
 print('PASS',ticks,'literal witnesses;',owned,'nontrivial early owner multipliers')
 assert owned>0
