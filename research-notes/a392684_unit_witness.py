from math import factorial,lcm,prod
from functools import lru_cache
@lru_cache(2048)
def reps(J,b,L):
    g=[0]*b
    for x in range(1,L+1):
        if J%x==0 and not g[x%b]:g[x%b]=x
    assert all(g);return g

from a392684_unit_bank import improved,small,facs,sieve,gcd
@lru_cache(24)
def units(J,b,l,ub):
    phi=b
    for p,e in facs(b,sieve(l-1)):phi=phi//p*(p-1)
    a={}
    for x in small(J,l):
        if x>ub:break
        r=x%b
        if gcd(r,b)==1:a.setdefault(r,x)
        if len(a)==phi:return a
    a={1:1}
    for p,e in facs(J,sieve(l-1)):
        if b%p==0:continue
        old=list(a.items());v=1
        for j in range(e):
            v*=p
            for r,x in old:
                y=x*v
                if y<=ub:
                    z=r*v%b
                    if y<a.get(z,y+1):a[z]=y
            if len(a)==phi:return a
    raise AssertionError('incomplete unit group')

def lift(J,b,r,l,ub):
    g=gcd(b,r);v=b//g;w=r//g
    while gcd(w,b)!=1:w+=v
    d=g*units(J,b,l,ub)[w%b];assert d%b==r and b*J%d==0 and d<=b*ub;return d

def witness(lo,hi,k,n,a,lim,nt,tail):
    bs,top,R,W,U,amin,A,T,J,d,owner=improved(lo,hi,lim,nt,tail);assert amin<=a<=A
    h=k//2;hh=lo//2;t=(2*n+a)//(2*a)-h;assert t>0
    def vp(x,p):
        i=0
        while x%p==0:x//=p;i+=1
        return i
    C=[factorial(i)*factorial(k-1-i) for i in range(k)];co=[1]*k;reserved=set()
    for p in sieve(k-1):
        own=max(range(k),key=lambda i:vp(t+i,p));co[own]*=p**vp(C[own],p);reserved.add(own)
    if sum(x-1 for x in co)>W//owner:return None
    pairs=[(i,i+hh) for i in range(hh) if i not in reserved and i+hh not in reserved]
    peak=next(z for z in pairs if z[0]<=h-d and z[1]>=h+d);pairs.remove(peak);toploc=pairs[:len(top)-1]+[peak];assert len(toploc)==len(top)
    used=reserved|{v for z in toploc for v in z};adj=[(i,i+1) for i in range(0,k-1,2) if i not in used and i+1 not in used];fine,*low=adj[:len(bs)+1];assert len(low)==len(bs)
    for i,j in [*toploc,*low,fine]:co[i]=co[j]=0
    sx=a-sum(co);mx=n-a*t-sum(i*c for i,c in enumerate(co));P=1
    for (i,j),(b,cap,rich) in zip(low,bs):
        yy=(mx-i*sx)%b
        if rich:y=lift(J,b,yy,lo,cap//b);x=lift(J,b,(sx-y)%b,lo,cap//b)
        else:g=reps(J,b,cap);y=g[yy];x=g[(sx-y)%b]
        co[i]=P*x;co[j]=P*y;P*=b;sx,rr=divmod(sx-x-y,b);mx,qq=divmod(mx-i*x-j*y,b);assert rr==qq==0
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
    assert dig==0 and len(xs)==k and min(xs)>0 and sum(co)==a and all(ci%c==0 for ci,c in zip(C,co)) and sum(xs)==n and lcm(*xs)==prod(range(t,t+k));return t

if __name__=='__main__':
 count=0
 for lo,hi,lim,nt,ta in [(176,179,65536,3,5),(180,183,131072,3,7),(347,351,65536,3,5)]:
    o=improved(lo,hi,lim,nt,ta);assert o
    for k in (lo,hi):
      for a in (o[5],o[6]):
        for v in (-(a//2),(a-1)//2):
          for j in range(40):
            n=a*(15151+k//2+j)+v
            if witness(lo,hi,k,n,a,lim,nt,ta) is not None:break
          else:raise AssertionError('no witness')
          count+=1
 print('PASS',count,'full integer witnesses at bin, slope and offset endpoints')
