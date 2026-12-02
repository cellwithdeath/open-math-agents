"""Build a literal witness using reassigned full primaries, not slot-factorial multipliers."""
from math import factorial,prod,lcm
from a392684_fixed_slots import fixed,sieve
from a392684_unit_witness import reps,lift

def witness(lo,hi,k,n,a,lim,nt,tail):
    bs,top,R,W,U,amin,A,T,J,d,own=fixed(lo,hi,lim,nt,tail);assert lo<=k<=hi and amin<=a<=A
    h=k//2;hh=lo//2;t=(2*n+a)//(2*a)-h;assert t>0
    def vp(x,p):
        v=0
        while x%p==0:v+=1;x//=p
        return v
    peak=(hh//2,hh//2+hh);pairs=[(i,i+hh) for i in range(hh) if (i,i+hh)!=peak];toploc=pairs[:len(top)-1]+[peak];assert peak[0]<=h-d and peak[1]>=h+d
    used={j for e in toploc for j in e};adj=[(i,i+1) for i in range(0,k-1,2) if not used.intersection((i,i+1))];fine,*low=adj[:1+len(bs)];assert len(low)==len(bs)
    used.update(j for e in [fine,*low] for j in e);free=[i for i in range(k) if i not in used];ps=sieve(k-1);assert len(free)>=len(ps)
    co=[int(i not in used) for i in range(k)];outside=0
    for i,p in zip(free,ps):
        ex=sum(vp(t+j,p) for j in range(k));q=p**ex
        if q>T:return None
        co[i]=q//p**vp(t+i,p);C=factorial(i)*factorial(k-1-i);outside+=C%co[i]!=0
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
    assert dig==0 and len(xs)==k and min(xs)>0 and sum(co)==a and sum(xs)==n and lcm(*xs)==prod(range(t,t+k));return t,outside


if __name__=='__main__':
 import sys,json
 rows=json.load(open(sys.argv[1]));ticks=alien=0
 for lo,hi,nt,ta,lim,*_ in rows:
    o=fixed(lo,hi,lim,nt,ta)
    for k in sorted({lo,hi}):
      for a in (o[5],o[6]):
        for v in (-(a//2),(a-1)//2):
          for j in range(100):
            n=a*(15151+k//2+j)+v;w=witness(lo,hi,k,n,a,lim,nt,ta)
            if w is not None:break
          else:raise AssertionError('no witness')
          ticks+=1;alien+=w[1]
 print('PASS',ticks,'literal witnesses;',alien,'reassignments outside slot factorial budget')
 assert alien>0
