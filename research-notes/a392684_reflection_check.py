"""Independent scalar residue indexing and original LCM witness reconstruction for order 11."""
from math import prod,lcm,factorial
from random import Random
from itertools import product
from a392684_two_free import Portfolio
from a392684_nine import slots

def absent(row,r,Q):return bool(row is not None and (row[r%Q]>>(r//Q))&1)

def literal(port,n,aa,rows):
    Q=port.Q;m,v=port.free
    for A in aa:
      for direction in (1,-1):
        u,r=divmod(direction*n,A)
        for j in sorted(range(port.k-1),key=lambda i:abs(2*i-port.k+1)):
            t=u-j;B=A*j+r
            ss=[tab[t%q] for q,tab in zip(port.mods,port.tabs)];req=[None] if ss[2]&port.ob else slots(ss[2])
            for i2,i3,i5 in product(slots(ss[0]),slots(ss[1]),req):
                mode=0 if i5 is None else i5-m+1
                if not ((rows[A][i2,i3][mode][B%Q]>>(B//Q))&1):continue
                ds=[[d for d in z if d<=A and all(i!=ind or port.C[i]//d%p for ind,p in [(i2,2),(i3,3),(i5,5)])] for i,z in enumerate(port.opt)]
                cap=A//Q;layers=[[1]+[0]*cap]
                for i in port.outer:
                    pre=layers[-1];nxt=[0]*(cap+1)
                    for d in ds[i]:
                        b=d//Q;shift=i*b
                        for x in range(cap-b+1):
                            if pre[x]:nxt[x+b]|=pre[x]<<shift
                    layers.append(nxt)
                for d1,d2 in product(ds[m],ds[v]):
                    s=A-d1-d2;b=B-m*d1-v*d2
                    if min(s,b)<0 or s%Q or b%Q:continue
                    s//=Q;b//=Q
                    if not (layers[-1][s]>>b)&1:continue
                    co={m:d1,v:d2}
                    for pos in reversed(range(len(port.outer))):
                        i=port.outer[pos]
                        for d in ds[i]:
                            z=d//Q
                            if s>=z and b>=i*z and (layers[pos][s-z]>>(b-i*z))&1:break
                        else:raise AssertionError('unrecoverable DP predecessor')
                        co[i]=d;s-=z;b-=i*z
                    assert s==b==0
                    if direction==-1:t=-t-(port.k-1);co={i:co[port.k-1-i] for i in range(port.k)}
                    xs=[co[i]*(t+i) for i in range(port.k)]
                    assert t>0 and min(xs)>0 and len(xs)==port.k and sum(xs)==n and lcm(*xs)==prod(range(t,t+port.k))
                    return A,direction
                raise AssertionError('compressed positive hit not reproduced')
    raise AssertionError('no witness')

if __name__=='__main__':
    port=Portfolio(11,5,4);aa=[22831,45662];rows=port.compile(aa);rng=Random(39268411);count=0;examples={}
    for A in aa:
        plain=port.bank(A,rows[A],False);mirror=port.bank(A,rows[A],True)
        for _ in range(100):
            u=rng.randrange(port.M);b=mirror(u)
            for r in list(range(11))+list(range(A-10,A))+[rng.randrange(A) for z in range(200)]:
                n=A*u+r;q,z=divmod(-n,A);x=absent(plain(u),r,5);y=absent(plain(q%port.M),z,5)
                assert absent(b,r,5)==(x and y);count+=1
                if x and not y:examples[A]=n
    n0=10**31*493149600
    print('PASS scalar reflection comparisons',count,'sample mirror-only classes',examples,flush=True)
    for z in [0,1,249,10213,246574799]+list(examples.values()):print('original witness',z,literal(port,n0+z,aa,rows),flush=True)
    iv=[]
    for z in ([256,81,25,7,11],[256,81,25,77]):
        s=11-len(z);assert lcm(*z)==factorial(11);iv.append((sum(z)+s,sum(z)+prod(range(12-s,12))-1))
    assert iv[0][0]==386 and iv[0][1]+1>=iv[1][0] and iv[1][1]>=456565;print(iv)
