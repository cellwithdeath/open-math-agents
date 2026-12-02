"""A392684: exact interval endpoints and a same-slope lifting obstruction.
Run with ordinary Python -B, without -O. No external modules or data files.
"""
from math import factorial as F, lcm, prod
from fractions import Fraction




def primaries(N, top):
    out = []
    for p in range(2, top + 1):
        if N % p == 0:  # all smaller prime factors have already been removed
            q = 1
            while N % p == 0:
                q *= p
                N //= p
            out.append(q)
    assert N == 1
    return out


def ranges(k):
    K, J = F(k), F(k+1)
    a = sorted(primaries(K, k)); rows = []
    first = k + sum(q-1 for q in a)
    def record(m, z):
        h = len(z); s = k-h; M = F(m)
        assert lcm(*z) == M and min(z) > 0 and 0 <= s < m
        rows.append((sum(z)+s, sum(z)+M//F(m-s)-1, m, tuple(z)))
    while len(a) >= 2:
        record(k, a)
        a = sorted([a[0]*a[1], *a[2:]])
    B, C = primaries(J, k+1)[:2]  # complete 2- and 3-primaries
    for z in ([B,J//B], [B,J//8], [B,J//4], [C,J//3]):
        record(k+1,z)
    rows.sort(); edge = first - 1
    for lo, hi, m, z in rows:
        assert first <= lo <= edge+1 and lo <= hi, (k,lo,hi,edge)
        edge = max(edge,hi)
    assert first <= 2**k-2 and edge == J//2 + C - 1
    return first, edge, rows


def witness(k, n, row):
    lo, hi, m, z = row
    assert lo <= n <= hi
    u = n - sum(z); entries = []; w = 1
    for b in range(m,m-(k-len(z)),-1):
        u,d = divmod(u,b)
        if d: entries.append((d,w,b))
        w *= b
    assert u == 0
    while len(entries)<k-len(z):
        i = next(i for i,(d,w,b) in enumerate(entries) if d*w>1)
        d,w,b = entries.pop(i)
        if d==1:
            b += 1; assert w%b==0; w//=b; d=b
        entries.extend(((d-1,w,b),(1,w,b)))
    xs = [*z, *(d*w for d,w,b in entries)]
    assert min(xs)>0 and len(xs)==k and sum(xs)==n and lcm(*xs)==F(m)
    return xs


def lift(r, t, right=True):
    h=len(r); y=t+h if right else t-1
    assert y>0
    d=[abs(y-(t+i)) for i in range(h)]
    H=F(h); assert prod(d)==H
    assert all((Fraction(F(i)*F(h-1-i))/v).denominator==1 for i,v in enumerate(r))
    x=[v*(t+i) for i,v in enumerate(r)]
    assert all(v.denominator==1 for v in x) and lcm(*map(int,x))==prod(range(t,t+h))
    parts=[int(z)*di for z,di in zip(x,d)]+[H*y]
    assert lcm(*parts)==prod(range(t,t+h))*y
    S=sum(ri*di for ri,di in zip(r,d))+H
    n=sum(parts)

    off=sum(ri*di*(t+i-y) for i,(ri,di) in enumerate(zip(r,d)))
    assert n==S*y+off
    return S,n,off


def scalar_lift(xs,t,right):
    h=len(xs); y=t+h if right else t-1
    assert y>0 and lcm(*xs)==prod(range(t,t+h))
    u=v=1; H=F(h); L=lcm(*range(1,h+1)); M=1
    for p in range(2,h+1):
        if any(p%j==0 for j in range(2,p)):continue
        q=p
        while q*p<=h:q*=p
        M*=q*p
        if y%(q*p)==0:
            a=H
            while a%p==0:v*=p; a//=p
        else:
            a=y
            while a%p==0:u*=p; a//=p
    assert y%u==0 and L%u==0 and H%(u*v)==0
    z=[u*x for x in xs]+[v*y]
    assert sum(z)==u*sum(xs)+v*y and lcm(*z)==y*prod(range(t,t+h))
    return u,v,M

def obstruction():
    H=F(13)
    for f in (2,4,6,24,30):
        A=22839*f; assert A < F(11) and min(A,H-13*12*A)>=45678
    # Full-factorial 13-row is a simple test witness at arbitrary starts.
    # Also test rational rows built from pairwise coprime primitive parts.
    tests=0
    for h in range(2,15):
        R=[Fraction(F(i)*F(h-1-i)) for i in range(h)]
        T=lcm(*range(1,h))**2
        for t,rs in [(3,R),(10**24+1,R),(T*2,[Fraction(F(h-1)),*(Fraction(1,i) for i in range(1,h))])]:
            for right in (False,True):
                if t>1 or right:
                    lift(rs,t,right);scalar_lift([int(r*(t+i)) for i,r in enumerate(rs)],t,right);tests+=1
    return tests

if __name__=='__main__':
    assert __debug__
    count=0
    for k in range(14,176):
        first,last,rows=ranges(k)
        if k<=20 or k in (64,65,100,175):
            for row in rows:
                for n in (row[0],(row[0]+row[1])//2,row[1]):
                    witness(k,n,row);count+=1
        if k==14:print('k=14:',first,last)
    print('162 exact interval-cover checks;',count,'literal prefix witnesses;',obstruction(),'test starts/orientations for both lifts')


