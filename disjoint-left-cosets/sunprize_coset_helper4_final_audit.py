"""Private third reconstruction, from generator IDs rather than explicit row lists. No third-party code, no solver. Python 3.8+."""
from itertools import product,combinations
from math import gcd
from collections import Counter

def ck(ok):
 if not ok:raise ValueError('certificate failed')
def cycle(n,*letters):
 g=list(range(n));
 for a,b in zip(letters,letters[1:]+letters[:1]):g[a]=b
 return tuple(g)
def comp(g,h):return tuple(g[i] for i in h)
def group(n,gens):
 e=tuple(range(n));seen={e};todo=[e]
 while todo:
  z=todo.pop()
  for g in gens:
   v=comp(z,g)
   if v not in seen:seen.add(v);todo.append(v)
 return sorted(seen)
A=group(5,[cycle(5,0,i,j) for i,j in combinations(range(1,5),2)]);S=group(3,[cycle(3,0,1),cycle(3,1,2)]);ck((len(A),len(S))==(60,6));
def table(P):return [[P.index(comp(x,y)) for y in P] for x in P]
Aprod=table(A);Sprod=table(S);Ai=[r.index(0) for r in Aprod];Si=[r.index(0) for r in Sprod];pp=lambda x,y:3*Aprod[x//3][y//3]+(x+y)%3;qq=lambda x,y:2*Sprod[x//2][y//2]+(x+y)%2

def orbit(a,s,op,n):
 row=[a];b=op(a,s)
 while b!=a:
  ck(b not in row);row.append(b);b=op(b,s)
 ck(len(row)==n);return frozenset(row)
def family(sg,op,n):return [orbit(a,s,op,n) for a,s in sg]
Rp=family([(0,4),(37,16),(6,57),(36,87),(7,46)],pp,3);Bp=family([(37,14),(4,67),(3,45),(36,84),(6,1)],pp,3);R2=family([(0,39)],pp,2);B2=family([(39,36)],pp,2);D=family([(0,1),(2,1),(4,2),(7,5),(8,1)],qq,2);T=family([(0,6),(1,6),(2,8)],qq,3)
prodset=lambda r,b:[frozenset(product(x,y)) for x,y in product(r,b)]
Z=lambda i:(3*i,3)
# Stabilizer of the pair {1,3} (labels are now 1-based in the manuscript).
H=frozenset(Z(i) for i,a in enumerate(A) if {a[0],a[2]}=={0,2});X=prodset(Bp,D)+prodset(R2,T)+[H];Y=prodset(Rp,D)+prodset(B2,T);X0=set.union(set(),*map(set,X));Y0=set.union(set(),*map(set,Y));extra2={(3*i,3) for i in orbit(1,8,lambda i,j:Aprod[i][j],2)};extra3={(3*i,3) for i in orbit(27,10,lambda i,j:Aprod[i][j],3)};ck(X0==Y0|extra2|extra3|{Z(7)} and len(X0)==174 and len(Y0)==168)
rows=[]
for z in range(6):
 for block in (X if z else Y+[extra2,extra3]):rows.append({(p//3,p%3,q//2,q%2,z) for p,q in block})
for p,q in product(range(180),range(12)):
 if (p,q) not in X0:rows.append({(p//3,p%3,q//2,q%2,z) for z in range(6)})
G=set(product(range(60),range(3),range(6),range(2),range(6))); N=len(G);allseen=set();ind=[]
# A finite nonempty subset W is a left coset iff it is closed under (x,y,z) -> x*y^-1*z.
for W in rows:
 ck(bool(W) and W<=G and W.isdisjoint(allseen));allseen|=W;ind.append(N//len(W))
 for a,b,c in product(W,repeat=3):
  z=(Aprod[Aprod[a[0]][Ai[b[0]]]][c[0]],(a[1]-b[1]+c[1])%3,Sprod[Sprod[a[2]][Si[b[2]]]][c[2]],(a[3]-b[3]+c[3])%2,(a[4]-b[4]+c[4])%6);ck(z in W)
assertion=Counter(gcd(i,j) for i,j in combinations(ind,2));ck(N==12960 and len(rows)==2161 and G-allseen=={(7,0,1,1,0)} and assertion=={2160:2333880});print('PASS generator-orbit reconstruction and ternary closure of every row, full union and pair gcds:',N,len(rows),len(allseen),dict(Counter(ind)),dict(assertion),G-allseen)
