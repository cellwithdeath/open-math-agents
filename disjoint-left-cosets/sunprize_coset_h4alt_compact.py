"""Self-contained compact witness. Pure Python; constructs 2,161 actual left cosets in S_19, checks each.
Run with python -I -B. All digits/tables specified here; no solver, input files or search code.
"""
from itertools import permutations,product
from collections import Counter
from math import gcd
from functools import reduce

def require(b):
 if not b:raise ValueError('invalid certificate')
def comp(p,q):return tuple(p[i] for i in q)
def inv(p):return tuple(p.index(i) for i in range(len(p)))
def shift(k):return [tuple((i+t)%k for i in range(k)) for t in range(k)]
def blocks(*p):return tuple(v+sum(len(w) for w in p[:i]) for i,q in enumerate(p) for v in q)
A5=[p for p in permutations(range(5)) if sum(a>b for i,a in enumerate(p) for b in p[i+1:])%2==0];S3=list(permutations(range(3)));id19=tuple(range(19))
# Label P=A5 x C3 by a=3*i+j and Q=S3 x C2 by b=2*i+j.
P=[blocks(*t) for t in product(A5,shift(3))];Q=[blocks(*t) for t in product(S3,shift(2))];G=[blocks(p,q,z) for p,q,z in product(P,Q,shift(6))];require(len(set(G))==len(G)==12960)
def leftcos(L):
 a=L[0];v=inv(a);H={comp(v,g) for g in L};require(len(H)==len(L) and tuple(range(len(a))) in H and all(comp(u,w) in H for u,w in product(H,H)));require({comp(a,h) for h in H}==set(L))
def support(F):
 flat=[u for tile in F for u in tile];require(len(flat)==len(set(flat)));return set(flat)
R3=[[0,4,8],[37,50,54],[6,51,78],[36,75,108],[7,65,144]]
B3=[[37,51,65],[4,50,75],[3,54,108],[36,78,144],[6,7,8]]
R2=[[0,39]];B2=[[39,3]]
D=[[0,1],[2,3],[4,6],[7,10],[8,9]];T=[[0,6,8],[1,7,9],[2,4,10]]
for F in [R3,B3,R2,B2]:
 for l in F:leftcos([P[t] for t in l])
for F in [D,T]:
 for l in F:leftcos([Q[t] for t in l])
require(support(R3)-support(B3)==support(R2)-support(B2)=={0}); require(support(B3)-support(R3)==support(B2)-support(R2)=={3});require((support(R2)|support(B2))&(support(R3)|support(B3))=={0,3});require(support(D)==support(T)|{3} and 3 not in support(T))
# Each product is a left coset in P x Q, ID=12*a+b.
def times(F,H):return [[12*a+b for a,b in product(f,h)] for f,h in product(F,H)]
R=times(R3,D)+times(B2,T);B=times(B3,D)+times(R2,T);rr=support(R);bb=support(B);require(rr-bb=={3} and bb-rr=={39});
emb=lambda i:36*i+3 # ((A5[i],0), Q[3])
U=B+[[emb(i) for i in [0,7,10,27,30,33]]];V=R;E=[[emb(i) for i in x] for x in [[1,10],[27,30,33]]];hole=emb(7);su=support(U);sv=support(V);require(su==sv|support(E)|{hole} and len(su-sv)==6)
# In layers 1..5 use U. In layer 0 use V plus the two exceptional rows.
rows=[[6*t+z for t in l] for z in range(6) for l in (V+E if z==0 else U)];rows += [[6*t+z for z in range(6)] for t in range(len(P)*len(Q)) if t not in su];occupied=support(rows);require(occupied==set(range(len(G)))-{6*hole});
for l in rows:leftcos([G[t] for t in l]);
c=Counter(len(G)//len(l) for l in rows);require(c=={2160:2159,4320:1,6480:1});K=len(rows);m=max(gcd(i,j) for i in c for j in c if i!=j or c[i]>1);require(m==2160 and K==2161);print('PASS S19-permutation check: order',len(G),'rows',K,'covered',len(occupied),'missing ID',6*hole,'max gcd',m,'indices and counts',dict(c));print('patch supports:',len(su),len(sv),'local exceptions IDs',E,'local uncovered ID',hole)
