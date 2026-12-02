from a392684_fixed_slots import *
from a392684_relocate import occupancy
from a392684_medium import prime_table
from math import isqrt

def rescue(l,u,A,Gamma):
 if u*A>=factorial(l):return False
 Cmin=factorial((l-1)//2)*factorial(l//2);Cmax=factorial((u-1)//2)*factorial(u//2)
 for bits in range(2,max(3,l//2+1)):
    K=1<<bits
    if Cmin<=80*u*A*K+8*u or Gamma<2**(u+1)*max(u*u,K*K):continue
    bases=[]
    for p in sieve(l-1):
        if p>K:break
        v=p
        while v*p<=K:v*=p
        bases.append(v)
    bases.sort(reverse=True);v=1;i=j=0
    for at,b in enumerate(bases,1):
        v*=b
        if not i and v>4*u*A:i=at
        if not j and v>Cmax:j=at
        if i and j:break
    if i and j and 2*i+j<=(l-1)//2:return bits
 return False


def direct(l,u,o,Z):
 a,A,T=o[5:8];H=1<<Z;g=ceilq((u//2+1)*A,H);X=isqrt((A-a)//(2*g));
 if not 16<=X<=2**21:return
 U=(u//2+1)*A;b=occupancy(l,u,T,2*H);tab=prime_table(1<<X.bit_length());B=rescue(l,u,A,g)
 for div in (4,3,6,2,8,12,16):
    Y=X//div;s=bisect_right(tab,X)-bisect_right(tab,Y);L=0
    while (Y+1)**(L+1)<=2*H:L+=1
    if s>=2 and linear_clique(s,b,L) and (Y+1)**min(s,512)>2*U:
       return [Z,b,X,Y,s,L,B,g.bit_length()]

def visit(l,u):
 if u-l<4:
    for nt,ta,lim in [(3,5,65536),(2,5,65536),(3,7,131072),(2,3,8192),(2,1,8192)]:
        o=fixed(l,u,lim,nt,ta)
        if not o:continue
        for z in (27,28,26,30,32,25,34,24,29,31):
            d=direct(l,u,o,z)
            if d and d[6]:ret=[l,u,nt,ta,lim,*d];print('bin',*ret,flush=True);return [ret]
 if l==u:print('uncertified',l,flush=True);return []
 m=(l+u)//2;return visit(l,m)+visit(m+1,u)
if __name__=='__main__':
 import sys,json
 l,u=map(int,sys.argv[1:3]);rows=visit(l,u);k=l
 for a,b,*_ in rows:assert a==k;k=b+1
 assert k==u+1
 with open(sys.argv[3],'x',encoding='utf8') as f:json.dump(rows,f,separators=(',',':'))
