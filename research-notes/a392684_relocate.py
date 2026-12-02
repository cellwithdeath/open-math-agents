"""Bound failed windows by deep prime powers, after moving shallow primaries to separate slots."""
from a392684_unit_bank import *
from math import comb

def simple(l,u,lim=65536,nt=3,ta=5):
    o=improved(l,u,lim,nt,ta)
    if not o:return None
    _,_,R,W,U,amin,A,T,J,d,own=o
    return amin,A,T

def occupancy(l,u,T,V):
    # If there is no deep site, all primaries are small enough to relocate independently.
    F=factorial(u-1);z=0
    for p,e in facs(F,sieve(u-1)):
        Q=p
        while Q*p**e<=T:Q*=p
        # If primary P_p>T then at the max-valuation site p^vp(t+i)>=Q.
        # Distinct candidates need not use the same prime; sum the crude occupancies.
        z+=1+V//Q
    return z

def lock(l,u,amin,A,T,z):
    H=1<<z;G=ceilq((u//2+1)*A,H);X=isqrt((A-amin)//(2*G))
    if not 16<=X<=2**22 or not rescue_flex(l,u,A,H,X):return None
    B=occupancy(l,u,T,2*H);tab=prime_table(1<<X.bit_length());
    for div in (4,3,6,2,8,12,16):
        Y=X//div;s=bisect_right(tab,X)-bisect_right(tab,Y);L=0
        while (Y+1)**(L+1)<=2*H:L+=1
        if s>=2 and linear_clique(s,B,L) and (Y+1)**min(s,256)>128*H*u*u:return [z,B,X,Y,s,L]
    return None

if __name__=='__main__':
 import sys
 for l in map(int,sys.argv[1:]):
    for n,t,lim in [(3,5,65536),(3,7,131072),(2,3,65536),(2,2,8192),(2,1,4096),(2,6,8192),(3,3,8192)]:
        o=simple(l,l,lim,n,t)
        if not o:continue
        hit=next((s for z in (32,36,28,30,34,26,38,40,24,42) if (s:=lock(l,l,*o,z))),None)
        if hit:print(l,'bank',lim,n,t,'lock',hit,flush=True);break
    else:print(l,'no',flush=True)
