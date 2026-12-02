"""Pinned concrete input and recipe certificates, no moving-bank import, no writes.
Optional: --literal checks actual k-part witnesses at boundaries and carries.
Arg --json prints every full certificate. The G comparison is performed ONLY for
z explicitly specified in the owner's message; other rows give rescue thresholds.
"""
from a392684_worker_uniform_center import candidate,bank,brief,need,literal
from math import factorial,prod
import sys,json
# Exact A copied from fixed(k,k,65536,3,5)[6], k=40..51 in order.
DATA=[
(7882797741229316505600,8190,0,10604499373,26),
(7882797741229316505600,8190,0,10604499373,None),
(17900417870966292480000,8190,0,10604499373,27),
(1449933847548269690880000,420,1,30517578125,None),
(1061243967751260733440000,420,1,30517578125,27),
(1965266606946779136000000,4095,0,137858491849,None),
(157657868125008958586880000000,8190,0,1792160394037,26),
(157657868125008958586880000000,8190,0,1792160394037,None),
(252353611262329117212672000000,8190,0,1792160394037,None),
(17664752788363038204887040000000,8190,1,3138428376721,None),
(104924519179705909751316480000000,4095,0,23298085122481,27),
(8918584130275002328861900800000000,8190,0,23298085122481,None)]

def get(k):
    A,q,rule,gamma,z=DATA[k-40]; H=k*A; bankinfo=bank(k,H,q,rule);need(bankinfo is not None,'bank gaps')
    row=candidate(k,H,q,bankinfo,8192,-257,());need(row is not None,'padding');row['rule']=rule
    need(row['Gamma']==gamma and prod(row['period'].values())//row['B']>(k-1)//2,'pinned certificate')
    G=None if z is None else ((k//2+1)*A+(1<<z)-1)//(1<<z)
    need(G is None or G>=gamma,'given lock falls short');return row,G

if __name__=='__main__':
    checks=0
    for k in range(40,52):
        row,G=get(k);checks+=literal(row) if '--literal' in sys.argv else 0
        print(k,row['Gamma'],G if G is not None else '-',len(row['high']),len(row['padding']),flush=True)
        if '--json' in sys.argv:print(json.dumps(row,sort_keys=True))
    print('12 exact universal rescue rows;',checks,'literal witnesses; no direct-lock proof run')
