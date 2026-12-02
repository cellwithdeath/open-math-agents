"""Check the exact moving bank -> deep sites -> common offset -> centered witness chain."""
from a392684_direct_cover import direct,fixed,ceilq
from a392684_worker_uniform_center_fixed import get,DATA
from a392684_worker_uniform_center import literal,prod
from a392684_worker_uniform_lift import ranges
import sys

def check(k,points=False):
    o=fixed(k,k,65536,3,5);A=o[6];assert DATA[k-40][0]==A
    row,_=get(k);assert row['H']>= (k//2+1)*A and prod(row['period'].values())//row['B']>(k-1)//2
    lo,edge,_=ranges(k);assert lo<=2**k-2 and edge> (k//2+2)*A
    for z in range(16,42):
        hit=direct(k,k,o,z);g=ceilq((k//2+1)*A,1<<z)
        if hit and g>=row['Gamma']:break
    else:raise ValueError(('no lock',k))
    return [k,z,hit[1:6],g,row['Gamma'],literal(row) if points else 0]
if __name__=='__main__':
 assert __debug__
 for k in range(40,52):print(check(k,'--literal' in sys.argv),flush=True)
 print('PASS complete consecutive range 40..51, every n >= 2^k-2')
