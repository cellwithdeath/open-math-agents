from a392684_owner_digits import row
from functools import lru_cache
import json,sys

def cover(lo,hi):
 rows=[]
 def visit(l,u):
    if u-l<8:
        for nt,ta,li,pc in [(3,5,65536,8),(3,7,131072,8),(3,5,65536,6),(3,5,65536,5),(3,8,65536,6),(4,5,65536,8),(2,5,65536,8),(2,5,131072,6)]:
            for z in (36,40,38,42,44,32,46,48,50,34):
                hit=row(l,u,z,li,nt,ta,pc)
                if hit:rows.append(hit);print('bin',*hit,flush=True);return
    if u==l:print('not certified',l,flush=True);return
    m=(l+u)//2;visit(l,m);visit(m+1,u)
 visit(lo,hi)
 n=lo
 for l,u,*_ in rows:assert l==n;n=u+1
 assert n==hi+1
 return rows
if __name__=='__main__':
 x=cover(int(sys.argv[1]),int(sys.argv[2]));print('PASS',len(x),flush=True)
 if len(sys.argv)>3:
    with open(sys.argv[3],'x',encoding='utf8') as f:json.dump(x,f,separators=(',',':'))
