"""Place the digit bank first; shallow prime corrections use separate spare slots."""
from a392684_unit_bank import *
from a392684_relocate import lock
@lru_cache(64)
def fixed(l,u,limit=65536,nt=3,tail=5):
    h=l//2;hb=u//2;ps=sieve(l-1);pc=len(sieve(u-1));peak=h//2;d=min(h-(peak),peak+h-hb);nr=min(h-2*nt-1,(l-pc)//2-nt-1)
    if d<=0 or nr<tail:return None
    C=gcd(*(factorial(i)*factorial(l-1-i) for i in range(l)));J=lcm(*range(1,h+1));left=C//J;top=[]
    for x in range((h+1)//2,1,-1):
        while len(top)<nt and left%x==0:top.append(x);left//=x
    if len(top)!=nt:return None
    top.sort();P=prod(top);B=h+1;v=1
    for x in top:B+=v*(x+1);v*=x
    # The cheap final low digits keep the costly early representatives harmless.
    from a392684_residue_digits import digit_cap
    suffix=[]
    for x in reversed(divs(left,ps,min(limit,8192))):
        if x<=1 or J%x or left%x or len(suffix)==tail:continue
        q=digit_cap(J,x,8192,48)
        if q:
            while left%x==0 and len(suffix)<tail:suffix.append((x,q,False));left//=x
    early=[]
    rsuf=prod(b for b,q,_ in suffix);survivable=rsuf*P//(64*nr)
    for turn in range(nr-len(suffix)):
        if left==1:break
        choices=divs(left,ps,limit);idx=len(choices)-1;found=False
        while idx>=1:
            b=choices[idx];q=unitcap(J,b,l)
            if q and q<survivable*prod(x for x,y,z in early):
                early.append((b,b*q,True));left//=b;found=True;break
            idx=bisect_right(choices,15*b//16)-1
        if not found:break
    bs=sorted(early+suffix,key=lambda z:-ceilq(z[1],z[0]));R=1;U=0
    for b,q,_ in bs:U+=2*R*q;R*=b
    W=R*P;assert C%(J*W)==0 and all(J%i==0 for i in range(1,2*top[-1]))
    for den in (2,3,4,5,6,8,12,16,24,32,48,64):
        A=R*B+W//den
        if 2*(d*W-hb*(A-W))>A:break
    for own in (32,64,128):
        cap=W//own;amin=R*B+u+U+cap
        if amin<A and cap//pc>1 and 2*(d*W-hb*(A-W))>A:return bs,top,R,W,U,amin,A,cap//pc,J,d,own
    return None



def row(l,u):
 for nt,ta,lim in [(3,5,65536),(3,7,131072),(2,5,65536),(2,3,65536),(3,3,16384),(2,2,32768),(3,7,4096),(2,4,131072),(2,1,8192)]:
    o=fixed(l,u,lim,nt,ta)
    if o:
       for z in (32,36,28,30,34,26,38,40,24,22,20,42,44):
          hit=lock(l,u,o[5],o[6],o[7],z)
          if hit:return [l,u,nt,ta,lim,*hit]
 return None

def cover(l,u):
 if u-l<8:
    q=row(l,u)
    if q:print('bin',*q,flush=True);return [q]
 if l==u:print('uncertified',l,flush=True);return []
 m=(l+u)//2;return cover(l,m)+cover(m+1,u)
if __name__=='__main__':
 import sys,json
 if sys.argv[1]=='cover':
    l,u=map(int,sys.argv[2:4]);rows=cover(l,u);n=l
    for a,b,*_ in rows:assert a==n;n=b+1
    assert n==u+1
    with open(sys.argv[4],'x',encoding='utf8') as f:json.dump(rows,f,separators=(',',':'))
 else:
    for l in map(int,sys.argv[1:]):print(l,row(l,l),flush=True)
