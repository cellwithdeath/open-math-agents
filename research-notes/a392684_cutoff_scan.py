"""Check all integer orders on an interval, with no gap from adaptive subdivision.
Each passing bin proves the full quantifier over n for all k in that bin.
"""
from a392684_stratified import site_count
from functools import lru_cache
from time import monotonic
import sys,json

def cover(start,end):
    bins=[];failed=[]
    def visit(lo,hi):
        # Keep the finite sieve/analytic pi switch on bin boundaries.
        if lo<2**21<hi:return visit(lo,2**21) and visit(2**21+1,hi)
        if hi>lo+max(32,lo//8):
            m=(lo+hi)//2;return visit(lo,m) and visit(m+1,hi)
        if lo<4096 and hi>lo+max(8,lo//128):
            m=(lo+hi)//2;return visit(lo,m) and visit(m+1,hi)
        sched=([8,12,16,4,0,20,-2] if lo<4096 else [0,4,8,12,16]) if lo<65536 else [0]
        for z in sched:
            depth=18 if lo<8192 else 14; tight=lo<65536
            ok,stats=site_count(lo,hi,4,depth,z,tight)
            if ok:
                bins.append([lo,hi,z,depth,int(tight),*stats]);return True
        if hi==lo:failed.append(lo);return False
        m=(lo+hi)//2;return visit(lo,m) and visit(m+1,hi)
    e=start.bit_length()-1;ts=monotonic()
    while 1<<e<=end:
        L=max(start,1<<e);U=min(end,(1<<(e+1))-1)
        if not visit(L,U):raise AssertionError(('uncertified',failed))
        print('certified interval',L,U,'total bins',len(bins),'seconds',round(monotonic()-ts,1),flush=True);e+=1
    p=start
    for lo,hi,*rest in bins:assert lo==p and hi>=lo;p=hi+1
    assert p==end+1
    return bins
if __name__=='__main__':
    lo,hi=map(int,sys.argv[1:3]);bins=cover(lo,hi)
    if len(sys.argv)>3:
        from pathlib import Path
        with Path(sys.argv[3]).open('x',encoding='utf8') as f:json.dump(bins,f,separators=(',',':'))
    print('PASS continuous integer range',lo,hi,'bins',len(bins),flush=True)
