"""Recheck three small orders including all finite-prefix integers, from no saved tables."""
from a392684_small_complement import gaps,prefix
from math import lcm

def cover(k,slopes,expect):
    sign=[];period=1
    for A,E in zip(slopes,expect):
        M,holes=gaps(k,A);assert sum(x.bit_count() for x in holes)==E
        sign.append((A,M,holes));period=lcm(period,A*M)
    A,M,holes=sign[0];accepted=0
    for u,word in enumerate(holes):
        while word:
            d=word&-word;r=A*u+d.bit_length()-1;word-=d
            for n in range(r,period,A*M):
                assert any(not ((gap[(n//b)%m]>>(n%b))&1) for b,m,gap in sign[1:]);accepted+=1
    bound=(k-1)*max(slopes)-k*(k-1)//2;assert prefix(k,2**k-2,bound)==(True,None)
    print('PASS',k,'slopes',slopes,'period',period,'lifted first-row holes checked',accepted,'prefix through',bound,flush=True)
if __name__=='__main__':
    assert __debug__;cover(5,[20,24],[22,22]);cover(6,[50],[0]);cover(7,[105],[0])
