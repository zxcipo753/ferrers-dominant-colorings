"""Independently replay each positive analytic decision and verify the census population."""
import argparse
from fractions import Fraction
from functools import lru_cache
from itertools import accumulate, groupby, product
from math import gcd
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from dilation_certificate import boundary


@lru_cache(maxsize=65536)
def envelope(shape):
    if not shape:
        return ((Fraction(0),0,0),)
    values=[(l,len(list(group))) for l,group in groupby(shape)]
    lens,heights=zip(*values)
    widths=tuple(b-a for a,b in zip((0,*lens[:0:-1]),reversed(lens)))
    segments,_=boundary(heights,widths)
    knots=[];value=Fraction(0)
    for lo,hi,slope in segments:
        intercept=value-lo*slope
        assert intercept.denominator==1
        knots.append((lo,slope,int(intercept)))
        value+=(hi-lo)*slope
    assert value==sum(shape)
    knots.append((segments[-1][1],0,int(value)))
    return tuple(knots)


def scaled_value(env,time):
    return min(a*time.numerator+b*time.denominator for _,a,b in env)


def verify_strip(h,w,j):
    lens=list(accumulate(w))[::-1];m=4-j;u=w[j]
    shape=tuple(l for n,l in zip(h,lens) for _ in range(n))
    lengths=[l-u if r<m else l for r,l in enumerate(lens)]
    base=tuple(l for n,l in zip(h,lengths) if l for _ in range(n))
    D,B=envelope(shape),envelope(base)
    base_knots={k for k,_,_ in D+B}
    for mask in range(1<<m):
        ids=[r for r in range(m) if mask&(1<<r)]
        size=sum(h[r] for r in ids)
        R=envelope(tuple(lengths[r] for r in ids if lengths[r] for _ in range(h[r])))
        for k in base_knots | {k for k,_,_ in R}:
            lhs=scaled_value(D,k)+scaled_value(R,k)-scaled_value(B,k)
            assert lhs<=k.numerator*size+k.denominator*u*(sum(h[:m])-size),(h,w,j,mask,k)


def verify(path,cap):
    groups=list(product(range(1,cap+1),repeat=4))
    expect={(h,w) for h in groups for w in groups if h<=w and gcd(*h,*w)==1}
    all_count=len(expect);rank_count=0
    for row in path.read_text().splitlines():
        *v,code=map(int,row.split())
        h,w=tuple(v[:4]),tuple(v[4:])
        expect.remove((h,w))
        if code==-1:continue
        assert 0<=code<8
        if code>=4:h,w=w,h
        verify_strip(h,w,code%4)
        rank_count+=1
    assert not expect
    print(f'{all_count} primitive rays up to transposition; {rank_count} valid strip '
          f'certificates; {all_count-rank_count} sent to coefficient replay.')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('census',type=Path)
    p.add_argument('--cap',type=int,default=4)
    args=p.parse_args()
    verify(args.census,args.cap)
