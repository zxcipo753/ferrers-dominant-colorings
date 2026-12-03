"""Exact sufficient test on every dilation of a four-length template."""
from fractions import Fraction
from itertools import accumulate
import sys


def cut_lines(group_sizes, lengths):
    for i, height in enumerate([0, *accumulate(group_sizes)]):
        for width in {0,*lengths}:
            area = sum(n*max(0,l-width) for n,l in zip(group_sizes[i:],lengths[i:]))
            yield height+width,area


def automatic_prefixes(h,w):
    """A nonempty interval is a failure of a bound only, never a disproof."""
    H, u = sum(h), w[0]
    if H < sum(w):
        raise ValueError('transpose first')
    lengths = [sum(w[:4-i]) for i in range(4)]
    full_lines = list(cut_lines(h,lengths))
    failures = []
    for groups, t in enumerate(accumulate(h[:2]),1):
        lines = [(s-u,c) for s,c in full_lines]
        lines.extend(cut_lines(h[:groups],[l-u for l in lengths[:groups]]))
        low,high = Fraction(0),Fraction(H)
        for s,c in lines:
            slope,intercept = s-t+u,c-u*(H-t)
            if slope > 0:
                low = max(low,Fraction(-intercept,slope))
            elif slope < 0:
                high = min(high,Fraction(intercept,-slope))
            elif intercept <= 0:
                high = low
            if low >= high:
                break
        failures.append(None if high<=low else (low,high))
    return failures


def census(filename):
    counts=[0,0,0]
    for line in open(filename):
        *z,old=map(int,line.split())
        if old != -1:
            continue
        h,w=z[:4],z[4:]
        choices=[automatic_prefixes(a,b) for a,b in [(h,w),(w,h)] if sum(a)>=sum(b)]
        remaining=min(sum(v is not None for v in choice) for choice in choices)
        counts[remaining]+=1
    return counts


if __name__=='__main__':
    if len(sys.argv)==2:
        print('remaining tests on former rank-lift failures (0,1,2):',census(sys.argv[1]))
    else:
        for n in (1,4,5,7,13,60,200):
            assert automatic_prefixes([1,1,n,2],[1,n+1,1,1])==[None,None]
        print('passed family spot checks')
