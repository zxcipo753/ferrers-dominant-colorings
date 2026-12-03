"""Verify all finite cases left by the short-side enumerator using exact arithmetic."""
import argparse
import gzip
import json
from collections import Counter
from pathlib import Path
from box_certificates import census_rows, key
from dilation_certificate import tasks, certify
from prefix_shape_test import automatic_prefixes

HERE=Path(__file__).resolve().parent


def verify(census, supplement):
    with gzip.open(HERE/'box5.json.gz','rt') as stream:
        old=json.load(stream)
    with gzip.open(supplement,'rt') as stream:
        extra=json.load(stream)
    seen=set()
    extra_used=set()
    counts=Counter()
    for h,w in census_rows(census):
        name=key(h,w)
        assert name not in seen
        seen.add(name)
        if name in old:
            vectors=old[name]
            counts['old certificates']+=1
        elif any(all(v is None for v in automatic_prefixes(a,b))
                 for a,b in [(h,w),(w,h)] if sum(a)>=sum(b)):
            counts['rank prefix test']+=1
            continue
        else:
            vectors=extra[name]
            extra_used.add(name)
            counts['additional certificates']+=1
        assert vectors
        indices=set()
        for i,margin,eq,ub in tasks(h,w):
            certify(margin,eq,ub,vectors[i])
            indices.add(i)
        assert indices==set(vectors)
        counts['coefficient vectors']+=len(indices)
    assert extra_used==set(extra)
    print(dict(counts))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('census',type=Path)
    parser.add_argument('supplement',type=Path)
    args=parser.parse_args()
    verify(args.census,args.supplement)
