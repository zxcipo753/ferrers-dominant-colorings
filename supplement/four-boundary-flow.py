"""Conditional integer-flow completion of ten-block Ferrers quotas; Python 3.10+."""
from collections import Counter
from itertools import accumulate
import argparse
import json
from pathlib import Path
import random

import networkx as nx

from dilation_certificate import boundary, small_groups


def fill_intervals(lower, upper, target):
    if any(l > h for l, h in zip(lower, upper)) or not sum(lower) <= target <= sum(upper):
        return None
    spare = target - sum(lower)
    values = list(lower)
    for i, (l, h) in enumerate(zip(lower, upper)):
        take = min(spare, h-l)
        values[i] += take
        spare -= take
    return values


def complete(heights, widths, sizes, first, multiplicity=None):
    a,b,c,d = heights
    u,v,w,x = widths
    W = sum(widths)
    mult = [1]*len(sizes) if multiplicity is None else multiplicity
    assert W >= sum(heights) and sum(mult)==W and len(sizes)==len(first)==len(mult)
    assert all(type(n) is int and n>0 for n in mult)
    if any(len(f)!=4 or any(type(t) is not int or t<0 or t>n*cap for t,cap in zip(f,heights))
           or sum(f)>n*u for n,f in zip(mult,first)):
        return None
    if list(map(sum,zip(*first))) != [u*h for h in heights]:
        return None
    vals = [[n*h-e for h,e in zip(heights[:3],f[:3])] for n,f in zip(mult,first)]
    A,B,C = map(list,zip(*vals))
    Q = [n*q-sum(f) for n,q,f in zip(mult,sizes,first)]
    if sum(Q)!=a*(v+w+x)+b*(v+w)+c*v or any(not aa<=q<=aa+bb+cc for q,aa,bb,cc in zip(Q,A,B,C)):
        return None
    zero = [0]*len(sizes)
    hubs = [(a*v,zero,A,[max(0,aa-n*x) for aa,n in zip(A,mult)],W*x-a*x-sum(max(0,n*x-aa) for n,aa in zip(mult,A))),
            (a*(w+x)+b*w,[max(0,q-n*v) for n,q in zip(mult,Q)],[n*(w+x) for n in mult],[n*w for n in mult],a*x),
            ((b+c)*v,[max(0,q-aa-min(bb,n*w)) for q,aa,bb,n in zip(Q,A,B,mult)],
             [q-aa for q,aa in zip(Q,A)],C,b*v)]
    graph = nx.DiGraph()
    for j,(total,low,high,clip,budget) in enumerate(hubs):
        spare = total-sum(low)
        overflow = budget-sum(max(0,l-p) for l,p in zip(low,clip))
        if min(spare,overflow)<0 or any(l>h for l,h in zip(low,high)):
            return None
        graph.add_edge('s',j,capacity=spare)
        graph.add_edge(j,('gate',j),capacity=overflow)
        for i,(l,h,p) in enumerate(zip(low,high,clip)):
            standard = min(h,p)-min(l,p)
            graph.add_edge(j,('color',i),capacity=standard)
            graph.add_edge(('gate',j),('color',i),capacity=h-l-standard)
    demand = [q-sum(h[1][i] for h in hubs) for i,q in enumerate(Q)]
    if min(demand)<0:
        return None
    for i,dem in enumerate(demand):
        graph.add_edge(('color',i),'t',capacity=dem)
    value,flow = nx.maximum_flow(graph,'s','t')
    if value!=sum(demand):
        return None
    z,T,V = [[l+flow[j][('color',i)]+flow[('gate',j)][('color',i)]
              for i,l in enumerate(h[1])] for j,h in enumerate(hubs)]
    X = fill_intervals([max(0,t-n*w) for t,n in zip(T,mult)],[min(n*x,aa-zz) for aa,zz,n in zip(A,z,mult)],a*x)
    Y = fill_intervals([max(0,q-aa-bb) for q,aa,bb in zip(Q,A,B)],
                       [min(cc,sv) for cc,sv in zip(C,V)],c*v)
    if X is None or Y is None:
        return None
    return [[f[0],zz,aa-zz-xx,xx,f[1],sv-yy,q-aa-sv,f[2],yy,f[3]]
            for f,q,aa,zz,xx,yy,sv in zip(first,Q,A,z,X,Y,V)]


def verify_counts(h,w,q,counts,multiplicity=None):
    cells=[(r,c) for r in range(4) for c in range(4-r)]
    assert len(q)==len(counts) and all(len(vec)==10 for vec in counts)
    assert list(map(sum,zip(*counts)))==[h[r]*w[c] for r,c in cells]
    mult=[1]*len(q) if multiplicity is None else multiplicity
    for size,vec,m in zip(q,counts,mult):
        assert all(type(n) is int and n>=0 for n in vec) and sum(vec)==m*size
        for j in range(4):
            assert sum(v for v,(r,c) in zip(vec,cells) if r==j)<=m*h[j]
            assert sum(v for v,(r,c) in zip(vec,cells) if c==j)<=m*w[j]


def profile(h,w):
    segments,_=boundary(h,w)
    return [q for m,q in small_groups(segments,1) for _ in range(m)]


def outside_wide(h,w):
    shape=[n for n,k in zip(reversed(list(accumulate(w))),h) for _ in range(k)]
    return any(sum(tail[:k])<sum(min(k,t) for t in tail)
               for j in range(len(shape)) for tail in [shape[j:]] for k in range(1,len(tail)+1))


def outer_fails(h,w):
    original=[0,*accumulate(profile(h,w))]
    old=[0,*accumulate(profile(h[1:],w[:-1]))]
    return any(old[min(k,len(old)-1)]+h[0]*min(k,sum(w))>v for k,v in enumerate(original))


def search_first(h,w,q):
    from dilation_certificate import rows,margins,search
    cells=[(r,c) for r in range(4) for c in range(4-r)]
    eq,le=rows(cells,4,len(q))
    target=margins(h,w,cells,1,[(1,t) for t in q])
    vec=search(target,eq,le,4)
    return [[vec[i*10+j] for j in (0,4,7,9)] for i in range(len(q))]


def run():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('op',choices=['find','verify'])
    parser.add_argument('file',type=Path)
    parser.add_argument('--count',type=int,default=64)
    args=parser.parse_args()
    if args.op=='find':
        rng=random.Random(203962)
        cases=[]; seen=set(); unresolved=[]
        while len(cases)+len(unresolved)<args.count:
            h=tuple(rng.randint(1,8) for _ in range(4))
            w=tuple(rng.randint(1,8) for _ in range(4))
            if sum(h)>sum(w): h,w=w,h
            if (h,w) in seen or max(sum(h),sum(w))<=12: continue
            seen.add((h,w))
            if not all(outside_wide(a,b) and outer_fails(a,b) for a,b in [(h,w),(w,h)]): continue
            q=profile(h,w)
            try:
                first=search_first(h,w,q)
            except RuntimeError as exc:
                unresolved.append([h,w,str(exc)])
                continue
            cases.append([h,w,first])
        args.file.write_text(json.dumps({'cases':cases,'unresolved':unresolved},separators=(',',':'))+'\n')
    doc=json.loads(args.file.read_text())
    widths=Counter()
    for h,w,first in doc['cases']:
        assert all(outside_wide(a,b) and outer_fails(a,b) for a,b in [(h,w),(w,h)])
        q=profile(h,w)
        counts=complete(h,w,q,first)
        assert counts is not None
        verify_counts(h,w,q,counts)
        freq=Counter(q)
        grouped=[[sum(first[i][r] for i in range(len(q)) if q[i]==size) for r in range(4)]
                 for size in freq]
        classes=complete(h,w,list(freq),grouped,list(freq.values()))
        assert classes is not None
        verify_counts(h,w,list(freq),classes,list(freq.values()))
        widths[sum(w)]+=1
    print(len(doc['cases']),'exactly verified;',len(doc['unresolved']),'searches unresolved; width range',min(widths),max(widths))


if __name__=='__main__':
    run()
