"""Enumerate every two-label Kempe change preserving the prescribed frequencies."""
from collections import Counter, defaultdict
from itertools import combinations


def conflicts(table):
    # The shape here has a=b=2 and u=1.
    return tuple(max(0,k-sum(any(i not in r for r in table[:k]) for i in range(1,7)))
                 for k in (2,4))


def moves(table):
    for x,y in combinations(range(1,7),2):
        edges={(r,c):i for r,row in enumerate(table)
               for c,i in enumerate(row) if i in (x,y)}
        adjacent=defaultdict(list)
        for edge in edges:
            r,c=edge
            adjacent[0,r].append(edge)
            adjacent[1,c].append(edge)
        unseen=set(edges)
        components=[]
        while unseen:
            first=min(unseen)
            unseen.remove(first)
            part=[first]
            for r,c in part:
                for f in adjacent[0,r]+adjacent[1,c]:
                    if f in unseen:
                        unseen.remove(f)
                        part.append(f)
            components.append((part,sum(1 if edges[e]==x else -1 for e in part)))
        for mask in range(1,1<<len(components)):
            flipped=[part for j,(part,d) in enumerate(components) if mask>>j&1]
            if sum(d for j,(_,d) in enumerate(components) if mask>>j&1):
                continue
            out=[list(row) for row in table]
            for part in flipped:
                for r,c in part:
                    out[r][c]=x+y-out[r][c]
            yield tuple(map(tuple,out)), (x,y,tuple(e for part in flipped for e in part))


if __name__=='__main__':
    from prefix_repair import repair,columns
    start=((1,2,3,4,5),(2,4,5,3,1),(4,3,1,2),(6,5,2,1),(3,1),())
    assert conflicts(start)==(1,0)
    first=list(moves(start))
    assert all(sum(conflicts(t))>=1 for t,_ in first)
    assert all(Counter(i for row in t for i in row)==Counter(i for row in start for i in row)
               and all(len(set(r))==len(r) for r in list(t)+columns(t)) for t,_ in first)
    print('single-pair frequency-preserving changes:',len(first))
    for mid,op in first:
        if conflicts(mid)!=conflicts(start):
            continue
        for end,op2 in moves(mid):
            if conflicts(end)==(0,0):
                full=repair(end,1)
                q=[sum(i in r for r in full) for i in range(1,7)]
                ranks=[min(k*(r+c)+sum(max(0,len(row)-c) for row in full[r:])
                           for r in range(7) for c in range(7)) for k in range(7)]
                assert q==[b-a for a,b in zip(ranks,ranks[1:])]
                print('neutral change, then improving change (zero-based cells):',op,op2)
                print('resulting full coloring:',full)
                raise SystemExit(0)
    raise AssertionError('expected a two-change repair')
