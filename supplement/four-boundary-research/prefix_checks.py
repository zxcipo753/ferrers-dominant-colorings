"""Independent finite tests of prefix repair and two-pass straightening. Python 3.10+."""
from collections import Counter
from itertools import accumulate, combinations_with_replacement, product
from prefix_repair import columns, missing_capacity, repair, straighten_columns


def transpose(table):
    return columns(table)


def prefix_limits(table, height):
    counts = Counter()
    for t, row in enumerate(table,1):
        counts.update(row)
        if max(counts.values()) > t:
            return False
    return True


def small_straightenings():
    count = 0
    for height in range(1,4):
        for sizes in combinations_with_replacement(range(1,height+1),height):
            shape = sizes[::-1]
            stops = [0,*accumulate(shape)]
            for values in product(range(1,height+1), repeat=sum(shape)):
                table = [values[i:j] for i,j in zip(stops,stops[1:])]
                if not prefix_limits(table,height) or not prefix_limits(transpose(table),height):
                    continue
                out = transpose(straighten_columns(transpose(straighten_columns(table))))
                assert list(map(len,out)) == list(shape)
                assert Counter(i for r in out for i in r)==Counter(values)
                assert all(len(set(r))==len(r) for r in out+transpose(out))
                count += 1
    return count


def four_row_cores():
    # Exhaust labelled residual colorings for the four positive lengths in a 4x4 box.
    # This check allows nondominant frequencies whenever all prefix tests pass.
    shape = [3,2,1,0]
    stops = [0,*accumulate(shape)]
    count=0
    for values in product(range(1,5),repeat=sum(shape)):
        core = [values[i:j] for i,j in zip(stops,stops[1:])]
        if any(len(set(r))!=len(r) for r in core+columns(core)):
            continue
        if any(missing_capacity(core[:k],4,1)<k for k in range(1,5)):
            continue
        repair(core,1)
        count+=1
    return count


def strip_width_tests():
    # Several non-singleton strips from explicit cyclic full fillings.
    count=0
    for h in range(6,17):
        for u in range(2,h-2):
            sizes=[h]*2+[u+2]+[u+1]+[u]*(h-4)
            for offset in range(h):
                core=[[(r+c+offset)%h+1 for c in range(u,length)]
                      for r,length in enumerate(sizes)]
                repair(core,u)
                count+=1
    return count


def frozen_middle():
    pals=[{1,2,3,4,5},{1,2,3,4},{1,2,3,4},{1,2,3},{1}]
    bad=[{1,4,5},{2,3,4},{2,3,4},{1,2,3},{1}]
    def valid(upper):
        lower=[p-x for p,x in zip(pals,upper)]
        return (all(len(x)==min(3,len(p)) and x<=p for x,p in zip(upper,pals))
                and max(Counter(i for x in upper for i in x).values())<=3
                and max(Counter(i for x in lower for i in x).values())<=2)
    assert valid(bad)
    moves=0
    for j,(p,x) in enumerate(zip(pals,bad)):
        for up in p-x:
            for down in x:
                changed=bad.copy()
                changed[j]=(x-{down})|{up}
                moves+=1
                assert not valid(changed)
    full=[[5,4,3,2,1],[2,1,4,3],[4,3,2,1],[3,2,1],[1]]
    assert all(len(v)==len(set(v)) for v in full+columns(full))
    assert list(map(set,columns(full)))==pals
    assert [set(v[:3]) for v in columns(full)]==[{2,4,5},{1,3,4},*bad[2:]]
    q=[sum(i in row for row in full) for i in range(1,6)]
    ranks=[min(k*(r+c)+sum(max(0,len(row)-c) for row in full[r:])
               for r in range(6) for c in range(6)) for k in range(6)]
    assert q==[b-a for a,b in zip(ranks,ranks[1:])]
    return moves


if __name__=="__main__":
    print('two-pass weak tables',small_straightenings())
    print('labelled four-row cores',four_row_cores())
    print('strip width at least two',strip_width_tests())
    print('blocked individual middle exchanges',frozen_middle())
