"""Construct a full Ferrers coloring from a core satisfying the row-prefix test."""
from collections import Counter, deque
from itertools import groupby


def missing_capacity(rows, height, strip):
    counts = Counter(i for row in rows for i in row)
    return sum(min(strip, len(rows)-counts[i]) for i in range(1, height+1))


def order_equal_rows(core, height, strip):
    used = [0] * (height + 1)
    ordered = []
    for _, group in groupby(core, key=len):
        remaining = list(group)
        while remaining:
            def gain(row):
                return sum(used[i] < strip and i not in row for i in range(1, height+1))
            chosen = max(range(len(remaining)), key=lambda j: gain(remaining[j]))
            row = remaining.pop(chosen)
            ordered.append(row)
            for i in range(1, height+1):
                used[i] += i not in row
    return ordered


def divide_strip(tickets, height, strip):
    # A ticket joins a label to its row in the sorted batches of size strip.
    counts = [Counter() for _ in range(height)]
    for j, (stamp, label) in enumerate(sorted(tickets)):
        row = j // strip
        assert stamp <= row+1
        counts[row][label] += 1
    rows = [[] for _ in range(height)]
    for _ in range(strip):
        owner = {}
        def augment(row, seen):
            for label in sorted(counts[row]):
                if not counts[row][label] or label in seen:
                    continue
                seen.add(label)
                if label not in owner or augment(owner[label], seen):
                    owner[label] = row
                    return True
            return False
        for row in range(height):
            if not augment(row, set()):
                raise AssertionError("regular bipartite graph lacks a perfect matching")
        for label, row in owner.items():
            rows[row].append(label)
            counts[row][label] -= 1
    return rows


def straighten_columns(table):
    # Edges are indexed by their original row and column, including parallel
    # column--label edges. Deferred acceptance uses the individual occurrences.
    height = len(table)
    width = len(table[0])
    pending = {(r, c) for r, row in enumerate(table) for c in range(len(row))}
    out = [[0] * len(row) for row in table]
    for day in range(height):
        choices = [[] for _ in range(width)]
        for edge in sorted(pending):
            choices[edge[1]].append(edge)
        queue = deque(c for c in range(width) if choices[c])
        held = {}
        while queue:
            c = queue.popleft()
            if not choices[c]:
                continue
            edge = choices[c].pop()   # columns prefer deeper original rows
            label = table[edge[0]][c]
            if label not in held or edge < held[label]:
                if label in held:
                    queue.append(held[label][1])
                held[label] = edge   # a label prefers an earlier row
            else:
                queue.append(c)
        for label, edge in held.items():
            c = edge[1]
            assert c < len(out[day]) and not out[day][c]
            out[day][c] = label
            pending.remove(edge)
    assert not pending and all(all(row) for row in out)
    return out


def columns(table):
    return [[row[j] for row in table if j < len(row)] for j in range(len(table[0]))]


def repair(core, strip):
    height = len(core)
    assert height and strip > 0 and len(core[0])+strip <= height
    assert all(len(a) >= len(b) for a,b in zip(core,core[1:]))
    assert all(len(set(s)) == len(s) for s in list(core)+columns(core))
    assert all(1 <= i <= height for row in core for i in row)
    ordered = order_equal_rows(core, height, strip)
    if any(missing_capacity(ordered[:s], height, strip) < strip*s for s in range(1,height+1)):
        raise ValueError("this core fails the prefix certificate")
    tickets = []
    for i in range(1,height+1):
        missing = [r for r,row in enumerate(ordered,1) if i not in row]
        assert len(missing) >= strip
        tickets.extend((r,i) for r in missing[:strip])
    added = divide_strip(tickets,height,strip)
    provisional = [left+list(right) for left,right in zip(added,ordered)]
    full = straighten_columns(provisional)
    assert all(len(set(row)) == len(row) for row in full+columns(full))
    assert [set(v) for v in columns(full)[strip:]] == [set(v) for v in columns(core)]
    assert all(set(v)==set(range(1,height+1)) for v in columns(full)[:strip])
    return full


if __name__ == "__main__":
    core = [[6,5,4,3,2,1], [4,7,5,2,1,3], [5,4,6,1],
            [2,1,3], [3,2,1], [1,3,2], []]
    full = repair(core,1)
    h = len(full)
    q = [sum(i in r for r in full) for i in range(1,h+1)]
    assert q == [7,6,6,4,4,3,2]
    cells = {(r,c) for r,row in enumerate(full) for c in range(len(row))}
    # Independent rank check using Ferrers prefix covers.
    ranks = [min(k*(r+c)+sum(i>=r and j>=c for i,j in cells)
                 for r in range(h+1) for c in range(h+1)) for k in range(h+1)]
    assert q == [b-a for a,b in zip(ranks,ranks[1:])]
    blocked = [core[i] for i in (0,1,3,4,5)]
    assert missing_capacity(blocked,h,1) == 4 < len(blocked)
    print('Dominant coloring with unchanged old column palettes:')
    for row in full:
        print(*row)
