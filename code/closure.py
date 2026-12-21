#!/usr/bin/env python3
"""Check the order-eight files against extensions, deletions and local changes.

An invariant only finds a candidate match. In every case we exhibit and verify
the actual coordinate and letter permutations. This tests consistency of the
list, not the completeness of the census.
"""
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from arrays import Array, DATA, members, require
from switches import partitions

LETTERS = tuple(range(8))
PAIRS = tuple(combinations(LETTERS, 2))
GRID = set((x, y) for x in LETTERS for y in LETTERS)


class Frame:
    def __init__(self, columns):
        self.columns = tuple(tuple(a) for a in columns)
        self.d = d = len(columns)
        require(all(len(a) == 64 for a in columns), "wrong order")
        for a,b in combinations(columns, 2):
            require(set(zip(a,b)) == GRID, "invalid projection")
        self.cells = tuple(zip(*columns))
        lines = [0]*(8*d)
        for i,point in enumerate(self.cells):
            for j,label in enumerate(point):
                lines[8*j+label] |= 1 << i
        self.lines = lines
        avoid = []
        for point in self.cells:
            masks = [(lines[8*j+label]) for j,label in enumerate(point)]
            mask = (1<<64)-1
            for line in masks:
                mask &= ~line
            avoid.append(mask)
        # Per-line and per-direction keys have fixed lengths.
        linekeys = []
        for line in lines:
            p = []
            for x,y in combinations(members(line),2):
                common = avoid[x] & avoid[y]
                p.append(bytes(sorted((common & l).bit_count() for l in lines)))
            linekeys.append(b''.join(sorted(p)))
        self.color = [linekeys[k:k+8] for k in range(0,8*d,8)]
        self.key = [b''.join(sorted(c)) for c in self.color]
        self.signature = b''.join(sorted(self.key))

    def point(self, i, x, j, y):
        return self.cells[(self.lines[8*i+x] & self.lines[8*j+y]).bit_length()-1]


def verify(source, target, order, labels):
    """Check a map from source coordinate i to target coordinate order[i]."""
    d = source.d
    require(d == target.d and sorted(order) == list(range(d)), "direction map")
    for row in labels:
        require(tuple(sorted(row)) == LETTERS, "letter map")
    image = {tuple(labels[i][x] for i,x in enumerate(point)) for point in source.cells}
    expected = {tuple(point[j] for j in order) for point in target.cells}
    require(image == expected and len(image)==64, "incorrect map")


def relabel(source, target):
    """Complete partial maps using the unique cell on two nonparallel lines."""
    require(source.signature == target.signature, "no candidate")
    d = source.d

    def search(order, prev, todo):
        labels = [r[:] for r in prev]
        while todo:
            i,x,y = todo.pop()
            if labels[i][x] != -1:
                if labels[i][x] != y:
                    return None
                continue
            if y in labels[i] or source.color[i][x] != target.color[order[i]][y]:
                return None
            labels[i][x] = y
            for j in range(d):
                if i == j:
                    continue
                for a,b in enumerate(labels[j]):
                    if b == -1:
                        continue
                    u = source.point(i,x,j,a)
                    v = target.point(order[i],y,order[j],b)
                    for k in range(d):
                        value = labels[k][u[k]]
                        if value < 0:
                            todo.append((k,u[k],v[order[k]]))
                        elif value != v[order[k]]:
                            return None
        for i in range(d):
            if -1 in labels[i]:
                x = labels[i].index(-1)
                for y in LETTERS:
                    if y not in labels[i]:
                        ans = search(order, labels, [(i,x,y)])
                        if ans is not None:
                            return ans
                return None
        verify(source, target, order, labels)
        return order, labels

    for order in permutations(range(d)):
        if all(source.key[i] == target.key[j] for i,j in enumerate(order)):
            for point in target.cells:
                seeds = [(i,source.cells[0][i],point[order[i]]) for i in range(d)]
                res = search(order, [[-1]*8 for _ in range(d)], seeds)
                if res is not None:
                    return res
    raise ValueError("matching signature without a verified coordinate map")


def changes(columns):
    """Swap two letters of one coordinate on one connected component.

    Each component contains at least d-1 cells of each letter, so d >= 4
    allows at most two components. Complementing the choice just renames
    the two letters. We always take the component of the first cell.
    """
    for j,c in enumerate(columns):
        others = columns[:j] + columns[j+1:]
        lines = [[i for i,x in enumerate(c) if x==v] for v in LETTERS]
        for x,y in PAIRS:
            pool = lines[x]+lines[y]
            stack = [pool[0]]
            reached = {stack[0]}
            while stack:
                a = stack.pop()
                for b in pool:
                    if b not in reached and any(q[a] == q[b] for q in others):
                        reached.add(b)
                        stack.append(b)
            if len(reached) < 16:
                require(2*(len(columns)-1)<=len(reached)<=16-2*(len(columns)-1),
                        "component size")
                z = tuple(x+y-a if i in reached else a for i,a in enumerate(c))
                yield columns[:j] + (z,) + columns[j+1:]


def catalogue(d):
    records = (DATA/f'8-{d}.txt').read_text('ascii').splitlines()
    for i,record in enumerate(records,1):
        a = Array(8,d,record)
        yield i,a,Frame(a.coordinates)


def main():
    lookup = {4:{},5:{}}
    records = {}
    for d in (4,5):
        for i,a,f in catalogue(d):
            require(f.signature not in lookup[d], "repeated key")
            lookup[d][f.signature] = i
            records[d,i] = f.columns
        print("Indexed",d,"coordinates,",len(lookup[d]),"arrays",flush=True)
    require([len(lookup[d]) for d in (4,5)] == [2165,39], "input count")

    @lru_cache(maxsize=48)
    def target(d,j):
        return Frame(records[d,j])

    def locate(cols):
        src = Frame(cols)
        j = lookup[src.d][src.signature]
        dst = target(src.d,j)
        relabel(src,dst)
        return j

    deletions, extensions = Counter(), Counter()
    for i in range(1,40):
        cols = records[5,i]
        for left in combinations(cols,4):
            deletions[locate(left)] += 1
    require(set(deletions)==set(range(2128,2166)),"deletion coverage")
    print("Deletions",sum(deletions.values()),"onto",len(deletions),flush=True)

    for i,a,f in catalogue(4):
        for p in partitions(a):
            require(i in deletions,"unexpected extension")
            z = [-1]*64
            for t,part in enumerate(p):
                for j in members(part):
                    z[j] = t
            extensions[locate(f.columns+(tuple(z),))] += 1
    require(set(extensions) == set(range(1,40)) and sum(extensions.values())==1017,
            "extension coverage")
    print("Extensions",sum(extensions.values()),"onto",len(extensions),flush=True)

    for d in (4,5):
        count = moved = 0
        for i in range(1,len(lookup[d])+1):
            for cols in changes(records[d,i]):
                j = locate(cols)
                count += 1
                moved += i != j
        print("Component swaps",d,"coordinates,",count,"of which",moved,
              "change species",flush=True)
    print("PASS actual relabelings verified on all outputs.")


if __name__ == '__main__':
    main()
