"""Verify the plane decomposition and the order-eight partition counts."""
from collections import Counter
from itertools import combinations
from math import gcd

from arrays import DATA, checked, members, require
from rank import independent


def binary_full(b, incidence):
    pivots = {}
    for z in members(b):
        v = incidence[z]
        while v and v.bit_length() in pivots:
            v ^= pivots[v.bit_length()]
        if not v:
            return False
        pivots[v.bit_length()] = v
    return True


def matching_on_line(a, line, incidence):
    used = 0
    for x, y in combinations(members(line), 2):
        b = a.common(x, y)
        if binary_full(b, incidence) or independent(a.inc[z] for z in members(b)):
            continue
        pair = (1 << x) | (1 << y)
        if used & pair:
            return False
        used |= pair
    return True


def kernel(b, lines):
    """Return nullity and union of kernel supports by rational row reduction.

    Store each row as integers and cancel its content. A nonzero rational
    row multiple does not affect the equations. Zero and duplicate
    equations may be omitted.
    """
    points = list(members(b))
    a = [[(h >> j) & 1 for j in points] for h in {m & b for m in lines if m & b}]
    pivots = {}
    for j in range(len(points)):
        r = len(pivots)
        h = next((h for h in range(r, len(a)) if a[h][j]), None)
        if h is None:
            continue
        pivots[j] = r
        a[r], a[h] = a[h], a[r]
        for i, row in enumerate(a):
            if i != r and row[j]:
                v = [a[r][j]*x-row[j]*y for x, y in zip(row, a[r])]
                g = gcd(*v)
                a[i] = [x//g for x in v] if g > 1 else v
    free = set(range(len(points))) - pivots.keys()
    support = sum(1 << x for j, x in enumerate(points)
                  if j in free or any(a[pivots[j]][i] for i in free))
    return len(free), support


def prune(a, incidence):
    # compat[z][x] contains all y for which the pair x,y admits a kernel
    # vector nonzero at z. Start without any assumptions on repetitions.
    counts = Counter()
    compat = [[0 for _ in a.cells] for _ in a.cells]
    for line in a.lines:
        for x, y in combinations(members(line), 2):
            b = a.common(x, y)
            dim, active = (0, 0) if binary_full(b, incidence) else kernel(b, a.lines)
            counts[dim] += 1
            # A nonzero real kernel vector needs at least d entries of
            # each sign, using only the zero sums on intersecting lines.
            require(not dim or active.bit_count() >= 2*a.d, 'kernel support too small')
            for z in members(active):
                compat[z][x] |= 1 << y
                compat[z][y] |= 1 << x

    return counts, prune_edges(a,compat)


def prune_edges(a,compat):
    edges = list(a.avoid)
    while True:
        drop = [0 for _ in a.cells]
        for z in a.cells:
            for x in members(edges[z]):
                candidates = edges[z] & compat[z][x]
                if any(not (candidates & a.lines[h]) for h in a.inc[x]):
                    drop[z] |= 1 << x
                    drop[x] |= 1 << z
        if not any(drop):
            break
        edges = [e & ~b for e, b in zip(edges, drop)]
    for z in a.cells:
        for line in a.lines:
            for x, y, w in combinations(members(line & edges[z]), 3):
                mask = (1 << y) | (1 << w)
                require(not (compat[z][x] & mask == mask and compat[z][y] & (1 << w)),
                        ('triangle found', z, x, y, w))
    return sum(e.bit_count() for e in edges)//2


def partitions(a):
    def extend(remaining, chosen):
        r = chosen.bit_count()
        if r == a.n:
            yield chosen
            return
        for x in members(remaining & a.lines[r]):
            yield from extend(remaining & a.avoid[x], chosen | (1 << x))

    through = [[] for _ in a.cells]
    for transversal in extend(a.full, 0):
        for x in members(transversal):
            through[x].append(transversal)

    def visit(remaining, parts):
        if not remaining:
            yield tuple(parts)
            return
        x = (remaining & -remaining).bit_length() - 1
        for t in through[x]:
            if remaining & t == t:
                yield from visit(remaining ^ t, parts + [t])
    return visit(a.full, [])


def disconnected(a, p, q):
    total = p | q
    reached = p & -p
    while True:
        expanded = reached
        for i in members(reached):
            expanded |= total & ~a.avoid[i]
        if expanded == reached:
            return reached != total
        reached = expanded


def matching_number(a, parts):
    graph = [0]*a.n
    for i, j in combinations(range(a.n), 2):
        if disconnected(a, parts[i], parts[j]):
            graph[i] |= 1 << j
            graph[j] |= 1 << i

    def maximum(mask):
        if not mask:
            return 0
        i = (mask & -mask).bit_length() - 1
        rest = mask ^ (1 << i)
        ans = maximum(rest)
        for j in members(graph[i] & rest):
            ans = max(ans, 1 + maximum(rest ^ (1 << j)))
        return ans
    return maximum((1 << a.n)-1)


def main(exhaustive=False):
    table = []
    marked = {}
    fallback = []
    nullities, remaining, switched, other = Counter(), Counter(), {}, Counter()
    for i, a in checked(8, 4):
        inc = [sum(1 << h for h in labels) for labels in a.inc]
        shortcut = any(matching_on_line(a, line, inc) for line in a.lines)
        if not shortcut:
            fallback.append(i)
        if exhaustive or not shortcut:
            counts, edges = prune(a, inc)
            nullities.update(counts)
            remaining[edges] += 1
        matchings = Counter(matching_number(a, p) for p in partitions(a))
        require(bool(matchings) == (i > 2127), ('partition status', i))
        if matchings:
            table.append(' '.join(map(str,[i-2127]+[matchings[k] for k in range(5)])))
        if exhaustive and edges:
            marked[i] = (edges, dict(matchings))
        if any(k>0 for k in matchings):
            switched[i-2127] = dict(sorted(matchings.items()))
        else:
            other.update(matchings)
    require(fallback == [33, 167, 231, 237, 251, 326, 359, 924, 1696, 1697] +
            [2127+j for j in (1, 4, 6, 13, 16, 17, 18, 19, 22, 36)], fallback)
    print(f'n=8 d=4   {i} distinct arrays   {i-len(fallback)} matching certificates   {len(fallback)} other cases')
    print(f'Pruned {sum(remaining.values())} arrays, no triangles')
    print('Nullities', dict(sorted(nullities.items())))
    print('Surviving edge counts', dict(sorted(remaining.items())))
    if exhaustive:
        expected = {410:(128,{}), 452:(128,{}), 924:(64,{}), 944:(64,{}), 2009:(64,{}),
                    2135:(128,{0:1}), 2142:(128,{0:1}), 2143:(448,{4:16}),
                    2145:(1120,{0:60,4:764}), 2163:(576,{3:8,4:100})}
        require(marked == expected, ('per-species profile', marked))
        print('Nonempty edge sets with partition profiles', marked)
        require(nullities == {0: 1844243, 1: 91001, 2: 4492, 3: 99, 4: 5}, nullities)
        require(remaining == {0: 2155, 64: 3, 128: 4, 448: 1, 576: 1, 1120: 1}, remaining)
    require(switched == {16: {4: 16}, 18: {0: 60, 4: 764}, 36: {3: 8, 4: 100}}, switched)
    require(table == (DATA/'partitions.txt').read_text('ascii').splitlines(),
            'per-record partition counts')
    print('PASS   per-record partition counts on all 38 extendible arrays')
    require(other == {0: 69}, other)
    print('Switchable arrays by index in the nonmaximal file', switched)
    print('Other partitions by matching number', dict(other))
    total = sum(other.values()) + sum(sum(row.values()) for row in switched.values())
    print('PASS  ',total,'partitions  ',len(switched),'switchable species')
