"""The mod-five rank certificate for orders seven, eight and nine."""
from itertools import combinations
from arrays import checked, members, require


def independent(columns):
    """Sparse column elimination over F_5. Each column lists its ones."""
    pivots = {}
    for ones in columns:
        v = dict.fromkeys(ones, 1)
        while v:
            i = min(v)
            c = v[i]
            if i not in pivots:
                inv = pow(c, -1, 5)
                pivots[i] = {j: (inv * t) % 5 for j, t in v.items()}
                break
            for j, t in pivots[i].items():
                a = (v.get(j, 0) - c*t) % 5
                if a:
                    v[j] = a
                else:
                    v.pop(j, None)
        else:
            return False
    return True


def certify(a):
    count = 0
    for x, y in combinations(members(a.lines[0]), 2):
        b = a.common(x, y)
        require(independent(a.inc[z] for z in members(b)), ('dependent pair', x, y))
        count += 1
    return count


def main():
    from switches import partitions
    # A new classical coordinate exists exactly when its level sets give
    # a partition into transversals. Verify the table split independently
    # of the published maximal/nonmaximal labels.
    for n,d,cutoff in ((7,4,5),(8,5,38),(9,5,232)):
        count = 0
        for i,a in checked(n,d):
            can_extend = next(partitions(a),None) is not None
            require(can_extend == (i>cutoff), ('extension status',n,d,i))
            count += int(can_extend)
        print(f'n={n} d={d}   {i-count} maximal   {count} extendible')
    total = 0
    for n, d, expected in ((7, 4, 147), (8, 5, 1092), (9, 5, 13356)):
        count = 0
        for index, a in checked(n, d):
            count += certify(a)
        require(count == expected, 'wrong number of pair checks')
        total += count
        print(f'n={n} d={d}   {index:3} distinct arrays   {count:5} pairs of rank {(n-d)*(n-d+1)} mod 5')
    require(total == 14595, total)
    print(f'PASS   {total} full-rank tests')


if __name__ == '__main__':
    main()
