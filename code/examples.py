"""Small-order existence witnesses. All tests are over integers."""
from collections import Counter
from itertools import combinations
from arrays import Array, DATA, require


def array(lines, q):
    """Check all parallel classes and transversal intersections."""
    require(len(lines) >= 2, 'missing coordinate')
    universe = set(range(q*q))
    for group in lines:
        require(len(group) == q and all(len(h) == q for h in group), 'bad line size')
        require(set.union(*group) == universe, 'uncovered point')
    for s, t in combinations(lines, 2):
        require(all(len(h & k) == 1 for h in s for k in t), 'bad class intersection')


def even(q, poly):
    # Polynomial basis over F_2. The switching bit is the leading bit.
    def mul(a, b):
        val = 0
        while b:
            if b & 1:
                val ^= a
            b >>= 1
            a <<= 1
            if a & q:
                a ^= poly
        return val
    require(all(len({mul(a, b) for b in range(q)}) == q for a in range(1, q)),
            'nonfield')
    directions = [[{x*q + (b ^ mul(a, x)) for x in range(q)} for b in range(q)]
                  for a in range(q//2)]
    array(directions, q)
    if q == 8:
        # Identify this construction in the catalogue. First coordinates
        # are the directions 0,1. The next two are z,1+z for z^3=z+1.
        from rebuild import normalize
        latin = [[['']*q for _ in range(q)] for _ in range(2)]
        for x in range(q):
            for y in range(q):
                for i, a in enumerate((2, 3)):
                    latin[i][y][x ^ y] = chr(97+(y ^ mul(a, x)))
        from closure import Frame, relabel
        a = Array(8, 4, normalize(latin, 0))
        sig = a.signature()
        candidates = (DATA/'8-4.txt').read_text('ascii').splitlines()[2127:]
        require([i for i, w in enumerate(candidates, 1)
                 if Array(8, 4, w).signature() == sig] == [18], 'affine example')
        target = Array(8,4,candidates[17])
        original = Frame([tuple(y ^ mul(j, x) for x in range(q) for y in range(q))
                          for j in range(4)])
        order,labels = relabel(original,Frame(target.coordinates))
        print('order 8   finite-field example matches nonmaximal index 18')
        print('direction map',order,'letter maps',labels)
    counts = set()
    for chosen in range(1 << (q//2)):
        # Integer representative of the ray. Ignore the common sqrt(2)
        # denominator in a changed plane. Proportional rays in this list
        # are identical because the first nonzero coefficient is always 1.
        entries = []
        for x in range(q):
            for y in range(q):
                v = [0]*q
                if chosen & (1 << (x//2)) and y >= q//2:
                    v[x & ~1] = 1
                    v[x | 1] = (-1)**(x & 1)
                else:
                    v[x] = 1
                entries.append(tuple(v))
        for group in directions:
            for h in group:
                for i, j in combinations(h, 2):
                    require(sum(a*b for a, b in zip(entries[i], entries[j])) == 0,
                            'nonorthogonal line')
        counts.add(len(set(entries)))
    require(counts == set(range(q, 2*q+1, 2)), counts)
    print(f'order {q}   {q//2-1} outputs   exact integer rays {sorted(counts)}')


def odd(q):
    # q=7 uses F_7. q=9 uses (a+bi) with i^2=-1 over F_3.
    require(q in (7, 9), 'unsupported order')
    p = 7 if q == 7 else 3

    def mul(a, b):
        return ((a % p)*(b % p) - (a//p)*(b//p)) % p + \
               p*((a//p*(b % p) + (a % p)*(b//p)) % p)

    def sub(a, b):
        return (a % p - b % p) % p + p*((a//p - b//p) % p)

    def dot(a, b):
        return (a % p)*(b % p) + (a//p)*(b//p)
    field = range(q)
    u = {mul(x, x) for x in range(1, q)}
    alpha, beta = sorted(u)[:2]
    g = [mul(alpha if x in u else beta, x) for x in field]
    points = range(q*q)
    # A character of G is exp(2 pi i <parameter,point>/p).
    # All words start at exponent zero, so distinguish rays by equality.
    words = [tuple((dot(a, x) + dot(b, g[x])) % p for x in field)
             for a, b in map(lambda t: divmod(t, q), points)]
    require(len(set(words)) == q*q and all(w[0] == 0 for w in words), 'coincident rays')

    def vec_sub(a, b):
        return sub(a//q, b//q)*q + sub(a % q, b % q)
    # Search all slopes, including zero and the vertical direction.
    directions = []
    for c in range(q+1):
        m = [i//q if c == q else sub(i % q, mul(c, i//q)) for i in points]
        if len({m[x*q+g[x]] for x in field}) != q:
            continue
        kernel = [z for z in points if m[z] == 0]
        pullbacks = {i for i in points if all(
            (dot(i//q, z//q) + dot(i % q, z % q)) % p == 0 for z in kernel)}
        labels = {min(vec_sub(i, j) for j in pullbacks) for i in points}
        directions.append([{vec_sub(i, j) for j in pullbacks} for i in sorted(labels)])
    require(len(directions) == len(u), 'number of directions')
    array(directions, q)
    for group in directions:
        for line in group:
            for i, j in combinations(line, 2):
                counts = Counter((a-b) % p for a, b in zip(words[i], words[j]))
                require(all(counts[k] == q//p for k in range(p)), 'unbalanced exponents')
    print(f'order {q}   {len(u)-1} outputs   {len(set(words))} distinct character rays')


def main():
    for q in (7, 9):
        odd(q)
    for q, poly in ((4, 0b111), (8, 0b1011), (16, 0b10011)):
        even(q, poly)
    print('PASS   existence examples')
