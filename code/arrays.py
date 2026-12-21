"""Input validation and inequivalence of the classical orthogonal arrays."""
from itertools import combinations
from pathlib import Path


DATA = Path(__file__).resolve().parent / 'certificates'
# Egan and Wanless, Enumeration of MOLS of small order, species counts.
SIZES = {(7, 4): 7, (8, 5): 39, (9, 5): 371, (8, 4): 2165}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def members(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def expand(n, word):
    require(len(word) == n*(n-2) and set(word) <= set('012345678'[:n]), 'bad word')
    a = [*range(n), *map(int, word)]
    last = []
    for j in range(n):
        missing = set(range(n)) - set(a[j::n])
        require(len(missing) == 1, 'column has no unique completion')
        last.append(missing.pop())
    return a + last


class Array:
    def __init__(self, n, d, record):
        self.n, self.d = n, d
        self.cells = range(n*n)
        words = record.split()
        require(len(words) == d-2, 'wrong number of squares')
        coordinates = [[i//n for i in self.cells], [i % n for i in self.cells]]
        coordinates.extend(expand(n, w) for w in words)
        require(coordinates[2][::n] == list(range(n)), 'first column out of order')
        for p, q in combinations(coordinates, 2):
            require(len(set(zip(p, q))) == n*n, 'nonbijective projection')
        self.coordinates = coordinates
        # inc[x] lists the d lines containing x. Each line is a set of cells.
        self.inc = [tuple(i*n + c[x] for i, c in enumerate(coordinates)) for x in self.cells]
        lines = [0]*(n*d)
        for x in self.cells:
            for j in self.inc[x]:
                lines[j] |= 1 << x
        self.lines = lines
        self.full = (1 << (n*n)) - 1
        self.avoid = []
        for x in self.cells:
            mask = self.full
            for j in self.inc[x]:
                mask &= ~lines[j]
            require(mask.bit_count() == (n-1)*(n+1-d), 'bad avoider count')
            self.avoid.append(mask)

    def common(self, x, y):
        require(x != y and not (self.avoid[x] & (1 << y)), "pair must be collinear")
        b = self.avoid[x] & self.avoid[y]
        require(b.bit_count() == (self.n-self.d)*(self.n-self.d+1), 'bad common count')
        return b

    def signature(self):
        """Nested sorted lists, concatenated at fixed lengths. No hashes."""
        directions = []
        for j in range(0, self.n*self.d, self.n):
            group = []
            for line in self.lines[j:j+self.n]:
                pairs = []
                for x, y in combinations(members(line), 2):
                    b = self.common(x, y)
                    pairs.append(bytes(sorted((b & h).bit_count() for h in self.lines)))
                group.append(b''.join(sorted(pairs)))
            directions.append(b''.join(sorted(group)))
        return b''.join(sorted(directions))


def checked(n, d, folder=DATA):
    records = (folder / f'{n}-{d}.txt').read_text('ascii').splitlines()
    require(len(records) == SIZES[n, d], (n, d, 'wrong count'))
    seen = set()
    for i, row in enumerate(records, 1):
        a = Array(n, d, row)
        sig = a.signature()
        require(sig not in seen, (n, d, i, 'duplicate line invariant'))
        seen.add(sig)
        yield i, a
    require(len(seen) == SIZES[n, d], 'incomplete coverage')
