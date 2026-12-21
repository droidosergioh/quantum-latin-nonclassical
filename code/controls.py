"""Positive and negative controls for exact tests used in the paper."""
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

from arrays import Array, DATA, checked, require
from rank import independent, certify
from switches import (kernel, partitions, matching_number, disconnected,
                      binary_full, matching_on_line, prune, prune_edges)


def reject(f):
    try:
        f()
    except ValueError:
        return
    raise RuntimeError('invalid test case survived')


def rational_rank(cols):
    # Independent column reduction with exact fractions, using the last
    # nonzero row as the pivot. This is only used on tiny test matrices.
    basis = {}
    for c in cols:
        v = list(map(Fraction, c))
        for i in reversed(range(len(v))):
            if v[i]:
                if i not in basis:
                    basis[i] = [x / v[i] for x in v]
                    break
                v = [x - y*v[i] for x, y in zip(v, basis[i])]
    return len(basis)


def matrices():
    rnd = Random(20261217)
    require(independent([[1, 2], [1, 3]]), 'two independent columns')
    require(not independent([[1, 2], [1, 2]]), 'duplicate column')
    # J-I has determinant -5 in dimension six, so modular dependence
    # cannot be treated as evidence of actual dependence.
    almost = [[i for i in range(6) if i != j] for j in range(6)]
    require(not independent(almost), 'full rank over Q but singular modulo five')
    require(kernel(63, [63 ^ (1 << j) for j in range(6)]) == (0, 0), 'rational rank')
    for _ in range(256):
        r, s = rnd.randrange(1, 10), rnd.randrange(1, 10)
        cols = [[rnd.randrange(2) for _ in range(r)] for _ in range(s)]
        lines = [sum(col[i] << j for j, col in enumerate(cols)) for i in range(r)]
        rank = rational_rank(cols)
        support = sum(1 << j for j in range(s)
                      if rational_rank(cols[:j]+cols[j+1:]) == rank)
        ones = [[i for i in range(r) if col[i]] for col in cols]
        require(not independent(ones) or rank == s, 'unsound modular certificate')
        require(kernel((1 << s)-1, lines) == (s-rank, support), 'incorrect active columns')


def arrays():
    raw = (DATA / '7-4.txt').read_text('ascii').splitlines()
    a, b = raw[0].split()
    reject(lambda: Array(7, 4, raw[0][1:]))
    reject(lambda: Array(7, 4, '9'+raw[0][1:]))
    reject(lambda: Array(7, 4, a+' '+a))
    for j in range(len(raw[0])):
        if raw[0][j].isdigit():
            bad = raw[0][:j] + str((int(raw[0][j])+1) % 7) + raw[0][j+1:]
            reject(lambda: Array(7, 4, bad))
    with TemporaryDirectory() as work:
        path = Path(work)/'7-4.txt'
        path.write_text('\n'.join(raw[:-1]), 'ascii')
        reject(lambda: list(checked(7, 4, path.parent)))
        path.write_text('\n'.join(raw[:-1]+raw[:1]), 'ascii')
        reject(lambda: list(checked(7, 4, path.parent)))
    a = Array(7, 4, raw[0])
    sig = a.signature()
    a.lines = a.lines[7:]+list(reversed(a.lines[:7]))
    require(a.signature() == sig, 'signature changed under relabeling')
    # A legitimate array with a poor line choice must fail the one-line test.
    rejected = False
    for word in raw:
        a = Array(7, 4, word)
        for i, line in enumerate(a.lines):
            a.lines[0], a.lines[i] = line, a.lines[0]
            try:
                certify(a)
            except ValueError:
                rejected = True
                break
            a.lines[0], a.lines[i] = a.lines[i], line
        if rejected:
            break
    require(rejected, 'no deficient line found')
    # Positive control for counting, distinct from the main order-eight data.
    require([len(list(partitions(Array(7, 4, w)))) for w in raw] == [0]*5 + [4, 4],
            'order-seven partition counts')
    record = (DATA/'8-4.txt').read_text('ascii').splitlines()[2127+15]
    a = Array(8, 4, record)
    require([matching_number(a, p) for p in partitions(a)] == [4]*16,
            'known switches not recovered')


def pruning_controls():
    # Detect a zero column and an XOR dependence independently of Q-rank.
    require(binary_full(7,[1,3,7]),"binary rank positive control")
    require(not binary_full(7,[1,2,3]),"XOR dependence")
    require(not binary_full(7,[1,2,0]),"zero column")
    from types import SimpleNamespace
    # Deliberately artificial two-line fixture. On each opposite line
    # every cell has a cycle, a triangle or no compatible pair at all.
    small = SimpleNamespace(cells=range(8), lines=[15,240],
                            avoid=[240]*4+[15]*4, inc=[(i//4,) for i in range(8)])
    cycle = [(10,5,10,5,160,80,160,80) for _ in range(8)]
    require(prune_edges(small,cycle)==16,"unexpected deletion")
    require(prune_edges(small,[[0]*8]*8)==0,"missing deletion")
    triangle = [[small.lines[x//4] ^ (1<<x) for x in range(8)] for _ in range(8)]
    reject(lambda: prune_edges(small,triangle))
    require(disconnected(small,1,16),"failed to detect disconnection")
    require(not disconnected(small,1,2),"false disconnection")
    raw = (DATA/'8-4.txt').read_text('ascii').splitlines()
    for i,expected in [(1,True),(33,False)]:
        a = Array(8,4,raw[i-1])
        inc = [sum(1<<j for j in c) for c in a.inc]
        require(any(matching_on_line(a,h,inc) for h in a.lines)==expected,"bad shortcut")
    a = Array(8,4,raw[2142])
    inc = [sum(1<<j for j in c) for c in a.inc]
    require(prune(a,inc)[1]==448,"pruning lost a known edge set")
    # At (8,5) common-set size alone does not distinguish collinearity.
    a = Array(8,5,(DATA/'8-5.txt').read_text('ascii').splitlines()[0])
    z = (a.avoid[0] & -a.avoid[0]).bit_length()-1
    reject(lambda: a.common(0,z))
    reject(lambda: a.common(0,0))
    print("PASS   binary rank, connectedness, shortcuts, pruning and anti-triangle controls")


def main():
    pruning_controls()
    matrices()
    arrays()
    print('PASS   256 small matrix checks, modular controls, damaged data and partition checks')
