#!/usr/bin/env python3
"""Regenerate the one-line modular minors. Emit ASCII to standard output."""
from pathlib import Path
from itertools import combinations
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from arrays import Array, DATA, SIZES, members, require

ALPHABET = '0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghi'


def witness(a,x,y):
    # Process columns in grid order. The selected rows in pivot order
    # form a minor with nonzero leading minors modulo 5.
    basis = {}
    det = 1
    for z in members(a.common(x,y)):
        v = [0]*(a.n*a.d)
        for i in a.inc[z]:
            v[i] = 1
        for i,w in basis.items():
            c = v[i]
            if c:
                v = [(s-c*t)%5 for s,t in zip(v,w)]
        # Among the available pivots prefer a short original line.
        nz = [i for i,t in enumerate(v) if t]
        require(nz, ('dependent',x,y,z))
        b = a.common(x,y)
        i = min(nz,key=lambda i:(a.lines[i]&b).bit_count())
        det = det*v[i]%5
        basis[i] = [t*pow(v[i],-1,5)%5 for t in v]
    return ''.join(ALPHABET[i] for i in basis)+str(det)


def main():
    for n,d in ((7,4),(8,5),(9,5)):
        records = (DATA/f'{n}-{d}.txt').read_text('ascii').splitlines()
        require(len(records)==SIZES[n,d], 'record count')
        for i,row in enumerate(records,1):
            a = Array(n,d,row)
            print(n,d,i,*(witness(a,x,y) for x,y in combinations(range(n),2)))


if __name__ == '__main__':
    main()

