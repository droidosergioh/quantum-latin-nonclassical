#!/usr/bin/env python3
"""Check all 14,595 supplied minors directly over the integers.

Standalone. This file does not use a solver, the rank implementation or
the input parser of the other tests. It never searches for a successful row.
"""
from pathlib import Path
from itertools import combinations, product
from collections import Counter

DATA = Path(__file__).resolve().parent/'certificates'
ALPHABET = '0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghi'


def require(ok, *args):
    if not ok:
        raise ValueError(args)


def grid(n,d,record):
    # Decode points as words of length d. Row and column are coordinates 0,1.
    letters = record.split()
    require(len(letters)==d-2,'word count')
    points = [[i,j] for i,j in product(range(n),repeat=2)]
    for s in letters:
        require(len(s)==n*(n-2) and set(s)<=set(ALPHABET[:n]), 'digit alphabet')
        a = list(range(n))+[int(t) for t in s]
        last = []
        for j in range(n):
            col = a[j::n]
            require(len(set(col))==n-1,'partial column')
            last.append(n*(n-1)//2-sum(col))
        for p,t in zip(points,a+last):
            p.append(t)
    pairs = set(product(range(n),repeat=2))
    for i,j in combinations(range(d),2):
        require({(p[i],p[j]) for p in points}==pairs, 'projection')
    return points


def determinant(a):
    # Fraction-free elimination. The supplied pivot order also makes the
    # leading minors nonzero, so no pivot search or sign change is needed.
    n = len(a)
    denominator = 1
    for i in range(n-1):
        row = a[i]
        pivot = row[i]
        require(pivot%5,'invalid leading minor',i)
        for t in range(i+1,n):
            v = a[t]
            c = v[i]
            if not c and pivot==denominator:
                continue
            for j in range(i+1,n):
                q,r = divmod(pivot*v[j]-c*row[j],denominator)
                require(not r,'nonintegral quotient')
                v[j] = q
        denominator = pivot
    return a[-1][-1]


def verify(n,d,x,y,points,word):
    b = [v for v in points if all(s!=u and s!=w for s,u,w in zip(v,x,y))]
    k = (n-d)*(n-d+1)
    require(len(b)==k and len(word)==k+1,'size')
    rows = [divmod(ALPHABET.index(t),n) for t in word[:-1]]
    require(len(set(rows))==k and all(i<d for i,j in rows),'bad row list')
    a = [[int(v[i]==j) for v in b] for i,j in rows]
    det = determinant(a)
    require(word[-1] in '1234' and det%5==int(word[-1]),'minor residue',det)
    return abs(det)


def main():
    data = iter((DATA/'pivots.txt').read_text('ascii').splitlines())
    total = corrupt = 0
    for n,d,size in ((7,4,7),(8,5,39),(9,5,371)):
        records = (DATA/f'{n}-{d}.txt').read_text('ascii').splitlines()
        require(len(records)==size,'file length')
        counts = Counter()
        for i,s in enumerate(records,1):
            a = grid(n,d,s)
            r,t,number,*words = next(data).split()
            require((r,t,number)==(str(n),str(d),str(i)),'array index')
            require(len(words)==n*(n-1)//2,'pair count')
            for (x,y),w in zip(combinations(a[:n],2),words):
                counts[verify(n,d,x,y,a,w)]+=1
            x,y = a[0],a[1]
            w = words[0]
            # Coordinate zero, label zero is the line of x,y. Its
            # incidence row is zero on B. Inserting that row last
            # keeps the preceding pivots and forces determinant zero.
            require('0' not in w[:-1],'zero row in witness')
            for bad in (w[1]+w[1:], w[:-1]+str(1+int(w[-1])%4), w[:-2]+'0'+w[-1]):
                try:
                    verify(n,d,x,y,a,bad)
                except ValueError as err:
                    if bad[-2]=='0':
                        require(err.args == (('minor residue',0),),'zero determinant control')
                    corrupt+=1
                else:
                    raise ValueError('bad witness accepted')
        total+=sum(counts.values())
        print('n =',n, 'arrays',size, 'minors',sum(counts.values()),
              'absolute determinant range',min(counts),max(counts),
              'units', counts[1], flush=True)
    require(next(data,None) is None,'extra witness')
    require((total,corrupt)==(14595,1251),'coverage')
    print('PASS',total,'nonzero integer determinants,',corrupt,'invalid witnesses rejected.')


if __name__ == '__main__':
    main()

