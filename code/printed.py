#!/usr/bin/env python3
"""Read the displayed order-eight inputs and realize all 15 claimed examples."""
from itertools import product, combinations
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
C = list(product(range(8),repeat=2))
U = set(range(8))


def require(ok, *data):
    if not ok:
        raise ValueError(data)


def unpack(w):
    rows = [list(range(8))]+[list(map(int,r)) for r in w]
    last = []
    for col in zip(*rows):
        require(len(set(col))==7,'forced last row')
        last.append(next(iter(U-set(col))))
    return sum(rows+[last],[])


def examples(s):
    counts = [0]*5
    lines = [[i for i in range(64) if s[h][i]==j] for h in range(4) for j in range(8)]
    incidence = [set(j for j in range(64) if j!=i and
                     any(x[i]==x[j] for x in s[:4])) for i in range(64)]
    components = []
    for a in range(0,8,2):
        total = {i for i,t in enumerate(s[4]) if t in (a,a+1)}
        first = min(total)
        left = total & incidence[first]
        right = total & incidence[min(left)]
        rest = total-left-right
        for group in (left|right,rest):
            pairs = [{i for i in group if s[4][i]==t} for t in (a,a+1)]
            for j in (0,1):
                require(len(pairs[j])==4,'component order')
                for i in pairs[j]:
                    require(incidence[i] & total==pairs[1-j],'not a complete bipartite graph')
        components.append(left|right)
    for count in range(5):
        vectors = []
        for i,k in enumerate(s[4]):
            a = k//2
            v = [0]*8
            if a<count and i in components[a]:
                v[2*a],v[2*a+1] = 1,(-1)**k
            else:
                v[k]=1
            require(next(t for t in v if t)==1,'first nonzero entry')
            vectors.append(tuple(v))
        # Unit normalization has no effect on zeros or rays. All integer
        # representatives have leading coefficient one.
        require(len(set(vectors))==8+2*count, 'ray count')
        for line in lines:
            require(len(line)==8, 'line length')
            for i,j in combinations(line,2):
                require(sum(x*y for x,y in zip(vectors[i],vectors[j]))==0,'dot product')
                counts[count]+=1
    return sum(counts)


def main():
    text = (ROOT/'paper/rigidity.tex').read_text('utf-8')
    first,rest = text.split(r'\paragraph{Explicit switches.}')
    digits = re.findall(r'\\texttt\{([0-7]{8})\}',first.split(r'\begin{tabular}{@{}r@{\quad}llllll@{}}')[1])
    require(len(digits)==36, 'display length')
    rows = rest.split(r'\begin{verbatim}')[1].split(r'\end{verbatim}')[0].strip().splitlines()
    copies = (ROOT/'code/certificates/witnesses.txt').read_text('ascii').splitlines()
    require(len(rows)==3 and [s.split() for s in rows]==[s.split() for s in copies],
            'printed examples disagree with certificate')
    db = (ROOT/'code/certificates/8-4.txt').read_text('ascii').splitlines()
    total = 0
    for z,label in enumerate((16,18,36)):
        x = digits[12*z:12*z+6]
        y = digits[12*z+6:12*z+12]
        require(db[2126+label].split()==[''.join(x),''.join(y)], 'catalogue',label)
        n,*letters = rows[z].split()
        require(int(n)==label and len(letters)==8 and all(len(w)==8 for w in letters),'row')
        s = [[a for a,b in C],[b for a,b in C],unpack(x),unpack(y),list(map(int,''.join(letters)))]
        for a,b in combinations(s,2):
            require(set(zip(a,b))==set(C),'array',label)
        total+=examples(s)
        print('Input',label, 'all projections, four switchable pairs, 8 10 12 14 16 rays')
    require(total==13440,'product count')
    print('PASS 3 displayed arrays, 15 completions,',total,'exact products.')


if __name__ == '__main__':
    main()

