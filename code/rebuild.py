#!/usr/bin/env python3
"""Regenerate the array certificates from the Egan and Wanless catalogue.

By default, compare the result byte for byte with the supplied certificates.
Use --output NEW_DIRECTORY to write regenerated files instead.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from urllib.request import urlopen


HERE = Path(__file__).resolve().parent
BASE = 'https://users.monash.edu.au/~iwanless/data/MOLS/'
# The number of maximal species and the number of nonmaximal species.
COUNTS = {(7, 4): (5, 2), (8, 5): (38, 1), (9, 5): (232, 139), (8, 4): (2127, 38)}
SIXTH_ROW = {5, 38, 57, 78, 79}  # indices starting at one in maxMOLS9.3.txt


def require(condition, message):
    if not condition:
        raise ValueError(message)


def parse(data, n, k, count):
    header, *body = data.decode('ascii').splitlines()
    require(list(map(int, header.split()[:3])) == [n, n, k * count], 'bad header')
    rows = [r.strip() for r in body if r.strip()]
    require(len(rows) == count * k * n, 'wrong number of rows')
    require(all(sorted(r) == sorted('abcdefghi'[:n]) for r in rows), 'invalid row')
    for start in range(0, len(rows), n * k):
        yield [rows[i:i+n] for i in range(start, start + n * k, n)]


def normalize(squares, ref):
    """Use column labels to name letters on the chosen row, then sort rows."""
    n = len(squares[0])
    rows = sorted(range(n), key=lambda r: squares[0][ref].index(squares[0][r][0]))
    require(rows[0] == ref, 'row ordering')
    encoded = []
    for square in squares:
        labels = {a: str(i) for i, a in enumerate(square[ref])}
        seq = [''.join(labels[a] for a in square[r]) for r in rows]
        for c in range(n):
            require(len({s[c] for s in seq}) == n, 'repeated symbol in column')
        # The first row is the identity. The columns determine the last row.
        encoded.append(''.join(seq[1:-1]))
    return ' '.join(encoded)


def generate(folder):
    digest = {name: h for h, name in
              (s.split() for s in (HERE / 'sources.sha256').read_text('ascii').splitlines())}
    for (n, d), counts in COUNTS.items():
        words = []
        for prefix, total in zip(('max', 'nmax'), counts):
            name = f'{prefix}MOLS{n}.{d-2}.txt'
            if folder is not None:
                raw = (folder / name).read_bytes()
            else:
                with urlopen(BASE + name, timeout=60) as f:
                    raw = f.read()
            require(sha256(raw).hexdigest() == digest.pop(name), f'digest mismatch for {name}')
            for i, squares in enumerate(parse(raw, n, d-2, total), 1):
                ref = 5 if name == 'maxMOLS9.3.txt' and i in SIXTH_ROW else 0
                words.append(normalize(squares, ref))
        yield f'{n}-{d}.txt', ('\n'.join(words) + '\n').encode('ascii')
    require(not digest, 'unexpected source')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument('--local', type=Path, help='directory containing all eight catalogue files')
    source.add_argument('--download', action='store_true', help='read sources via HTTPS')
    parser.add_argument('--output', type=Path, help='create this directory instead of comparing')
    args = parser.parse_args()
    if args.output:
        args.output.mkdir()
    for name, result in generate(args.local):
        if args.output:
            (args.output / name).write_bytes(result)
        else:
            require((HERE / 'certificates' / name).read_bytes() == result, name)
        print(name, result.count(b'\n'), 'records', sha256(result).hexdigest())
    print('All sources and records verified.' if not args.output else 'Certificates regenerated.')


if __name__ == '__main__':
    main()
