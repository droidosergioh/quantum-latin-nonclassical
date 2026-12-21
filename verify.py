#!/usr/bin/env python3
"""Offline verification of the finite claims on nonclassical families."""
import argparse
from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent / 'code'))
import controls
import cross
import examples
import rank
import minors
import switches


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('scope', choices=('rank', 'examples', 'classification', 'closure', 'all'))
    p.add_argument('--cross', action='store_true', help='also run alternative GNU C++17 tests on all inputs')
    args = p.parse_args()
    start = time.perf_counter()
    print('Python', sys.version.split()[0], 'scope', args.scope, 'C++', args.cross, flush=True)
    controls.main()
    if args.scope in ('rank', 'all'):
        rank.main()
        minors.main()
    if args.scope in ('examples', 'all'):
        examples.main()
    if args.scope in ('classification', 'all'):
        print('Checking planes and partitions. Full enumeration:', args.scope == 'all', flush=True)
        switches.main(exhaustive=args.scope == 'all')
    if args.scope == 'closure':
        import closure
        closure.main()
    if args.cross:
        cross.main()
    print(f'PASS   elapsed {time.perf_counter() - start:.2f} s')


if __name__ == '__main__':
    main()
