#!/usr/bin/env python3
"""Exact Schur witness checker. Standard library only, independent of construction.

python3 -B verify.py                       # supplied witnesses
python3 -B verify.py S 8 5845 path.txt      # or WS k N path.txt
Files have N whitespace-separated decimal colors, one-based, in order 1..N.
"""
import sys
from pathlib import Path


def check(kind, k, n, colors):
    if kind not in ('S','WS') or k < 1 or n < 1:
        raise ValueError('expected S or WS and positive k,N')
    if len(colors) != n:
        raise ValueError(f'expected {n} entries; got {len(colors)}')
    if set(colors) != set(range(1,k+1)):
        raise ValueError(f'expected exactly the alphabet 1..{k}')
    weak = kind == 'WS'
    total = 0
    for c in range(1,k+1):
        xs = [x for x,t in enumerate(colors,1) if t==c]
        # B has bit y set iff y has this color. B & (B >> x) tests y and x+y.
        B = sum(1 << y for y in xs)
        for x in xs:
            if 2*x + weak > n:
                break
            total += ((B & (B >> x)) >> (x+weak)).bit_count()
    print(f'{kind}({k}): length={n}, alphabet=1..{k}, monochromatic triples={total}')
    if total:
        raise ValueError('invalid coloring')


def verify(kind, k, n, path):
    words = Path(path).read_text(encoding='ascii').split()
    if any(not s.isdecimal() for s in words):
        raise ValueError('non-decimal token')
    check(kind, k, n, list(map(int, words)))


if __name__ == '__main__':
    if len(sys.argv)==5:
        verify(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),sys.argv[4])
    elif len(sys.argv)==1:
        certs_dir = Path(__file__).resolve().parent.parent / 'certificates'
        for kind,k,n in [('S',8,5845),('S',10,62373),('WS',9,23382)]:
            verify(kind,k,n,certs_dir / f'witness_{kind}{k}_{n}.txt')
    else:
        sys.exit(__doc__)
