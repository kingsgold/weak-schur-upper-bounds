"""Exact, construction-independent verification of all members of each box."""
from collections import Counter
from math import prod
from pathlib import Path


def require(ok):
    if not ok:
        raise ValueError('certificate failed')


def audit(k,w,b):
    root=Path(__file__).resolve().parent.parent / 'certificates'
    text=(root/f'schur-{k}-lower-{w+b}.txt').read_text()
    original=[int(c,36) for c in ''.join(text.split())]
    require(len(original)==w+b and original[w:]==original[:b])
    masks=[1<<c for c in original[:w]]
    for line in (root/f'box{k}.txt').read_text().splitlines():
        i,m=line.split();i=int(i)-1;m=int(m,16)
        require(0<=i<w and 0<m<1<<k and m&masks[i]==masks[i] and masks[i].bit_count()==1)
        masks[i]=m
    # At least one forced position of each color fixes all permutations.
    require({1<<i for i in range(k)}<=set(masks))
    require(all(m<1<<(k-1) for m in masks[:b]))
    require(masks[b]==masks[-1]==1<<(k-1))
    for c in range(k):
        positions=[i for i,m in enumerate(masks,1) if (m>>c)&1]
        B=sum(1<<j for j in positions)
        # All ordinary sums landing in the support, and all modular wraps
        # (the latter are permitted only for the special label).
        for x in positions:
            require(not ((B<<x)&B))
            if c!=k-1:
                require(not ((B<<x)&(B<<w)))
    alt=list(map(int,(root/f'witness_S{k}_{w+b}.txt').read_text().split()))
    require(len(alt)==w+b and all(masks[i%w]&(1<<(c-1)) for i,c in enumerate(alt)))
    dims=[m.bit_count() for m in masks]
    product=prod(dims)*prod(dims[:b])
    print(f'S({k}) width={w}, tail={b}, union violations=0; forced all {k} labels')
    print('  dimensions (width, tail):',dict(sorted(Counter(dims).items())),dict(sorted(Counter(dims[:b]).items())))
    print('  log2 floor:',product.bit_length()-1,'; changed entries:',sum(x+1!=y for x,y in zip(original,alt)))


if __name__=='__main__':
    audit(8,4095,1750)
    audit(10,43713,18660)
