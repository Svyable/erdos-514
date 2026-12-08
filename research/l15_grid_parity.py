from itertools import product

def edges(n):
    return [('h', i, j) for j in range(n+1) for i in range(n)] + [('v', i, j) for j in range(n) for i in range(n+1)]

def boundary(cells):
    out = set()
    for i,j in cells:
        out.symmetric_difference_update({('h',i,j),('h',i,j+1),('v',i,j),('v',i+1,j)})
    return out

def sweep(cycle,n):
    cells=set()
    for j in range(n):
        parity=False
        for i in range(n+1):
            parity ^= ('v',i,j) in cycle
            if parity and i<n: cells.add((i,j))
        if parity: raise ValueError('odd strip crossing')
    if boundary(cells)!=cycle: raise ValueError('not a closed chain')
    return cells

def main(n=4):
    # Independent cycle basis: spanning tree = every horizontal edge + x=0 verticals.
    E=edges(n); idx={e:i for i,e in enumerate(E)}
    def mask(es): return sum(1<<idx[e] for e in es)
    basis=[mask([('v',0,j),('v',i,j)]+[(t,k,y) for y in (j,j+1) for k in range(i) for t in ('h',)]) for j in range(n) for i in range(1,n+1)]
    # Enumerate the cycle space by Gray code, not by square boundaries.
    m=0;prev=0
    for a in range(1<<len(basis)):
        g=a^(a>>1)
        if a: m ^= basis[(g^prev).bit_length()-1]
        prev=g
        cycle={e for k,e in enumerate(E) if m>>k&1}
        cells=sweep(cycle,n)
        assert boundary(cells)==cycle
    for bad in ({('v',0,0)}, {('h',0,0)}):
        try: sweep(bad,n)
        except ValueError: pass
        else: raise AssertionError('accepted open chain')
    print(f'{1<<len(basis)} closed chains; 2 open-chain controls rejected')
if __name__=='__main__': main()
