"""Reproduce the support examples using only native zero and one steps."""
from CheckBM4Cuts import chains, expand, tests


def target(r, mask):
    out = [(i,i,i) for i in range(r+1)] + [(r+1,r+1,0)]
    for j in range(r, -1, -1):
        out.append((r+2,j,0))
        if j and mask & (1 << (j-1)):
            out.append((r+3,j-1,0))
    return tuple(out)


def generate(r, mask):
    w = tuple((i,i,i) for i in range(r+2))
    steps = 0

    def change(keep):
        nonlocal w, steps
        size = len(w)-1 + keep
        w = expand(w, 1, tuple(chains(w)))
        steps += 1
        assert len(w) >= size
        while len(w) > size:
            w = expand(w, 0, tuple(chains(w)))
            steps += 1

    def lower(j, spare):
        d = w[-1][0]
        assert w[-1][1] >= j
        while w[-1][1:] != (j,0):
            old = w[-1]
            last = old[1:] == ((j,1) if j else (1,0))
            change(2 if spare and last else 1)
            new = w[-2] if spare and last else w[-1]
            assert new[0] == d and new < old
            if spare and last:
                assert new == (d,j,0) and w[-1] == (d+1,j+1,1)
                return
        assert not spare

    def duplicate():
        lower(0, False)
        p = tuple(chains(w))[0][-1][0]
        old = w[p]
        change(1)
        assert w[-1] == old

    lower(r+1, True)
    for j in range(r, 0, -1):
        lower(j, True)
        if mask & (1 << (j-1)):
            lower(j-1, True)
            duplicate()
        duplicate()
    lower(0, False)
    assert w == target(r, mask) and tests(w)
    return w, steps


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Use Python without -O.')
    for r in range(1, 7):
        sample = [generate(r, mask) for mask in range(1 << r)]
        assert all(x[0] < y[0] for x,y in zip(sample,sample[1:]))
        print(r, len(sample), sum(s for w,s in sample), flush=True)
