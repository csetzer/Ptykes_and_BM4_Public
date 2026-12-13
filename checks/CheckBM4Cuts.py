"""Finite audit of the two scans. Run with Python 3, no dependencies."""
from collections import Counter


def chains(word):
    # Hunter, Definition 1.1, with the three rows padded by zeros.
    previous = [list(range(i - 1, -1, -1)) for i in range(len(word))]
    for row in range(3):
        current = []
        for i, col in enumerate(word):
            p = next((j for j in previous[i] if word[j][row] < col[row]), None)
            current.append([] if p is None else [p] + current[p])
        yield current
        previous = current


def expand(word, n, paths):
    r = next((j for j in (2, 1, 0) if paths[j][-1]), None)
    if r is None:
        return word[:-1]
    p = paths[r][-1][0]
    out = list(word[:p])
    for q in range(n + 1):
        for i in range(p, len(word) - 1):
            col = list(word[i])
            for j in range(r):
                if i == p or p in paths[j][i]:
                    col[j] += q * (word[-1][j] - word[p][j])
            out.append(tuple(col))
    return tuple(out)


def tests(word, strict=True):
    # Flat preorder comparisons. Every exit keeps its whole old word.
    stack, end, brothers = [], [len(word)] * len(word), {}
    guards = []
    for i, (d, m, t) in enumerate(word):
        if d > len(stack) or t > m or (not d and m):
            return False
        while len(stack) > d:
            end[stack.pop()] = i
        p = stack[-1] if stack else -1
        if d and m > word[p][1] + 1:
            return False
        if p in brothers:
            guards.append((i, brothers[p], 'sibling'))
        brothers[p] = i
        if m:
            a = next(j for j in reversed(stack) if word[j][1] < m)
            if t > word[a][2] + 1:
                return False
        level, first = m, True
        for j in reversed(stack):
            _, b, k = word[j]
            if b > level:
                continue
            if first and b == m:
                guards.append((i, j, 'tie'))
            level, first = b, False
            if k <= t:
                if k == t:
                    guards.append((i, j, 'rise' if b < m else 'tie'))
                break
        stack.append(i)

    def read(i, normalize=False, stop=False):
        depth, base, _ = word[i]
        limit = i
        for j in range(i, end[i]):
            d, m, t = word[j]
            if normalize and j >= limit and j > i and (m < base or stop and m == base):
                limit = end[j]
            if normalize and j >= limit:
                yield (d - depth, 1, m - base, t)
            else:
                yield (d - depth, 0, m, t)

    for i, j, kind in guards:
        left = tuple(read(i, kind == 'rise'))
        right = tuple(read(j, kind == 'rise', strict))
        if left > right or (left == right and kind != 'sibling'):
            return False
    return True


def extend(word):
    if not word:
        yield ((0, 0, 0),)
        return
    for d in range(word[-1][0] + 2):
        limit = 0 if not d else next(m + 1 for a, m, t in reversed(word) if a == d-1)
        for m in range(limit + 1):
            for t in range(m + 1):
                yield word + ((d, m, t),)


def local_test(word, p, prune):
    # Independent recursive tree version of the pivot inequalities.
    # Select endpoints by propagating visible calls up from the leaves.
    kids = [[] for _ in word]
    stack = []
    for i, (d, m, t) in enumerate(word):
        del stack[d:]
        if stack:
            kids[stack[-1]].append(i)
        stack.append(i)

    def exposed(i, b):
        m = word[i][1]
        if m > b:
            for j in kids[i]:
                yield from exposed(j, b)
        elif m == b:
            yield i

    def visible(i):
        m, t = word[i][1:]
        yield i
        for j in kids[i]:
            calls = ([j] if word[j][1] > m else []) + list(exposed(j, m))
            for a in calls:
                for v in visible(a):
                    if word[v][2] < t:
                        yield v
                    elif i == p and word[v][2] == t and word[v][1] > m:
                        endpoints.append(v)

    def tree(i, base, stop, drop):
        m, t = word[i][1:]
        if m < base or (stop and i != p and m == base):
            return (-1, tree(i, 0, False, drop))
        return (m-base, t, tuple(tree(j, base, stop, drop)
                                for j in kids[i] if not drop or j != len(word)-1))

    endpoints = []
    list(visible(p))
    right = tree(p, word[p][1], True, False)
    return all(tree(i, word[i][1], False, prune) < right for i in endpoints)


def verify(w, counts):
    paths = tuple(chains(w))
    strong = tests(w)
    counts['strong'] += strong
    top = paths[2][-1]
    if top:
        counts['top'] += 1
        p = top[0]
        b = w[p][1]
        for i in range(p+1, len(w)-1):
            active = all(w[j][1] > b for j in [i]+paths[0][i] if j > p)
            assert active == (p in paths[1][i])
        one = local_test(w, p, True)
        many = local_test(w, p, False)
        counts['one only'] += one and not many
    for n in (0, 1, 2, 3):
        out = expand(w, n, paths)
        assert out < w
        if strong:
            assert tests(out), (w, n, out)
        if top:
            expected = True if not n else one if n == 1 else many
            assert tests(out, False) == expected, (w, n, out, expected)


def audit(bound):
    # Last-leaf deletion preserves the tests. Hence prefix enumeration
    # visits every accepted word, including forests with several roots.
    layer = [()]
    for size in range(1, bound + 1):
        layer = [w for v in layer for w in extend(v) if tests(w, False)]
        counts = Counter()
        for w in layer:
            verify(w, counts)
        print(size, len(layer), counts, flush=True)

    w = ((0,0,0), (1,1,1), (2,2,1), (3,0,0),
         (2,2,0), (3,3,1), (4,4,1), (5,1,1))
    assert tests(w, False) and not tests(w)
    counts = Counter()
    verify(w, counts)
    assert counts['one only'] == 1
    print('Eight-column witness verified.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O so that checks are enabled.')
    audit(7)
