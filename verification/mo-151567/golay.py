"""Exact greedy-pivot distribution for the binary [23,12,7] Golay code."""
from array import array
from collections import Counter, deque
from fractions import Fraction
from math import factorial, comb

N, K = 23, 12
# The rows are the ordinary (unwrapped) shifts x^j*g(x), 0 <= j < 12.
GENERATOR = sum(1 << j for j in (11, 10, 6, 5, 4, 2, 0))
ROWS = [GENERATOR << i for i in range(K)]
COLUMNS = [sum(((row >> j) & 1) << i for i, row in enumerate(ROWS))
           for j in range(N)]
FULL = (1 << N) - 1


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def codebook():
    words = [0]
    for row in ROWS:
        words += [w ^ row for w in words]
    return set(words)


def automorphisms():
    cycle = list(range(1, N)) + [0]
    twist = list(range(N))
    for c in [(3, 17, 10, 7, 9), (4, 13, 14, 19, 5),
              (8, 18, 11, 12, 23), (15, 20, 22, 21, 16)]:
        for a, b in zip(c, c[1:] + c[:1]):
            twist[a - 1] = b - 1
    book = codebook()
    assert len(book) == 1 << K and min(x.bit_count() for x in book if x) == 7
    for perm in [cycle, twist]:
        assert sorted(perm) == list(range(N))
        assert all(sum(1 << perm[i] for i in members(row)) in book for row in ROWS)
    return twist


def coordinates(mask):
    """Map each vector in the span to its coefficients in the selected basis."""
    span = {0: 0}
    for k, col in enumerate(members(mask)):
        v = COLUMNS[col]
        assert v not in span
        span.update({x ^ v: c | (1 << k) for x, c in span.items()})
    return span


def orbit_levels():
    twist = automorphisms()
    low = [sum(1 << twist[i] for i in members(x)) for x in range(1 << 12)]
    high = [sum(1 << twist[i+12] for i in members(x)) for x in range(1 << 11)]
    labels = array('h', [-1]) * (1 << N)
    reps, sizes = [], []

    def classify(mask):
        if labels[mask] >= 0:
            return labels[mask]
        label = len(reps)
        reps.append(mask)
        queue = deque([mask])
        labels[mask] = label
        size = 0
        while queue:
            u = queue.popleft()
            size += 1
            for v in (((u << 1) & FULL) | (u >> (N - 1)), low[u & 4095] | high[u >> 12]):
                if labels[v] == -1:
                    labels[v] = label
                    queue.append(v)
        sizes.append(size)
        return label

    mass = {classify(0): Fraction(1)}
    for rank in range(K):
        next_mass = Counter()
        for label, prob in mass.items():
            rep = reps[label]
            span = coordinates(rep)
            exits = Counter(classify(rep | (1 << j)) for j, v in enumerate(COLUMNS)
                            if v not in span)
            total = sum(exits.values())
            for dest, count in exits.items():
                next_mass[dest] += prob * count / total
        mass = next_mass
        assert sum(mass.values()) == 1
    return [(reps[i], sizes[i], p) for i, p in mass.items()]


def row_group_order(supports):
    """Count row permutations preserving the family of nonpivot column supports."""
    target_patterns = [Counter(s & ((1 << k) - 1) for s in supports) for k in range(K + 1)]
    def visit(images, used, patterns):
        k = len(images)
        if k == K:
            return 1
        count = 0
        for i in range(K):
            if used >> i & 1:
                continue
            new = [p | (((s >> i) & 1) << k) for p, s in zip(patterns, supports)]
            if Counter(new) == target_patterns[k + 1]:
                count += visit(images + (i,), used | (1 << i), new)
        return count
    return visit((), 0, [0] * len(supports))


def linear_extensions(supports):
    """Count labeled orderings where every nonpivot follows its entire support."""
    states = [[0] * (len(supports) + 1) for _ in range(1 << K)]
    states[0][0] = 1
    for mask, row in enumerate(states):
        available = sum(s & mask == s for s in supports)
        for j in range(available + 1):
            ways = row[j]
            if j < available:
                row[j+1] += ways * (available - j)
            for i in members(((1 << K) - 1) ^ mask):
                states[mask | (1 << i)][j] += ways
    return states[-1][-1]


if __name__ == '__main__':
    assert len(set(COLUMNS)) == N and 0 not in COLUMNS
    dist = Counter()
    basis_count = 0
    for rep, size, prob in orbit_levels():
        span = coordinates(rep)
        supports = [span[COLUMNS[j]] for j in members(FULL ^ rep)]
        order = row_group_order(supports)
        ways = linear_extensions(supports)
        assert Fraction(size * ways, factorial(N)) == prob
        print(f'basis={rep:#08x} orbit={size} group={order} labeled_orders={ways} probability={prob}')
        dist[order] += prob
        basis_count += size
    print('independent 12-sets:', basis_count, 'of', comb(N, K))
    print('order probabilities:', sorted(dist.items()))
    print('expectation:', sum(o*p for o,p in dist.items()))
