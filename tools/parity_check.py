"""Exhaustive test of the parity count of Crossing.lean on small rectangles.

Usage: parity_check.py MAXLEN. Re-implements `bpos`, `crossCount`, `endCorr` and
`walkPot` from their Lean definitions and checks, for every chain of at most
MAXLEN cells in R(a, b), 2 <= a, b <= 4, from a boundary cell to a different
boundary cell (cells may repeat):
  * `bpos` is injective on boundary cells;
  * `walkPot_adj`: equal parity at adjacent cells of R off the chain;
  * `walkPot_boundary`: the stated parity at every boundary cell off the chain.
Exits non-zero on the first failure.
"""
# Standard Library
import itertools
import sys


def bpos(a, b, c):
    x, y = c
    if y == 0:
        return x
    if x == a - 1:
        return (a - 1) + y
    if y == b - 1:
        return (a - 1) + (b - 1) + (a - 1 - x)
    return 2 * (a - 1) + (b - 1) + (b - 1 - y)


def cross_count(l, x, y):
    n = 0
    for u, v in zip(l, l[1:]):
        if u[1] == v[1] and u[1] < y and (
                (u[0] + 1 == x and v[0] == x) or (u[0] == x and v[0] + 1 == x)):
            n += 1
    return n


def end_corr(e, c):
    if e[0] == 0:
        return 1 if (c[0] == 0 and e[1] < c[1]) else 0
    if e[1] == 0:
        return 1 if e[0] < c[0] else 0
    return 0


def walk_pot(l, p, q, c):
    return cross_count(l, c[0], c[1]) + end_corr(p, c) + end_corr(q, c)


def adj(c, d):
    return abs(c[0] - d[0]) + abs(c[1] - d[1]) == 1


def chains(cells, start, maxlen):
    stack = [[start]]
    while stack:
        l = stack.pop()
        yield l
        if len(l) < maxlen:
            for d in cells:
                if adj(l[-1], d):
                    stack.append(l + [d])


def main(maxlen):
    checked = 0
    for a, b in itertools.product(range(2, 5), repeat=2):
        cells = [(x, y) for x in range(a) for y in range(b)]
        bd = [c for c in cells if c[0] in (0, a - 1) or c[1] in (0, b - 1)]
        if len({bpos(a, b, c) for c in bd}) != len(bd):
            print('bpos not injective', a, b)
            return 1
        full = 2 * (a - 1) + 2 * (b - 1)
        pairs = [(c, d) for c in cells for d in cells if adj(c, d)]
        for p in bd:
            for l in chains(cells, p, maxlen):
                q = l[-1]
                if q == p or q not in bd:
                    continue
                on = set(l)
                pot = {c: walk_pot(l, p, q, c) % 2 for c in cells if c not in on}
                for c, d in pairs:
                    if c in pot and d in pot and pot[c] != pot[d]:
                        print('walkPot_adj fails', a, b, l, c, d)
                        return 1
                pp = full if p == (0, 0) else bpos(a, b, p)
                pq = full if q == (0, 0) else bpos(a, b, q)
                for c in bd:
                    if c in pot:
                        want = ((pp < bpos(a, b, c)) + (pq < bpos(a, b, c))) % 2
                        if pot[c] != want:
                            print('walkPot_boundary fails', a, b, l, c)
                            return 1
                checked += 1
    print(f'chains checked: {checked} (length <= {maxlen}, 2 <= a, b <= 4): no failure')
    return 0


if __name__ == '__main__':
    sys.exit(main(int(sys.argv[1])))
