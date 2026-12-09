"""Test the statements of Frame5.lean, Frame5Sides.lean and Frame5Tools.lean outside Lean.

The definitions (`Orient.back`, `loc`, `W`, `H`, `reflX`, `reflY`, `turn`, `tr`,
`pX`, `pY`, `pT`, `colLine`, `rowLine`) are re-implemented here from their Lean
text, and the statements are checked in two ways.

Part 1, random cell sets and random codes (ROUNDS rounds): the line counts of a
tile from its code (`colCount_tile`, `rowCount_tile`), the codes after a symmetry
of the rectangle (`flipX`, `flipY`, `halfTurn`, `transpose`) and of `P`
(`flipPX`, `flipPY`, `transposeP`), the code conditions of (T1), (T4), (T5) as
relations between tiles, the conclusions of (T1) and (T4), and the corner cells
of (T2).

Part 2, real tilings (non-rectangular polyominoes of at most MAXCELLS cells,
rectangles of area at most MAXAREA, four or more tiles, the four corner cells in
four distinct tiles): for every corner tile and every code that describes it,
(R) (`hside`, `vside`), (Full) (`hrun_eq_iff`, `vrun_eq_iff`), the side
equations (1) and (T1), (T2) at every side that only its two corner tiles meet.
Tilings by exactly five rectangles are used for the five-term line sums
(`col_sum`, `row_sum`) and for the bottom row in pattern O.

Part 3: formula (15) of report-A2 section 7.2 against the determinant of the
matrix M(1) built from the line sums, for all 64 choices of marks.

Part 4: the matrix `M72` of OppositeN.lean, re-typed here entry by entry, times
`w = (X_A, X_C, Y_A, Y_C)` against direct counts of the cells of five placed
copies (T_1, T_3 wide, T_2, T_4 tall, T_5 wide, a = b = s) in every column
read from the left and from the right and every row read from the bottom and
from the top; and its determinant at z = 1 against (15).

`--plant K` (K = 1, ..., 9) breaks one definition on purpose; `--plants` runs
all of them and exits 0 only if each one is caught. Exits non-zero on the first
failure.
"""
# Standard Library
import argparse
from fractions import Fraction
import itertools
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

# First Party
import frame_check  # noqa: E402

CODES = list(itertools.product((False, True), repeat=3))  # (swap, negX, negY)
PLANT = 0
NPLANTS = 9


def back(o, p, q, c):
    s, nx, ny = o
    if PLANT == 1:
        s = not s
    u, v = (c[1], c[0]) if s else (c[0], c[1])
    return (p - 1 - u if nx else u, q - 1 - v if ny else v)


def width(o, p, q):
    return q if o[0] else p


def height(o, p, q):
    return p if o[0] else q


def refl_x(o):
    s, nx, ny = o
    if PLANT == 2:
        return (s, not nx, ny)
    return (s, nx, not ny) if s else (s, not nx, ny)


def refl_y(o):
    s, nx, ny = o
    return (s, not nx, ny) if s else (s, nx, not ny)


def turn(o):
    return (o[0], not o[1], not o[2])


def tr(o):
    if PLANT == 3:
        return (not o[0], o[2], o[1])
    return (not o[0], o[1], o[2])


def p_x(o):
    return (o[0], not o[1], o[2])


def p_y(o):
    return (o[0], o[1], not o[2])


def p_t(o):
    if PLANT == 8:
        return (not o[0], o[1], o[2])
    return (not o[0], o[2], o[1])


def col_count(S, x):
    return sum(1 for c in S if c[0] == x)


def row_count(S, y):
    return sum(1 for c in S if c[1] == y)


def col_line(o, p, q, P, x):
    s, nx, ny = o
    if PLANT == 5:
        nx, ny = ny, nx
    if s:
        return row_count(P, q - 1 - x if ny else x)
    return col_count(P, p - 1 - x if nx else x)


def row_line(o, p, q, P, y):
    s, nx, ny = o
    if s:
        return col_count(P, p - 1 - y if nx else y)
    return row_count(P, q - 1 - y if ny else y)


def loc(a, b, x5, y5, i, c):
    x, y = c
    if PLANT == 4 and i == 3:
        return (a - 1 - x, b - 1 - y)
    return [(x, y), (a - 1 - x, y), (a - 1 - x, b - 1 - y), (x, b - 1 - y),
            (x - x5, y - y5)][i]


def tile(P, p, q, a, b, x5, y5, i, o, margin=14):
    """The cells c with back(loc(c)) in P, by brute force over a window."""
    return frozenset((x, y) for x in range(-margin, a + margin)
                     for y in range(-margin, b + margin)
                     if back(o, p, q, loc(a, b, x5, y5, i, (x, y))) in P)


class Failure(Exception):
    pass


def need(cond, name, *info):
    if not cond:
        raise Failure(f'{name}: {info}')


def random_set(rng, connected):
    """A set of cells in R(p, q) that meets all four sides of the box."""
    while True:
        p, q = rng.randint(1, 5), rng.randint(1, 5)
        if connected:
            cells = {(rng.randrange(p), rng.randrange(q))}
            for _ in range(rng.randint(0, p * q)):
                x, y = rng.choice(sorted(cells))
                dx, dy = rng.choice(((1, 0), (-1, 0), (0, 1), (0, -1)))
                if 0 <= x + dx < p and 0 <= y + dy < q:
                    cells.add((x + dx, y + dy))
        else:
            cells = {(x, y) for x in range(p) for y in range(q) if rng.random() < 0.6}
        if (cells and {x for x, _ in cells} >= {0, p - 1}
                and {y for _, y in cells} >= {0, q - 1}):
            return frozenset(cells), p, q


def symmetrize(rng, P, p, q):
    kind = rng.randrange(5)
    if kind == 1:
        return P | {(p - 1 - x, y) for x, y in P}
    if kind == 2:
        return P | {(x, q - 1 - y) for x, y in P}
    if kind == 3:
        return P | {(p - 1 - x, q - 1 - y) for x, y in P}
    if kind == 4 and p == q:
        out = set(P)
        for _ in range(3):
            out |= {(q - 1 - y, x) for x, y in out}
        return frozenset(out)
    return P


def part1_round(rng):
    P, p, q = random_set(rng, connected=False)
    a, b = rng.randint(2, 9), rng.randint(2, 9)
    o = [rng.choice(CODES) for _ in range(5)]
    x5, y5 = rng.randint(-2, a + 2), rng.randint(-2, b + 2)
    T = [tile(P, p, q, a, b, x5, y5, i, o[i]) for i in range(5)]
    for i in range(5):
        need(len(T[i]) == len(P), 'tile size', i)
        for x in range(-4, a + 4):
            need(col_count(T[i], x) == col_line(o[i], p, q, P, loc(a, b, x5, y5, i, (x, 0))[0]),
                 'colCount_tile', i, o[i], x)
        for y in range(-4, b + 4):
            need(row_count(T[i], y) == row_line(o[i], p, q, P, loc(a, b, x5, y5, i, (0, y))[1]),
                 'rowCount_tile', i, o[i], y)
    w4, h4 = width(o[4], p, q), height(o[4], p, q)
    # symmetries of the rectangle: (name, new codes, new x5, new y5, sigma, map, a', b')
    sx = [1, 0, 3, 2, 4] if PLANT != 6 else [0, 1, 2, 3, 4]
    syms = [
        ('flipX', [o[1], o[0], o[3], o[2], refl_x(o[4])], a - x5 - w4, y5, sx,
         lambda c: (a - 1 - c[0], c[1]), a, b),
        ('flipY', [o[3], o[2], o[1], o[0], refl_y(o[4])], x5, b - y5 - h4, [3, 2, 1, 0, 4],
         lambda c: (c[0], b - 1 - c[1]), a, b),
        ('halfTurn', [o[2], o[3], o[0], o[1], turn(o[4])], a - x5 - w4, b - y5 - h4,
         [2, 3, 0, 1, 4], lambda c: (a - 1 - c[0], b - 1 - c[1]), a, b),
        ('transpose', [tr(o[0]), tr(o[3]), tr(o[2]), tr(o[1]), tr(o[4])], y5, x5,
         [0, 3, 2, 1, 4], lambda c: (c[1], c[0]), b, a),
    ]
    for name, o2, x52, y52, sigma, g, a2, b2 in syms:
        for i in range(5):
            need(tile(P, p, q, a2, b2, x52, y52, i, o2[i]) == frozenset(g(c) for c in T[sigma[i]]),
                 name, i, o, x5, y5)
    # symmetries of P: the tiles do not change
    for name, P2, p2, q2, f in [
            ('flipPX', frozenset((p - 1 - x, y) for x, y in P), p, q, p_x),
            ('flipPY', frozenset((x, q - 1 - y) for x, y in P), p, q, p_y),
            ('transposeP', frozenset((y, x) for x, y in P), q, p, p_t)]:
        for i in range(5):
            need(tile(P2, p2, q2, a, b, x5, y5, i, f(o[i])) == T[i], name, i, o[i])
            need(width(f(o[i]), p2, q2) == width(o[i], p, q), name + ' W', o[i])
            need(height(f(o[i]), p2, q2) == height(o[i], p, q), name + ' H', o[i])
    # (T1): equal codes are mirror partners
    fx = lambda S: frozenset((a - 1 - x, y) for x, y in S)
    fy = lambda S: frozenset((x, b - 1 - y) for x, y in S)
    ht = lambda S: frozenset((a - 1 - x, b - 1 - y) for x, y in S)
    need(tile(P, p, q, a, b, x5, y5, 1, o[0]) == fx(T[0]), 'T1_bottom code')
    need(tile(P, p, q, a, b, x5, y5, 3, o[2]) == fx(T[2]), 'T1_top code')
    need(tile(P, p, q, a, b, x5, y5, 3, o[0]) == fy(T[0]), 'T1_left code')
    need(tile(P, p, q, a, b, x5, y5, 2, o[1]) == fy(T[1]), 'T1_right code')
    # (T4): half turn and quarter turn in codes
    need(tile(P, p, q, a, b, x5, y5, 2, o[0]) == ht(T[0]), 'T4_halfTurn code 0')
    need(tile(P, p, q, a, b, x5, y5, 3, o[1]) == ht(T[1]), 'T4_halfTurn code 1')
    S = [tile(P, p, q, a, a, x5, y5, i, o[i]) for i in range(5)]
    rho = lambda X: frozenset((a - 1 - y, x) for x, y in X)
    for i in range(4):
        j = (i + 1) % 4
        need(tile(P, p, q, a, a, x5, y5, j, tr(o[i])) == rho(S[i]), 'T4_quarter code', i)
    # (T5): the half turn of the strip next to a side
    w0, h0 = width(o[0], p, q), height(o[0], p, q)
    w1 = width(o[1], p, q)
    h2 = height(o[2], p, q)
    r5 = refl_y if PLANT != 7 else refl_x
    need(tile(P, p, q, a, b, x5, y5, 1, r5(o[0]))
         == frozenset((a - 1 - x, h0 - 1 - y) for x, y in T[0]), 'T5_bottom code', o[0])
    need(tile(P, p, q, a, b, x5, y5, 3, r5(o[2]))
         == frozenset((a - 1 - x, (b - h2) + (b - 1) - y) for x, y in T[2]), 'T5_top code', o[2])
    need(tile(P, p, q, a, b, x5, y5, 3, refl_x(o[0]))
         == frozenset((w0 - 1 - x, b - 1 - y) for x, y in T[0]), 'T5_left code', o[0])
    need(tile(P, p, q, a, b, x5, y5, 2, refl_x(o[1]))
         == frozenset((2 * a - w1 - 1 - x, b - 1 - y) for x, y in T[1]), 'T5_right code', o[1])
    # (T2): the corner of the box opposite to the mark
    for i, cell in enumerate([(w0 - 1, h0 - 1), (a - w1, height(o[1], p, q) - 1),
                              (a - width(o[2], p, q), b - h2),
                              (width(o[3], p, q) - 1, b - height(o[3], p, q))]):
        wi, hi = width(o[i], p, q), height(o[i], p, q)
        need((cell in T[i]) == (back(o[i], p, q, (wi - 1, hi - 1)) in P), 'T2 corner', i, o[i])
    # box of the tile and its four sides
    for i in range(5):
        wi, hi = width(o[i], p, q), height(o[i], p, q)
        ls = [loc(a, b, x5, y5, i, c) for c in T[i]]
        need({l[0] for l in ls} >= {0, wi - 1} and all(0 <= l[0] < wi for l in ls), 'box W', i)
        need({l[1] for l in ls} >= {0, hi - 1} and all(0 <= l[1] < hi for l in ls), 'box H', i)


def part1_t4(rng):
    """Conclusions of (T4): a tile T_5 that a symmetry maps to itself."""
    P, p, q = random_set(rng, connected=False)
    P = frozenset(symmetrize(rng, P, p, q))
    o4 = rng.choice(CODES)
    x5, y5 = rng.randint(0, 3), rng.randint(0, 3)
    w, h = width(o4, p, q), height(o4, p, q)
    hits = 0
    for da, db in itertools.product((-1, 0, 1), repeat=2):
        a, b = 2 * x5 + w + da, 2 * y5 + h + db
        T4 = tile(P, p, q, a, b, x5, y5, 4, o4)
        if frozenset((a - 1 - x, y) for x, y in T4) == T4:
            hits += 1
            need(a == 2 * x5 + w, 'T4_flipX centre')
            need(all(((c[0], q - 1 - c[1]) if o4[0] else (p - 1 - c[0], c[1])) in P for c in P),
                 'T4_flipX symmetry', o4)
        if frozenset((x, b - 1 - y) for x, y in T4) == T4:
            hits += 1
            need(b == 2 * y5 + h, 'T4_flipY centre')
            need(all(((p - 1 - c[0], c[1]) if o4[0] else (c[0], q - 1 - c[1])) in P for c in P),
                 'T4_flipY symmetry', o4)
        if frozenset((a - 1 - x, b - 1 - y) for x, y in T4) == T4:
            hits += 1
            need(a == 2 * x5 + w and b == 2 * y5 + h, 'T4_halfTurn centre')
            need(all((p - 1 - c[0], q - 1 - c[1]) in P for c in P), 'T4_halfTurn symmetry')
        if a == b and frozenset((a - 1 - y, x) for x, y in T4) == T4:
            hits += 1
            need(p == q, 'T4_quarter p = q')
            need(all((q - 1 - c[1], c[0]) in P for c in P), 'T4_quarter symmetry')
    return hits


def part1_t1(rng):
    """Conclusion of (T1) and `mirror_lt` for a connected set and its mirror image."""
    P, p, q = random_set(rng, connected=True)
    o = rng.choice(CODES)
    if back(o, p, q, (0, 0)) not in P:
        return 0
    w = width(o, p, q)
    hits = 0
    for a in range(max(2, w), 2 * w + 3):
        b = height(o, p, q) + 2
        T0 = tile(P, p, q, a, b, 0, 0, 0, o)
        T1 = tile(P, p, q, a, b, 0, 0, 1, o)
        if T0 & T1:
            continue
        need(all(2 * x < a - 1 for x, _ in T0), 'mirror_lt', sorted(T0), a)
        u = row_line(o, p, q, P, 0)
        if 2 * u == a:
            hits += 1
            need(u == w and a == 2 * w, 'T1_bottom', sorted(P), o, a)
    return hits


def corner_cells(a, b):
    return [(0, 0), (a - 1, 0), (a - 1, b - 1), (0, b - 1)]


def codes_of(P, p, q, a, b, i, T, x5=0, y5=0):
    return [o for o in CODES if tile(P, p, q, a, b, x5, y5, i, o, margin=1) == T]


def check_corner_tile(P, p, q, o, i):
    u, v = row_line(o, p, q, P, 0), col_line(o, p, q, P, 0)
    w, h = width(o, p, q), height(o, p, q)
    need(back(o, p, q, (0, 0)) in P, 'corner', i, o)
    for x in range(-2, w + 2):
        need((back(o, p, q, (x, 0)) in P) == (0 <= x < u), 'hside', i, o, x)
    for y in range(-2, h + 2):
        need((back(o, p, q, (0, y)) in P) == (0 <= y < v), 'vside', i, o, y)
    need(1 <= u <= w and 1 <= v <= h, 'run bounds', i, o)
    need((u == w) == (back(o, p, q, (w - 1, 0)) in P), 'hrun_eq_iff', i, o)
    need((v == h) == (back(o, p, q, (0, h - 1)) in P), 'vrun_eq_iff', i, o)


def check_sides(P, p, q, a, b, t, idx, codes, stats):
    """Sides of R that only their two corner tiles meet: (1), (T1), (T2)."""
    sides = [  # (the two corner tiles, cells of the side, run, extent along, extent across)
        ((0, 1), [(x, 0) for x in range(a)], row_line, width, height, a),
        ((2, 3), [(x, b - 1) for x in range(a)], row_line, width, height, a),
        ((0, 3), [(0, y) for y in range(b)], col_line, height, width, b),
        ((1, 2), [(a - 1, y) for y in range(b)], col_line, height, width, b),
    ]
    for (i, j), cells, run, along, across, length in sides:
        free = all(c in t[idx[i]] or c in t[idx[j]] for c in cells)
        for oi, oj in itertools.product(codes[i], codes[j]):
            if free:
                stats['free sides'] += 1
                need(run(oi, p, q, P, 0) + run(oj, p, q, P, 0) == length, 'side equation', i, j)
                if oi == oj:
                    stats['T1'] += 1
                    need(run(oi, p, q, P, 0) == along(oi, p, q) and length == 2 * along(oi, p, q),
                         'T1', i, j, oi)
            wi, hi = width(oi, p, q), height(oi, p, q)
            wj, hj = width(oj, p, q), height(oj, p, q)
            if (across(oi, p, q) == across(oj, p, q) and back(oi, p, q, (wi - 1, hi - 1)) in P
                    and back(oj, p, q, (wj - 1, hj - 1)) in P):
                stats['T2'] += 1
                need(along(oi, p, q) + along(oj, p, q) <= length, 'T2', i, j, oi, oj)


def check_five(P, p, q, a, b, t, idx, codes, stats):
    """Five tiles: the line sums, and the bottom row in pattern O."""
    i5 = next(i for i in range(5) if i not in idx)
    T5 = t[i5]
    x5, y5 = min(x for x, _ in T5), min(y for _, y in T5)
    c5 = codes_of(P, p, q, a, b, 4, T5, x5, y5)
    need(c5, 'code of T_5')
    for o in itertools.islice(itertools.product(*codes, c5), 64):
        stats['five-tile frames'] += 1
        for x in range(a):
            need(col_line(o[0], p, q, P, x) + col_line(o[1], p, q, P, a - 1 - x)
                 + col_line(o[2], p, q, P, a - 1 - x) + col_line(o[3], p, q, P, x)
                 + col_line(o[4], p, q, P, x - x5) == b, 'col_sum', x)
        for y in range(b):
            need(row_line(o[0], p, q, P, y) + row_line(o[1], p, q, P, y)
                 + row_line(o[2], p, q, P, b - 1 - y) + row_line(o[3], p, q, P, b - 1 - y)
                 + row_line(o[4], p, q, P, y - y5) == a, 'row_sum', y)
        w4, h4 = width(o[4], p, q), height(o[4], p, q)
        if (y5 == 0 and x5 >= 1 and x5 + w4 <= a - 1 and h4 <= b - 1
                and all(height(o[i], p, q) <= b - 1 for i in range(4))):
            stats['pattern O'] += 1
            u0, mu, u1 = (row_line(o[i], p, q, P, 0) for i in (0, 4, 1))
            need(u0 + mu + u1 == a and mu >= 1, 'FrameO.side_bottom')
            for x in range(a):
                need(((x, 0) in T5) == (u0 <= x < u0 + mu), 'FrameO.bottom4', x)


def part2(maxcells, maxarea):
    stats = dict.fromkeys(['tilings', 'corner tiles', 'codes', 'free sides', 'T1', 'T2',
                           'five-tile frames', 'pattern O'], 0)
    for P0 in frame_check.polyominoes(maxcells):
        P = frame_check.norm(P0)
        rect = frame_check.rectangular(P)
        p, q = max(x for x, _ in P) + 1, max(y for _, y in P) + 1
        n = len(P)
        for a in range(2, maxarea // 2 + 1):
            for b in range(2, maxarea // a + 1):
                k, rem = divmod(a * b, n)
                if rem or k < 4 or (rect and k != 5):
                    continue
                for t in frame_check.tilings(P, a, b):
                    idx = [next(i for i, T in enumerate(t) if c in T)
                           for c in corner_cells(a, b)]
                    if len(set(idx)) < 4:
                        continue
                    stats['tilings'] += 1
                    codes = [codes_of(P, p, q, a, b, i, t[idx[i]]) for i in range(4)]
                    for i in range(4):
                        need(codes[i], 'a code exists', i)
                        stats['corner tiles'] += 1
                        for o in codes[i]:
                            stats['codes'] += 1
                            check_corner_tile(P, p, q, o, i)
                    if not rect:
                        check_sides(P, p, q, a, b, t, idx, codes, stats)
                    if k == 5:
                        check_five(P, p, q, a, b, t, idx, codes, stats)
    return stats


def det(m):
    m = [[Fraction(x) for x in row] for row in m]
    n, d = len(m), Fraction(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if m[r][c]), None)
        if piv is None:
            return 0
        if piv != c:
            m[c], m[piv] = m[piv], m[c]
            d = -d
        d *= m[c][c]
        for r in range(c + 1, n):
            f = m[r][c] / m[c][c]
            m[r] = [x - f * y for x, y in zip(m[r], m[c])]
    return int(d)


def part3():
    """(15): det M(1) for w = (X_A, X_C, Y_A, Y_C); a mark is False for A, True for C.

    Corner tiles T_1, T_3 wide, T_2, T_4 tall, T_5 wide, as in section 7.2. The
    rows are the column sums read from the left and from the right and the row
    sums read from the bottom and from the top, each term taken from `colLine`
    and `rowLine` of the codes (negX = negY = mark).
    """
    def unit(kind, mark):  # coefficient vector of X_mark or Y_mark
        v = [0, 0, 0, 0]
        v[(0 if kind == 'X' else 2) + (1 if mark else 0)] += 1
        return v

    def add(*vs):
        return [sum(col) for col in zip(*vs)]

    for m1, m2, m3, m4, jl, jb in itertools.product((False, True), repeat=6):
        left = add(unit('X', m1), unit('X', not m3), unit('X', jl), unit('Y', m4),
                   unit('Y', not m2))
        right = add(unit('X', m3), unit('X', not m1), unit('X', not jl), unit('Y', m2),
                    unit('Y', not m4))
        bottom = add(unit('X', m2), unit('X', not m4), unit('Y', m1), unit('Y', not m3),
                     unit('Y', jb))
        top = add(unit('X', m4), unit('X', not m2), unit('Y', m3), unit('Y', not m1),
                  unit('Y', not jb))
        s = lambda m: -1 if m else 1
        d13, d24 = s(m1) - s(m3), s(m2) - s(m4)
        formula = 5 * ((d13 + s(jl)) * (d13 + s(jb)) + d24 * d24)
        got = det([left, right, bottom, top])
        need(abs(got) == abs(formula), 'formula (15)', (m1, m2, m3, m4, jl, jb), got, formula)
        need(formula % 2 == 1, '(15) odd')
        two_two = (m1 == m2 and m3 == m4 and m1 != m3) or (m1 == m4 and m2 == m3 and m1 != m2)
        if two_two:
            need(formula % 3 != 0, '(15) not divisible by 3')
    return 64


def poly_add(*ps):
    out = {}
    for pol in ps:
        for e, c in pol.items():
            out[e] = out.get(e, 0) + c
    return {e: c for e, c in out.items() if c}


def poly_mul(f, g):
    out = {}
    for e1, c1 in f.items():
        for e2, c2 in g.items():
            out[e1 + e2] = out.get(e1 + e2, 0) + c1 * c2
    return {e: c for e, c in out.items() if c}


def ind(j):
    return {0: 1} if j else {}


def mono(n, pol):
    return {e + n: c for e, c in pol.items()}


def m72(N, K, oL, oR, oB, oT, m1, m2, m3, m4, jL, jB):
    """`M72` of OppositeN.lean, in the order of its text; a polynomial is a dict."""
    n3 = m3 if PLANT == 9 else not m3
    return [
        [poly_add(ind(not m1), mono(N, ind(m3)), mono(oL, ind(not jL))),
         poly_add(ind(m1), mono(N, ind(n3)), mono(oL, ind(jL))),
         poly_add(ind(not m4), mono(K, ind(m2))),
         poly_add(ind(m4), mono(K, ind(not m2)))],
        [poly_add(ind(not m3), mono(N, ind(m1)), mono(oR, ind(jL))),
         poly_add(ind(m3), mono(N, ind(not m1)), mono(oR, ind(not jL))),
         poly_add(ind(not m2), mono(K, ind(m4))),
         poly_add(ind(m2), mono(K, ind(not m4)))],
        [poly_add(ind(not m2), mono(N, ind(m4))),
         poly_add(ind(m2), mono(N, ind(not m4))),
         poly_add(ind(not m1), mono(K, ind(m3)), mono(oB, ind(not jB))),
         poly_add(ind(m1), mono(K, ind(not m3)), mono(oB, ind(jB)))],
        [poly_add(ind(not m4), mono(N, ind(m2))),
         poly_add(ind(m4), mono(N, ind(not m2))),
         poly_add(ind(not m3), mono(K, ind(m1)), mono(oT, ind(jB))),
         poly_add(ind(m3), mono(K, ind(not m1)), mono(oT, ind(not jB)))]]


def part4_round(rng):
    """`n72_poly` without the tiling: both sides count the cells of the five copies."""
    p = rng.randint(3, 7)
    q = rng.randint(2, p - 1)
    P = frozenset((x, y) for x in range(p) for y in range(q) if rng.random() < 0.6)
    N = rng.randint(2, 5)
    s, K = p + N, p + N - q
    x5, y5 = rng.randint(1, N - 1), rng.randint(1, K - 1)
    m1, m2, m3, m4, jL, jB = (rng.random() < 0.5 for _ in range(6))
    codes = [(False, m1, m1), (True, m2, m2), (False, m3, m3), (True, m4, m4),
             (False, jL, jB)]
    tiles = [tile(P, p, q, s, s, x5, y5, i, codes[i]) for i in range(5)]
    for T in tiles:
        need(all(0 <= x < s and 0 <= y < s for x, y in T), 'part 4: a copy leaves R')
    w = [{c: col_count(P, p - 1 - c if j else c) for c in range(p)} for j in (False, True)]
    w += [{c: row_count(P, q - 1 - c if j else c) for c in range(q)} for j in (False, True)]
    w = [{e: c for e, c in pol.items() if c} for pol in w]
    M = m72(N, K, x5, s - p - x5, y5, s - q - y5, m1, m2, m3, m4, jL, jB)
    direct = [
        {c: sum(col_count(T, c) for T in tiles) for c in range(s)},
        {c: sum(col_count(T, s - 1 - c) for T in tiles) for c in range(s)},
        {c: sum(row_count(T, c) for T in tiles) for c in range(s)},
        {c: sum(row_count(T, s - 1 - c) for T in tiles) for c in range(s)}]
    for r in range(4):
        lhs = poly_add(*(poly_mul(M[r][k], w[k]) for k in range(4)))
        rhs = {e: c for e, c in direct[r].items() if c}
        need(lhs == rhs, 'part 4: row of M72', r, (m1, m2, m3, m4, jL, jB))
    sg = lambda m: -1 if m else 1
    d13, d24 = sg(m1) - sg(m3), sg(m2) - sg(m4)
    formula = 5 * ((d13 + sg(jL)) * (d13 + sg(jB)) + d24 * d24)
    got = det([[sum(pol.values()) for pol in row] for row in M])
    need(abs(got) == abs(formula), 'part 4: det M72(1) against (15)', got, formula)


def run(args):
    rng = random.Random(args.seed)
    for _ in range(args.rounds):
        part1_round(rng)
    t4 = sum(part1_t4(rng) for _ in range(args.rounds * 4))
    t1 = sum(part1_t1(rng) for _ in range(args.rounds * 4))
    stats = part2(args.maxcells, args.maxarea)
    marks = part3()
    for _ in range(args.rounds * 4):
        part4_round(rng)
    return t4, t1, stats, marks


def main():
    global PLANT
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('-n', '--maxcells', type=int, default=5,
                    help='largest polyomino of part 2, in cells (default 5)')
    ap.add_argument('-m', '--maxarea', type=int, default=40,
                    help='largest rectangle of part 2, in cells (default 40)')
    ap.add_argument('-r', '--rounds', type=int, default=300,
                    help='rounds of part 1 (default 300)')
    ap.add_argument('-s', '--seed', type=int, default=20261125, help='random seed')
    ap.add_argument('-p', '--plant', type=int, default=0,
                    help=f'break definition K on purpose (1 to {NPLANTS}); the check must fail')
    ap.add_argument('-a', '--plants', action='store_true',
                    help='run every planted error and require each to be caught')
    args = ap.parse_args()
    if args.plants:
        missed = []
        for k in range(1, NPLANTS + 1):
            PLANT = k
            try:
                run(args)
                missed.append(k)
            except Failure as e:
                print(f'plant {k}: caught ({str(e)[:60]})')
        PLANT = 0
        if missed:
            print(f'planted errors not caught: {missed}')
            return 1
        print(f'all {NPLANTS} planted errors caught')
        return 0
    PLANT = args.plant
    try:
        t4, t1, stats, marks = run(args)
    except Failure as e:
        print('FAIL', e)
        return 1
    print(f'part 1: {args.rounds} rounds of random sets and codes; '
          f'(T4) instances: {t4}; (T1) instances: {t1}')
    print('part 2: ' + '; '.join(f'{k}: {v}' for k, v in stats.items()))
    print(f'part 3: formula (15) for {marks} choices of marks')
    print(f'part 4: M72 against direct counts and (15): {args.rounds * 4} rounds')
    print('no failure')
    return 0


if __name__ == '__main__':
    sys.exit(main())
