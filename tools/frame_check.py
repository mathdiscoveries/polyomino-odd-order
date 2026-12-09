"""Test the coordinate statements of Spine.lean and H1.lean on real tilings.

Usage: frame_check.py MAXCELLS MAXAREA. Enumerates the non-rectangular
polyominoes with at most MAXCELLS cells and all their k-copy tilings (k >= 2)
of rectangles of area at most MAXAREA; in every tiling with a tile on row 0 it
picks isometries kappa_i with kappa_i(T) = T_i (every choice, capped) and
checks the Lean statements, re-implemented here from their text: Lemma 4 (a),
(b), (c), Lemma 9, the clean lines and blocks of Lemma 5, the first facts
about type H2, and for type H1 the bounds, Lemma 25 (a), (b), the column
blocks, Lemma 30 (a), (b) and Steps 1, 2 of Theorem 22. Exits non-zero on the
first failure.
"""
# Standard Library
import itertools
import sys

ISOS = list(itertools.product((False, True), repeat=3))


def apply(g, c):
    swap, nx, ny, sx, sy = g
    u, v = (c[1], c[0]) if swap else (c[0], c[1])
    return ((-u if nx else u) + sx, (-v if ny else v) + sy)


def norm(cells):
    mx = min(x for x, _ in cells)
    my = min(y for _, y in cells)
    return frozenset((x - mx, y - my) for x, y in cells)


def orientations(p):
    return {norm([apply((s, nx, ny, 0, 0), c) for c in p]) for s, nx, ny in ISOS}


def polyominoes(n):
    cur = {frozenset([(0, 0)])}
    out = []
    for size in range(1, n + 1):
        out.append(cur)
        nxt = set()
        for p in cur:
            for x, y in p:
                for d in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                    c = (x + d[0], y + d[1])
                    if c not in p:
                        nxt.add(min(orientations(p | {c}), key=sorted))
        cur = nxt
    return [p for level in out for p in level]


def rectangular(p):
    xs = {x for x, _ in p}
    ys = {y for _, y in p}
    return len(p) == len(xs) * len(ys)


def tilings(p, a, b, cap=400):
    ors = [sorted(o, key=lambda c: (c[1], c[0])) for o in orientations(p)]
    out = []
    grid = {}

    def rec(tiles):
        if len(out) >= cap:
            return
        free = next(((x, y) for y in range(b) for x in range(a) if (x, y) not in grid), None)
        if free is None:
            out.append([frozenset(t) for t in tiles])
            return
        for o in ors:
            ox, oy = o[0]
            placed = [(x - ox + free[0], y - oy + free[1]) for x, y in o]
            if all(0 <= x < a and 0 <= y < b and (x, y) not in grid for x, y in placed):
                for c in placed:
                    grid[c] = 1
                rec(tiles + [placed])
                for c in placed:
                    del grid[c]

    rec([])
    return out


def kappas(t0, ti):
    res = []
    for s, nx, ny in ISOS:
        img = [apply((s, nx, ny, 0, 0), c) for c in t0]
        sx = min(x for x, _ in ti) - min(x for x, _ in img)
        sy = min(y for _, y in ti) - min(y for _, y in img)
        g = (s, nx, ny, sx, sy)
        if frozenset(apply(g, c) for c in t0) == ti:
            res.append(g)
    return res


def consecutive(marks):
    m = sorted(marks)
    return list(zip(m, m[1:]))


def check(a, b, t, i0, kap):
    """Return the name of the first failing statement, or None."""
    k = len(t)
    T = t[i0]
    d = max(y for _, y in T) + 1
    rc = lambda S, y: sum(1 for c in S if c[1] == y)
    cc = lambda S, x: sum(1 for c in S if c[0] == x)
    if kap[i0] != (False, False, False, 0, 0):
        return 'base'
    if not (2 <= d <= b):
        return 'two_le_d'
    if any(not any((x, y) in T for x in range(a)) for y in range(d)):
        return 'exists_in_row'
    horiz = [i for i in range(k) if not kap[i][0]]
    vert = [i for i in range(k) if kap[i][0]]
    for i in horiz:
        _, nx, ny, sx, sy = kap[i]
        if not ((not nx and sx == 0) or (nx and sx == a - 1)):
            return 'horizontal_spine.1'
        if not (0 <= sy < b and all((x, sy) in t[i] for x in range(a))):
            return 'horizontal_spine.2'
        if not all((sy - d < y <= sy) if ny else (sy <= y < sy + d) for _, y in t[i]):
            return 'horizontal_spine.3'
        if not any((x, sy + (-(d - 1) if ny else d - 1)) in t[i] for x in range(a)):
            return 'horizontal_far_row'
        for j in range(k):
            if j != i and not (all(y < sy for _, y in t[j]) or all(y > sy for _, y in t[j])):
                return 'separated_by_spine_row'
    if len({kap[i][4] for i in horiz}) != len(horiz):
        return 'horizontal_spine_injective'
    box = {}
    for i in vert:
        _, nx, ny, sx, sy = kap[i]
        bx = sx - (d - 1) if nx else sx
        by = sy - (a - 1) if ny else sy
        box[i] = (bx, by)
        if not all((sx, y) in t[i] for y in range(by, by + a)):
            return 'vertical_spine.spine'
        if {x for x, _ in t[i]} != set(range(bx, bx + d)) or \
                {y for _, y in t[i]} != set(range(by, by + a)):
            return 'vertical_spine.box'
        if not (0 <= bx and bx + d <= a and 1 <= by and by + a <= b):
            return 'vertical_spine.bounds'
        if not (d <= a <= b - 1):
            return 'vertical_bounds'
        for x in range(-2, a + 2):
            if rc(t[i], (-x if ny else x) + sy) != cc(T, x):
                return 'vertical_rowCount'
        for j in range(-2, d + 2):
            if cc(t[i], (-j if nx else j) + sx) != rc(T, j):
                return 'vertical_colCount'
        for x in range(a):
            for j in range(d):
                img = ((-j if nx else j) + sx, (-x if ny else x) + sy)
                if (img in t[i]) != ((x, j) in T):
                    return 'vertical_mem'
    marks = {0, b} | {kap[i][4] + 1 if kap[i][2] else kap[i][4] for i in horiz}
    for c in marks:
        for j in range(k):
            if not (all(y < c for _, y in t[j]) or all(y >= c for _, y in t[j])):
                return 'clean_line'
    for c, c2 in consecutive(marks):
        inside = [i for i in range(k) if all(c <= y < c2 for _, y in t[i])]
        if len(inside) < 2:
            return 'block.card'
        for i in inside:
            if i in horiz and not kap[i][2] and kap[i][4] != c:
                return 'block.up'
            if i in horiz and kap[i][2] and kap[i][4] != c2 - 1:
                return 'block.down'
        if sum(1 for i in inside if i in horiz) > 2:
            return 'block.two'
    if 2 * (len(marks) - 1) > k:
        return 'two_mul_blocks_le'
    for i1 in horiz:
        _, nx, ny, sx, sy = kap[i1]
        if i1 != i0 and ny and sy == b - 1 and all(j in vert for j in range(k) if j not in (i0, i1)):
            for x in range(a):
                for y in range(b):
                    if ((x, y) in t[i1]) != (((a - 1 - x if nx else x), b - 1 - y) in T):
                        return 'TypeH2.top_mem'
                if cc(t[i1], x) != cc(T, a - 1 - x if nx else x):
                    return 'TypeH2.top_colCount'
            if any(rc(t[i1], r) != rc(T, b - 1 - r) for r in range(b)):
                return 'TypeH2.top_rowCount'
            if vert and not (2 <= d <= a <= b - 2):
                return 'TypeH2.bounds'
    if len(horiz) == 1 and k >= 2:
        if not (2 <= d <= a <= b - 1):
            return 'TypeH1.bounds'
        top = [i for i in vert if any(y == b - 1 for _, y in t[i])]
        if not all(any((x, b - 1) in t[i] for i in top) for x in range(a)):
            return 'lemma25a.cover'
        if any(box[i][1] != b - a for i in top):
            return 'lemma25a.boxY'
        for i in top:
            for j in top:
                sx = kap[i][3]
                if i != j and not (all(x < sx for x, _ in t[j]) or all(x > sx for x, _ in t[j])):
                    return 'lemma25a.separation'
        cm = {0, a} | {kap[i][3] + 1 if kap[i][1] else kap[i][3] for i in top}
        blocks = consecutive(cm)
        for i in top:
            hit = [(e, e2) for e, e2 in blocks if e <= box[i][0] and box[i][0] + d <= e2]
            if len(hit) != 1:
                return 'column_blocks.in_block'
            e, e2 = hit[0]
            if (not kap[i][1] and kap[i][3] != e) or (kap[i][1] and kap[i][3] != e2 - 1):
                return 'column_blocks.spine'
        for e, e2 in blocks:
            ins = [i for i in top if e <= box[i][0] and box[i][0] + d <= e2]
            if e2 - e < d or not ins:
                return 'lemma25b'
            if len({kap[i][1] for i in ins}) != len(ins):
                return 'column_blocks_unique'
            if len(ins) == 2 and not (d + 1 <= e2 - e <= 2 * d):
                return 'lemma25d'
        s = next(y for y in range(d + 1) if not all((x, y) in T for x in range(a)))
        if not (1 <= s <= d - 1):
            return 'exists_fullRows'
        for i in vert:
            if box[i][1] < s or (any(y == s for _, y in t[i]) != (box[i][1] == s)):
                return 'lemma30a'
            for j in range(s):
                col = (-j if kap[i][1] else j) + kap[i][3]
                if not all((col, y) in t[i] for y in range(box[i][1], box[i][1] + a)):
                    return 'thick_spine'
        if not any(box[i][1] == s for i in vert):
            return 'lemma30a.exists'
        if d == a:
            if not any(all((x, b - 1) in t[i] for x in range(a)) for i in vert):
                return 'theorem22_top_row'
            if not (all((0, y) in T for y in range(a)) or all((a - 1, y) in T for y in range(a))):
                return 'theorem22_full_column'
            if k % 2:
                return 'theorem22'
    return None


def main(maxcells, maxarea):
    seen = frames = h1 = h2 = 0
    for p in polyominoes(maxcells):
        if rectangular(p):
            continue
        n = len(p)
        for a in range(2, maxarea // 2 + 1):
            for b in range(2, maxarea // a + 1):
                if (a * b) % n or a * b // n < 2:
                    continue
                for t in tilings(p, a, b):
                    seen += 1
                    for i0, T in enumerate(t):
                        if not all((x, 0) in T for x in range(a)):
                            continue
                        choices = [kappas(T, ti) for ti in t]
                        choices[i0] = [(False, False, False, 0, 0)]
                        for kap in itertools.islice(itertools.product(*choices), 64):
                            frames += 1
                            hz = sum(1 for g in kap if not g[0])
                            h1 += hz == 1
                            h2 += hz == 2
                            fail = check(a, b, t, i0, kap)
                            if fail:
                                print('FAIL', fail, a, b, [sorted(x) for x in t], i0, kap)
                                return 1
    print(f'tilings: {seen}; frames checked: {frames} '
          f'(one horizontal tile: {h1}, two: {h2}); no failure')
    return 0


if __name__ == '__main__':
    sys.exit(main(int(sys.argv[1]), int(sys.argv[2])))
