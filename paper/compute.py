"""Hermetic exact checks behind every computed number of the manuscript.

Integer arithmetic only, no floating point. Reads only the files declared
in `paper.toml` `[compute] inputs`; never the manuscript. The checks:

1. the code box of Section 8, run as printed, with its corner owners and the
   failure of connectedness;
2. a four-copy tiling of R(3,4), rebuilt here from the rows ABB, AAB, CDD,
   CCD (auxiliary: the paper does not print it);
3. a brute-force search of every non-rectangular free polyomino with at most
   seven cells for five-copy and three-copy rectangle tilings, with positive
   controls;
4. the runs alpha and beta of the polyomino drawn in the marks figure;
5. the digests and counts of the recorded search (verdicts, digest lists of
   the logs of both runs, counters, recorded counts) and the tuple-count
   formula of the five search families.
"""

# Standard Library
import ast
import hashlib
import json
from math import comb
from pathlib import Path
import re

# First Party
from ouropen_emit import Emitter

DATA = Path('data')
COUNTERS = DATA / 'records' / 'counters-C5T-n460.txt'
MARKS = Path('figures') / 'case_one_marks.out'

# SHA-256 of data/logs-n319.sha256, which names each log without its folder.
# The original list has the folder of the run before each name; README.md
# gives the comparison.
V1_LOG_LIST = ('0b2b478129bb6dd0297f6c9a9a13c1f5'
               '94182f2d14fac3215b556549aafcad0d')

# --- code box of Section 8, verbatim and in document order -------------------
U, V, E = (0, 3), (1, 2, 4), (1, -1)
Z = zip([U,U,V,V,V], [(0,1,3),(2,4,5),(0,3),(1,4),(2,5)])
parts = [[(x, y) for x in X for y in Y] for X, Y in Z]
assert len(set(sum(parts, []))) == 30 == sum(map(len, parts))
def canon(S):  # least image under the 8 symmetries
    J = [[(s*x, t*y)[::r] for x, y in S]
         for s in E for t in E for r in E]
    return min(sorted((x - min(j)[0], y - min(q for _, q in j))
                      for x, y in j) for j in J)
assert all(canon(p) == canon(parts[0]) for p in parts)
# --- end of the code box ---------------------------------------------------

SYM = (
    lambda x, y: (x, y), lambda x, y: (-x, y),
    lambda x, y: (x, -y), lambda x, y: (-x, -y),
    lambda x, y: (y, x), lambda x, y: (-y, x),
    lambda x, y: (y, -x), lambda x, y: (-y, -x),
)
STEPS = ((1, 0), (-1, 0), (0, 1), (0, -1))


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def norm(cells):
    mx = min(x for x, _ in cells)
    my = min(y for _, y in cells)
    return frozenset((x - mx, y - my) for x, y in cells)


def images(cells):
    """All distinct images of a cell set under the 8 symmetries, normalized."""
    return {norm(frozenset(f(x, y) for x, y in cells)) for f in SYM}


def connected(cells):
    cells = set(cells)
    if not cells:
        return False
    seen, stack = set(), [next(iter(cells))]
    while stack:
        x, y = stack.pop()
        if (x, y) in seen:
            continue
        seen.add((x, y))
        stack += [(x + dx, y + dy) for dx, dy in STEPS
                  if (x + dx, y + dy) in cells]
    return len(seen) == len(cells)


def is_rect(cells):
    xs = {x for x, _ in cells}
    ys = {y for _, y in cells}
    return len(cells) == (max(xs) - min(xs) + 1) * (max(ys) - min(ys) + 1)


def free_polyominoes(nmax):
    """Free polyominoes with at most nmax cells, one per congruence class."""
    level = {frozenset({(0, 0)})}
    out = [level]
    for _ in range(nmax - 1):
        nxt = set()
        for poly in level:
            for x, y in poly:
                for dx, dy in STEPS:
                    c = (x + dx, y + dy)
                    if c not in poly:
                        nxt.add(min(images(poly | {c}), key=sorted))
        level = nxt
        out.append(level)
    return out


def tiles(poly, a, b, k):
    """Whether R(a,b) has a k-copy tiling by poly (exhaustive exact cover)."""
    placed = set()
    for img in images(poly):
        wx = max(x for x, _ in img) + 1
        hy = max(y for _, y in img) + 1
        for dx in range(a - wx + 1):
            for dy in range(b - hy + 1):
                placed.add(frozenset((x + dx, y + dy) for x, y in img))
    placed = sorted(placed, key=sorted)
    by_cell = {}
    for i, t in enumerate(placed):
        for c in t:
            by_cell.setdefault(c, []).append(i)

    def rec(free, left):
        if not free:
            return left == 0
        if left == 0:
            return False
        c = min(free)
        for i in by_cell.get(c, ()):
            if placed[i] <= free and rec(free - placed[i], left - 1):
                return True
        return False

    return rec(frozenset((x, y) for x in range(a) for y in range(b)), k)


def check_box(e):
    a = max(x for p in parts for x, _ in p) + 1
    b = max(y for p in parts for _, y in p) + 1
    cells = sorted(c for p in parts for c in p)
    e.check('box_partition',
            cells == [(x, y) for x in range(a) for y in range(b)],
            'the sets of the box partition R(a,b)')
    e.check('box_congruent', len({tuple(canon(p)) for p in parts}) == 1,
            'the sets of the box are congruent')
    corners = [(0, 0), (a - 1, 0), (a - 1, b - 1), (0, b - 1)]
    owners = [next(i for i, p in enumerate(parts) if c in p) for c in corners]
    e.check('box_corner_owners', len(set(owners)) == len(corners),
            'the four corner cells lie in four different sets')
    e.check('box_not_connected', not any(connected(p) for p in parts),
            'none of the sets is connected')
    e.emit('box_k', len(parts), note='Sets in the code box of Section 8')
    e.emit('box_a', a, note='Columns of the rectangle of the code box')
    e.emit('box_b', b, note='Rows of the rectangle of the code box')
    e.emit('box_corners', len(set(owners)),
           note='Distinct sets holding the corner cells of R(5,6)')


def check_remark(e):
    """The four-copy tiling of R(3,4) of the Draft 2 remark after Corollary 2.8.

    Draft 3 cuts the remark (see sources-read.md); the checks still run, and
    the values are emitted as auxiliary because the manuscript no longer
    prints them.
    """
    rows = ('ABB', 'AAB', 'CDD', 'CCD')
    poly = norm(frozenset({(1, 0), (0, 1), (1, 1)}))
    a, b = len(rows[0]), len(rows)
    named = {}
    for y, row in enumerate(rows):
        e.check('remark_row_width', len(row) == a, row)
        for x, ch in enumerate(row):
            named.setdefault(ch, set()).add((x, y))
    e.check('remark_congruent',
            all(norm(frozenset(t)) in images(poly) for t in named.values()),
            'every lettered tile is congruent to the polyomino')
    corners = [(0, 0), (a - 1, 0), (a - 1, b - 1), (0, b - 1)]
    owners = [next(c for c, t in named.items() if q in t) for q in corners]
    e.check('remark_corner_tiles', len(set(owners)) == len(corners),
            'four distinct corner tiles')
    e.check('remark_no_lower_left',
            not is_rect(poly) and (0, 0) not in poly,
            'no translate contains the lower-left cell of its box')
    e.emit('remark_k', len(named), auxiliary=True,
           note='Copies in the R(3,4) remark')
    e.emit('remark_a', a, auxiliary=True,
           note='Columns of the remark rectangle')
    e.emit('remark_b', b, auxiliary=True,
           note='Rows of the remark rectangle')


def check_small(e):
    """Brute force for small n with positive controls (a check, not a proof)."""
    nmax = 7
    levels = free_polyominoes(nmax)
    counts = [len(level) for level in levels]
    # OEIS A000105, free polyominoes with 1..7 cells
    e.check('small_counts', counts == [1, 1, 2, 5, 12, 35, 108], str(counts))
    found = {5: 0, 3: 0}
    nonrect = 0
    for n, level in enumerate(levels, 1):
        for poly in level:
            if is_rect(poly):
                continue
            nonrect += 1
            for k in found:
                for a in range(2, k * n + 1):
                    if (k * n) % a:
                        continue
                    b = k * n // a
                    if a <= b and tiles(poly, a, b, k):
                        found[k] += 1
    e.check('small_five', found[5] == 0, 'no five-copy tiling, n <= 7')
    e.check('small_three', found[3] == 0, 'no three-copy tiling, n <= 7')
    ell = norm(frozenset({(0, 0), (1, 0), (0, 1)}))
    e.check('small_controls',
            tiles(ell, 2, 3, 2) and tiles(ell, 3, 4, 4) and tiles(ell, 2, 6, 4),
            'L-tromino positive controls at k = 2 and k = 4')
    e.emit('small_n_max', nmax, note='Cell bound of the brute-force check')
    e.emit('small_nonrect', nonrect,
           note='Non-rectangular free polyominoes with at most 7 cells')
    e.emit('small_found', found[5] + found[3], auxiliary=True,
           note='Five- and three-copy tilings found by brute force')


def check_marks(e):
    rec = ast.literal_eval(MARKS.read_text().replace('true', 'True')
                           .replace('false', 'False'))
    cells = {tuple(c) for c in rec['marks']['P']}
    p = max(x for x, _ in cells) + 1
    q = max(y for _, y in cells) + 1
    alpha = next(y for y in range(q + 1) if (p - 1, y) not in cells)
    beta = next(x for x in range(p + 1) if (x, q - 1) not in cells)
    e.check('marks_connected', connected(cells), 'pictured P is a polyomino')
    e.check('marks_corners',
            (0, 0) in cells and (p - 1, 0) in cells and (0, q - 1) in cells
            and (p - 1, q - 1) not in cells,
            'occupied corners E, A, B and empty corner D')
    e.check('marks_recorded', (rec['marks']['alpha'], rec['marks']['beta'])
            == (alpha, beta), 'runs recorded in figures/case_one_marks.out')
    e.emit('marks_alpha', alpha, note='Run of A along AD in the marks figure')
    e.emit('marks_beta', beta, note='Run of B along BD in the marks figure')


def pairs(m, lo):
    """Factor pairs (a, b) of m with lo <= a <= b."""
    out = []
    a = lo
    while a * a <= m:
        if m % a == 0:
            out.append((a, m // a))
        a += 1
    return out


def orientations(w, h, a, b):
    """Placements of a w x h box at a fixed corner of R(a, b)."""
    return 4 * ((w <= a and h <= b) + (h <= a and w <= b))


def all_placements(w, h, a, b):
    out = 0
    for ww, hh in ((w, h), (h, w)):
        if ww <= a and hh <= b:
            out += 4 * (a - ww + 1) * (b - hh + 1)
    return out


def tuples_i(n, k):
    """Tuples of I(k): g_1 fixed, g_2..g_4 at three corners, g_5 free."""
    out = 0
    for a, b in pairs(k * n, 2):
        for w in range(1, a + 1):
            for h in range(1, b + 1):
                if w * h > n and w + h - 1 <= n:
                    out += (orientations(w, h, a, b) ** 3
                            * all_placements(w, h, a, b))
    return out


def tuples_h1(n, k):
    """Tuples of H_1(k): w = a; g_2 (and g_3 if h < a) fixed up to symmetry."""
    out = 0
    for a in range(2, k * n + 1):
        if (k * n) % a or a > k * n // a - 1:
            continue
        b = k * n // a
        for h in range(2, a + 1):
            if a * h > n and a + h - 1 <= n:
                fixed = 2 if h < a else 1
                vertical = 4 * (a - h + 1) * (b - a)
                out += 4 ** fixed * comb(vertical, k - 1 - fixed)
    return out


def tuples_h2(n, k):
    """Tuples of H_2(k): g_2 = (t, 0, b - h), t in {2, 3}; the rest vertical."""
    out = 0
    for a in range(2, k * n + 1):
        if (k * n) % a or a > k * n // a - 2:
            continue
        b = k * n // a
        for h in range(2, a + 1):
            if a * h > n and a + h - 1 <= n:
                out += 2 * comb(4 * (a - h + 1) * (b - a - 1), k - 2)
    return out


def family_tuples(nmax):
    """Tuples of I(5), H_1(5), H_2(5), H_1(3), H_2(3) for n = 1..nmax."""
    return sum(tuples_i(n, 5) + tuples_h1(n, 5) + tuples_h2(n, 5)
               + tuples_h1(n, 3) + tuples_h2(n, 3)
               for n in range(1, nmax + 1))


def read_digests(path):
    out = {}
    for line in path.read_text().splitlines():
        digest, name = line.split()
        out[name] = digest
    return out


def read_verdict(name):
    text = (DATA / name).read_text()
    m = re.search(r'for every n = 1\.\.(\d+),', text)
    t = re.search(r'cover all (\d+) tuples', text)
    ok = text.startswith('VERDICT CLEAN') and 'exit=0' in text
    return ok, int(m.group(1)), int(t.group(1))


def check_frontier(e):
    verdicts = read_digests(DATA / 'VERDICTS.sha256')
    for name in ('verdict-C5T-n460.txt', 'verdict-C5T-n319.txt'):
        e.check('verdict_digest:' + name,
                verdicts[name] == sha256(DATA / name), name)
    ok, nmax, tuples = read_verdict('verdict-C5T-n460.txt')
    ok1, nmax1, tuples1 = read_verdict('verdict-C5T-n319.txt')
    e.check('verdict_clean', ok and ok1, 'both verdicts CLEAN with exit 0')

    recorded = json.loads((DATA / 'recorded-runs.json').read_text())
    run, first = recorded['run_n460'], recorded['run_n319']
    e.check('counters_digest', run['counters_sha256'] == sha256(COUNTERS),
            COUNTERS.name)
    e.check('recorded_ranges', (run['nmax'], first['nmax']) == (nmax, nmax1),
            'the verdicts cover the recorded ranges of n')
    e.check('logs_list_digest',
            sha256(DATA / 'logs-n460.sha256') == run['log_list_sha256'],
            'digest list equals the recorded one')

    rect_v1 = first['rectangular_leaves']
    e.check('v1_tuples_record',
            first['tuples'] == tuples1 == family_tuples(nmax1),
            'tuple count of the earlier run')
    e.check('v1_logs_list_digest',
            sha256(DATA / 'logs-n319.sha256') == V1_LOG_LIST,
            'digest list of the earlier run, names without folders')
    logs_v1 = (DATA / 'logs-n319.sha256').read_text().splitlines()
    e.check('v1_logs_record', len(logs_v1) == first['logs']
            and len(logs_v1) == 5 * nmax1,
            'one log per family and n in the earlier run')

    logs = [ln.split() for ln in
            (DATA / 'logs-n460.sha256').read_text().splitlines()]
    e.check('logs_recorded_count',
            len(logs) == run['logs'],
            'log count equals the recorded one')
    fams = {('I', '5'), ('H1', '5'), ('H2', '5'), ('H1', '3'), ('H2', '3')}
    seen = set()
    for digest, name in logs:
        lm = re.match(r'tmpl-(I|H1|H2)-k([35])-n(\d{3})\.[a-z]+$', name)
        e.check('log_entry', lm is not None
                and re.fullmatch('[0-9a-f]{64}', digest) is not None, name)
        seen.add((lm.group(1), lm.group(2), int(lm.group(3))))
    e.check('logs_cover', seen == {(f, k, n) for f, k in fams
                                   for n in range(1, nmax + 1)},
            'one log per family and n')
    e.check('logs_count', len(logs) == len(fams) * nmax, 'families x n')

    counters = {}
    for line in COUNTERS.read_text().splitlines():
        name, _, n_runs, rest = line.split(' ', 3)
        counters[name] = (int(n_runs), ast.literal_eval(rest))
    fam_names = sorted(n for n in counters if n != 'total')
    e.check('counters_families', len(fam_names) == len(fams), str(fam_names))
    rect = sum(counters[n][1]['rectsol'] for n in fam_names)
    other = sum(counters[n][1]['solutions'] for n in counters)
    e.check('counters_total', rect == counters['total'][1]['rectsol'],
            'family leaf counts add up to the total')
    # The total line prints 0 in this field, which is not a maximum.
    e.check('counters_maxnodes',
            max(counters[n][1]['maxnodes_max'] for n in fam_names) == 1,
            'largest node count of one tuple over the five families')
    e.check('counters_runs', counters['total'][0] == len(logs),
            'one search per log')
    e.check('counters_no_solution', other == 0,
            'no non-rectangular solution in the counters')

    formula = family_tuples(nmax)
    e.check('tuples_formula', formula == tuples,
            'family_tuples(N) equals the verdict tuple count')

    c21 = recorded['enumeration_n21']
    e.emit('n_frontier', nmax, note='Largest n of the run of record')
    e.emit('n_frontier_v1', nmax1, note='Largest n of the earlier run')
    e.emit('n_logs_v1', len(logs_v1), note='Log files of the earlier run')
    e.emit('n_rect_v1', rect_v1,
           note='Rectangular leaves of the earlier run, from its record')
    e.emit('n_logs', len(logs), note='Log files of the run of record')
    e.emit('n_families', len(fams), note='Search families per n')
    e.emit('n_tuples', formula, note='Tuples of the five families, n <= N')
    e.emit('n_rect', rect, note='Rectangular leaves reported by the counters')
    e.emit('other_tilings', other, note='Non-rectangular solutions reported')
    e.emit('c5_21_nmax', c21['nmax'], note='Cell bound of C5(21)')
    e.emit('c5_21_polyominoes', c21['free_polyominoes'],
           note='Free polyominoes enumerated by C5(21)')


def main() -> None:
    e = Emitter()
    check_box(e)
    check_remark(e)
    check_small(e)
    check_marks(e)
    check_frontier(e)
    e.save()


if __name__ == '__main__':
    main()
