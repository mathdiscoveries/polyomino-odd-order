#!/usr/bin/env python3
"""Figures of Section 5 (case (I) does not occur), in the paper's style.

Colours and fonts are those of the paper's figures/common.py (Draft 1). Every
picture shows a configuration that the proof rules out, drawn on a small grid;
the numbers are examples, not data. Two figures: case_one_marks.png (marks and
runs, with the strip below) and case_one_frames.png (the box frames, with the
pinwheel). Each writes a receipt <name>.out (JSON): size, resolution, the cells
and boxes drawn, and the geometric checks the drawing passes.
Run: python make_case_one.py [-o DIR].
"""
# Standard Library
import argparse
import json
import os

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import Rectangle  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
NAVY, DNAVY = '#1B4F72', '#163A54'
GOLD, AMBER = '#D49B1A', '#FDF6E7'
RED, MUTED, RULE, TINT = '#A62626', '#4A5568', '#A6BCCB', '#EDF3F7'
CORNER = ['#1B4F72', '#2E86AB', '#8AB8D7', '#5B8DB0']
plt.rcParams['font.family'] = 'DejaVu Sans'


def init_ax(ax, a, b, pad=1.4):
    ax.set_xlim(-pad, a + pad)
    ax.set_ylim(-pad, b + pad)
    ax.set_aspect('equal')
    ax.axis('off')
    return ax


def grid(ax, a, b, edge=DNAVY):
    for x in range(a + 1):
        ax.plot([x, x], [0, b], color=RULE, lw=0.3, zorder=0)
    for y in range(b + 1):
        ax.plot([0, a], [y, y], color=RULE, lw=0.3, zorder=0)
    ax.add_patch(Rectangle((0, 0), a, b, fc='none', ec=edge, lw=1.2, zorder=5))


def cells(ax, pts, color, alpha=1.0, z=2):
    ax.drawn = getattr(ax, 'drawn', []) + [[int(x), int(y)] for x, y in pts]
    for x, y in pts:
        ax.add_patch(Rectangle((x, y), 1, 1, fc=color, ec='white', lw=0.5,
                               alpha=alpha, zorder=z))


def box(ax, x, y, w, h, color, lw=1.4, ls='-', z=4):
    ax.add_patch(Rectangle((x, y), w, h, fc='none', ec=color, lw=lw, ls=ls,
                           zorder=z))


def label(ax, x, y, s, color=DNAVY, size=7, **kw):
    kw.setdefault('ha', 'center')
    kw.setdefault('va', 'center')
    ax.text(x, y, s, color=color, fontsize=size, zorder=8, **kw)


def run(ax, x0, y0, x1, y1, color, s, dx=0, dy=0):
    """A run drawn as a thick segment along a side, with its length."""
    ax.plot([x0, x1], [y0, y1], color=color, lw=3.2, solid_capstyle='butt',
            zorder=6)
    label(ax, (x0 + x1) / 2 + dx, (y0 + y1) / 2 + dy, s, color=color,
          size=7)


# The example polyomino: p = 5, q = 3, corners E, A, B occupied, D not.
P = [(x, 0) for x in range(5)] + [(0, 1), (0, 2), (1, 2), (2, 1)]


def runs_of(P):
    """Box size and the runs of A (up the right side) and B (along the top) of P."""
    p = max(x for x, _ in P) + 1
    q = max(y for _, y in P) + 1
    S = set(P)
    alpha = next(y for y in range(q + 1) if (p - 1, y) not in S)
    beta = next(x for x in range(p + 1) if (x, q - 1) not in S)
    return p, q, alpha, beta


def draw_marks(axs, rec):
    p, q, alpha, beta = runs_of(P)
    S = set(P)
    corners = {'E': (0, 0), 'A': (p - 1, 0), 'B': (0, q - 1), 'D': (p - 1, q - 1)}
    occupied = sorted(k for k, c in corners.items() if c in S)
    assert occupied == ['A', 'B', 'E'], occupied
    assert all((x, 0) in S for x in range(p)), 'EA is full'
    rec['marks'] = dict(P=sorted(P), p=p, q=q, occupied_corners=occupied, EA_full=True,
                        alpha=alpha, beta=beta)
    ax = init_ax(axs[0], 5, 3, pad=1.6)
    grid(ax, 5, 3, edge=MUTED)
    cells(ax, P, NAVY)
    for (x, y, s) in [(-0.45, -0.45, 'E'), (5.45, -0.45, 'A'),
                      (-0.45, 3.45, 'B'), (5.45, 3.45, 'D')]:
        label(ax, x, y, s, size=8, fontweight='bold')
    ax.plot([4.2, 4.8], [2.2, 2.8], color=RED, lw=1.4, zorder=7)
    ax.plot([4.2, 4.8], [2.8, 2.2], color=RED, lw=1.4, zorder=7)
    run(ax, 0, -0.12, 5, -0.12, GOLD, 'EA full, p = 5', dy=-0.75)
    run(ax, -0.12, 0, -0.12, 3, GOLD, 'q = 3', dx=-0.85)
    run(ax, 0, 3.12, beta, 3.12, GOLD, '\u03b2 = %d' % beta, dy=0.55)
    run(ax, 5.12, 0, 5.12, alpha, GOLD, '\u03b1 = %d' % alpha, dx=0.75)
    ax.set_title('P in its box: occupied\ncorners E, A, B; D empty',
                 fontsize=7.6, color=DNAVY, fontweight='bold')

    def corner_tile(ax, pts, w, h, title, u, v):
        init_ax(ax, 6.5, 6.5, pad=0.9)
        for x in range(7):
            ax.plot([x, x], [0, 6.5], color=RULE, lw=0.3, zorder=0)
        for y in range(7):
            ax.plot([0, 6.5], [y, y], color=RULE, lw=0.3, zorder=0)
        ax.plot([0, 6.5], [0, 0], color=DNAVY, lw=1.6, zorder=6)
        ax.plot([0, 0], [0, 6.5], color=DNAVY, lw=1.6, zorder=6)
        cells(ax, pts, CORNER[0])
        box(ax, 0, 0, w, h, GOLD, lw=1.0, ls='--')
        run(ax, 0, -0.14, u[0], -0.14, GOLD, u[1], dy=-0.55)
        run(ax, -0.14, 0, -0.14, v[0], GOLD, v[1], dx=-0.55)
        ax.set_title(title, fontsize=7.6, color=DNAVY, fontweight='bold')

    tb = [(x, 2 - y) for x, y in P]
    corner_tile(axs[1], tb, 5, 3, 'Mark B, wide: u = \u03b2, v = q',
                (2, '\u03b2'), (3, 'q'))
    label(axs[1], 0.5, 0.5, 'B', color='white', size=7, fontweight='bold')
    te = [(y, x) for x, y in P]
    corner_tile(axs[2], te, 3, 5, 'Mark E, tall: u = q, v = p',
                (3, 'q'), (5, 'p'))
    label(axs[2], 0.5, 0.5, 'E', color='white', size=7, fontweight='bold')


def draw_strip(ax, rec):
    a, b, H = 10, 6, 3
    T = [(x, 0) for x in range(6)] + [(0, 1)] + [(x, 2) for x in range(4)]
    Tp = [(a - 1 - x, H - 1 - y) for x, y in T]
    assert not set(T) & set(Tp), 'T and its half turn are disjoint'
    assert all(0 <= x < a and 0 <= y < H for x, y in T + Tp), 'both lie in the strip'
    assert {x for x, y in T + Tp if y == 0} == set(range(a)), 'row 0 lies in T and T\''
    rec['strip'] = dict(a=a, b=b, H=H, T=sorted(T), T_half_turn=sorted(Tp), disjoint=True,
                        row0_in_T_and_Tprime=True)
    init_ax(ax, a + 7, b, pad=0.8)
    grid(ax, a, b)
    ax.add_patch(Rectangle((0, H), a, b - H, fc=TINT, ec='none', zorder=1))
    cells(ax, T, CORNER[0])
    cells(ax, Tp, CORNER[1])
    rest = [(x, 1) for x in range(1, a - 1)]
    cells(ax, rest, '#F2F2F2')
    ax.plot([-0.4, a + 0.4], [H, H], color=RED, lw=1.2, ls='--', zorder=7)
    label(ax, 2.5, 0.5, 'T', color='white', size=8, fontweight='bold')
    label(ax, a - 2.5, 2.5, "T'", color='white', size=8, fontweight='bold')
    label(ax, a / 2, (H + b) / 2, 'the other two corner tiles: rows \u2265 H',
          color=MUTED, size=7.5)
    ax.plot([a / 2], [H / 2], marker='o', ms=4, color=GOLD, zorder=9)
    label(ax, a / 2, H / 2 + 0.05, '', size=6)
    x0 = a + 0.8
    lines = ['Free side: T and T\' fill row 0.',
             "T' = half turn of T in the strip",
             '[0, a) \u00d7 [0, H) (centre: dot).',
             'So they fill row H \u2212 1 too,',
             'every other tile is below it or',
             'above it, and the cut (dashed)',
             'splits R into two rectangles: one',
             'is tiled by exactly 3 copies.',
             'Against Maltby (1994).']
    for i, s in enumerate(lines):
        ax.text(x0, b - 0.2 - 0.68 * i, s, fontsize=7, color=DNAVY, va='top',
                zorder=8)


def pinwheel_boxes(p, q):
    return [(0, 0, p, q), (p, 0, q, p), (q, p, p, q), (0, q, q, p)]


def draw_pinwheel(axs, rec):
    p, q = 7, 5
    s = p + q
    boxes = pinwheel_boxes(p, q)
    covered = [(x, y) for (bx, by, w, h) in boxes for x in range(bx, bx + w) for y in range(by, by + h)]
    centre = {(x, y) for x in range(q, p) for y in range(q, p)}
    assert len(covered) == len(set(covered)), 'the four boxes are disjoint'
    assert set(covered) | centre == {(x, y) for x in range(s) for y in range(s)}, 'they leave out the centre square'
    rec['pinwheel'] = dict(p=p, q=q, a=s, b=s, boxes=boxes, centre=[q, p], disjoint=True)
    ax = init_ax(axs[0], s, s, pad=1.0)
    grid(ax, s, s)
    for i, (x, y, w, h) in enumerate(pinwheel_boxes(p, q)):
        ax.add_patch(Rectangle((x, y), w, h, fc=CORNER[i], ec='white', lw=1.0,
                               alpha=0.85, zorder=2))
        label(ax, x + w / 2, y + h / 2, 'T%d' % (i + 1), color='white',
              size=8, fontweight='bold')
    cells(ax, [(x, y) for x in range(q, p) for y in range(q, p)], GOLD, z=3)
    label(ax, s / 2, s / 2, '5', color='white', size=8, fontweight='bold')
    ax.set_title('Boxes of the corner tiles (p > q, a = b = p + q);\n'
                 'the centre square [q, p)\u00b2 lies in T5',
                 fontsize=7.6, color=DNAVY, fontweight='bold')
    ax = init_ax(axs[1], s, s, pad=1.0)
    grid(ax, s, s)
    for i, (x, y, w, h) in enumerate(pinwheel_boxes(p, q)):
        box(ax, x, y, w, h, CORNER[i], lw=1.6)
    cells(ax, [(p - 1, y) for y in range(q)], CORNER[0], alpha=0.55)
    cells(ax, [(q, y) for y in range(p, s)], CORNER[2], alpha=0.75)
    x5, y5 = 2, 3
    box(ax, x5, y5, p, q, GOLD, lw=1.8, ls='--', z=6)
    cells(ax, [(p - 1, y5), (q, y5 + q - 1)], RED, z=7)
    label(ax, x5 + p / 2, y5 + q / 2, 'box(T5), p wide', color=GOLD, size=7,
          fontweight='bold')
    rec['pinwheel'].update(t5=[x5, y5, p, q], cells_drawn=sorted(axs[0].drawn),
                           cells_drawn_side_not_full=sorted(axs[1].drawn))
    ax.set_title('One long side not full: both long sides of\n'
                 'box(T5) meet a short side of T1 or T3',
                 fontsize=7.6, color=DNAVY, fontweight='bold')


def frame_panel(ax, s_a, s_b, boxes, title, t5=None):
    init_ax(ax, s_a, s_b, pad=0.6)
    grid(ax, s_a, s_b)
    for i, (x, y, w, h) in enumerate(boxes):
        box(ax, x, y, w, h, CORNER[i], lw=1.5)
    if t5:
        box(ax, *t5, GOLD, lw=1.6, ls='--', z=6)
    ax.set_title(title, fontsize=7.2, color=DNAVY, fontweight='bold')


def inside(boxes, a, b):
    return all(0 <= x and 0 <= y and x + w <= a and y + h <= b for x, y, w, h in boxes)


def draw_frames(axs, rec):
    frames = {}
    # |S| = 1: all marks equal, runs u, v alternate around R (section 3).
    ax = axs[0]
    s = 8
    init_ax(ax, s, s, pad=0.6)
    grid(ax, s, s)
    u, v = 5, 3
    run(ax, 0, 0, u, 0, CORNER[0], '')
    run(ax, s, 0, s - v, 0, CORNER[1], '')
    run(ax, s, 0, s, u, CORNER[1], '')
    run(ax, s, s, s, s - v, CORNER[2], '')
    run(ax, s, s, s - u, s, CORNER[2], '')
    run(ax, 0, s, v, s, CORNER[3], '')
    run(ax, 0, s, 0, s - u, CORNER[3], '')
    run(ax, 0, 0, 0, v, CORNER[0], '')
    for (x, y) in [(0.5, 0.5), (s - 0.5, 0.5), (s - 0.5, s - 0.5),
                   (0.5, s - 0.5)]:
        label(ax, x, y, 'm', size=7, fontweight='bold')
    label(ax, s / 2, s / 2, 'quarter turn\npermutes T1..T4', color=MUTED,
          size=6.4)
    ax.set_title('One mark (all equal):\nruns u = 5, v = 3 alternate',
                 fontsize=7.2, color=DNAVY, fontweight='bold')
    # |S| = 4, boxes are the quadrants (section 4.2).
    ax = axs[1]
    frames['four'] = dict(a=8, b=8, boxes=[(0, 0, 4, 4), (4, 0, 4, 4), (4, 4, 4, 4), (0, 4, 4, 4)])
    frame_panel(ax, 8, 8, [(0, 0, 4, 4), (4, 0, 4, 4), (4, 4, 4, 4),
                           (0, 4, 4, 4)], '|S| = 4, equal boxes:\n'
                'T5 crosses T1 inside Q1')
    cells(ax, [(0, 0), (3, 3)], CORNER[0], z=3)
    ax.plot([0.5, 1.2, 2.5, 3.5], [0.5, 2.2, 3.1, 3.5], color=CORNER[0],
            lw=1.4, ls='--', zorder=7)
    cells(ax, [(4, 1), (3, 1), (2, 1), (2, 2), (2, 3), (2, 4)], GOLD, z=3)
    ax.plot([2.5], [3.1], marker='x', ms=7, mew=2, color=RED, zorder=9)
    # |S| = 3, pattern N, p > q, marks (B, E, E, A) (section 5.2).
    ax = axs[2]
    p, q, d = 5, 3, 1
    a, b = p + q - d, p + q
    frames['three'] = dict(a=a, b=b, boxes=[(0, 0, p, q), (a - q, 0, q, p), (a - p, p, p, q), (0, q, q, p)],
                           t5=(1, 3, p, q))
    frame_panel(ax, a, b, [(0, 0, p, q), (a - q, 0, q, p), (a - p, p, p, q),
                           (0, q, q, p)], '|S| = 3, marks B, E, E, A:\n'
                'rows q\u22121 and p are blocked', t5=(1, 3, p, q))
    cells(ax, [(x, q - 1) for x in range(p)], CORNER[0], alpha=0.8, z=3)
    cells(ax, [(x, p) for x in range(q, a)], CORNER[2], alpha=0.9, z=3)
    # |S| = 2 adjacent, pattern N (section 6.2): L = 5, r = 2, M = 3.
    ax = axs[3]
    L, r, M = 5, 2, 3
    s = L + r
    frames['adjacent'] = dict(a=s, b=s, boxes=[(0, 0, L, M), (s - M, 0, M, L), (r, s - M, L, M), (0, r, M, L)],
                              t5=(1, 3, L, M))
    frame_panel(ax, s, s, [(0, 0, L, M), (s - M, 0, M, L), (r, s - M, L, M),
                           (0, r, M, L)], 'Two adjacent corners:\n'
                'F on four sides, T5 row y = 3', t5=(1, 3, L, M))
    for (x0, y0, x1, y1, c) in [(0, 0, L, 0, 0), (s, 0, s, L, 1),
                                (s, s, r, s, 2), (0, s, 0, r, 3)]:
        ax.plot([x0, x1], [y0, y1], color=CORNER[c], lw=3.2, zorder=7)
    cells(ax, [(L - 1, 0), (L - 1, 1)], CORNER[0], z=3)
    cells(ax, [(r, L), (r, L + 1)], CORNER[2], z=3)
    cells(ax, [(r - 1, r)], CORNER[3], z=3)
    cells(ax, [(L, L - 1)], CORNER[1], z=3)
    cells(ax, [(x, 3) for x in range(1, 6)], GOLD, alpha=0.8, z=3)
    # |S| = 2 opposite, pattern N (section 7.2): p = 5, q = 4, h = 4, v = 3.
    ax = axs[4]
    p, q, s = 5, 4, 7
    N = s - p
    frames['opposite'] = dict(a=s, b=s, boxes=[(0, 0, p, q), (s - q, 0, q, p), (s - p, s - q, p, q), (0, s - p, q, p)],
                              t5=(1, 1, p, q))
    frame_panel(ax, s, s, [(0, 0, p, q), (s - q, 0, q, p), (s - p, s - q, p, q),
                           (0, s - p, q, p)], 'Two opposite corners:\n'
                'lines c < s \u2212 p = 2 (shaded)', t5=(1, 1, p, q))
    band = set()
    for c in range(N):
        for t in range(s):
            band |= {(c, t), (s - 1 - c, t), (t, c), (t, s - 1 - c)}
    cells(ax, sorted(band), TINT, z=1)
    axs[5].axis('off')
    notes = ['Box frames of the configurations',
             'that the proof rules out.',
             'Corner boxes: T1 to T4 (blues);',
             'box(T5): dashed gold. Filled:',
             'corners, full sides, run ends; in',
             '|S| = 4 one example of a path.',
             'Red marks the clash.',
             'Below: |S| = 4, unequal boxes.',
             'Small examples, not data.']
    for i, s in enumerate(notes):
        axs[5].text(0.02, 0.94 - 0.11 * i, s, fontsize=7, color=DNAVY,
                    transform=axs[5].transAxes, va='top')
    for name, f in frames.items():
        assert inside(f['boxes'] + ([f['t5']] if 't5' in f else []), f['a'], f['b']), name
        corners = [(0, 0), (f['a'] - 1, 0), (f['a'] - 1, f['b'] - 1), (0, f['b'] - 1)]
        assert all(x <= cx < x + w and y <= cy < y + h for (x, y, w, h), (cx, cy) in zip(f['boxes'], corners)), name
        f['boxes_inside_R'] = True
        f['box_i_holds_corner_i'] = True
    for name, k in dict(four=1, three=2, adjacent=3, opposite=4).items():
        frames[name]['cells_drawn'] = sorted(axs[k].drawn)
    rec['frames'] = frames
    rec['one_mark'] = dict(a=8, b=8, runs=[u, v], note='sides only, no cells filled')


def save(fig, outdir, name, rec):
    out = os.path.join(outdir, name + '.png')
    fig.savefig(out)
    with open(out, 'rb') as fh:
        head = fh.read(24)  # PNG signature and IHDR: width and height at bytes 16 to 24
    pw, ph = int.from_bytes(head[16:20], 'big'), int.from_bytes(head[20:24], 'big')
    rec.update(figure=name + '.png', generator='make_case_one.py', pixels=[pw, ph], dpi=int(fig.dpi),
               printed_size_in=[round(pw / fig.dpi, 3), round(ph / fig.dpi, 3)],
               scale='drawn 6.51 in wide; supplementary drawing omitted from both current editions')
    with open(os.path.join(outdir, name + '.out'), 'w') as fh:
        json.dump(rec, fh, indent=1, sort_keys=True)
        fh.write('\n')
    plt.close(fig)
    return out


def fig_marks(outdir):
    """Marks and runs (three panels) with the strip below."""
    fig = plt.figure(figsize=(6.51, 4.45), dpi=300)
    top, bottom = fig.subfigures(2, 1, height_ratios=[2.05, 2.4])
    rec = {}
    axs = top.subplots(1, 3)
    draw_marks(axs, rec)
    top.subplots_adjust(left=0.02, right=0.98, top=0.82, bottom=0.02, wspace=0.12)
    ax = bottom.subplots()
    draw_strip(ax, rec)
    rec['marks']['cells_drawn'] = [sorted(x.drawn) for x in axs]
    rec['strip']['cells_drawn'] = sorted(ax.drawn)
    bottom.subplots_adjust(left=0.01, right=0.99, top=0.98, bottom=0.02)
    return save(fig, outdir, 'case_one_marks', rec)


def fig_frames(outdir):
    """The box frames (five panels and a legend) with the pinwheel below."""
    fig = plt.figure(figsize=(6.51, 7.45), dpi=300)
    top, bottom = fig.subfigures(2, 1, height_ratios=[4.5, 2.95])
    rec = {}
    axs = top.subplots(2, 3).ravel()
    draw_frames(axs, rec)
    top.subplots_adjust(left=0.01, right=0.99, top=0.93, bottom=0.01, wspace=0.1, hspace=0.25)
    axs2 = bottom.subplots(1, 2)
    draw_pinwheel(axs2, rec)
    bottom.subplots_adjust(left=0.01, right=0.99, top=0.86, bottom=0.01, wspace=0.08)
    return save(fig, outdir, 'case_one_frames', rec)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('-o', '--outdir', default=HERE,
                    help='folder for the PNG files (default: this folder)')
    args = ap.parse_args()
    for make in (fig_marks, fig_frames):
        print('WROTE', make(args.outdir))


if __name__ == '__main__':
    main()
