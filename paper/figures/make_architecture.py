#!/usr/bin/env python3
"""Discovery and proof architecture: what was found, how, and how each part is supported."""
import os

from common import HERE, NAVY, DNAVY, GOLD, AMBER, GREEN, GREENBG, MUTED, RED, RULE, TINT, param, write_receipt
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch

plt.rcParams['font.family'] = 'DejaVu Sans'
N = param('Nfrontier')
fig, ax = plt.subplots(figsize=(7.0, 4.6), dpi=300)
ax.set_xlim(0, 140)
ax.set_ylim(0, 100)
ax.axis('off')


def box(x, y, w, h, title, lines, fc, ec, tc=DNAVY):
    ax.add_patch(FancyBboxPatch((x, y), w, h, boxstyle='round,pad=0.4,rounding_size=1.2',
                                fc=fc, ec=ec, lw=1.0))
    ax.text(x + w / 2, y + h - 4.5, title, ha='center', va='center', fontsize=8.4,
            fontweight='bold', color=tc)
    for i, ln in enumerate(lines):
        ax.text(x + w / 2, y + h - 10 - 5.4 * i, ln, ha='center', va='center', fontsize=8.0,
                color=DNAVY)


def arrow(x1, y1, x2, y2, col=NAVY):
    ax.annotate('', xy=(x2, y2), xytext=(x1, y1),
                arrowprops=dict(arrowstyle='-|>', lw=1.1, color=col, shrinkA=0, shrinkB=0))


# Row 1: how it was found and the shared structure
box(2, 78, 66, 20, 'Any 5-copy tiling, tile not a rectangle',
    ['crossing, corner, spine and block lemmas', 'one case split: shape (I) or (II)'], TINT, NAVY)
box(72, 78, 66, 20, 'Case (II): one tile holds two corners',
    ['(II.1): the three-copy theorem (in print)', '(II.2), (II.3): case analysis (Lean 4; outline)'], TINT, NAVY)
# Row 2
box(2, 46, 66, 26, 'Case (I): four corner tiles, one more',
    ['tiles meet sides in intervals, possibly empty', 'corner tiles meet only their two sides',
     'the left-over tile meets at most one side'], GREENBG, GREEN)
box(72, 46, 66, 26, 'Theorem 1: no 5-copy tiling',
    ['no rectangle is tiled by exactly five', 'congruent copies of a polyomino',
     'that is not a rectangle'], GREENBG, GREEN)
# Row 3
box(2, 14, 66, 26, 'Case (I) does not occur',
    ['occupied corners of the box of the tile', 'marks, runs; mirror, strip, symmetry',
     'one, two, three, four corners: excluded'], GREENBG, GREEN)
box(72, 14, 66, 26, 'Independent check: computed',
    ['search for the tile by placement tuples',
     'verdict: none found, 1 \u2264 n \u2264 %s cells' % N, 'not used by any proof'], AMBER, GOLD)

arrow(68.4, 89, 71.6, 89)
arrow(35, 77.5, 35, 72.5)
arrow(105, 77.5, 105, 72.5)
arrow(35, 45.6, 35, 40.4)
ax.plot([68.4, 70, 70, 80], [30, 30, 43, 43], color=NAVY, lw=1.1)
arrow(80, 43, 80, 45.6)
ax.plot([105, 105], [40.4, 45.6], color=GOLD, lw=1.1, ls='--')
ax.text(70, 7, 'Blue and green: all 66 of 66 claims proved in Lean 4; Sections 3 to 5 print outlines. No human referee.',
        ha='center', va='center', fontsize=8.0, color=MUTED)
ax.text(70, 2, 'Amber: independent search for 1 \u2264 n \u2264 %s cells (Theorem 8 also proved in Lean 4 for all n).' % N,
        ha='center', va='center', fontsize=8.0, color=MUTED)

out = os.path.join(HERE, 'discovery_architecture.png')
fig.savefig(out, dpi=300, facecolor='white', bbox_inches='tight', pad_inches=0.03)
write_receipt(fig, 'discovery_architecture', 'make_architecture.py', inputs={'numbers.json n_frontier': N},
              scale='saved with a tight bounding box; supplementary drawing omitted from both current editions',
              note='a diagram of the logical structure, no data')
print('WROTE', os.path.basename(out))
