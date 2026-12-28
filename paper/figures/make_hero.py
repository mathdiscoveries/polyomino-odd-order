#!/usr/bin/env python3
"""Page-1 banner, drawn 6.51 in x 1.55 in at 300 DPI."""
import os

from common import HERE, NAVY, DNAVY, GOLD, AMBER, MUTED, RED, RULE, CORNER, param, corner_rect, write_receipt
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle, FancyBboxPatch

plt.rcParams['font.family'] = 'DejaVu Sans'
N = param('Nfrontier')
fig = plt.figure(figsize=(6.51, 1.55), dpi=300)
W = [0.245, 0.245, 0.245, 0.225]
xs = [0.01, 0.263, 0.516, 0.769]


def panel(i, title):
    ax = fig.add_axes([xs[i], 0.01, W[i], 0.84])
    ax.set_xlim(0, 100)
    ax.set_ylim(0, 60)
    ax.axis('off')
    fig.text(xs[i] + W[i] / 2, 0.985, title, ha='center', va='top',
             fontsize=8.4, fontweight='bold', color=DNAVY)
    return ax


def schematic(ax, t5=(38, 22, 24, 18), hl=False, two=False, cross=False):
    x0, y0, w, h = 6, 12, 88, 46
    ax.add_patch(Rectangle((x0, y0), w, h, fc='white', ec=DNAVY, lw=1.0))
    if two:
        ax.add_patch(Rectangle((x0, y0 + h - 14), w, 14, fc='#E8A33C', ec='white', lw=0.6))
        ax.text(x0 + w / 2, y0 + h - 7, 'one tile, two corners', ha='center', va='center',
                fontsize=8, color='white', fontweight='bold')
        ax.plot([x0 + 3, x0 + w - 3], [y0 + 2, y0 + h - 17], color=RED, lw=2.2)
        ax.plot([x0 + 3, x0 + w - 3], [y0 + h - 17, y0 + 2], color=RED, lw=2.2)
        return
    for k, (cx, cy) in enumerate([(x0, y0), (x0 + w - 22, y0), (x0 + w - 22, y0 + h - 15), (x0, y0 + h - 15)]):
        corner_rect(ax, cx, cy, 22, 15, CORNER[k])
    ax.text(x0 + 11, y0 + 7.5, '1', color='white', ha='center', va='center', fontsize=8, fontweight='bold')
    ax.text(x0 + w - 11, y0 + 7.5, '2', color='white', ha='center', va='center', fontsize=8, fontweight='bold')
    ax.text(x0 + w - 11, y0 + h - 7.5, '3', color='white', ha='center', va='center', fontsize=8, fontweight='bold')
    ax.text(x0 + 11, y0 + h - 7.5, '4', color='white', ha='center', va='center', fontsize=8, fontweight='bold')
    ax.add_patch(Rectangle((t5[0], t5[1]), t5[2], t5[3], fc=GOLD, ec='white', lw=0.6))
    ax.text(t5[0] + t5[2] / 2, t5[1] + t5[3] / 2, '5', color='white', ha='center', va='center',
            fontsize=8, fontweight='bold')
    if cross:
        # A badge in the empty band between tiles 4 and 3, clear of every label.
        cx, cy, r = x0 + w / 2, y0 + h - 8, 5.5
        ax.plot([cx - r, cx + r], [cy - r, cy + r], color=RED, lw=2.2)
        ax.plot([cx - r, cx + r], [cy + r, cy - r], color=RED, lw=2.2)


ax = panel(0, 'Any 5-copy tiling')
schematic(ax)
ax.text(50, 3, 'by a non-rectangular tile', ha='center', va='bottom', fontsize=8, color=MUTED)

ax = panel(1, 'No corner pair')
schematic(ax, two=True)
ax.text(50, 3, 'excluded (Proposition 3)', ha='center', va='bottom', fontsize=8, color=DNAVY)

ax = panel(2, 'Four corner tiles')
schematic(ax, cross=True)
ax.text(50, 3, 'excluded (Theorem 2)', ha='center', va='bottom', fontsize=8, color=DNAVY)

ax = panel(3, 'Check: computed')
ax.add_patch(FancyBboxPatch((4, 23), 92, 32, boxstyle='round,pad=0.3', fc=AMBER, ec=GOLD, lw=1.0))
ax.text(50, 49, 'search verdict: none', ha='center', va='center', fontsize=8, color=DNAVY)
ax.text(50, 39.5, 'non-rectangular found', ha='center', va='center', fontsize=8, color=DNAVY)
ax.text(50, 29, r'$1 \leq n \leq %s$ cells' % N, ha='center', va='center', fontsize=8.2,
        color=DNAVY, fontweight='bold')
ax.plot([8, 92], [16, 16], color=RULE, lw=1.6)
for v, lab in [(8, '1'), (92, N)]:
    ax.plot([v, v], [13, 19], color=NAVY, lw=1.3)
    ax.text(v, 7.5, lab, ha='center', va='center', fontsize=8, color=NAVY)
ax.text(50, 7.5, 'cells n per tile', ha='center', va='center', fontsize=8, color=MUTED)

out = os.path.join(HERE, 'hero_graphic.png')
fig.savefig(out, dpi=300, facecolor='white')
write_receipt(fig, 'hero_graphic', 'make_hero.py', inputs={'numbers.json n_frontier': N},
              scale='drawn 6.51 in wide; the graphical abstract of page 1, set at 0.76 of the line width in the illustrated edition', note='schematic panels, no data')
print('WROTE', os.path.basename(out), fig.get_size_inches())
