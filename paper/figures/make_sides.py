#!/usr/bin/env python3
"""Case (I) on the sides: schematic of the two patterns N and O of Section 5 (not actual tilings)."""
import os

from common import HERE, NAVY, DNAVY, GOLD, AMBER, MUTED, RED, RULE, CORNER, param, write_receipt
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle

plt.rcParams['font.family'] = 'DejaVu Sans'
fig, axes = plt.subplots(1, 2, figsize=(3.35, 1.75), dpi=300)


def draw(ax, title, t5):
    ax.set_xlim(0, 100)
    ax.set_ylim(0, 88)
    ax.axis('off')
    ax.add_patch(Rectangle((8, 14), 84, 56, fc='white', ec=DNAVY, lw=1.0))
    spots = [(8, 14, 26, 22, '1'), (66, 14, 26, 22, '2'), (66, 48, 26, 22, '3'), (8, 48, 26, 22, '4')]
    for k, (x, y, w, h, lab) in enumerate(spots):
        ax.add_patch(Rectangle((x, y), w, h, fc=CORNER[k], ec='white', lw=0.6))
        ax.text(x + w / 2, y + h / 2, lab, color='white', ha='center', va='center', fontsize=8,
                fontweight='bold')
    x, y, w, h = t5
    ax.add_patch(Rectangle((x, y), w, h, fc=GOLD, ec='white', lw=0.6))
    ax.text(x + w / 2, y + h / 2, '5', color='white', ha='center', va='center', fontsize=8,
            fontweight='bold')
    ax.text(50, 80, title, ha='center', va='center', fontsize=8, color=DNAVY, fontweight='bold')


RECT = (8, 14, 84, 56)  # the rectangle R in panel coordinates
T5 = {'N': (40, 33, 20, 20), 'O': (38, 14, 24, 22)}


def sides_met(t5):
    x, y, w, h = t5
    X, Y, W, H = RECT
    return [s for s, hit in [('bottom', y == Y), ('top', y + h == Y + H), ('left', x == X), ('right', x + w == X + W)] if hit]


assert sides_met(T5['N']) == [] and sides_met(T5['O']) == ['bottom']
draw(axes[0], 'no side', T5['N'])
draw(axes[1], 'exactly one side', T5['O'])
axes[0].text(50, 6, 'pattern N: tile 5 inside', ha='center', va='center', fontsize=8, color=DNAVY)
axes[1].text(50, 6, 'pattern O: bottom side only', ha='center', va='center', fontsize=8, color=DNAVY)
fig.subplots_adjust(left=0.01, right=0.99, top=0.99, bottom=0.01, wspace=0.05)
out = os.path.join(HERE, 'case_one_sides.png')
fig.savefig(out, dpi=300, facecolor='white')
write_receipt(fig, 'case_one_sides', 'make_sides.py', scale='drawn 3.35 in wide; supplementary drawing omitted from both current editions',
              schematic='not a tiling; positions in panel units', rectangle=RECT, tile5=T5,
              sides_met={k: sides_met(v) for k, v in T5.items()})
print('WROTE', os.path.basename(out))
