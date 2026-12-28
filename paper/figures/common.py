"""Shared colours and parameter reader for the figures.

Numbers come from ../numbers.json, which compute.py writes.
"""
import json
import os

import matplotlib
matplotlib.use('Agg')
from matplotlib.patches import Rectangle

HERE = os.path.dirname(os.path.abspath(__file__))
NAVY, DNAVY = '#1B4F72', '#163A54'
GOLD, AMBER = '#D49B1A', '#FDF6E7'
GREEN, GREENBG = '#1E6B45', '#EAF5EF'
RED, MUTED, RULE, TINT = '#A62626', '#4A5568', '#A6BCCB', '#EDF3F7'
CORNER = ['#1B4F72', '#2E86AB', '#8AB8D7', '#5B8DB0']


# Names used in the figure scripts and their keys in numbers.json.
NUMBER_KEYS = {'Nfrontier': 'n_frontier'}


def param(name):
    """Value of parameter `name` in ../numbers.json as a display string."""
    with open(os.path.join(HERE, '..', 'numbers.json')) as fh:
        values = json.load(fh)['values']
    return str(values[NUMBER_KEYS.get(name, name)]['raw'])


def corner_rect(ax, x, y, w, h, color, lw=0.6):
    ax.add_patch(Rectangle((x, y), w, h, fc=color, ec='white', lw=lw))


def write_receipt(fig, name, generator, **extra):
    """Write <name>.out (JSON) beside <name>.png: size, resolution, inputs and checks."""
    dpi = 300
    with open(os.path.join(HERE, name + '.png'), 'rb') as fh:
        head = fh.read(24)  # PNG signature and IHDR: width and height at bytes 16 to 24
    pw, ph = int.from_bytes(head[16:20], 'big'), int.from_bytes(head[20:24], 'big')
    rec = dict(figure=name + '.png', generator=generator, pixels=[pw, ph], dpi=dpi,
               printed_size_in=[round(pw / dpi, 3), round(ph / dpi, 3)], **extra)
    with open(os.path.join(HERE, name + '.out'), 'w') as fh:
        json.dump(rec, fh, indent=1, sort_keys=True)
        fh.write('\n')
