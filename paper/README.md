# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact checks behind every computed number of the manuscript. | Sections 7, 9 | 1 s |
| `paper/figures/common.py` | Shared colours and parameter reader for the figures. | not named in the text | 1 s |
| `paper/figures/make_architecture.py` | Discovery and proof architecture: what was found, how, and how each part is supported. | not named in the text | 1 s |
| `paper/figures/make_case_one.py` | Figures of Section 5 (case (I) does not occur), in the paper's style. | not named in the text | 1 s |
| `paper/figures/make_hero.py` | Page-1 banner, drawn 6.51 in x 1.55 in at 300 DPI. | not named in the text | 1 s |
| `paper/figures/make_sides.py` | Case (I) on the sides: schematic of the two patterns N and O of Section 5 (not actual tilings). | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
The timed runs used Python 3.11.2.
The Python import scan found matplotlib.

A folder that the paper names is here inside `paper/`: `data/` is `paper/data/`.

The paper also names files that are not here. Not complete, or not here at all: `data/`.

These files belong to the edition 2026-12-29-v12 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `5fc37336c05307df0a37ee66ea72696726aea4f3aba6ad678f544230d020d12c`; of this copy: `2610e77ef1226a3ac0fbd1515fbdd66f1ddb7a541f842a319f43c95b16ae6e85`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
