# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/cert/binary.py` | Facts about the run's binary that the floating-point lemmas use. | Sections 3, 4, 7 | not run for this page |
| `paper/cert/coeffs.py` | The coefficient formula of the slope program, against PARI. | Sections 4, 7 | not run for this page |
| `paper/cert/sharp.py` | Outward bounds for the main proof: B# = T+ + R# for one row of the run. | Sections 3, 4 | not run for this page; used by `cert/table.py` |
| `paper/cert/signs.py` | PARI's root number and conductor of E_n for every target, again. | Sections 4, 7 | not run for this page |
| `paper/cert/slope_indep.py` | An independent computation of L'(E_n, 1) for a few n. | Sections 4, 7 | not run for this page |
| `paper/cert/slope_sample.py` | Rerun the slope program on a fixed sample of targets and compare. | Sections 4, 7 | not run for this page |
| `paper/cert/table.py` | Read the slope table of the range run and check it row by row. | Sections 3, 4 | not run for this page; used by `cert/slope_indep.py`, `cert/slope_sample.py` |
| `paper/cert/targets.py` | The target set of the paper and the two classical families inside it. | Sections 4, 7 | not run for this page; used by `cert/coeffs.py`, `cert/signs.py`, `cert/table.py`, `cert/triangles.py` |
| `paper/cert/triangles.py` | Check the rational right triangles for the numbers flagged small. | Sections 4, 7 | not run for this page |
| `paper/compute.py` | Hermetic exact verification and number emitter for congruent-numbers-classes-5-6 (Draft 3). | Sections 4, 7 | 14 s |
| `paper/inputs/sharp.py` | Outward bounds for the main proof: B# = T+ + R# for one row of the run. | Section 3 | used by `compute.py` |
| `paper/inputs/sieve.py` | Pure-Python exact segmented sieve for T(lo, hi) and classical families A, B. | not named in the text | used by `compute.py` |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |
| `paper/src/cn_e1_bound.py` | A bound on the error of one E_1 value in cn_l1.c (the constant E1_ABS). | Sections 3, 4, 7 | not run for this page |
| `paper/src/cn_l1.c` | cn_l1.c: the derivative at 1 of the L-function of the congruent number curve E_n: y^2 = x^3 - n^2 x, with a bound on its own error. | Sections 4, 7 | not run for this page; used by `cert/slope_sample.py` |

## What rests on a program

| Statement | Proof | Program |
| --- | --- | --- |
| Assume Hypothesis (H): on the machine of the recorded run, (a) every call to the C library function log returned a binary64 value within 1 unit in the last place of the exact natural logarithm of its argument, and (b) the startup table of Taylor coefficients of Ein constructed by cn_l1 is the deposited table cert/data/range3-grid/grid-fma.tsv. Then every integer n in T is congruent, and for each of the 758,517 integers n in T \ S outside the set S of thm_exact, L'(E_n, 1) != 0 and E_n(Q) contains a point of infinite order | by the program, not in Lean | `paper/cert/table.py`, not run for this page; `cert/table.out` is what it printed in an earlier run, `paper/cert/slope_sample.py`, not run for this page; no record of its output lies beside it, `paper/cert/slope_indep.py`, not run for this page; no record of its output lies beside it, `paper/cert/signs.py`, not run for this page; no record of its output lies beside it, `paper/cert/coeffs.py`, not run for this page; no record of its output lies beside it, `paper/src/cn_e1_bound.py`, not run for this page; no record of its output lies beside it |
| Let n >= 1 be squarefree with n = 5, 6, or 7 (mod 8). Then L'(E_n, 1) = 2 sum_{k >= 1} chi(k) a_k(E_1) / k * E_1(ck) | written proof, not in Lean | `paper/cert/coeffs.py`, not run for this page; no record of its output lies beside it, `paper/cert/slope_indep.py`, not run for this page; no record of its output lies beside it |
| For every K >= 1 and c > 0, 2 sum_{k > K} \|a_k(E_1)\| / k * E_1(ck) <= T(K) = (pi/4) e^{-cK} / (K sqrt K) * ((sqrt K + 2)^2 / c + (1 + 2/sqrt K) / c^2) | written proof, not in Lean | `paper/cert/table.py`, not run for this page; `cert/table.out` is what it printed in an earlier run |
| Assume Hypothesis (H). For every n in T of the recorded run and every summed index k, let v_k be the exact difference of the two doubles whose rounded difference cn_l1 takes as E_1(ck) (setting v_k = 0 for computed x = ck >= 48). Then \|v_k - E_1(ck)\| <= eps = 4 * 10^-14 relative to exact c | written proof, not in Lean | `paper/src/cn_e1_bound.py`, not run for this page; no record of its output lies beside it |
| Assume Hypothesis (H). For a number n of the recorded run with truncation point K, summed term count m, block count beta = floor(m/1024), printed value l1, and bounds lambda >= log K and mu >= log(1/c), \|l1 - 2 sum_{k <= K} (chi(k) a_k(E_1) / k) E_1(ck)\| <= R# | written proof, not in Lean | `paper/cert/table.py`, not run for this page; `cert/table.out` is what it printed in an earlier run, `paper/cert/binary.py`, not run for this page; no record of its output lies beside it |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
These records are from earlier runs that were not repeated for this page: `cert/table.out`, `inputs/slope_sample.out`.
The Python import scan found cypari, numpy, scipy.
The programs in C need a C compiler.

A folder that the paper names is here inside `paper/`: `cert/` is `paper/cert/`.

## Copies with changes

Programs of which more than a comment is changed:

- `cert/table.py`: a copy; it reads the run in `cert/data/range3`, where that lies here. SHA-256 of the original: `c80c62613a21ed1610a92683e61197c23a40719f747090c851256c77617a8886`; of this copy: `b52b1f7f45b34460d0dbf04f8126f112fca4330ab801cde15cabb1c95b08f6f4`.
- `cert/triangles.py`: a copy; the three files of triangles have other names. SHA-256 of the original: `72b3ef05213ea1733386f37210bfb832e2d080d197b7da712f5949d6cfa868cf`; of this copy: `41665c3152929b04f241e6639dfc96f3eaf02656668ea3aefa74f4257f28cd37`.

Read by `compute.py`:

- `inputs/triangles.out`: a copy; the three files of triangles have other names. SHA-256 of the original: `4f5682226f15221ba0394d833bac08f185b068d1983ac262e45ed24d147d871b`; of this copy: `be9993bf89d770fc38b6ef508d3a78c2fb5e83bd63669b304432122f13e6efc8`.

The three files of triangles in `inputs/triangles/` have plain names here, the same three that `cert/triangles.py` and `inputs/triangles.out` name; their contents are unchanged.

These files belong to the edition 2026-12-13-v7 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `inputs/lean/receipt.json`: the record as the Lean package here holds it, without notes on our own work. SHA-256 of the original: `5183570edca34447394a84b27bd28ba676bd637cdec08afadf07325e7c3b72c5`; of this copy: `d8b5d694a498c8ff80081dba4a70ed5674fa95079bab4d6225540513ba442e00`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `1ccd78a277cdaf1890ceaeced4b74b65eaa95936433ca738c6459b89472d4632`; of this copy: `a3954a664735dca2c0f578ecb4cc45bd092275058dd940a4c500708258617824`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
- `receipt.json`: the record as the Lean package here holds it, without notes on our own work. SHA-256 of the original: `e074ed1e4d16ed633c13a84c44faa65c654156241773c6a3221115a64541ebaa`; of this copy: `d8b5d694a498c8ff80081dba4a70ed5674fa95079bab4d6225540513ba442e00`.
