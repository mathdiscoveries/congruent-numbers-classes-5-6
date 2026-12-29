# Claims Outside the Lean 4 Kernel, with Their Barriers

Every one of the 26 compared theorems is proved in `Solution.lean` and the audited library (with all 170 declarations audited in `CongruentNumbers/Verify.lean`) in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only; `Challenge.lean` holds the intentional Palomar Comparator `sorry` placeholders against which Palomar Comparator checks `Solution.lean`; 24 compared theorems are unconditional, including `small_set_certified` and the real-arithmetic error-propagation theorems for Lemmas 14 and 15, and 2 are conditional on explicit analytic interface hypotheses).

In the companion paper, **1 of 2 main results** (`thm_exact`, `CongruentNumbers.small_set_certified`
for all 1,406 small-slope integers of `S`) and **8 of 14 total paper claims** are fully verified
inside the pure Lean 4 kernel (plus Fermat's infinite descent for `n = 1, 2`, the mod-8 residue
sign condition `ε(n) = rootNumberSign n = -1` on `T`, and the soundness of `checkTriangleCert`).
In addition, the pure-kernel real-inequality error-budget and rounding-propagation algebra of
**Lemma 14 (`lem_eone`)** and **Lemma 15 (`lem_round`)** is formalized in
`CongruentNumbers/RoundingBounds.lean` (9 compared theorems). The remaining external portions of
the 6 paper claims outside full kernel coverage sit outside the Lean kernel for the concrete
reasons documented below.

## 1. Theorem 1 (`thm_main`, Main Result 1 of 2 — Analytic Track on `T \ S`)

- **Statement:** Under Hypothesis (H) on the recorded C run (1-ulp `libm` `log` and startup
  `Ein` Taylor table matching `grid-fma.tsv`), every integer `n ∈ T` (all 759,923 squarefree
  integers in `(20,000,000, 25,000,000)` with `n ≡ 5 (mod 8)` or `n ≡ 6 (mod 16)`) is congruent,
  and for each of the 758,517 integers `n ∈ T \ S`, `L'(E_n, 1) ≠ 0` and `E_n(ℚ)` contains a
  point of infinite order.
- **Outside-Lean classes:** `external_literature_not_in_mathlib` and `external_compute_scale`.
- **Irreducible barriers:**
  1. *External analytic number theory not in Mathlib v4.35.0:* modularity of elliptic curves over
     `ℚ` (Breuil–Conrad–Diamond–Taylor 2001 Theorem A; Darmon–Diamond–Taylor 2007 Atkin–Lehner
     Theorem 1.22, Theorem 3.1, Propositions 1.53, 1.56, 3.20), the Birch–Stephens (1966) global
     root-number formula for `E_n` (`w(E_n) = ε(n) = -1` for squarefree `n ≡ 5, 6, 7 (mod 8)`,
     cited via Elkies 2002; carried alongside the functional equation inside the
     `RootNumberVanishing` interface), Gross–Zagier (1986) Chapter I §7 Theorem (7.3) clause 1,
     Cremona (1997) eq. (2.8.6) and Proposition 2.13.1, and Rubin–Silverberg (2009) Theorem 5.6.
  2. *Run-scale floating-point computation and hardware/libm hypothesis:* evaluating the series
     for all 759,923 curves of `T` (758,517 nonzero curves in `T \ S`) up to
     `K_max = 464,225,545` terms required `9,825.7` wall-clock seconds on 32 CPU cores
     (at most `87.34` core-hours) in C binary64/x87 arithmetic under Hypothesis (H), far beyond
     pure Lean kernel evaluation.
- **What IS formalized in pure-kernel Lean 4:** All 1,406 small-slope numbers of `S`
  (`small_set_certified`, unconditionally), the finite-set partition assembly theorem
  (`t9a_finset_congruent_of_partition`), the `InT9aClass` analytic-slope bridge
  (`t9a_congruent_of_inT9aClass_slope`), the `|L'_approx| > 4 B` error-margin soundness test
  (`lprime_flag_threshold_sound`), the mod-8 residue sign condition `ε(n) = -1` on `T` (`n ≡ 5`
  or `6 mod 8`, `rootNumberSign_eq_neg_one_of_inT9aClass`), the elliptic-curve equivalence
  (`congruent_iff_elliptic_point`), and the real-arithmetic error-budget and rounding-propagation
  algebra of Lemmas 14 and 15 (`CongruentNumbers/RoundingBounds.lean`).

## 2. Proposition 11 (`prop_chain`, Modularity and Gross–Zagier Chain)

- **Outside-Lean class:** `external_literature_not_in_mathlib`.
- **Irreducible barrier:** Invokes Breuil–Conrad–Diamond–Taylor (2001) Theorem A,
  Darmon–Diamond–Taylor (2007) Theorem 1.22 / Theorem 3.1 / Propositions 1.53, 1.56, 3.20, the
  Birch–Stephens (1966) root-number formula for `E_n` (`w(E_n) = ε(n) = -1` for squarefree
  `n ≡ 5, 6, 7 (mod 8)`, not in Mathlib v4.35.0; carried alongside the functional equation by the
  `RootNumberVanishing` interface), global root-number vanishing (`w(E_n) = -1 ⇒ L(E_n, 1) = 0`),
  and Gross–Zagier (1986) Chapter I §7 Theorem (7.3) clause 1, none of which exist in Mathlib
  v4.35.0. In Lean, `two_torsion_classification` characterizes affine `y = 0` points on `E_n` as
  `x ∈ {0, n, -n}` (without defining a group law or point order), and
  `congruent_iff_elliptic_point` proves the final algebraic step `y ≠ 0 ⇒ congruent`
  unconditionally; deducing a rational point with `y ≠ 0` from `L'(E_n, 1) ≠ 0` is carried by the
  `GZKHypothesis` interface.

## 3. Proposition 12 (`prop_series`, Rapidly Convergent Series for `L'(E_n, 1)`)

- **Outside-Lean class:** `external_literature_not_in_mathlib`.
- **Irreducible barrier:** Invokes modularity of `E_n` (`prop_chain`), Cremona (1997) eq. (2.8.6)
  and Proposition 2.13.1 (rapidly convergent `L'(f, 1)` series from the modular functional
  equation), and Rubin–Silverberg (2009) Theorem 5.6 (CM point counting for `E_1`), none of which
  are formalized in Mathlib v4.35.0. Spot-checked against PARI `ellan` across 1,180,000
  coefficients and PARI `lfun` across all 126 squarefree `n ≤ 400` in classes
  `5, 6, 7 (mod 8)` (companion verification scripts archived at `https://mathdiscoveries.org/results/congruent-numbers-classes-5-6`).

## 4. Lemma 14 (`lem_eone`, Exponential-Integral Evaluation Bound — Partial Lean Propagation + External Machine/Grid Barrier + Real-Analysis Inputs)

- **Partial pure-kernel Lean 4 formalization (`CongruentNumbers/RoundingBounds.lean`):**
  The real-inequality 7-component error-budget propagation step is proved unconditionally in
  pure-kernel Lean 4 and exposed in `Challenge.lean` / `comparator.json`:
  - `higham_prod_error_bound` (Higham's `j`-rounding product bound `|∏ (1 + δ_i) - 1| ≤ γ_j(u)`),
  - `horner4_rounding_bound` (degree-4 Horner 8-rounding bound `γ_8(u) ∑ |t_j| |d|^j`),
  - `lem_eone_propagation_under_48` (exact telescoping propagation of all 7 components used on the
    `x_hat < 48` branch — the Lean statement is more general and carries no explicit `x_hat < 48`
    hypothesis — combining 5-rounding argument error, weighted grid-table error, Taylor remainder
    `D^5 / (5 * 5!)`, Horner rounding, logarithm/addition rounding, `dx` rounding `2^{-61}`, and
    logarithm-split error into `e1SevenPartBudget`),
  - `lem_eone_tail_arg_bound` (5-rounding truncation-branch bound `48 ≤ x_hat ⇒ 48 (1 - 6 u) ≤ x_ex`
    and `47.99 < x_ex`), and
  - `lem_eone_budget_le_eps` (exact verification that the `grid-fma.tsv` bounds
    `b_table ≤ 1.076e-15`, `S_horner ≤ 4.4485`, `b_tail ≤ 3e-23` yield
    `e1SevenPartBudget ≤ 1.794e-14 ≤ 4e-14 = e1Eps`).
- **Remaining outside-Lean class:** `external_compute_scale`.
- **Irreducible external machine/binary/grid barrier:** Connecting the compiled C binary `cn_l1`
  and its actual runtime operations to the local floating-point hypotheses requires ELF disassembly
  (companion verification archive at `https://mathdiscoveries.org/results/congruent-numbers-classes-5-6`), the empirical/machine assumption Hypothesis (H)(a) that C `libm` `log` returns
  within 1 ulp on the run host, Hypothesis (H)(b) that the startup `Ein` table matches the
  6,145-node file `grid-fma.tsv`, and 80-digit reference table auditing across all `6,145 × 5`
  entries (companion verification archive).
- **Unformalized elementary real-analysis inputs (non-main hardening debt, alongside `lem_tail` in §6):**
  `lem_eone_propagation_under_48` takes abstract real scalars satisfying 19 explicit inequalities;
  discharging those analytic hypotheses for the true exponential integral `E_1` and entire
  exponential integral `Ein` uses five elementary real-analysis facts proved in writing in the
  companion paper rather than in Lean:
  - (a) `E_1(x) = Ein(x) - γ - log x` (instantiating `hE1_def` with Euler's constant `γ`);
  - (b) the degree-4 Taylor remainder bound `|∑_{j=0}^4 c_j dx^j - Ein(x_g + dx)| ≤ |dx|^5 / (5 · 5!)`
    from `c_tay` being the exact Taylor coefficients and `|Ein^{(5)}| ≤ 1/5` (instantiating `htaylor`);
  - (c) the Lipschitz bound `|Ein'| ≤ 1` (instantiating `hEin_lip`);
  - (d) the mean-value bound `|E_1(x̂) - E_1(x)| ≤ |x̂ - x| / min(x, x̂)` from `|x E_1'(x)| = e^{-x} ≤ 1`
    (instantiating `hE1_lip`); and
  - (e) the truncation-branch tail bound `E_1(x) ≤ 3 · 10^{-23}` for `x > 47.99` (instantiating
    `b_tail`, since `e^{-47.99} / 47.99 ≈ 2.9996 · 10^{-23}`).
  These five elementary real-analysis facts are not irreducible external barriers; they are open
  non-main Mathlib real-analysis hardening debt alongside `lem_tail` (§6).

## 5. Lemma 15 (`lem_round`, Summation and Rounding Bound — Partial Lean Propagation + External Binary/Run-Scale Barrier + Real-Analysis Inputs)

- **Partial pure-kernel Lean 4 formalization (`CongruentNumbers/RoundingBounds.lean`):**
  The real-arithmetic summation and rounding propagation algebra is proved unconditionally in
  pure-kernel Lean 4 and exposed in `Challenge.lean` / `comparator.json`:
  - `higham_prod_error_bound` (3-rounding per-term multiplier `|θ_k| ≤ γ_3(u)`),
  - `higham_seq_sum_error_bound` (sequential left-to-right summation absolute error
    `|s (n + 1) - ∑ x_i| ≤ γ_n(u) ∑ |x_i|`),
  - `two_level_block_sum_error_bound` (exact two-level block-summation absolute error
    `|S - ∑ E_blk| ≤ (γ_out (1 + γ_in) + γ_in) ∑ M_blk`, supplying together with
    `higham_seq_sum_error_bound` for inner `γ_{1023}` and outer `γ_{β+1}` the block-summation
    hypothesis `hS : |S - ∑ t_k| ≤ ρ ∑ |t_k|`),
  - `lem_round_propagation` (per-term magnitude and deviation bounds, two-level block-sum
    error `hS`, separated binary64 cast `|d - 2 S| ≤ u |d|` and 17-digit formatting
    `|l1 - d| ≤ 10^{-16} |l1|`, assembled into `|l1 - 2 ∑_{k ∈ I} χ_k w_k E_k| ≤ R#`), and
  - `lem_round_of_e1_bound` (end-to-end specialization from `0 ≤ E_k ≤ E_max` giving
    `A* = E_max * W*` and 3 elementary per-term roundings).
- **Remaining outside-Lean class:** `external_compute_scale`.
- **Irreducible external binary/runtime barrier:** Confirming that the compiled x86-64 binary
  `cn_l1` executes SSE2 binary64 block summation (0 FMA) and x87 80-bit `long double` outer
  accumulation (companion verification archive), discharging Hypothesis (H) and the `lem_eone` binary/libm/grid
  bounds, and executing the C summation across all `759,923` curves (`9,825.7` s on 32 cores, at
  most `87.34` core-hours).
- **Unformalized elementary real-analysis inputs (non-main hardening debt, alongside `lem_tail` in §6):**
  Discharging (f) the uniform term bound `0 ≤ E_1(ck) ≤ E_max = μ + e^{-1}` (instantiating
  `A* = E_max * W*` in `lem_round_of_e1_bound`), the elementary exponential-integral inputs (a)–(e)
  of Lemma 14, and the elementary primary Gaussian-integer lattice-point weight bound
  `∑_{k ≤ K} |w_k| ≤ W*` (shared with `lem_tail` below).

## 6. Non-Main Hardening Debt: Analytic Tail Bound (`lem_tail`) and Exponential-Integral Analysis Inputs

- **Status:** Non-main helper lemmas (`in_main: false`, `in_abstract: false`), currently proved in
  writing in the companion manuscript and recomputed per row by the companion certificate scripts archived at `https://mathdiscoveries.org/results/congruent-numbers-classes-5-6`.
- **Honest assessment (NOT an irreducible external barrier):** `lem_tail` bounds
  `2 ∑_{k > K} (|a_k(E_1)| / k) E_1(ck) ≤ T(K)` by elementary primary Gaussian integer
  lattice-point counting (`M(t) ≤ π (√t + 2)^2 / 8`), `E_1(x) < e^{-x} / x`, and summation by
  parts (the same lattice-point bound also supplies `∑_{k ≤ K} |w_k| ≤ W*` in `lem_round`), while
  inputs (a)–(f) in §§4–5 supply the elementary analytic properties of `E_1` and `Ein` feeding
  `lem_eone_propagation_under_48` and `lem_round_of_e1_bound`. None of these has an external
  literature or compute-scale obstacle; all remain open non-main formalization debt for future
  Mathlib real-analysis / measure-theory hardening.
