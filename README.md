# Congruent Numbers in Classes 5 (mod 8) and 6 (mod 16) on (20,000,000, 25,000,000): Kernel Triangle Certification and Algebraic Foundations

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/congruent-numbers-classes-5-6
- **Repository:** https://github.com/mathdiscoveries/congruent-numbers-classes-5-6
- **License:** Apache-2.0

## Scope

This package proves **1 of 2 main results** and **8 of 14 companion-paper claims** fully in the pure Lean 4 kernel, plus the real-arithmetic error-budget and rounding-propagation algebra of **Lemmas 14 and 15** (`26` compared theorems in `Challenge.lean` — `24` unconditional, including the main certificate `small_set_certified`, and `2` conditional on explicit analytic interfaces — zero `sorry`, zero `native_decide`, standard axioms only):

- Unconditional pure-kernel certification of all `1,406` small-slope integers of `S` (`small_set_certified`, `smallList_length`, `smallList_sorted`, `smallList_nodup`) and independent Pratt/triangle certification of eight explicit record witnesses (`t9a_record_witnesses_certified`).
- Classical algebraic foundations and Fermat descent (`congruent_iff_elliptic_point`, `congruent_iff_three_squares_ap`, `two_torsion_classification`, `isCongruent_mul_sq_iff`, `not_isCongruent_one`, `not_isCongruent_two`).
- Triangle certificate checker soundness (`checkTriangleCert_sound`, `checkTriangleCert_elliptic`), the mod-8 residue sign condition on `T` (`rootNumberSign_eq_neg_one_of_inT9aClass`), `|L'_approx| > 4 B` error-margin soundness (`lprime_flag_threshold_sound`), and finite-set partition assembly (`t9a_finset_congruent_of_partition`, `t9a_congruent_of_inT9aClass_slope`).
- Real-arithmetic error-budget and rounding propagation for Lemmas 14 and 15 (`higham_prod_error_bound`, `higham_seq_sum_error_bound`, `horner4_rounding_bound`, `lem_eone_propagation_under_48`, `lem_eone_tail_arg_bound`, `lem_eone_budget_le_eps`, `two_level_block_sum_error_bound`, `lem_round_propagation`, `lem_round_of_e1_bound`).

The complementary `758,517`-curve analytic slope track of Theorem 1 (`thm_main`, under Hypothesis (H)) relies on external literature not in Mathlib (modularity, Birch–Stephens, Gross–Zagier, Cremona, Rubin–Silverberg) and run-scale floating-point computation (`9,825.7` s on `32` cores, at most `87.34` core-hours) outside Lean; see `CongruentNumbers/BARRIERS.md`.

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **Christophe Breuil, Brian Conrad, Fred Diamond, and Richard Taylor**, *"On the modularity of elliptic curves over Q: wild 3-adic exercises"* (`doi:10.1090/S0894-0347-01-00370-8`) — Modularity of elliptic curves over Q (Theorem A), supplying the analytic modularity step outside Lean for the 758,517-curve analytic track of the companion paper.
- **Benedict H. Gross and Don B. Zagier**, *"Heegner points and derivatives of L-series"* (`doi:10.1007/BF01388809`) — Chapter I, Section 7, Theorem (7.3), clause 1, supplying the external Gross-Zagier interface parameterized as GZKHypothesis in t9a_finset_congruent_of_partition and t9a_congruent_of_inT9aClass_slope.
- **Noam D. Elkies**, *"Curves Dy^2 = x^3 - x of odd analytic rank"* (`doi:10.1007/3-540-45455-1_20`) — Prior computational verification for |D| < 10^6 in classes 5, 6, 7 (mod 8) and global root-number sign -1 for squarefree n = 5, 6, 7 (mod 8).
- **Mark Watkins**, *"On elliptic curves and random matrix theory"* (`doi:10.5802/jtnb.653`) — Section 3.3 (with T. A. Fisher) extends positive-rank certification to 10^9 for ordinary Heegner classes 7 (mod 8) and 14 (mod 16), leaving classes 5 (mod 8) and 6 (mod 16) above 10^6.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline.
