# Congruent Numbers in Classes 5 (mod 8) and 6 (mod 16) on (20,000,000, 25,000,000): Kernel Triangle Certification and Algebraic Foundations

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/congruent-numbers-classes-5-6
- **Repository:** https://github.com/mathdiscoveries/congruent-numbers-classes-5-6
- **License:** Apache-2.0

## Scope

This package proves **1 of 2 main results** and **8 of 14 companion-paper claims** fully in the pure Lean 4 kernel, plus the real-arithmetic error-budget and rounding-propagation algebra of **Lemmas 14 and 15** (`26` compared theorems proved in `Solution.lean` and the audited library — `24` unconditional, including the main certificate `small_set_certified`, and `2` conditional on explicit analytic interfaces — with zero `sorry`, zero `native_decide`, and standard axioms only; `Challenge.lean` holds the intentional specification `sorry` placeholders for the target signatures proved in `Solution.lean`):

- Unconditional pure-kernel certification of every integer in the explicit `1,406`-element list `smallList` (`small_set_certified`, `smallList_length`, `smallList_sorted`, `smallList_nodup`; identifying `smallList` as exhausting the external C run's small-slope subset `S ⊂ T` is external to Lean) and direct pure-kernel Pratt/triangle certification (independent of the external numerical slope computation) of eight explicit record witnesses (`t9a_record_witnesses_certified`).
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
- **Noam D. Elkies**, *"Curves Dy^2 = x^3 - x of odd analytic rank"* (`doi:10.1007/3-540-45455-1_20`, `arXiv:math/0208056`) — Prior computational verification for |D| < 10^6 in classes 5, 6, 7 (mod 8) and global root-number sign -1 for squarefree n = 5, 6, 7 (mod 8).
- **Mark Watkins**, *"On elliptic curves and random matrix theory"* (`doi:10.5802/jtnb.653`) — Section 3.3 (with T. A. Fisher) extends positive-rank certification to 10^9 for ordinary Heegner classes 7 (mod 8) and 14 (mod 16), leaving classes 5 (mod 8) and 6 (mod 16) above 10^6.
- **J. E. Cremona**, *"Algorithms for Modular Elliptic Curves"* (`https://johncremona.github.io/book/`) — 2nd ed., Cambridge University Press (1997); Chapter 2 eq. (2.8.6) and Proposition 2.13.1 supply the rapidly convergent L'(f, 1) series outside Lean for the 758,517-curve analytic track.
- **Karl Rubin and Alice Silverberg**, *"Point counting on reductions of CM elliptic curves"* (`doi:10.1016/j.jnt.2009.01.020`, `arXiv:0706.3711v4`) — Definition 2.3 and Theorem 5.6 supply the CM point-counting formula a_p(E_1) outside Lean for the analytic track.
- **B. J. Birch and N. M. Stephens**, *"The parity of the rank of the Mordell-Weil group"* (`https://zbmath.org/0146.42401`, Topology 5 (1966), 295–299) — Global root-number formula w(E_n) = -1 for squarefree n = 5, 6, 7 (mod 8), cited via Elkies (2002) for the external `RootNumberVanishing` interface (original 1966 text not directly accessed).
- **Henri Darmon, Fred Diamond, and Richard Taylor**, *"Fermat's Last Theorem"* (`doi:10.4310/CDM.1995.v1995.n1.a1`) — Atkin–Lehner Theorem 1.22, Theorem 3.1, and Propositions 1.53, 1.56, 3.20 supply the newform correspondence outside Lean for Proposition 11.
- **Kurt Heegner**, *"Diophantische Analysis und Modulfunktionen"* (`doi:10.1007/BF01174749`, Math. Z. 56 (1952), 227–253) — Introduces the modular-function method for congruent numbers (read in full via GDZ scan).
- **Paul Monsky**, *"Mock Heegner points and congruent numbers"* (`doi:10.1007/BF02570859`, Math. Z. 204 (1990), 45–67) — First published proof for primes p = 5 (mod 8) and unified proof for 1- and 2-odd-prime families (read in full via GDZ scan).
- **Ye Tian**, *"Congruent numbers and Heegner points"* (`doi:10.4310/CJM.2014.v2.n1.a4`, Camb. J. Math. 2 (2014), 117–161; `arXiv:1210.8231`) — Proves infinitely many squarefree congruent numbers with k+1 odd prime divisors in each class 5, 6, 7 (mod 8) (read in full).
- **Ye Tian, Xinyi Yuan, and Shou-Wu Zhang**, *"Genus periods, genus points and congruent number problem"* (`doi:10.4310/AJM.2017.v21.n4.a5`, Asian J. Math. 21 (2017), 721–774; `arXiv:1411.4728`) — Genus-period parity criteria proving rank 1 and congruence for infinite families in classes 5, 6, 7 (mod 8) (read in full).
- **Priyavrat Deshpande, Aditya Karnataki, and Pratiksha Shingavekar**, *"Unveiling arithmetic statistics of congruent number elliptic curves via data science and machine learning"* (`arXiv:2509.03129`, 2025) — Compiles unconditional 2-Selmer ranks for D < 3·10^6 and conditional Mordell–Weil ranks above 10^6 (read in full).
- **Alexander Smith**, *"The congruent numbers have positive natural density"* (`arXiv:1603.08479`, 2016) — Proves positive natural density (at least 55.9%) of congruent numbers in classes 5, 6, 7 (mod 8); abstract and introduction reviewed during literature search.
- **Heng Chen, Rong Ma, and Tuoping Du**, *"An exact way to verify whether n is a congruent number using Heegner points"* (`arXiv:2411.14188`, 2024) — Heegner-point verification method for single values of n; abstract and theorem statements reviewed during literature search (not cited as a range result).
- **Nicholas F. Rogers**, *"Rank computations for the congruent number elliptic curves"* (`doi:10.1080/10586458.2000.10504662`, Experiment. Math. 9 (2000), 591–594) — Neighbouring computational study of high-rank congruent number curves noted in literature search (bibliographic metadata verified).
- **Joel Canary**, *"Congruent numbers up to 10^6, certified in Lean"* (`https://github.com/joelcanary/congruent-numbers-certified`) — Independent Lean 4 formalization certifying 553,177 congruent numbers $n \le 10^6$ from LMFDB/Rathbun data with a 2-adic torsion descent and bridge to `formal-conjectures` (read in full).
- **Google DeepMind**, *`formal-conjectures` (`FormalConjectures/Wikipedia/CongruentNumber.lean`)* (`https://github.com/google-deepmind/formal-conjectures`) — Independent Lean 4 specification stating Tunnell's criterion, proving 5, 6, 7, and 157 congruent, and leaving `not_congruentNumber_1` open with `sorry` (read in full).
- **Leonardo de Moura and Sebastian Ullrich**, *"The Lean 4 theorem prover and programming language"* (`doi:10.1007/978-3-030-79876-5_37`, CADE 28, LNCS 12699, Springer 2021, 625–635) — Lean 4 theorem prover and trusted kernel verifying the 170 declarations (26 compared theorems) of `CongruentNumbers` (read in full).
- **The mathlib Community**, *"The Lean mathematical library"* (`doi:10.1145/3372885.3373824`, CPP 2020, ACM 2020, 367–381; `arXiv:1910.09336`) — Mathlib mathematical library used by `CongruentNumbers` (read in full).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Local Lean 4 kernel checks (`lake build`, `CongruentNumbers/Verify.lean`, and local specification comparisons recorded in `CongruentNumbers/receipt.json`) have been run; independent Palomar Comparator verification of `Solution.lean` against `Challenge.lean` and automated editorial review take place in the Palomar submission pipeline after submission.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
