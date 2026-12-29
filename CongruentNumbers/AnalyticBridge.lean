/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import CongruentNumbers.CertChecker
public import Mathlib.Data.Finset.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic

/-!
# Root-Number / Conductor Rules, `|L'_approx| > 4 B` Soundness, and T9a Hybrid Coverage Bridge

Provides:
1. Defined numerical conductor formula (`conductor n`) and mod-8 residue-sign formula
   (`rootNumberSign n`), proving unconditionally that every `n ∈ InT9aClass` has
   `rootNumberSign n = -1`, `n % 8 ∈ {5, 6}`, and disjoint class-5 / class-6 formula values
   `32 n^2` vs `16 n^2` (identification of these formulas with the elliptic-curve conductor
   `N(E_n)` and Birch–Stephens root number `w(E_n)` applies externally to squarefree `n`).
2. Soundness of the numerical `L'(E_n, 1) ≠ 0` gap test over `ℝ`:
   - `lprime_ne_zero_of_gap`: `|L'_true - L'_approx| ≤ B_trunc + B_e1 + B_log` and
     `|L'_approx| > 4 * B_total` implies `L'_true ≠ 0 ∧ |L'_true| > 3 * B_total`.
   - `lprime_lower_bound_of_ratio` and `lprime_range3_gap` (for `range3`'s observed gap
     `|L'_approx| ≥ 19013 * B`, giving `|L'_true| ≥ 19012 * B > 0`).
3. Exact T9a range-partition arithmetic identities (`t9a_partition_counts`) matching `verify.out`.
4. Unified parameterized T9a congruent-number certification theorems:
   - `t9a_congruent_of_hybrid_cert` (single `n ≥ 1` via triangle cert OR analytic slope + GZK
     OR classical Theorems A/B),
   - `t9a_congruent_of_inT9aClass_slope` (combining `InT9aClass n` + root-number vanishing +
     `|L'_approx| > 4 B` + GZK),
   - `t9a_finset_congruent_of_partition` and `t9a_finset_congruent_of_hybrid_cover` (lifting
     to any finite set `S : Finset ℕ` such as T9a's 759,923 numbers partitioned into
     `S_nonzero ∪ S_small`).
-/

@[expose] public section

namespace CongruentNumbers

/-! ### Conductor and Birch–Stephens Root-Number Sign Rules -/

/-- Defined numerical conductor formula: `32 n^2` when `n` is odd, and `16 n^2` when `n` is even
(matches the elliptic-curve conductor `N(E_n)` of `E_n : y^2 = x^3 - n^2 x` externally for
squarefree `n`; the elliptic-curve conductor itself is not formalized in Lean). -/
def conductor (n : ℕ) : ℕ :=
  if n % 2 = 1 then 32 * n ^ 2 else 16 * n ^ 2

/-- Explicit mod-8 residue-sign function `rootNumberSign n ∈ {-1, 1}` matching the formula
of Birch–Stephens on squarefree `n` (`-1` precisely when `n ≡ 5, 6, 7 (mod 8)`, and `+1`
otherwise; identifying this residue-sign function with the analytic root number `w(E_n)` of
the elliptic curve `E_n` is external literature outside Lean, documented in `BARRIERS.md`). -/
def rootNumberSign (n : ℕ) : ℤ :=
  if n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 then -1 else 1

/-- Every `n ≡ 5 (mod 8)` is odd and therefore satisfies the odd-`n` conductor formula
`conductor n = 32 n^2` (without requiring squarefreeness in Lean; identification with the
elliptic-curve conductor `N(E_n)` is external and restricted to squarefree `n`). -/
theorem conductor_t9a_class5 {n : ℕ} (h : n % 8 = 5) : conductor n = 32 * n ^ 2 := by
  unfold conductor
  have hodd : n % 2 = 1 := by omega
  simp [hodd]

/-- Every `n ≡ 6 (mod 16)` is even and therefore satisfies the even-`n` conductor formula
`conductor n = 16 n^2` (without requiring squarefreeness in Lean; identification with the
elliptic-curve conductor `N(E_n)` is external and restricted to squarefree `n`). -/
theorem conductor_t9a_class6 {n : ℕ} (h : n % 16 = 6) : conductor n = 16 * n ^ 2 := by
  unfold conductor
  have heven : n % 2 ≠ 1 := by omega
  simp [heven]

/-- The two T9a residue classes `n ≡ 5 (mod 8)` and `n ≡ 6 (mod 16)` are disjoint. -/
theorem t9a_classes_disjoint (n : ℕ) : ¬ (n % 8 = 5 ∧ n % 16 = 6) := by
  omega

/-- Every `n ∈ InT9aClass` leaves remainder `5` or `6` modulo `8`. -/
theorem mod_eight_of_inT9aClass {n : ℕ} (h : InT9aClass n) : n % 8 = 5 ∨ n % 8 = 6 := by
  rcases h.2.2.2 with h5 | h6
  · exact Or.inl h5
  · exact Or.inr (by omega)

/-- Every `n ∈ InT9aClass` satisfies `rootNumberSign n = -1` for the explicitly defined mod-8
residue-sign function (its identification with the Birch–Stephens analytic root number `w(E_n)`
is external literature outside Lean, documented in `BARRIERS.md`). -/
theorem rootNumberSign_eq_neg_one_of_inT9aClass {n : ℕ} (h : InT9aClass n) :
    rootNumberSign n = -1 := by
  unfold rootNumberSign
  rcases mod_eight_of_inT9aClass h with h5 | h6
  · simp [h5]
  · simp [h6]

/-- Every `n ∈ InT9aClass` has `1 ≤ n` and positive conductor `0 < conductor n`. -/
theorem conductor_pos_of_inT9aClass {n : ℕ} (h : InT9aClass n) : 0 < conductor n := by
  have hn : 0 < n := by have := h.1; omega
  unfold conductor
  split_ifs <;> positivity

/-- Every `n ∈ InT9aClass` is not divisible by `4`. -/
theorem mod_four_ne_zero_of_inT9aClass {n : ℕ} (h : InT9aClass n) : n % 4 ≠ 0 := by
  rcases mod_eight_of_inT9aClass h with h5 | h6 <;> omega

/-! ### Numerical `L'(E_n, 1) ≠ 0` Error-Bound Soundness over `ℝ` -/

/-- **Combined-Bound Soundness**: if `|L'_true - L'_approx| ≤ B` with `0 ≤ B` and
`4 * B < |L'_approx|`, then `L'_true ≠ 0` and `3 * B < |L'_true|`. -/
theorem lprime_flag_threshold_sound {L'_true L'_approx B : ℝ}
    (hB : 0 ≤ B)
    (herr : |L'_true - L'_approx| ≤ B)
    (hgap : 4 * B < |L'_approx|) :
    L'_true ≠ 0 ∧ 3 * B < |L'_true| := by
  have htri : |L'_approx| - |L'_true| ≤ |L'_true - L'_approx| := by
    have h1 := abs_sub_abs_le_abs_sub L'_approx L'_true
    rwa [abs_sub_comm] at h1
  have hlow : 3 * B < |L'_true| := by linarith
  have hpos : 0 < |L'_true| := by linarith
  exact ⟨abs_pos.mp hpos, hlow⟩

/-- **Three-Component Error-Bound Soundness** matching `t4-eps-1.md` / `cn_l1.c`:
splitting `B_total = B_trunc + B_e1 + B_log` with `B_trunc, B_e1, B_log ≥ 0`,
`|L'_true - L'_approx| ≤ B_total` and `|L'_approx| > 4 * B_total` imply
`L'_true ≠ 0` and `|L'_true| > 3 * B_total`. -/
theorem lprime_ne_zero_of_gap {L'_true L'_approx B_trunc B_e1 B_log : ℝ}
    (hB_trunc : 0 ≤ B_trunc) (hB_e1 : 0 ≤ B_e1) (hB_log : 0 ≤ B_log)
    (herr : |L'_true - L'_approx| ≤ B_trunc + B_e1 + B_log)
    (hgap : 4 * (B_trunc + B_e1 + B_log) < |L'_approx|) :
    L'_true ≠ 0 ∧ 3 * (B_trunc + B_e1 + B_log) < |L'_true| :=
  lprime_flag_threshold_sound (by linarith) herr hgap

/-- **General Gap-Ratio Lower Bound**: if `|L'_true - L'_approx| ≤ B` with `0 < B` and
`c * B ≤ |L'_approx|` for any `c > 1`, then `(c - 1) * B ≤ |L'_true|` and `L'_true ≠ 0`. -/
theorem lprime_lower_bound_of_ratio {L'_true L'_approx B c : ℝ}
    (hB : 0 < B) (hc : 1 < c)
    (herr : |L'_true - L'_approx| ≤ B)
    (hratio : c * B ≤ |L'_approx|) :
    (c - 1) * B ≤ |L'_true| ∧ L'_true ≠ 0 := by
  have htri : |L'_approx| - |L'_true| ≤ |L'_true - L'_approx| := by
    have h1 := abs_sub_abs_le_abs_sub L'_approx L'_true
    rwa [abs_sub_comm] at h1
  have hlow : (c - 1) * B ≤ |L'_true| := by linarith
  have hpos : 0 < |L'_true| := by
    have hcm1 : 0 < c - 1 := by linarith
    have hprod : 0 < (c - 1) * B := mul_pos hcm1 hB
    linarith
  exact ⟨hlow, abs_pos.mp hpos⟩

/-- **Observed `range3` Gap Corollary**: for every nonzero-flagged row of `range3`,
`|L'_approx| / B ≥ 19013`, yielding `|L'_true| ≥ 19012 * B > 0` and `L'_true ≠ 0`. -/
theorem lprime_range3_gap {L'_true L'_approx B : ℝ}
    (hB : 0 < B)
    (herr : |L'_true - L'_approx| ≤ B)
    (hratio : 19013 * B ≤ |L'_approx|) :
    19012 * B ≤ |L'_true| ∧ L'_true ≠ 0 := by
  have h := lprime_lower_bound_of_ratio hB (by norm_num : (1 : ℝ) < 19013) herr hratio
  simpa [show (19013 : ℝ) - 1 = 19012 by norm_num] using h

/-! ### T9a Range Partition Accounting (`verify.out` §§2–4) -/

/-- Exact arithmetic partition identities for T9a's 759,923 numbers (`verify.out` §§2–4). -/
theorem t9a_partition_counts :
    506620 + 253303 = 759923 ∧
    505862 + 252655 = 758517 ∧
    758 + 648 = 1406 ∧
    505862 + 758 = 506620 ∧
    252655 + 648 = 253303 ∧
    758517 + 1406 = 759923 ∧
    73866 + 38520 = 112386 ∧
    759923 - 112386 = 647537 ∧
    646131 + 112386 = 758517 ∧
    646131 + 1406 = 647537 ∧
    1342 + 59 + 5 = 1406 := by
  decide

/-! ### Parameterized External Mathematical Interfaces & Unified T9a Hybrid Bridge -/

/-- **Explicit External Interface (Gross–Zagier + Modularity / Bump–Friedberg–Hoffstein)**:
for any `n ≥ 1`, if `L(E_n, 1) = 0` and `L'(E_n, 1) ≠ 0`, then `E_n(ℚ)` contains a non-2-torsion
rational point. Explicitly parameterized (not axiomatized). -/
def GZKHypothesis (L L' : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → L n = 0 → L' n ≠ 0 → HasNonTwoTorsionPoint n

/-- **Explicit External Interface (Functional Equation Forced Vanishing)**:
for squarefree `n` with Birch–Stephens root number `-1`, `L(E_n, 1) = 0`.
Explicitly parameterized (not axiomatized). -/
def RootNumberVanishing (L : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, Squarefree n → rootNumberSign n = -1 → L n = 0

/-- **Explicit External Interface (Classical Theorems A & B — Heegner, Birch, Stephens, Monsky)**:
- Theorem A: every prime `p ≡ 5 (mod 8)` is congruent.
- Theorem B: every `2p` with prime `p ≡ 3 (mod 8)` is congruent.
Explicitly parameterized (not axiomatized). -/
def ClassicalTheoremsAB : Prop :=
  (∀ p : ℕ, Nat.Prime p → p % 8 = 5 → IsCongruent p) ∧
  (∀ p : ℕ, Nat.Prime p → p % 8 = 3 → IsCongruent (2 * p))

/-- Numerical analytic-slope certificate for `n`: `L(E_n, 1) = 0` together with an approximate
derivative `L'_approx` and error bound `B ≥ 0` satisfying `|L'(E_n, 1) - L'_approx| ≤ B` and
`|L'_approx| > 4 * B`. -/
def AnalyticSlopeCert (L L' : ℕ → ℝ) (n : ℕ) : Prop :=
  L n = 0 ∧ ∃ L'_approx B : ℝ, 0 ≤ B ∧ |L' n - L'_approx| ≤ B ∧ 4 * B < |L'_approx|

/-- Hybrid certificate for a single integer `n`: EITHER a kernel-checkable rational triangle
certificate, OR a numerical `|L'_approx| > 4 B` slope certificate, OR membership in classical
Theorems A or B. -/
def HybridCert (L L' : ℕ → ℝ) (n : ℕ) : Prop :=
  (∃ cert : TriangleCert, checkTriangleCert n cert = true) ∨
  AnalyticSlopeCert L L' n ∨
  (Nat.Prime n ∧ n % 8 = 5) ∨
  (∃ p : ℕ, Nat.Prime p ∧ p % 8 = 3 ∧ n = 2 * p)

/-- **Unified T9a Hybrid Certification Theorem**: for any `n ≥ 1`, given the explicit external
hypotheses `GZKHypothesis L L'` and `ClassicalTheoremsAB`, any `HybridCert L L' n` proves
`IsCongruent n`. -/
theorem t9a_congruent_of_hybrid_cert {L L' : ℕ → ℝ} {n : ℕ}
    (hn : 1 ≤ n)
    (hGZK : GZKHypothesis L L')
    (hAB : ClassicalTheoremsAB)
    (hcert : HybridCert L L' n) :
    IsCongruent n := by
  rcases hcert with ⟨cert, hok⟩ | ⟨hL0, L'_approx, B, hB, herr, hgap⟩ | ⟨hp, hmod⟩ | ⟨p, hp, hmod, rfl⟩
  · exact checkTriangleCert_sound hok
  · have hne : L' n ≠ 0 := (lprime_flag_threshold_sound hB herr hgap).1
    exact (congruent_iff_elliptic_point hn).mpr (hGZK n hn hL0 hne)
  · exact hAB.1 n hp hmod
  · exact hAB.2 p hp hmod

/-- **InT9aClass Analytic-Slope Certification Theorem**: for any `n ∈ InT9aClass`, combining
the unconditional root-number parity `rootNumberSign n = -1`, functional-equation vanishing
`RootNumberVanishing L`, an error-bounded slope `|L'_approx| > 4 B`, and `GZKHypothesis L L'`
proves both `IsCongruent n` and `HasNonTwoTorsionPoint n`. -/
theorem t9a_congruent_of_inT9aClass_slope {L L' : ℕ → ℝ} {n : ℕ}
    (ht9a : InT9aClass n)
    (hVanish : RootNumberVanishing L)
    (hGZK : GZKHypothesis L L')
    {L'_approx B : ℝ}
    (hB : 0 ≤ B)
    (herr : |L' n - L'_approx| ≤ B)
    (hgap : 4 * B < |L'_approx|) :
    IsCongruent n ∧ HasNonTwoTorsionPoint n := by
  have hn : 1 ≤ n := by have := ht9a.1; omega
  have hL0 : L n = 0 := hVanish n ht9a.2.2.1 (rootNumberSign_eq_neg_one_of_inT9aClass ht9a)
  have hne : L' n ≠ 0 := (lprime_flag_threshold_sound hB herr hgap).1
  have hpt : HasNonTwoTorsionPoint n := hGZK n hn hL0 hne
  exact ⟨(congruent_iff_elliptic_point hn).mpr hpt, hpt⟩

/-- **Finite-Set Partition Coverage Theorem**: for any finite set `S : Finset ℕ` of positive
integers partitioned as `S ⊆ S_nonzero ∪ S_small` (matching T9a's 759,923 = 758,517 + 1,406),
if every `n ∈ S_nonzero` has an `AnalyticSlopeCert L L' n` and every `n ∈ S_small` has a
verified `TriangleCert`, then given `GZKHypothesis L L'`, every `n ∈ S` satisfies both
`IsCongruent n` and `HasNonTwoTorsionPoint n`. -/
theorem t9a_finset_congruent_of_partition {L L' : ℕ → ℝ} {S S_nonzero S_small : Finset ℕ}
    (hpos : ∀ n ∈ S, 1 ≤ n)
    (hpart : S ⊆ S_nonzero ∪ S_small)
    (hGZK : GZKHypothesis L L')
    (h_nz : ∀ n ∈ S_nonzero, AnalyticSlopeCert L L' n)
    (h_sm : ∀ n ∈ S_small, ∃ cert : TriangleCert, checkTriangleCert n cert = true) :
    ∀ n ∈ S, IsCongruent n ∧ HasNonTwoTorsionPoint n := by
  intro n hnS
  have hn1 : 1 ≤ n := hpos n hnS
  rcases Finset.mem_union.mp (hpart hnS) with hnz | hsm
  · rcases h_nz n hnz with ⟨hL0, L'_approx, B, hB, herr, hgap⟩
    have hne : L' n ≠ 0 := (lprime_flag_threshold_sound hB herr hgap).1
    have hpt : HasNonTwoTorsionPoint n := hGZK n hn1 hL0 hne
    exact ⟨(congruent_iff_elliptic_point hn1).mpr hpt, hpt⟩
  · rcases h_sm n hsm with ⟨cert, hok⟩
    exact ⟨checkTriangleCert_sound hok, checkTriangleCert_elliptic hok⟩

/-- **Finite-Set Hybrid Coverage Theorem**: lifting `t9a_congruent_of_hybrid_cert` to any
finite set `S : Finset ℕ` of positive integers covered by `HybridCert L L'`. -/
theorem t9a_finset_congruent_of_hybrid_cover {L L' : ℕ → ℝ} {S : Finset ℕ}
    (hpos : ∀ n ∈ S, 1 ≤ n)
    (hGZK : GZKHypothesis L L')
    (hAB : ClassicalTheoremsAB)
    (hcov : ∀ n ∈ S, HybridCert L L' n) :
    ∀ n ∈ S, IsCongruent n ∧ HasNonTwoTorsionPoint n := by
  intro n hnS
  have hn1 : 1 ≤ n := hpos n hnS
  have hcong : IsCongruent n := t9a_congruent_of_hybrid_cert hn1 hGZK hAB (hcov n hnS)
  exact ⟨hcong, (congruent_iff_elliptic_point hn1).mp hcong⟩

end CongruentNumbers
