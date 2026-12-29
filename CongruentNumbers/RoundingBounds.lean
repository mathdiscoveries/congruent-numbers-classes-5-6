/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Range

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Real-Arithmetic Error-Budget and Rounding Propagation (Lemmas 14 and 15)

Pure-kernel Lean 4 formalization of the real-inequality propagation algebra underlying
the companion manuscript's Lemma 14 (`lem_eone`, exponential-integral 7-part error budget)
and Lemma 15 (`lem_round`, two-level block summation and rounding bound `R#`):

1. **Higham fundamental rounding bounds** (`highamGamma`, `higham_prod_error_bound`,
   `higham_prod_lower_bound`, `higham_seq_sum_error_bound`, `horner4_rounding_bound`):
   - `j` elementary relative roundings `|δ_i| ≤ u` satisfy `|∏ (1 + δ_i) - 1| ≤ γ_j(u)` and
     `1 - j u ≤ ∏ (1 + δ_i)`.
   - Left-to-right sequential summation of `n + 1` terms with `0 ≤ u` and `n u < 1` satisfies
     `|s (n + 1) - ∑ x_i| ≤ γ_n(u) ∑ |x_i|`.
   - Degree-4 Horner evaluation (`8` roundings) differs from `∑_{j=0}^4 t_j d^j` by at most
     `γ_8(u) ∑_{j=0}^4 |t_j| |d|^j`.
2. **Lemma 14 (`lem_eone`) 7-component propagation** (`e1HalfStep`, `e1Eps`, `e1SevenPartBudget`,
   `lem_eone_propagation_under_48`, `lem_eone_tail_arg_bound`, `lem_eone_budget_le_eps`):
   - Under the local analytic and binary64 rounding hypotheses for `x_hat < 48` (5 argument
     roundings, degree-4 Horner rounding, table error, Taylor remainder `D^5 / (5 * 5!)`,
     logarithm/addition error with `|log c|, log k < 32`, and `dx` rounding `≤ 2^{-61}`),
     `|(horner4Rounded t dx_hat δh - L_hat) - E1_xex| ≤ e1SevenPartBudget b_table S_horner b_tail`.
   - In the truncation branch `48 ≤ x_hat`, the 5 argument roundings force
     `48 * (1 - 6 u) ≤ x_ex` and `47.99 < x_ex`.
   - For the `grid-fma.tsv` grid bounds (`b_table ≤ 1.076e-15`, `S_horner ≤ 4.4485`,
     `b_tail ≤ 3e-23`), `e1SevenPartBudget ≤ 1.794e-14 ≤ 4e-14 = e1Eps`.
3. **Lemma 15 (`lem_round`) summation and rounding propagation** (`roundRho`, `roundBound`,
   `two_level_block_sum_error_bound`, `cast_and_print_error_bound`, `lem_round_propagation`,
   `lem_round_of_e1_bound`, `lem_round_tail_flag_sound`):
   - Two-level block summation (inner error `γ_in`, outer error `γ_out`) gives the absolute
     estimate `|S - ∑ E_blk| ≤ (γ_out (1 + γ_in) + γ_in) ∑ M_blk`.
   - Separating the binary64 cast `d` of `2 S` (`|d - 2 S| ≤ u |d|`) from 17-digit formatting
     `l1` (`|l1 - d| ≤ 10^{-16} |l1|`) gives `|l1 - 2 S| ≤ (10^{-16} + u (1 + 10^{-16})) |l1|`.
   - Combining per-term 3-rounding perturbations, `|v_k - E_k| ≤ ε`, `∑ |w_k| ≤ W*`,
     `∑ |w_k| E_k ≤ A*`, two-level summation, and cast/printing proves
     `|l1 - 2 ∑_{k ∈ I} χ_k w_k E_k| ≤ R#`.
-/

@[expose] public section

namespace CongruentNumbers

/-! ### Core Rounding and Error-Budget Definitions -/

/-- IEEE 754 binary64 unit roundoff `u = 2^{-53}`. -/
noncomputable def unitRoundoff : ℝ := 1 / (2 : ℝ) ^ 53

/-- Higham's rounding constant `γ_j(u) = j u / (1 - j u)`. -/
noncomputable def highamGamma (u : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) * u / (1 - (j : ℝ) * u)

/-- Half-grid distance bound `D = 1/256 + 2^{-47}` for nearest-node rounding at spacing `1/128`. -/
noncomputable def e1HalfStep : ℝ := 1 / 256 + 1 / (2 : ℝ) ^ 47

/-- Target exponential-integral error budget `ε = 4 · 10^{-14}` (`E1_ABS` in `cn_l1.c`). -/
noncomputable def e1Eps : ℝ := ((4 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) ^ 14

/-- Exact degree-4 Taylor polynomial `∑_{j=0}^4 t_j d^j`. -/
def poly4 (t : Fin 5 → ℝ) (d : ℝ) : ℝ :=
  ∑ j : Fin 5, t j * d ^ (j : ℕ)

/-- Rounded degree-4 Horner evaluation of `t_0 + d (t_1 + d (t_2 + d (t_3 + d t_4)))`
with 8 elementary rounding perturbations `δ : Fin 8 → ℝ`. -/
def horner4Rounded (t : Fin 5 → ℝ) (d : ℝ) (δ : Fin 8 → ℝ) : ℝ :=
  let p3 := (t 3 + (t 4 * d) * (1 + δ 0)) * (1 + δ 1)
  let p2 := (t 2 + (p3 * d) * (1 + δ 2)) * (1 + δ 3)
  let p1 := (t 1 + (p2 * d) * (1 + δ 4)) * (1 + δ 5)
  (t 0 + (p1 * d) * (1 + δ 6)) * (1 + δ 7)

/-- Combined 7-component `E_1` error budget of Lemma 14 (`lem_eone` / `cn_e1_bound.py`),
parameterized by the grid-table bound `b_table`, the grid Horner scale `S_horner`, and the
truncation tail bound `b_tail` past `48 * (1 - 6 u)`. -/
noncomputable def e1SevenPartBudget (b_table S_horner b_tail : ℝ) : ℝ :=
  b_table +
  e1HalfStep ^ 5 / (5 * 120) +
  highamGamma unitRoundoff 8 * S_horner +
  (3 / (2 : ℝ) ^ 48 + (58 / 100 : ℝ) * unitRoundoff) +
  (highamGamma unitRoundoff 5 * (1 + highamGamma unitRoundoff 5) + unitRoundoff) +
  1 / (2 : ℝ) ^ 61 +
  b_tail

/-- Two-level block-summation rounding factor `ρ = γ_{β+1} (1 + γ_{1023}) + γ_{1023}`
for `1,024`-term binary64 inner blocks accumulated into `β + 1` outer sums. -/
noncomputable def roundRho (u : ℝ) (β : ℕ) : ℝ :=
  highamGamma u (β + 1) * (1 + highamGamma u 1023) + highamGamma u 1023

/-- Rounding-error upper bound `R#` of Lemma 15 (`lem_round` / `sharp.py`):
`2 ρ (1 + γ_3) (A* + ε W*) + 2 (ε (1 + γ_3) W* + γ_3 A*) + (10^{-16} + u (1 + 10^{-16})) |l1|`. -/
noncomputable def roundBound (u ε W_star A_star l1 : ℝ) (β : ℕ) : ℝ :=
  2 * roundRho u β * (1 + highamGamma u 3) * (A_star + ε * W_star) +
  2 * (ε * (1 + highamGamma u 3) * W_star + highamGamma u 3 * A_star) +
  (1 / ((10 : ℕ) : ℝ) ^ 16 + u * (1 + 1 / ((10 : ℕ) : ℝ) ^ 16)) * |l1|

/-! ### Part I: Higham Fundamental Rounding Lemmas -/

/-- `γ_0(u) = 0`. -/
theorem highamGamma_zero (u : ℝ) : highamGamma u 0 = 0 := by
  simp [highamGamma]

/-- `γ_j(u) ≥ 0` whenever `u ≥ 0` and `j u < 1`. -/
theorem highamGamma_nonneg {u : ℝ} {j : ℕ} (hu : 0 ≤ u) (hju : (j : ℝ) * u < 1) :
    0 ≤ highamGamma u j := by
  unfold highamGamma
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg j) hu) (by linarith)

/-- Monotonicity of `γ_j(u)` in `j` for `0 ≤ u` and `k u < 1`. -/
theorem highamGamma_mono {u : ℝ} {j k : ℕ} (hu : 0 ≤ u) (hjk : j ≤ k) (hku : (k : ℝ) * u < 1) :
    highamGamma u j ≤ highamGamma u k := by
  unfold highamGamma
  have hjkR : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk
  have hju_le : (j : ℝ) * u ≤ (k : ℝ) * u := mul_le_mul_of_nonneg_right hjkR hu
  exact div_le_div₀ (mul_nonneg (Nat.cast_nonneg k) hu) hju_le (by linarith) (by linarith)

/-- Inductive recurrence inequality `γ_j(u) (1 + u) + u ≤ γ_{j+1}(u)`. -/
theorem highamGamma_step {u : ℝ} {j : ℕ} (hu : 0 ≤ u) (hj1u : ((j + 1 : ℕ) : ℝ) * u < 1) :
    highamGamma u j * (1 + u) + u ≤ highamGamma u (j + 1) := by
  unfold highamGamma
  have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hj1u ⊢
  have hden_j : 0 < 1 - (j : ℝ) * u := by linarith
  have hden_j1 : 0 < 1 - ((j : ℝ) + 1) * u := by linarith
  have heq : (j : ℝ) * u / (1 - (j : ℝ) * u) * (1 + u) + u =
      ((j : ℝ) + 1) * u / (1 - (j : ℝ) * u) := by
    have hne : 1 - (j : ℝ) * u ≠ 0 := ne_of_gt hden_j
    rw [eq_div_iff hne]
    calc
      ((j : ℝ) * u / (1 - (j : ℝ) * u) * (1 + u) + u) * (1 - (j : ℝ) * u)
          = ((j : ℝ) * u / (1 - (j : ℝ) * u) * (1 - (j : ℝ) * u)) * (1 + u) +
              u * (1 - (j : ℝ) * u) := by ring
      _ = ((j : ℝ) * u) * (1 + u) + u * (1 - (j : ℝ) * u) := by rw [div_mul_cancel₀ _ hne]
      _ = ((j : ℝ) + 1) * u := by ring
  rw [heq]
  exact div_le_div_of_nonneg_left
    (mul_nonneg (add_nonneg (Nat.cast_nonneg j) zero_le_one) hu) hden_j1 (by linarith)

/-- Exact identity `1 + γ_j(u) = 1 / (1 - j u)` whenever `j u < 1`. -/
theorem one_add_highamGamma_eq {u : ℝ} {j : ℕ} (hju : (j : ℝ) * u < 1) :
    1 + highamGamma u j = 1 / (1 - (j : ℝ) * u) := by
  unfold highamGamma
  have hne : 1 - (j : ℝ) * u ≠ 0 := by linarith
  rw [eq_div_iff hne]
  calc
    (1 + (j : ℝ) * u / (1 - (j : ℝ) * u)) * (1 - (j : ℝ) * u)
        = (1 - (j : ℝ) * u) + (j : ℝ) * u / (1 - (j : ℝ) * u) * (1 - (j : ℝ) * u) := by ring
    _ = (1 - (j : ℝ) * u) + (j : ℝ) * u := by rw [div_mul_cancel₀ _ hne]
    _ = 1 := by ring

/-- One-step product update for Higham's rounding lemma. -/
theorem higham_prod_step {u P δ : ℝ} {j : ℕ}
    (hu : 0 ≤ u) (hj1u : ((j + 1 : ℕ) : ℝ) * u < 1)
    (hP : |P - 1| ≤ highamGamma u j) (hδ : |δ| ≤ u) :
    |P * (1 + δ) - 1| ≤ highamGamma u (j + 1) := by
  have hju : (j : ℝ) * u < 1 := by
    have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hj1u
    linarith
  have hγ_nonneg : 0 ≤ highamGamma u j := highamGamma_nonneg hu hju
  have hid : P * (1 + δ) - 1 = (P - 1) * (1 + δ) + δ := by ring
  rw [hid]
  have h1δ : |1 + δ| ≤ 1 + u := by
    have h1 : |1 + δ| ≤ |1| + |δ| := abs_add_le 1 δ
    simp only [abs_one] at h1
    linarith
  have hmul : |(P - 1) * (1 + δ)| ≤ highamGamma u j * (1 + u) := by
    rw [abs_mul]
    exact mul_le_mul hP h1δ (abs_nonneg _) hγ_nonneg
  calc
    |(P - 1) * (1 + δ) + δ| ≤ |(P - 1) * (1 + δ)| + |δ| := abs_add_le _ _
    _ ≤ highamGamma u j * (1 + u) + u := add_le_add hmul hδ
    _ ≤ highamGamma u (j + 1) := highamGamma_step hu hj1u

/-- **Higham's product rounding bound**: for `j` elementary relative roundings `|δ_i| ≤ u`
with `0 ≤ u` and `j u < 1`, `|∏_{i < j} (1 + δ_i) - 1| ≤ γ_j(u)`. -/
theorem higham_prod_error_bound {j : ℕ} {u : ℝ} {δ : ℕ → ℝ}
    (hu : 0 ≤ u) (hju : (j : ℝ) * u < 1)
    (hδ : ∀ i ∈ Finset.range j, |δ i| ≤ u) :
    |∏ i ∈ Finset.range j, (1 + δ i) - 1| ≤ highamGamma u j := by
  induction j with
  | zero =>
    simp [highamGamma_zero]
  | succ k ih =>
    have hku : (k : ℝ) * u < 1 := by
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hju
      linarith
    have hδ_prev : ∀ i ∈ Finset.range k, |δ i| ≤ u := fun i hi =>
      hδ i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
    have hδ_k : |δ k| ≤ u := hδ k (Finset.mem_range.mpr (Nat.lt_succ_self k))
    rw [Finset.prod_range_succ]
    exact higham_prod_step hu hju (ih hku hδ_prev) hδ_k

/-- Bernoulli-style lower bound `1 - j u ≤ ∏_{i < j} (1 + δ_i)` when `|δ_i| ≤ u`, `0 ≤ u`,
and `j u < 1`. -/
theorem higham_prod_lower_bound {j : ℕ} {u : ℝ} {δ : ℕ → ℝ}
    (hu : 0 ≤ u) (hju : (j : ℝ) * u < 1)
    (hδ : ∀ i ∈ Finset.range j, |δ i| ≤ u) :
    1 - (j : ℝ) * u ≤ ∏ i ∈ Finset.range j, (1 + δ i) := by
  induction j with
  | zero =>
    simp
  | succ k ih =>
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hku : (k : ℝ) * u < 1 := by rw [hcast] at hju; linarith
    have hδ_prev : ∀ i ∈ Finset.range k, |δ i| ≤ u := fun i hi =>
      hδ i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
    have hδ_k : |δ k| ≤ u := hδ k (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have hih : 1 - (k : ℝ) * u ≤ ∏ i ∈ Finset.range k, (1 + δ i) := ih hku hδ_prev
    have h1_sub_u : 1 - u ≤ 1 + δ k := by
      have hlo := (abs_le.mp hδ_k).1
      linarith
    have h1_sub_u_nonneg : 0 ≤ 1 - u := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by rw [hcast]; linarith
      have h1le := mul_le_mul_of_nonneg_right hk1 hu
      linarith
    rw [Finset.prod_range_succ]
    have hmul : (1 - (k : ℝ) * u) * (1 - u) ≤
        (∏ i ∈ Finset.range k, (1 + δ i)) * (1 + δ k) :=
      mul_le_mul hih h1_sub_u h1_sub_u_nonneg (by linarith)
    have hbern : 1 - ((k + 1 : ℕ) : ℝ) * u ≤ (1 - (k : ℝ) * u) * (1 - u) := by
      have hku2 : 0 ≤ (k : ℝ) * u ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg u)
      have hexp : (1 - (k : ℝ) * u) * (1 - u) = 1 - ((k : ℝ) + 1) * u + (k : ℝ) * u ^ 2 := by
        ring
      rw [hcast, hexp]
      linarith
    linarith

/-- **Higham sequential summation bound**: for `0 ≤ u` with `n u < 1`, if `s 1 = x 0` and each
subsequent addition `i ∈ {1, …, n}` incurs relative error at most `u`
(`|s (i + 1) - (s i + x i)| ≤ u |s i + x i|`), then
`|s (n + 1) - ∑_{i=0}^n x_i| ≤ γ_n(u) ∑_{i=0}^n |x_i|`. -/
theorem higham_seq_sum_error_bound {n : ℕ} {u : ℝ} {x s : ℕ → ℝ}
    (hu : 0 ≤ u) (hnu : (n : ℝ) * u < 1)
    (hs1 : s 1 = x 0)
    (hstep : ∀ i, 1 ≤ i → i ≤ n → |s (i + 1) - (s i + x i)| ≤ u * |s i + x i|) :
    |s (n + 1) - ∑ i ∈ Finset.range (n + 1), x i| ≤
      highamGamma u n * ∑ i ∈ Finset.range (n + 1), |x i| := by
  induction n with
  | zero =>
    simp [Finset.sum_range_succ, hs1, highamGamma_zero]
  | succ k ih =>
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hku : (k : ℝ) * u < 1 := by rw [hcast] at hnu; linarith
    have hih := ih hku (fun i hi1 hik => hstep i hi1 (Nat.le_succ_of_le hik))
    have hlast : |s (k + 2) - (s (k + 1) + x (k + 1))| ≤ u * |s (k + 1) + x (k + 1)| :=
      hstep (k + 1) (by omega) (le_refl (k + 1))
    set S_ex := ∑ i ∈ Finset.range (k + 1), x i
    set M := ∑ i ∈ Finset.range (k + 1), |x i|
    have hM_nonneg : 0 ≤ M := Finset.sum_nonneg (fun i _ => abs_nonneg (x i))
    have hSex_le : |S_ex| ≤ M := Finset.abs_sum_le_sum_abs x (Finset.range (k + 1))
    have hs_add_le : |s (k + 1) + x (k + 1)| ≤ (1 + highamGamma u k) * M + |x (k + 1)| := by
      have hdecomp : s (k + 1) + x (k + 1) = (s (k + 1) - S_ex) + (S_ex + x (k + 1)) := by ring
      rw [hdecomp]
      have h1 : |(s (k + 1) - S_ex) + (S_ex + x (k + 1))| ≤
          |s (k + 1) - S_ex| + |S_ex + x (k + 1)| := abs_add_le _ _
      have h2 : |S_ex + x (k + 1)| ≤ |S_ex| + |x (k + 1)| := abs_add_le _ _
      have hring : highamGamma u k * M + M = (1 + highamGamma u k) * M := by ring
      linarith
    have hstep_bound : |s (k + 2) - (s (k + 1) + x (k + 1))| ≤
        u * ((1 + highamGamma u k) * M + |x (k + 1)|) :=
      le_trans hlast (mul_le_mul_of_nonneg_left hs_add_le hu)
    have htri : |s (k + 2) - (S_ex + x (k + 1))| ≤
        |s (k + 2) - (s (k + 1) + x (k + 1))| + |s (k + 1) - S_ex| := by
      have hid : s (k + 2) - (S_ex + x (k + 1)) =
          (s (k + 2) - (s (k + 1) + x (k + 1))) + (s (k + 1) - S_ex) := by ring
      rw [hid]
      exact abs_add_le _ _
    have hg_step : highamGamma u k * (1 + u) + u ≤ highamGamma u (k + 1) :=
      highamGamma_step hu hnu
    have hu_le_g : u ≤ highamGamma u (k + 1) := by
      have hg1 : u ≤ highamGamma u 1 := by
        unfold highamGamma
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by rw [hcast]; linarith
        have h1u : (1 : ℝ) * u < 1 := by
          have := mul_le_mul_of_nonneg_right hk1 hu
          linarith
        have hden : 0 < 1 - ((1 : ℕ) : ℝ) * u := by push_cast; linarith
        rw [le_div_iff₀ hden]
        have hexp : u * (1 - ((1 : ℕ) : ℝ) * u) = ((1 : ℕ) : ℝ) * u - u ^ 2 := by
          push_cast; ring
        rw [hexp]
        linarith [sq_nonneg u]
      exact le_trans hg1 (highamGamma_mono hu (by omega) hnu)
    have hM_mul : (highamGamma u k * (1 + u) + u) * M ≤ highamGamma u (k + 1) * M :=
      mul_le_mul_of_nonneg_right hg_step hM_nonneg
    have hx_mul : u * |x (k + 1)| ≤ highamGamma u (k + 1) * |x (k + 1)| :=
      mul_le_mul_of_nonneg_right hu_le_g (abs_nonneg _)
    have hcomb : u * ((1 + highamGamma u k) * M + |x (k + 1)|) + highamGamma u k * M =
        (highamGamma u k * (1 + u) + u) * M + u * |x (k + 1)| := by ring
    have hrhs : highamGamma u (k + 1) * (M + |x (k + 1)|) =
        highamGamma u (k + 1) * M + highamGamma u (k + 1) * |x (k + 1)| := by ring
    rw [Finset.sum_range_succ x (k + 1), Finset.sum_range_succ (fun i => |x i|) (k + 1)]
    change |s (k + 2) - (S_ex + x (k + 1))| ≤ highamGamma u (k + 1) * (M + |x (k + 1)|)
    linarith

/-- **Degree-4 Horner rounding bound**: evaluating `t_0 + d(t_1 + d(t_2 + d(t_3 + d t_4)))`
with 8 elementary roundings `|δ_i| ≤ u` (`0 ≤ u`, `8 u < 1`) incurs error at most
`γ_8(u) ∑_{j=0}^4 |t_j| |d|^j`. -/
theorem horner4_rounding_bound {u d : ℝ} {t : Fin 5 → ℝ} {δ : Fin 8 → ℝ}
    (hu : 0 ≤ u) (h8u : 8 * u < 1)
    (hδ : ∀ i : Fin 8, |δ i| ≤ u) :
    |horner4Rounded t d δ - poly4 t d| ≤
      highamGamma u 8 * ∑ j : Fin 5, |t j| * |d| ^ (j : ℕ) := by
  have h8u' : ((8 : ℕ) : ℝ) * u < 1 := by norm_num; linarith
  set p1 : ℝ := (1 : ℝ) * (1 + δ 7)
  set p2 : ℝ := p1 * (1 + δ 6)
  set p3 : ℝ := p2 * (1 + δ 5)
  set p4 : ℝ := p3 * (1 + δ 4)
  set p5 : ℝ := p4 * (1 + δ 3)
  set p6 : ℝ := p5 * (1 + δ 2)
  set p7 : ℝ := p6 * (1 + δ 1)
  set p8 : ℝ := p7 * (1 + δ 0)
  have hp0 : |(1 : ℝ) - 1| ≤ highamGamma u 0 := by simp [highamGamma_zero]
  have hp1 : |p1 - 1| ≤ highamGamma u 1 :=
    higham_prod_step hu (by push_cast; linarith) hp0 (hδ 7)
  have hp2 : |p2 - 1| ≤ highamGamma u 2 :=
    higham_prod_step hu (by push_cast; linarith) hp1 (hδ 6)
  have hp3 : |p3 - 1| ≤ highamGamma u 3 :=
    higham_prod_step hu (by push_cast; linarith) hp2 (hδ 5)
  have hp4 : |p4 - 1| ≤ highamGamma u 4 :=
    higham_prod_step hu (by push_cast; linarith) hp3 (hδ 4)
  have hp5 : |p5 - 1| ≤ highamGamma u 5 :=
    higham_prod_step hu (by push_cast; linarith) hp4 (hδ 3)
  have hp6 : |p6 - 1| ≤ highamGamma u 6 :=
    higham_prod_step hu (by push_cast; linarith) hp5 (hδ 2)
  have hp7 : |p7 - 1| ≤ highamGamma u 7 :=
    higham_prod_step hu (by push_cast; linarith) hp6 (hδ 1)
  have hp8 : |p8 - 1| ≤ highamGamma u 8 :=
    higham_prod_step hu (by push_cast; linarith) hp7 (hδ 0)
  have hb1 : |p1 - 1| ≤ highamGamma u 8 :=
    le_trans hp1 (highamGamma_mono hu (by decide) h8u')
  have hb3 : |p3 - 1| ≤ highamGamma u 8 :=
    le_trans hp3 (highamGamma_mono hu (by decide) h8u')
  have hb5 : |p5 - 1| ≤ highamGamma u 8 :=
    le_trans hp5 (highamGamma_mono hu (by decide) h8u')
  have hb7 : |p7 - 1| ≤ highamGamma u 8 :=
    le_trans hp7 (highamGamma_mono hu (by decide) h8u')
  have hpoly : poly4 t d =
      t 0 * d ^ 0 + t 1 * d ^ 1 + t 2 * d ^ 2 + t 3 * d ^ 3 + t 4 * d ^ 4 := by
    unfold poly4
    rw [Fin.sum_univ_five]
    rfl
  have hdiff : horner4Rounded t d δ - poly4 t d =
      (p1 - 1) * (t 0 * d ^ 0) + (p3 - 1) * (t 1 * d ^ 1) + (p5 - 1) * (t 2 * d ^ 2) +
      (p7 - 1) * (t 3 * d ^ 3) + (p8 - 1) * (t 4 * d ^ 4) := by
    rw [hpoly]
    dsimp only [horner4Rounded, p8, p7, p6, p5, p4, p3, p2, p1]
    ring
  have hterm : ∀ (c x : ℝ) (k : ℕ), |c| ≤ highamGamma u 8 →
      |c * (x * d ^ k)| ≤ highamGamma u 8 * (|x| * |d| ^ k) := fun c x k hc => by
    rw [abs_mul, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right hc (mul_nonneg (abs_nonneg x) (pow_nonneg (abs_nonneg d) k))
  have ht0 := hterm (p1 - 1) (t 0) 0 hb1
  have ht1 := hterm (p3 - 1) (t 1) 1 hb3
  have ht2 := hterm (p5 - 1) (t 2) 2 hb5
  have ht3 := hterm (p7 - 1) (t 3) 3 hb7
  have ht4 := hterm (p8 - 1) (t 4) 4 hp8
  have htri : |horner4Rounded t d δ - poly4 t d| ≤
      |(p1 - 1) * (t 0 * d ^ 0)| + |(p3 - 1) * (t 1 * d ^ 1)| + |(p5 - 1) * (t 2 * d ^ 2)| +
      |(p7 - 1) * (t 3 * d ^ 3)| + |(p8 - 1) * (t 4 * d ^ 4)| := by
    rw [hdiff]
    have h1 := abs_add_le
      ((p1 - 1) * (t 0 * d ^ 0) + (p3 - 1) * (t 1 * d ^ 1) + (p5 - 1) * (t 2 * d ^ 2) +
        (p7 - 1) * (t 3 * d ^ 3)) ((p8 - 1) * (t 4 * d ^ 4))
    have h2 := abs_add_le
      ((p1 - 1) * (t 0 * d ^ 0) + (p3 - 1) * (t 1 * d ^ 1) + (p5 - 1) * (t 2 * d ^ 2))
      ((p7 - 1) * (t 3 * d ^ 3))
    have h3 := abs_add_le
      ((p1 - 1) * (t 0 * d ^ 0) + (p3 - 1) * (t 1 * d ^ 1)) ((p5 - 1) * (t 2 * d ^ 2))
    have h4 := abs_add_le ((p1 - 1) * (t 0 * d ^ 0)) ((p3 - 1) * (t 1 * d ^ 1))
    linarith
  have hsum_rhs : ∑ j : Fin 5, |t j| * |d| ^ (j : ℕ) =
      |t 0| * |d| ^ 0 + |t 1| * |d| ^ 1 + |t 2| * |d| ^ 2 +
      |t 3| * |d| ^ 3 + |t 4| * |d| ^ 4 := by
    rw [Fin.sum_univ_five]
    rfl
  rw [hsum_rhs]
  have hdist : highamGamma u 8 *
      (|t 0| * |d| ^ 0 + |t 1| * |d| ^ 1 + |t 2| * |d| ^ 2 +
        |t 3| * |d| ^ 3 + |t 4| * |d| ^ 4) =
      highamGamma u 8 * (|t 0| * |d| ^ 0) + highamGamma u 8 * (|t 1| * |d| ^ 1) +
      highamGamma u 8 * (|t 2| * |d| ^ 2) + highamGamma u 8 * (|t 3| * |d| ^ 3) +
      highamGamma u 8 * (|t 4| * |d| ^ 4) := by ring
  linarith

/-! ### Part II: Lemma 14 (`lem_eone`) 7-Component Error-Budget Propagation -/

/-- **Lemma 14 (`lem_eone`) error propagation for the evaluation branch (`x_hat < 48`)**:
combining 5-rounding argument error (`x_hat = x_ex ∏_{i<5}(1 + δx_i)` with `|x E_1'(x)| ≤ 1`),
table coefficient error, degree-4 Taylor remainder (`D^5 / (5 * 5!)`), 8-rounding Horner error,
logarithm/addition rounding (`|log c|, log k < 32`, 1-ulp `log`), `dx` rounding (`≤ 2^{-61}`),
and `log(fl(c k))` vs `log c + log k` yields `|v - E_1(x_ex)| ≤ e1SevenPartBudget`. -/
theorem lem_eone_propagation_under_48
    {x_ex x_hat x_g dx_hat : ℝ}
    {δx : ℕ → ℝ} {t c_tay : Fin 5 → ℝ} {δh : Fin 8 → ℝ}
    {b_table S_horner b_tail : ℝ}
    {Ein_eval Ein_xhat E1_xhat E1_xex : ℝ}
    {gamma_ex gamma_hat log_c_hat log_k log_xhat fl_log_c fl_log_k g0 L_hat : ℝ}
    (hx_ex : 0 < x_ex)
    (hx_hat : x_hat = x_ex * ∏ i ∈ Finset.range 5, (1 + δx i))
    (hδx : ∀ i ∈ Finset.range 5, |δx i| ≤ unitRoundoff)
    (hdx_abs : |dx_hat| ≤ e1HalfStep)
    (hdx_err : |dx_hat - (x_hat - x_g)| ≤ 1 / (2 : ℝ) ^ 61)
    (hδh : ∀ i : Fin 8, |δh i| ≤ unitRoundoff)
    (htab : ∑ j : Fin 5, |t j - c_tay j| * e1HalfStep ^ (j : ℕ) ≤ b_table)
    (hscale : ∑ j : Fin 5, |t j| * e1HalfStep ^ (j : ℕ) ≤ S_horner)
    (hbtail : 0 ≤ b_tail)
    (hE1_def : E1_xhat = Ein_xhat - (gamma_ex + log_xhat))
    (htaylor : |poly4 c_tay dx_hat - Ein_eval| ≤ |dx_hat| ^ 5 / (5 * 120))
    (hEin_lip : |Ein_eval - Ein_xhat| ≤ |dx_hat - (x_hat - x_g)|)
    (hE1_lip : |E1_xhat - E1_xex| ≤ |x_hat - x_ex| / min x_ex x_hat)
    (hlog_split : |log_xhat - (log_c_hat + log_k)| ≤ unitRoundoff)
    (hlog_c : |fl_log_c - log_c_hat| ≤ 1 / (2 : ℝ) ^ 48)
    (hgamma : |gamma_hat - gamma_ex| ≤ (58 / 100 : ℝ) * unitRoundoff)
    (hg0 : |g0 - (gamma_hat + fl_log_c)| ≤ 1 / (2 : ℝ) ^ 49)
    (hlog_k : |fl_log_k - log_k| ≤ 1 / (2 : ℝ) ^ 48)
    (hLhat : |L_hat - (g0 + fl_log_k)| ≤ 1 / (2 : ℝ) ^ 49) :
    |(horner4Rounded t dx_hat δh - L_hat) - E1_xex| ≤
      e1SevenPartBudget b_table S_horner b_tail := by
  have hu : 0 ≤ unitRoundoff := by unfold unitRoundoff; norm_num
  have h5u : ((5 : ℕ) : ℝ) * unitRoundoff < 1 := by unfold unitRoundoff; norm_num
  have h8u : 8 * unitRoundoff < 1 := by unfold unitRoundoff; norm_num
  have hγ8_nonneg : 0 ≤ highamGamma unitRoundoff 8 :=
    highamGamma_nonneg hu (by norm_num; linarith)
  -- Component 3: Horner rounding
  have hcomp3 : |horner4Rounded t dx_hat δh - poly4 t dx_hat| ≤
      highamGamma unitRoundoff 8 * S_horner := by
    have h0 := @horner4_rounding_bound unitRoundoff dx_hat t δh hu h8u hδh
    have hsum : ∑ j : Fin 5, |t j| * |dx_hat| ^ (j : ℕ) ≤
        ∑ j : Fin 5, |t j| * e1HalfStep ^ (j : ℕ) :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg dx_hat) hdx_abs (j : ℕ))
          (abs_nonneg (t j))
    exact le_trans h0 (mul_le_mul_of_nonneg_left (le_trans hsum hscale) hγ8_nonneg)
  -- Component 1: Table error
  have hcomp1 : |poly4 t dx_hat - poly4 c_tay dx_hat| ≤ b_table := by
    have hsub : poly4 t dx_hat - poly4 c_tay dx_hat =
        ∑ j : Fin 5, (t j - c_tay j) * dx_hat ^ (j : ℕ) := by
      unfold poly4
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsub]
    calc
      |∑ j : Fin 5, (t j - c_tay j) * dx_hat ^ (j : ℕ)|
          ≤ ∑ j : Fin 5, |(t j - c_tay j) * dx_hat ^ (j : ℕ)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin 5, |t j - c_tay j| * e1HalfStep ^ (j : ℕ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_pow]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (abs_nonneg dx_hat) hdx_abs (j : ℕ)) (abs_nonneg _)
      _ ≤ b_table := htab
  -- Component 2: Taylor remainder
  have hcomp2 : |poly4 c_tay dx_hat - Ein_eval| ≤ e1HalfStep ^ 5 / (5 * 120) :=
    le_trans htaylor (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg dx_hat) hdx_abs 5) (by norm_num))
  -- Component 6: dx rounding
  have hcomp6 : |Ein_eval - Ein_xhat| ≤ 1 / (2 : ℝ) ^ 61 := le_trans hEin_lip hdx_err
  -- Component 4: Logarithms and additions
  have hcomp4 : |L_hat - (gamma_ex + log_c_hat + log_k)| ≤
      3 / (2 : ℝ) ^ 48 + (58 / 100 : ℝ) * unitRoundoff := by
    have hlog_id : L_hat - (gamma_ex + log_c_hat + log_k) =
        (L_hat - (g0 + fl_log_k)) + (g0 - (gamma_hat + fl_log_c)) +
        (gamma_hat - gamma_ex) + (fl_log_c - log_c_hat) + (fl_log_k - log_k) := by ring
    rw [hlog_id]
    have h1 := abs_add_le
      ((L_hat - (g0 + fl_log_k)) + (g0 - (gamma_hat + fl_log_c)) +
        (gamma_hat - gamma_ex) + (fl_log_c - log_c_hat)) (fl_log_k - log_k)
    have h2 := abs_add_le
      ((L_hat - (g0 + fl_log_k)) + (g0 - (gamma_hat + fl_log_c)) + (gamma_hat - gamma_ex))
      (fl_log_c - log_c_hat)
    have h3 := abs_add_le
      ((L_hat - (g0 + fl_log_k)) + (g0 - (gamma_hat + fl_log_c))) (gamma_hat - gamma_ex)
    have h4 := abs_add_le (L_hat - (g0 + fl_log_k)) (g0 - (gamma_hat + fl_log_c))
    have hpow : (1 / (2 : ℝ) ^ 49) + (1 / (2 : ℝ) ^ 49) + (1 / (2 : ℝ) ^ 48) +
        (1 / (2 : ℝ) ^ 48) = 3 / (2 : ℝ) ^ 48 := by norm_num
    linarith
  -- Component 5a: 5-rounding argument error via |x E_1'(x)| ≤ 1
  have hcomp5a : |E1_xhat - E1_xex| ≤
      highamGamma unitRoundoff 5 * (1 + highamGamma unitRoundoff 5) := by
    set P := ∏ i ∈ Finset.range 5, (1 + δx i)
    have hP_err : |P - 1| ≤ highamGamma unitRoundoff 5 :=
      higham_prod_error_bound hu h5u hδx
    have hP_low : 1 - (5 : ℝ) * unitRoundoff ≤ P := by
      simpa using higham_prod_lower_bound hu h5u hδx
    have h1_5u_pos : 0 < 1 - (5 : ℝ) * unitRoundoff := by unfold unitRoundoff; norm_num
    have hmin_ge : x_ex * (1 - (5 : ℝ) * unitRoundoff) ≤ min x_ex x_hat := by
      refine le_min ?_ ?_
      · have h5u_nn : 0 ≤ x_ex * (5 * unitRoundoff) :=
          mul_nonneg (le_of_lt hx_ex) (by unfold unitRoundoff; norm_num)
        linarith
      · rw [hx_hat]
        exact mul_le_mul_of_nonneg_left hP_low (le_of_lt hx_ex)
    have hnum : |x_hat - x_ex| ≤ x_ex * highamGamma unitRoundoff 5 := by
      rw [hx_hat, show x_ex * P - x_ex = x_ex * (P - 1) by ring, abs_mul,
        abs_of_nonneg (le_of_lt hx_ex)]
      exact mul_le_mul_of_nonneg_left hP_err (le_of_lt hx_ex)
    have hdiv : |x_hat - x_ex| / min x_ex x_hat ≤
        (x_ex * highamGamma unitRoundoff 5) / (x_ex * (1 - (5 : ℝ) * unitRoundoff)) :=
      div_le_div₀ (mul_nonneg (le_of_lt hx_ex) (highamGamma_nonneg hu h5u)) hnum
        (mul_pos hx_ex h1_5u_pos) hmin_ge
    have hsimp : (x_ex * highamGamma unitRoundoff 5) / (x_ex * (1 - (5 : ℝ) * unitRoundoff)) =
        highamGamma unitRoundoff 5 * (1 + highamGamma unitRoundoff 5) := by
      rw [mul_div_mul_left _ _ (ne_of_gt hx_ex)]
      have h1g : 1 + highamGamma unitRoundoff 5 = 1 / (1 - (5 : ℝ) * unitRoundoff) := by
        simpa using one_add_highamGamma_eq h5u
      rw [h1g]
      ring
    exact le_trans hE1_lip (le_trans hdiv (le_of_eq hsimp))
  -- Exact telescoping assembly of all 7 components
  have htele : (horner4Rounded t dx_hat δh - L_hat) - E1_xex =
      (horner4Rounded t dx_hat δh - poly4 t dx_hat) +
      (poly4 t dx_hat - poly4 c_tay dx_hat) +
      (poly4 c_tay dx_hat - Ein_eval) +
      (Ein_eval - Ein_xhat) +
      (-(L_hat - (gamma_ex + log_c_hat + log_k))) +
      (log_xhat - (log_c_hat + log_k)) +
      (E1_xhat - E1_xex) := by
    rw [hE1_def]
    ring
  rw [htele]
  have h1 := abs_add_le
    ((horner4Rounded t dx_hat δh - poly4 t dx_hat) +
      (poly4 t dx_hat - poly4 c_tay dx_hat) +
      (poly4 c_tay dx_hat - Ein_eval) +
      (Ein_eval - Ein_xhat) +
      (-(L_hat - (gamma_ex + log_c_hat + log_k))) +
      (log_xhat - (log_c_hat + log_k))) (E1_xhat - E1_xex)
  have h2 := abs_add_le
    ((horner4Rounded t dx_hat δh - poly4 t dx_hat) +
      (poly4 t dx_hat - poly4 c_tay dx_hat) +
      (poly4 c_tay dx_hat - Ein_eval) +
      (Ein_eval - Ein_xhat) +
      (-(L_hat - (gamma_ex + log_c_hat + log_k)))) (log_xhat - (log_c_hat + log_k))
  have h3 := abs_add_le
    ((horner4Rounded t dx_hat δh - poly4 t dx_hat) +
      (poly4 t dx_hat - poly4 c_tay dx_hat) +
      (poly4 c_tay dx_hat - Ein_eval) +
      (Ein_eval - Ein_xhat)) (-(L_hat - (gamma_ex + log_c_hat + log_k)))
  have h4 := abs_add_le
    ((horner4Rounded t dx_hat δh - poly4 t dx_hat) +
      (poly4 t dx_hat - poly4 c_tay dx_hat) +
      (poly4 c_tay dx_hat - Ein_eval)) (Ein_eval - Ein_xhat)
  have h5 := abs_add_le
    ((horner4Rounded t dx_hat δh - poly4 t dx_hat) +
      (poly4 t dx_hat - poly4 c_tay dx_hat)) (poly4 c_tay dx_hat - Ein_eval)
  have h6 := abs_add_le
    (horner4Rounded t dx_hat δh - poly4 t dx_hat) (poly4 t dx_hat - poly4 c_tay dx_hat)
  rw [abs_neg] at h3
  unfold e1SevenPartBudget
  linarith

/-- **Lemma 14 (`lem_eone`) truncation-branch argument bound**: if the 5-rounding binary64
argument `x_hat = x_ex ∏_{i<5}(1 + δx_i)` satisfies `48 ≤ x_hat`, then the exact argument
satisfies `48 * (1 - 6 u) ≤ x_ex` and `47.99 < x_ex`. -/
theorem lem_eone_tail_arg_bound {x_ex x_hat : ℝ} {δx : ℕ → ℝ}
    (hx_ex : 0 < x_ex)
    (hx_hat : x_hat = x_ex * ∏ i ∈ Finset.range 5, (1 + δx i))
    (hδx : ∀ i ∈ Finset.range 5, |δx i| ≤ unitRoundoff)
    (h48 : 48 ≤ x_hat) :
    48 * (1 - 6 * unitRoundoff) ≤ x_ex ∧ (4799 / 100 : ℝ) < x_ex := by
  have hu : 0 ≤ unitRoundoff := by unfold unitRoundoff; norm_num
  have h5u : ((5 : ℕ) : ℝ) * unitRoundoff < 1 := by unfold unitRoundoff; norm_num
  set P := ∏ i ∈ Finset.range 5, (1 + δx i)
  have hP_err : |P - 1| ≤ highamGamma unitRoundoff 5 := higham_prod_error_bound hu h5u hδx
  have hP_le : P ≤ 1 / (1 - (5 : ℝ) * unitRoundoff) := by
    have h1 : P - 1 ≤ highamGamma unitRoundoff 5 := (abs_le.mp hP_err).2
    have h2 : 1 + highamGamma unitRoundoff 5 = 1 / (1 - (5 : ℝ) * unitRoundoff) := by
      simpa using one_add_highamGamma_eq h5u
    linarith
  have h1_5u_pos : 0 < 1 - (5 : ℝ) * unitRoundoff := by unfold unitRoundoff; norm_num
  have hx_hat_le : x_hat ≤ x_ex / (1 - (5 : ℝ) * unitRoundoff) := by
    rw [hx_hat, show x_ex / (1 - (5 : ℝ) * unitRoundoff) =
        x_ex * (1 / (1 - (5 : ℝ) * unitRoundoff)) by ring]
    exact mul_le_mul_of_nonneg_left hP_le (le_of_lt hx_ex)
  have h48_div : 48 ≤ x_ex / (1 - (5 : ℝ) * unitRoundoff) := le_trans h48 hx_hat_le
  have h48_5u : 48 * (1 - (5 : ℝ) * unitRoundoff) ≤ x_ex := (le_div_iff₀ h1_5u_pos).mp h48_div
  have h48_6u : 48 * (1 - 6 * unitRoundoff) ≤ 48 * (1 - (5 : ℝ) * unitRoundoff) := by
    unfold unitRoundoff; norm_num
  have h4799 : (4799 / 100 : ℝ) < 48 * (1 - 6 * unitRoundoff) := by
    unfold unitRoundoff; norm_num
  exact ⟨le_trans h48_6u h48_5u, lt_of_lt_of_le h4799 (le_trans h48_6u h48_5u)⟩

/-- **Lemma 14 (`lem_eone`) `grid-fma.tsv` budget verification**: under the grid bounds
`b_table ≤ 1.076e-15`, `S_horner ≤ 4.4485`, and `b_tail ≤ 3e-23`, the 7-component error budget
satisfies `e1SevenPartBudget ≤ 1.794e-14 ≤ 4e-14 = e1Eps`. -/
theorem lem_eone_budget_le_eps {b_table S_horner b_tail : ℝ}
    (htab : b_table ≤ 1076 / (10 : ℝ) ^ 18)
    (hscale : S_horner ≤ 44485 / 10000)
    (htail : b_tail ≤ 3 / (10 : ℝ) ^ 23) :
    e1SevenPartBudget b_table S_horner b_tail ≤ 1794 / (10 : ℝ) ^ 17 ∧
      e1SevenPartBudget b_table S_horner b_tail ≤ e1Eps := by
  have hγ8_nonneg : 0 ≤ highamGamma unitRoundoff 8 := by
    unfold highamGamma unitRoundoff; norm_num
  have h2 : e1HalfStep ^ 5 / (5 * 120) ≤ 1516 / (10 : ℝ) ^ 18 := by
    unfold e1HalfStep; norm_num
  have h3a : highamGamma unitRoundoff 8 * S_horner ≤
      highamGamma unitRoundoff 8 * (44485 / 10000) :=
    mul_le_mul_of_nonneg_left hscale hγ8_nonneg
  have h3b : highamGamma unitRoundoff 8 * (44485 / 10000) ≤ 3952 / (10 : ℝ) ^ 18 := by
    unfold highamGamma unitRoundoff; norm_num
  have h4 : 3 / (2 : ℝ) ^ 48 + (58 / 100 : ℝ) * unitRoundoff ≤ 10723 / (10 : ℝ) ^ 18 := by
    unfold unitRoundoff; norm_num
  have h5 : highamGamma unitRoundoff 5 * (1 + highamGamma unitRoundoff 5) + unitRoundoff ≤
      667 / (10 : ℝ) ^ 18 := by
    unfold highamGamma unitRoundoff; norm_num
  have h6 : 1 / (2 : ℝ) ^ 61 ≤ 1 / (10 : ℝ) ^ 18 := by norm_num
  have h7 : b_tail ≤ 1 / (10 : ℝ) ^ 18 := by
    have : (3 / (10 : ℝ) ^ 23 : ℝ) ≤ 1 / (10 : ℝ) ^ 18 := by norm_num
    linarith
  have htot : e1SevenPartBudget b_table S_horner b_tail ≤ 1794 / (10 : ℝ) ^ 17 := by
    unfold e1SevenPartBudget
    have hsum : (1076 / (10 : ℝ) ^ 18) + (1516 / (10 : ℝ) ^ 18) + (3952 / (10 : ℝ) ^ 18) +
        (10723 / (10 : ℝ) ^ 18) + (667 / (10 : ℝ) ^ 18) + (1 / (10 : ℝ) ^ 18) +
        (1 / (10 : ℝ) ^ 18) ≤ 1794 / (10 : ℝ) ^ 17 := by norm_num
    linarith
  have heps : (1794 / (10 : ℝ) ^ 17 : ℝ) ≤ e1Eps := by unfold e1Eps; push_cast; norm_num
  exact ⟨htot, le_trans htot heps⟩

/-! ### Part III: Lemma 15 (`lem_round`) Summation and Rounding Propagation -/

/-- **Two-level block summation absolute error bound** (Lemma 15): combining inner block
absolute errors `|S_blk b - E_blk b| ≤ γ_in * M_blk b` (where `|E_blk b| ≤ M_blk b`) with
outer accumulation error `|S - ∑ S_blk b| ≤ γ_out * ∑ |S_blk b|` (`0 ≤ γ_out`) yields
`|S - ∑ E_blk b| ≤ (γ_out (1 + γ_in) + γ_in) * ∑ M_blk b`. -/
theorem two_level_block_sum_error_bound {B : Finset ℕ}
    {E_blk M_blk S_blk : ℕ → ℝ} {S γ_in γ_out : ℝ}
    (hγ_out : 0 ≤ γ_out)
    (hEM : ∀ b ∈ B, |E_blk b| ≤ M_blk b)
    (hinner : ∀ b ∈ B, |S_blk b - E_blk b| ≤ γ_in * M_blk b)
    (houter : |S - ∑ b ∈ B, S_blk b| ≤ γ_out * ∑ b ∈ B, |S_blk b|) :
    |S - ∑ b ∈ B, E_blk b| ≤ (γ_out * (1 + γ_in) + γ_in) * ∑ b ∈ B, M_blk b := by
  have hSblk_le : ∀ b ∈ B, |S_blk b| ≤ (1 + γ_in) * M_blk b := fun b hb => by
    have h1 : |S_blk b| ≤ |E_blk b| + |S_blk b - E_blk b| := by
      calc
        |S_blk b| = |E_blk b + (S_blk b - E_blk b)| := by congr 1; ring
        _ ≤ |E_blk b| + |S_blk b - E_blk b| := abs_add_le (E_blk b) (S_blk b - E_blk b)
    have h2 := hEM b hb
    have h3 := hinner b hb
    have hring : M_blk b + γ_in * M_blk b = (1 + γ_in) * M_blk b := by ring
    linarith
  have hsum_Sblk : ∑ b ∈ B, |S_blk b| ≤ (1 + γ_in) * ∑ b ∈ B, M_blk b := by
    calc
      ∑ b ∈ B, |S_blk b| ≤ ∑ b ∈ B, (1 + γ_in) * M_blk b := Finset.sum_le_sum hSblk_le
      _ = (1 + γ_in) * ∑ b ∈ B, M_blk b := (Finset.mul_sum B M_blk (1 + γ_in)).symm
  have houter' : |S - ∑ b ∈ B, S_blk b| ≤ γ_out * ((1 + γ_in) * ∑ b ∈ B, M_blk b) :=
    le_trans houter (mul_le_mul_of_nonneg_left hsum_Sblk hγ_out)
  have hinner_sum : |∑ b ∈ B, S_blk b - ∑ b ∈ B, E_blk b| ≤ γ_in * ∑ b ∈ B, M_blk b := by
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ b ∈ B, (S_blk b - E_blk b)| ≤ ∑ b ∈ B, |S_blk b - E_blk b| :=
        Finset.abs_sum_le_sum_abs _ B
      _ ≤ ∑ b ∈ B, γ_in * M_blk b := Finset.sum_le_sum hinner
      _ = γ_in * ∑ b ∈ B, M_blk b := (Finset.mul_sum B M_blk γ_in).symm
  have htri : |S - ∑ b ∈ B, E_blk b| ≤
      |S - ∑ b ∈ B, S_blk b| + |∑ b ∈ B, S_blk b - ∑ b ∈ B, E_blk b| :=
    abs_sub_le S (∑ b ∈ B, S_blk b) (∑ b ∈ B, E_blk b)
  have hrhs : γ_out * ((1 + γ_in) * ∑ b ∈ B, M_blk b) + γ_in * ∑ b ∈ B, M_blk b =
      (γ_out * (1 + γ_in) + γ_in) * ∑ b ∈ B, M_blk b := by ring
  linarith

/-- Separating the binary64 cast `d` of `2 * S` (`|d - 2 * S| ≤ u * |d|`) from 17-digit
decimal formatting `l1` of `d` (`|l1 - d| ≤ 10^{-16} * |l1|`) gives
`|l1 - 2 * S| ≤ (10^{-16} + u * (1 + 10^{-16})) * |l1|`. -/
theorem cast_and_print_error_bound {u S d l1 : ℝ}
    (hu : 0 ≤ u)
    (hcast : |d - 2 * S| ≤ u * |d|)
    (hprint : |l1 - d| ≤ (1 / (10 : ℝ) ^ 16) * |l1|) :
    |l1 - 2 * S| ≤ (1 / (10 : ℝ) ^ 16 + u * (1 + 1 / (10 : ℝ) ^ 16)) * |l1| := by
  have hd_le : |d| ≤ (1 + 1 / (10 : ℝ) ^ 16) * |l1| := by
    have h1 : |d| ≤ |l1| + |d - l1| := by
      calc
        |d| = |l1 + (d - l1)| := by congr 1; ring
        _ ≤ |l1| + |d - l1| := abs_add_le l1 (d - l1)
    have h2 : |d - l1| = |l1 - d| := abs_sub_comm d l1
    have hring : |l1| + (1 / (10 : ℝ) ^ 16) * |l1| = (1 + 1 / (10 : ℝ) ^ 16) * |l1| := by ring
    linarith
  have hcast' : |d - 2 * S| ≤ u * ((1 + 1 / (10 : ℝ) ^ 16) * |l1|) :=
    le_trans hcast (mul_le_mul_of_nonneg_left hd_le hu)
  have htri : |l1 - 2 * S| ≤ |l1 - d| + |d - 2 * S| := abs_sub_le l1 d (2 * S)
  have hrhs : (1 / (10 : ℝ) ^ 16) * |l1| + u * ((1 + 1 / (10 : ℝ) ^ 16) * |l1|) =
      (1 / (10 : ℝ) ^ 16 + u * (1 + 1 / (10 : ℝ) ^ 16)) * |l1| := by ring
  linarith

/-- **Lemma 15 (`lem_round`) rounding-error propagation**: combining per-term `E_1` bounds
`|v_k - E_k| ≤ ε`, 3-rounding perturbations `|θ_k| ≤ γ_3(u)`, exact weight/weighted-sum bounds
`∑ |w_k| ≤ W*` and `∑ |w_k| E_k ≤ A*`, two-level block-summation error
`|S - ∑ t_k| ≤ ρ ∑ |t_k|`, binary64 cast error `|d - 2 S| ≤ u |d|`, and 17-digit formatting
error `|l1 - d| ≤ 10^{-16} |l1|` proves `|l1 - 2 ∑_{k ∈ I} χ_k w_k E_k| ≤ roundBound`. -/
theorem lem_round_propagation {I : Finset ℕ} {β : ℕ}
    {u ε W_star A_star S d l1 : ℝ}
    {χ w E v θ t : ℕ → ℝ}
    (hu : 0 ≤ u)
    (h1023 : (1023 : ℝ) * u < 1)
    (hβ : ((β + 1 : ℕ) : ℝ) * u < 1)
    (hε : 0 ≤ ε)
    (hχ : ∀ k ∈ I, |χ k| ≤ 1)
    (hE : ∀ k ∈ I, 0 ≤ E k)
    (hW : ∑ k ∈ I, |w k| ≤ W_star)
    (hA : ∑ k ∈ I, |w k| * E k ≤ A_star)
    (hv : ∀ k ∈ I, |v k - E k| ≤ ε)
    (hθ : ∀ k ∈ I, |θ k| ≤ highamGamma u 3)
    (ht : ∀ k ∈ I, t k = χ k * w k * v k * (1 + θ k))
    (hS : |S - ∑ k ∈ I, t k| ≤ roundRho u β * ∑ k ∈ I, |t k|)
    (hcast : |d - 2 * S| ≤ u * |d|)
    (hprint : |l1 - d| ≤ (1 / (10 : ℝ) ^ 16) * |l1|) :
    |l1 - 2 * ∑ k ∈ I, χ k * w k * E k| ≤ roundBound u ε W_star A_star l1 β := by
  have h3u : ((3 : ℕ) : ℝ) * u < 1 := by push_cast; linarith
  have h1023' : ((1023 : ℕ) : ℝ) * u < 1 := by norm_num; linarith
  have hγ3 : 0 ≤ highamGamma u 3 := highamGamma_nonneg hu h3u
  have hγ1023 : 0 ≤ highamGamma u 1023 := highamGamma_nonneg hu h1023'
  have hγβ : 0 ≤ highamGamma u (β + 1) := highamGamma_nonneg hu hβ
  have hρ : 0 ≤ roundRho u β := by
    unfold roundRho
    exact add_nonneg (mul_nonneg hγβ (by linarith)) hγ1023
  have h1γ3 : 0 ≤ 1 + highamGamma u 3 := by linarith
  have hterm_abs : ∀ k ∈ I, |t k| ≤ (1 + highamGamma u 3) * (|w k| * E k + ε * |w k|) :=
    fun k hk => by
      have hv_abs : |v k| ≤ E k + ε := by
        have h1 : |v k| ≤ |E k| + |v k - E k| := by
          calc
            |v k| = |E k + (v k - E k)| := by congr 1; ring
            _ ≤ |E k| + |v k - E k| := abs_add_le (E k) (v k - E k)
        rw [abs_of_nonneg (hE k hk)] at h1
        linarith [hv k hk]
      have h1θ_abs : |1 + θ k| ≤ 1 + highamGamma u 3 := by
        have h1 : |1 + θ k| ≤ |1| + |θ k| := abs_add_le 1 (θ k)
        simp only [abs_one] at h1
        linarith [hθ k hk]
      have hχw : |χ k * w k| ≤ |w k| := by
        rw [abs_mul]
        calc
          |χ k| * |w k| ≤ 1 * |w k| := mul_le_mul_of_nonneg_right (hχ k hk) (abs_nonneg _)
          _ = |w k| := one_mul _
      rw [ht k hk, abs_mul, abs_mul]
      have h12 : |χ k * w k| * |v k| ≤ |w k| * (E k + ε) :=
        mul_le_mul hχw hv_abs (abs_nonneg _) (abs_nonneg _)
      have h123 : |χ k * w k| * |v k| * |1 + θ k| ≤
          |w k| * (E k + ε) * (1 + highamGamma u 3) :=
        mul_le_mul h12 h1θ_abs (abs_nonneg _)
          (mul_nonneg (abs_nonneg _) (add_nonneg (hE k hk) hε))
      calc
        |χ k * w k| * |v k| * |1 + θ k|
            ≤ |w k| * (E k + ε) * (1 + highamGamma u 3) := h123
        _ = (1 + highamGamma u 3) * (|w k| * E k + ε * |w k|) := by ring
  have hsum_abs_t : ∑ k ∈ I, |t k| ≤ (1 + highamGamma u 3) * (A_star + ε * W_star) := by
    calc
      ∑ k ∈ I, |t k|
          ≤ ∑ k ∈ I, (1 + highamGamma u 3) * (|w k| * E k + ε * |w k|) :=
            Finset.sum_le_sum hterm_abs
      _ = (1 + highamGamma u 3) * ∑ k ∈ I, (|w k| * E k + ε * |w k|) :=
            (Finset.mul_sum I _ (1 + highamGamma u 3)).symm
      _ = (1 + highamGamma u 3) * ((∑ k ∈ I, |w k| * E k) + ε * ∑ k ∈ I, |w k|) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum I (fun k => |w k|) ε]
      _ ≤ (1 + highamGamma u 3) * (A_star + ε * W_star) :=
            mul_le_mul_of_nonneg_left (add_le_add hA (mul_le_mul_of_nonneg_left hW hε)) h1γ3
  have hterm_err : ∀ k ∈ I,
      |t k - χ k * w k * E k| ≤
        ε * (1 + highamGamma u 3) * |w k| + highamGamma u 3 * (|w k| * E k) :=
    fun k hk => by
      have h1θ_abs : |1 + θ k| ≤ 1 + highamGamma u 3 := by
        have h1 : |1 + θ k| ≤ |1| + |θ k| := abs_add_le 1 (θ k)
        simp only [abs_one] at h1
        linarith [hθ k hk]
      have hχw : |χ k * w k| ≤ |w k| := by
        rw [abs_mul]
        calc
          |χ k| * |w k| ≤ 1 * |w k| := mul_le_mul_of_nonneg_right (hχ k hk) (abs_nonneg _)
          _ = |w k| := one_mul _
      have hid : t k - χ k * w k * E k =
          (χ k * w k) * ((v k - E k) * (1 + θ k) + θ k * E k) := by
        rw [ht k hk]
        ring
      have hinner_abs : |(v k - E k) * (1 + θ k) + θ k * E k| ≤
          ε * (1 + highamGamma u 3) + highamGamma u 3 * E k := by
        have h1 : |(v k - E k) * (1 + θ k) + θ k * E k| ≤
            |(v k - E k) * (1 + θ k)| + |θ k * E k| := abs_add_le _ _
        have h2 : |(v k - E k) * (1 + θ k)| ≤ ε * (1 + highamGamma u 3) := by
          rw [abs_mul]
          exact mul_le_mul (hv k hk) h1θ_abs (abs_nonneg _) hε
        have h3 : |θ k * E k| ≤ highamGamma u 3 * E k := by
          rw [abs_mul, abs_of_nonneg (hE k hk)]
          exact mul_le_mul_of_nonneg_right (hθ k hk) (hE k hk)
        linarith
      rw [hid, abs_mul]
      calc
        |χ k * w k| * |(v k - E k) * (1 + θ k) + θ k * E k|
            ≤ |w k| * (ε * (1 + highamGamma u 3) + highamGamma u 3 * E k) :=
              mul_le_mul hχw hinner_abs (abs_nonneg _) (abs_nonneg _)
        _ = ε * (1 + highamGamma u 3) * |w k| + highamGamma u 3 * (|w k| * E k) := by ring
  have hsum_err_t : |∑ k ∈ I, t k - ∑ k ∈ I, χ k * w k * E k| ≤
      ε * (1 + highamGamma u 3) * W_star + highamGamma u 3 * A_star := by
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ k ∈ I, (t k - χ k * w k * E k)|
          ≤ ∑ k ∈ I, |t k - χ k * w k * E k| := Finset.abs_sum_le_sum_abs _ I
      _ ≤ ∑ k ∈ I, (ε * (1 + highamGamma u 3) * |w k| + highamGamma u 3 * (|w k| * E k)) :=
            Finset.sum_le_sum hterm_err
      _ = ε * (1 + highamGamma u 3) * (∑ k ∈ I, |w k|) +
            highamGamma u 3 * (∑ k ∈ I, |w k| * E k) := by
            rw [Finset.sum_add_distrib,
              ← Finset.mul_sum I (fun k => |w k|) (ε * (1 + highamGamma u 3)),
              ← Finset.mul_sum I (fun k => |w k| * E k) (highamGamma u 3)]
      _ ≤ ε * (1 + highamGamma u 3) * W_star + highamGamma u 3 * A_star :=
            add_le_add (mul_le_mul_of_nonneg_left hW (mul_nonneg hε h1γ3))
              (mul_le_mul_of_nonneg_left hA hγ3)
  have hcp := cast_and_print_error_bound hu hcast hprint
  have hS' : |S - ∑ k ∈ I, t k| ≤
      roundRho u β * ((1 + highamGamma u 3) * (A_star + ε * W_star)) :=
    le_trans hS (mul_le_mul_of_nonneg_left hsum_abs_t hρ)
  have htele : l1 - 2 * ∑ k ∈ I, χ k * w k * E k =
      (l1 - 2 * S) + 2 * (S - ∑ k ∈ I, t k) + 2 * (∑ k ∈ I, t k - ∑ k ∈ I, χ k * w k * E k) := by
    ring
  have htri : |l1 - 2 * ∑ k ∈ I, χ k * w k * E k| ≤
      |l1 - 2 * S| + 2 * |S - ∑ k ∈ I, t k| + 2 * |∑ k ∈ I, t k - ∑ k ∈ I, χ k * w k * E k| := by
    rw [htele]
    have h1 := abs_add_le ((l1 - 2 * S) + 2 * (S - ∑ k ∈ I, t k))
      (2 * (∑ k ∈ I, t k - ∑ k ∈ I, χ k * w k * E k))
    have h2 := abs_add_le (l1 - 2 * S) (2 * (S - ∑ k ∈ I, t k))
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h1 h2
    linarith
  have hrhs :
      (1 / (10 : ℝ) ^ 16 + u * (1 + 1 / (10 : ℝ) ^ 16)) * |l1| +
      2 * (roundRho u β * ((1 + highamGamma u 3) * (A_star + ε * W_star))) +
      2 * (ε * (1 + highamGamma u 3) * W_star + highamGamma u 3 * A_star) =
      roundBound u ε W_star A_star l1 β := by
    unfold roundBound
    push_cast
    ring
  linarith

/-- **Lemma 15 (`lem_round`) end-to-end specialization from `0 ≤ E_k ≤ E_max` and 3 elementary
per-term roundings**: discharges `A* = E_max * W*` (matching `A* = (μ + e^{-1}) W*`) and
`|θ_k| ≤ γ_3(u)` via `higham_prod_error_bound`, concluding
`|l1 - 2 ∑_{k ∈ I} χ_k w_k E_k| ≤ roundBound u ε W_star (E_max * W_star) l1 β`. -/
theorem lem_round_of_e1_bound {I : Finset ℕ} {β : ℕ}
    {u ε W_star E_max S d l1 : ℝ}
    {χ w E v t : ℕ → ℝ} {δ : ℕ → ℕ → ℝ}
    (hu : 0 ≤ u)
    (h1023 : (1023 : ℝ) * u < 1)
    (hβ : ((β + 1 : ℕ) : ℝ) * u < 1)
    (hε : 0 ≤ ε)
    (hEmax : 0 ≤ E_max)
    (hχ : ∀ k ∈ I, |χ k| ≤ 1)
    (hE : ∀ k ∈ I, 0 ≤ E k ∧ E k ≤ E_max)
    (hW : ∑ k ∈ I, |w k| ≤ W_star)
    (hv : ∀ k ∈ I, |v k - E k| ≤ ε)
    (hδ : ∀ k ∈ I, ∀ i ∈ Finset.range 3, |δ k i| ≤ u)
    (ht : ∀ k ∈ I, t k = χ k * w k * v k * ∏ i ∈ Finset.range 3, (1 + δ k i))
    (hS : |S - ∑ k ∈ I, t k| ≤ roundRho u β * ∑ k ∈ I, |t k|)
    (hcast : |d - 2 * S| ≤ u * |d|)
    (hprint : |l1 - d| ≤ (1 / (10 : ℝ) ^ 16) * |l1|) :
    |l1 - 2 * ∑ k ∈ I, χ k * w k * E k| ≤ roundBound u ε W_star (E_max * W_star) l1 β := by
  have h3u : ((3 : ℕ) : ℝ) * u < 1 := by push_cast; linarith
  have hA : ∑ k ∈ I, |w k| * E k ≤ E_max * W_star := by
    calc
      ∑ k ∈ I, |w k| * E k ≤ ∑ k ∈ I, |w k| * E_max :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hE k hk).2 (abs_nonneg _)
      _ = (∑ k ∈ I, |w k|) * E_max := (Finset.sum_mul I (fun k => |w k|) E_max).symm
      _ ≤ W_star * E_max := mul_le_mul_of_nonneg_right hW hEmax
      _ = E_max * W_star := mul_comm _ _
  let θ : ℕ → ℝ := fun k => (∏ i ∈ Finset.range 3, (1 + δ k i)) - 1
  have hθ : ∀ k ∈ I, |θ k| ≤ highamGamma u 3 := fun k hk =>
    higham_prod_error_bound hu h3u (hδ k hk)
  have ht' : ∀ k ∈ I, t k = χ k * w k * v k * (1 + θ k) := fun k hk => by
    rw [ht k hk]
    dsimp only [θ]
    ring
  exact lem_round_propagation hu h1023 hβ hε hχ (fun k hk => (hE k hk).1)
    hW hA hv hθ ht' hS hcast hprint

/-- **Tail + rounding combination**: combining a truncation tail bound `|L' - S_trunc| ≤ T_bound`
with a rounding bound `|l1 - S_trunc| ≤ R_bound` yields `|L' - l1| ≤ T_bound + R_bound`, and if
`4 * (T_bound + R_bound) < |l1|` (`0 ≤ T_bound`, `0 ≤ R_bound`), then `L' ≠ 0` and
`3 * (T_bound + R_bound) < |L'|`. -/
theorem lem_round_tail_flag_sound {L' S_trunc l1 T_bound R_bound : ℝ}
    (hT0 : 0 ≤ T_bound) (hR0 : 0 ≤ R_bound)
    (htail : |L' - S_trunc| ≤ T_bound)
    (hround : |l1 - S_trunc| ≤ R_bound)
    (hgap : 4 * (T_bound + R_bound) < |l1|) :
    L' ≠ 0 ∧ 3 * (T_bound + R_bound) < |L'| := by
  have herr : |L' - l1| ≤ T_bound + R_bound := by
    have h1 := abs_sub_le L' S_trunc l1
    rw [abs_sub_comm S_trunc l1] at h1
    linarith
  have htri : |l1| - |L'| ≤ |L' - l1| := by
    have h1 := abs_sub_abs_le_abs_sub l1 L'
    rwa [abs_sub_comm] at h1
  have hlow : 3 * (T_bound + R_bound) < |L'| := by linarith
  have hpos : 0 < |L'| := by linarith
  exact ⟨abs_pos.mp hpos, hlow⟩

end CongruentNumbers
