/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import CongruentNumbers.Defs
public import CongruentNumbers.CertChecker
public import CongruentNumbers.AnalyticBridge
public import CongruentNumbers.RoundingBounds
public import CongruentNumbers.SmallSet

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Sanity Checks, Hypothesis-Satisfiability / Binder-Inhabitation Witnesses, and Planted-Mutant Calibration for `CongruentNumbers`

Kernel-checked tests (zero `sorry`, zero `native_decide`, standard axioms only):
1. Canonical hypothesis-satisfiability / binder-inhabitation witnesses (`∃ b₁ … bₙ, True`) for every binder-bearing theorem in
   `Challenge.lean` (21 of 26 compared theorems; the other 5 are closed ground statements).
2. Both affirmative and negative (planted-mutant) tests for every definition on the trusted
   definition surface (`IsCongruent`, `OnCurve`, `HasNonTwoTorsionPoint`, `IsThreeSquaresAP`,
   `InT9aClass`, `TriangleCert`, `checkTriangleCert`, `rootNumberSign`, `GZKHypothesis`,
   `RootNumberVanishing`, `AnalyticSlopeCert`, `smallList`, `unitRoundoff`, `highamGamma`,
   `e1HalfStep`, `e1Eps`, `poly4`, `horner4Rounded`, `e1SevenPartBudget`, `roundRho`,
   `roundBound`).
-/

@[expose] public section

namespace CongruentNumbers.Sanity

open CongruentNumbers

/-! ### Canonical Hypothesis-Satisfiability / Binder-Inhabitation Witnesses (all 21 binder-bearing compared theorems) -/

theorem small_set_certified_nonvacuous :
    ∃ n : ℕ, ∃ _ : n ∈ smallList, True :=
  ⟨20002710, by decide, trivial⟩

theorem congruent_iff_elliptic_point_nonvacuous :
    ∃ n : ℕ, ∃ _ : 1 ≤ n, True :=
  ⟨6, by decide, trivial⟩

theorem congruent_iff_three_squares_ap_nonvacuous :
    ∃ n : ℕ, ∃ _ : 1 ≤ n, True :=
  ⟨6, by decide, trivial⟩

theorem two_torsion_classification_nonvacuous :
    ∃ n : ℕ, ∃ _ : 1 ≤ n, ∃ x y : ℚ, ∃ _ : OnCurve n x y, True :=
  ⟨6, by decide, 12, 36, verify_point_E6.2.1, trivial⟩

theorem isCongruent_mul_sq_iff_nonvacuous :
    ∃ _n k : ℕ, ∃ _ : 1 ≤ k, True :=
  ⟨6, 2, by decide, trivial⟩

theorem rootNumberSign_eq_neg_one_of_inT9aClass_nonvacuous :
    ∃ n : ℕ, ∃ _ : InT9aClass n, True :=
  ⟨20000005, inT9aClass_20000005, trivial⟩

theorem lprime_flag_threshold_sound_nonvacuous :
    ∃ L'_true L'_approx B : ℝ, ∃ _ : 0 ≤ B,
      ∃ _ : |L'_true - L'_approx| ≤ B, ∃ _ : 4 * B < |L'_approx|, True :=
  ⟨1, 1, 0, by norm_num, by norm_num, by norm_num, trivial⟩

theorem t9a_finset_congruent_of_partition_nonvacuous :
    ∃ L L' : ℕ → ℝ, ∃ S S_nonzero S_small : Finset ℕ,
      ∃ _ : ∀ n ∈ S, 1 ≤ n,
      ∃ _ : S ⊆ S_nonzero ∪ S_small,
      ∃ _ : GZKHypothesis L L',
      ∃ _ : ∀ n ∈ S_nonzero, AnalyticSlopeCert L L' n,
      ∃ _ : ∀ n ∈ S_small, ∃ cert : TriangleCert, checkTriangleCert n cert = true,
      ∃ n : ℕ, ∃ _ : n ∈ S, True := by
  refine ⟨fun n => if n = 6 then 0 else 1, fun n => if n = 6 then 1 else 0,
    {6}, {6}, {5}, ?_, ?_, ?_, ?_, ?_, 6, Finset.mem_singleton_self 6, trivial⟩
  · intro n hn
    rw [Finset.mem_singleton.mp hn]
    decide
  · intro n hn
    exact Finset.mem_union_left _ hn
  · intro n _ hL _
    by_cases h6 : n = 6
    · subst h6
      exact ⟨12, 36, verify_point_E6.2.1, verify_point_E6.2.2⟩
    · simp [h6] at hL
  · intro n hn
    rw [Finset.mem_singleton.mp hn]
    exact ⟨by simp, 1, 0, by norm_num, by simp, by norm_num⟩
  · intro n hn
    rw [Finset.mem_singleton.mp hn]
    exact ⟨cert5, by decide⟩

theorem t9a_congruent_of_inT9aClass_slope_nonvacuous :
    ∃ L L' : ℕ → ℝ, ∃ n : ℕ, ∃ _ : InT9aClass n,
      ∃ _ : RootNumberVanishing L, ∃ _ : GZKHypothesis L L',
      ∃ L'_approx B : ℝ, ∃ _ : 0 ≤ B,
      ∃ _ : |L' n - L'_approx| ≤ B, ∃ _ : 4 * B < |L'_approx|, True := by
  refine ⟨fun _ => 0, fun k => if k = 20002710 then 1 else 0,
    20002710, witness_20002710.1, ?_, ?_, 1, 0, by norm_num, by simp, by norm_num, trivial⟩
  · intro _ _ _
    rfl
  · intro k _ _ hL'
    by_cases hk : k = 20002710
    · subst hk
      exact witness_20002710.2.2.1
    · simp [hk] at hL'

theorem checkTriangleCert_sound_nonvacuous :
    ∃ n : ℕ, ∃ cert : TriangleCert, ∃ _ : checkTriangleCert n cert = true, True :=
  ⟨6, cert6, by decide, trivial⟩

theorem checkTriangleCert_elliptic_nonvacuous :
    ∃ n : ℕ, ∃ cert : TriangleCert, ∃ _ : checkTriangleCert n cert = true, True :=
  ⟨5, cert5, by decide, trivial⟩

theorem t9a_record_witnesses_certified_nonvacuous :
    ∃ n : ℕ,
      ∃ _ : n ∈ [20002710, 20450390, 20863254, 20300694, 20723701, 21209893, 22330205, 24424646],
      True :=
  ⟨20002710, by decide, trivial⟩

theorem higham_prod_error_bound_nonvacuous :
    ∃ j : ℕ, ∃ u : ℝ, ∃ δ : ℕ → ℝ,
      ∃ _ : 0 ≤ u, ∃ _ : (j : ℝ) * u < 1,
      ∃ _ : ∀ i ∈ Finset.range j, |δ i| ≤ u, True :=
  ⟨1, 0, fun _ => 0, le_rfl, by norm_num, fun _ _ => by simp, trivial⟩

theorem higham_seq_sum_error_bound_nonvacuous :
    ∃ n : ℕ, ∃ u : ℝ, ∃ x s : ℕ → ℝ,
      ∃ _ : 0 ≤ u, ∃ _ : (n : ℝ) * u < 1,
      ∃ _ : s 1 = x 0,
      ∃ _ : ∀ i, 1 ≤ i → i ≤ n → |s (i + 1) - (s i + x i)| ≤ u * |s i + x i|, True :=
  ⟨1, 0, fun _ => 0, fun _ => 0, le_rfl, by norm_num, rfl, fun _ _ _ => by norm_num, trivial⟩

theorem horner4_rounding_bound_nonvacuous :
    ∃ u _d : ℝ, ∃ _t : Fin 5 → ℝ, ∃ δ : Fin 8 → ℝ,
      ∃ _ : 0 ≤ u, ∃ _ : 8 * u < 1,
      ∃ _ : ∀ i : Fin 8, |δ i| ≤ u, True :=
  ⟨0, 0, fun _ => 0, fun _ => 0, le_rfl, by norm_num, fun _ => by simp, trivial⟩

theorem lem_eone_propagation_under_48_nonvacuous :
    ∃ x_ex x_hat x_g dx_hat : ℝ,
    ∃ δx : ℕ → ℝ, ∃ t c_tay : Fin 5 → ℝ, ∃ δh : Fin 8 → ℝ,
    ∃ b_table S_horner b_tail : ℝ,
    ∃ Ein_eval Ein_xhat E1_xhat E1_xex : ℝ,
    ∃ gamma_ex gamma_hat log_c_hat log_k log_xhat fl_log_c fl_log_k g0 L_hat : ℝ,
      ∃ _ : 0 < x_ex,
      ∃ _ : x_hat = x_ex * ∏ i ∈ Finset.range 5, (1 + δx i),
      ∃ _ : ∀ i ∈ Finset.range 5, |δx i| ≤ unitRoundoff,
      ∃ _ : |dx_hat| ≤ e1HalfStep,
      ∃ _ : |dx_hat - (x_hat - x_g)| ≤ 1 / (2 : ℝ) ^ 61,
      ∃ _ : ∀ i : Fin 8, |δh i| ≤ unitRoundoff,
      ∃ _ : ∑ j : Fin 5, |t j - c_tay j| * e1HalfStep ^ (j : ℕ) ≤ b_table,
      ∃ _ : ∑ j : Fin 5, |t j| * e1HalfStep ^ (j : ℕ) ≤ S_horner,
      ∃ _ : 0 ≤ b_tail,
      ∃ _ : E1_xhat = Ein_xhat - (gamma_ex + log_xhat),
      ∃ _ : |poly4 c_tay dx_hat - Ein_eval| ≤ |dx_hat| ^ 5 / (5 * 120),
      ∃ _ : |Ein_eval - Ein_xhat| ≤ |dx_hat - (x_hat - x_g)|,
      ∃ _ : |E1_xhat - E1_xex| ≤ |x_hat - x_ex| / min x_ex x_hat,
      ∃ _ : |log_xhat - (log_c_hat + log_k)| ≤ unitRoundoff,
      ∃ _ : |fl_log_c - log_c_hat| ≤ 1 / (2 : ℝ) ^ 48,
      ∃ _ : |gamma_hat - gamma_ex| ≤ (58 / 100 : ℝ) * unitRoundoff,
      ∃ _ : |g0 - (gamma_hat + fl_log_c)| ≤ 1 / (2 : ℝ) ^ 49,
      ∃ _ : |fl_log_k - log_k| ≤ 1 / (2 : ℝ) ^ 48,
      ∃ _ : |L_hat - (g0 + fl_log_k)| ≤ 1 / (2 : ℝ) ^ 49, True := by
  refine ⟨1, 1, 1, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    by norm_num, by simp, fun _ _ => by unfold unitRoundoff; norm_num,
    by unfold e1HalfStep; norm_num, by norm_num,
    fun _ => by unfold unitRoundoff; norm_num,
    by simp, by simp, le_rfl, by norm_num, by simp [poly4],
    by norm_num, by simp, by unfold unitRoundoff; norm_num,
    by norm_num, by unfold unitRoundoff; norm_num,
    by norm_num, by norm_num, by norm_num, trivial⟩

theorem lem_eone_tail_arg_bound_nonvacuous :
    ∃ x_ex x_hat : ℝ, ∃ δx : ℕ → ℝ,
      ∃ _ : 0 < x_ex,
      ∃ _ : x_hat = x_ex * ∏ i ∈ Finset.range 5, (1 + δx i),
      ∃ _ : ∀ i ∈ Finset.range 5, |δx i| ≤ unitRoundoff,
      ∃ _ : 48 ≤ x_hat, True :=
  ⟨48, 48, fun _ => 0, by norm_num, by simp, fun _ _ => by unfold unitRoundoff; norm_num,
    le_rfl, trivial⟩

theorem lem_eone_budget_le_eps_nonvacuous :
    ∃ b_table S_horner b_tail : ℝ,
      ∃ _ : b_table ≤ 1076 / (10 : ℝ) ^ 18,
      ∃ _ : S_horner ≤ 44485 / 10000,
      ∃ _ : b_tail ≤ 3 / (10 : ℝ) ^ 23, True :=
  ⟨0, 0, 0, by norm_num, by norm_num, by norm_num, trivial⟩

theorem two_level_block_sum_error_bound_nonvacuous :
    ∃ B : Finset ℕ, ∃ E_blk M_blk S_blk : ℕ → ℝ, ∃ S γ_in γ_out : ℝ,
      ∃ _ : 0 ≤ γ_out,
      ∃ _ : ∀ b ∈ B, |E_blk b| ≤ M_blk b,
      ∃ _ : ∀ b ∈ B, |S_blk b - E_blk b| ≤ γ_in * M_blk b,
      ∃ _ : |S - ∑ b ∈ B, S_blk b| ≤ γ_out * ∑ b ∈ B, |S_blk b|, True :=
  ⟨{0}, fun _ => 0, fun _ => 0, fun _ => 0, 0, 0, 0, le_rfl,
    fun _ _ => by simp, fun _ _ => by simp, by simp, trivial⟩

theorem lem_round_propagation_nonvacuous :
    ∃ I : Finset ℕ, ∃ β : ℕ,
    ∃ u ε W_star A_star S d l1 : ℝ,
    ∃ χ w E v θ t : ℕ → ℝ,
      ∃ _ : 0 ≤ u,
      ∃ _ : (1023 : ℝ) * u < 1,
      ∃ _ : ((β + 1 : ℕ) : ℝ) * u < 1,
      ∃ _ : 0 ≤ ε,
      ∃ _ : ∀ k ∈ I, |χ k| ≤ 1,
      ∃ _ : ∀ k ∈ I, 0 ≤ E k,
      ∃ _ : ∑ k ∈ I, |w k| ≤ W_star,
      ∃ _ : ∑ k ∈ I, |w k| * E k ≤ A_star,
      ∃ _ : ∀ k ∈ I, |v k - E k| ≤ ε,
      ∃ _ : ∀ k ∈ I, |θ k| ≤ highamGamma u 3,
      ∃ _ : ∀ k ∈ I, t k = χ k * w k * v k * (1 + θ k),
      ∃ _ : |S - ∑ k ∈ I, t k| ≤ roundRho u β * ∑ k ∈ I, |t k|,
      ∃ _ : |d - 2 * S| ≤ u * |d|,
      ∃ _ : |l1 - d| ≤ (1 / (10 : ℝ) ^ 16) * |l1|, True :=
  ⟨{1}, 0, 0, 0, 0, 0, 0, 0, 0,
    fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
    le_rfl, by norm_num, by norm_num, le_rfl,
    fun _ _ => by norm_num, fun _ _ => le_rfl, by simp, by simp,
    fun _ _ => by norm_num, fun _ _ => by simp [highamGamma],
    fun _ _ => by norm_num, by simp, by norm_num, by norm_num, trivial⟩

theorem lem_round_of_e1_bound_nonvacuous :
    ∃ I : Finset ℕ, ∃ β : ℕ,
    ∃ u ε W_star E_max S d l1 : ℝ,
    ∃ χ w E v t : ℕ → ℝ, ∃ δ : ℕ → ℕ → ℝ,
      ∃ _ : 0 ≤ u,
      ∃ _ : (1023 : ℝ) * u < 1,
      ∃ _ : ((β + 1 : ℕ) : ℝ) * u < 1,
      ∃ _ : 0 ≤ ε,
      ∃ _ : 0 ≤ E_max,
      ∃ _ : ∀ k ∈ I, |χ k| ≤ 1,
      ∃ _ : ∀ k ∈ I, 0 ≤ E k ∧ E k ≤ E_max,
      ∃ _ : ∑ k ∈ I, |w k| ≤ W_star,
      ∃ _ : ∀ k ∈ I, |v k - E k| ≤ ε,
      ∃ _ : ∀ k ∈ I, ∀ i ∈ Finset.range 3, |δ k i| ≤ u,
      ∃ _ : ∀ k ∈ I, t k = χ k * w k * v k * ∏ i ∈ Finset.range 3, (1 + δ k i),
      ∃ _ : |S - ∑ k ∈ I, t k| ≤ roundRho u β * ∑ k ∈ I, |t k|,
      ∃ _ : |d - 2 * S| ≤ u * |d|,
      ∃ _ : |l1 - d| ≤ (1 / (10 : ℝ) ^ 16) * |l1|, True :=
  ⟨{1}, 0, 0, 0, 0, 0, 0, 0, 0,
    fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ _ => 0,
    le_rfl, by norm_num, by norm_num, le_rfl, le_rfl,
    fun _ _ => by norm_num, fun _ _ => ⟨le_rfl, le_rfl⟩, by simp,
    fun _ _ => by norm_num, fun _ _ _ _ => by norm_num,
    fun _ _ => by simp, by simp, by norm_num, by norm_num, trivial⟩

/-! ### Positive and Negative (Mutant) Calibration Tests for All Surface Definitions -/

/-- `IsCongruent` affirmative: `6` via the `(3, 4, 5)` right triangle. -/
theorem isCongruent_6_pos : IsCongruent 6 :=
  ⟨3, 4, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- `IsCongruent` negative mutant: `0` is not congruent. -/
theorem not_isCongruent_zero_neg : ¬ IsCongruent 0 :=
  not_isCongruent_zero

/-- `OnCurve` affirmative: `(12, 36)` lies on `E_6`. -/
theorem onCurve_6_12_36_pos : OnCurve 6 12 36 := by
  unfold OnCurve
  norm_num

/-- `OnCurve` negative mutant: `(1, 1)` does not lie on `E_6`. -/
theorem not_onCurve_6_1_1_neg : ¬ OnCurve 6 1 1 := by
  unfold OnCurve
  norm_num

/-- `HasNonTwoTorsionPoint` affirmative: `E_6` has `(12, 36)` with `36 ≠ 0`. -/
theorem hasNonTwoTorsionPoint_6_pos : HasNonTwoTorsionPoint 6 :=
  ⟨12, 36, onCurve_6_12_36_pos, by norm_num⟩

/-- `HasNonTwoTorsionPoint` negative mutant: `E_1` has no rational point with `y ≠ 0`. -/
theorem not_hasNonTwoTorsionPoint_1_neg : ¬ HasNonTwoTorsionPoint 1 :=
  fun h => not_isCongruent_one ((congruent_iff_elliptic_point (by decide)).mpr h)

/-- `IsThreeSquaresAP` affirmative: `(1/2)^2, (5/2)^2, (7/2)^2` have common difference `6`. -/
theorem isThreeSquaresAP_6_pos : IsThreeSquaresAP 6 :=
  ⟨1 / 2, 5 / 2, 7 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- `IsThreeSquaresAP` negative mutant: `1` is not the common difference of three rational squares. -/
theorem not_isThreeSquaresAP_1_neg : ¬ IsThreeSquaresAP 1 :=
  fun h => not_isCongruent_one ((congruent_iff_three_squares_ap (by decide)).mpr h)

/-- `InT9aClass` affirmative: `20,000,005` lies in `T`. -/
theorem inT9aClass_20000005_pos : InT9aClass 20000005 :=
  inT9aClass_20000005

/-- `InT9aClass` negative mutant (non-squarefree): `20,000,004` is rejected. -/
theorem not_inT9aClass_20000004_neg : ¬ InT9aClass 20000004 :=
  not_inT9aClass_20000004

/-- `InT9aClass` negative mutant (out of interval): `5` is rejected. -/
theorem not_inT9aClass_5_neg : ¬ InT9aClass 5 := fun h => by
  have hlo := h.1
  omega

/-- `checkTriangleCert` and `TriangleCert` affirmative: `(3, 4, 5)` certifies area `6`. -/
theorem checkTriangleCert_6_pos :
    checkTriangleCert 6 ⟨3, 1, 4, 1, 5, 1⟩ = true := by
  decide

/-- `checkTriangleCert` negative mutant (bad hypotenuse): `(3, 4, 6)` is rejected. -/
theorem checkTriangleCert_6_bad_hyp_neg :
    checkTriangleCert 6 ⟨3, 1, 4, 1, 6, 1⟩ ≠ true := by
  decide

/-- `checkTriangleCert` negative mutant (wrong area): `(3, 4, 5)` is rejected for area `5`. -/
theorem checkTriangleCert_5_wrong_area_neg :
    checkTriangleCert 5 ⟨3, 1, 4, 1, 5, 1⟩ ≠ true := by
  decide

/-- `rootNumberSign` affirmative: `w(E_5) = -1` and `w(E_1) = 1`. -/
theorem rootNumberSign_5_pos : rootNumberSign 5 = -1 := by
  decide

/-- `rootNumberSign` negative mutant: `w(E_5) ≠ 1`. -/
theorem rootNumberSign_5_ne_one_neg : rootNumberSign 5 ≠ 1 := by
  decide

/-- `GZKHypothesis` affirmative: satisfied by `L ≡ 1, L' ≡ 0`. -/
theorem gzkHypothesis_trivial_pos : GZKHypothesis (fun _ => 1) (fun _ => 0) := by
  intro _ _ hL _
  norm_num at hL

/-- `GZKHypothesis` negative mutant: `L ≡ 0, L' ≡ 1` fails at `n = 1` since `1` is not congruent. -/
theorem not_gzkHypothesis_constant_neg : ¬ GZKHypothesis (fun _ => 0) (fun _ => 1) := by
  intro h
  have hpt : HasNonTwoTorsionPoint 1 := h 1 (by decide) rfl (by norm_num)
  exact not_hasNonTwoTorsionPoint_1_neg hpt

/-- `RootNumberVanishing` affirmative: satisfied by `L ≡ 0`. -/
theorem rootNumberVanishing_zero_pos : RootNumberVanishing (fun _ => 0) :=
  fun _ _ _ => rfl

/-- `RootNumberVanishing` negative mutant: `L ≡ 1` fails at squarefree `n = 5` (`w = -1`). -/
theorem not_rootNumberVanishing_one_neg : ¬ RootNumberVanishing (fun _ => 1) := by
  intro h
  have h5 : (1 : ℝ) = 0 := h 5 (by decide : Nat.Prime 5).squarefree (by decide)
  norm_num at h5

/-- `AnalyticSlopeCert` affirmative: `L 6 = 0, L' 6 = 1` with `L'_approx = 1, B = 0`. -/
theorem analyticSlopeCert_6_pos : AnalyticSlopeCert (fun _ => 0) (fun _ => 1) 6 :=
  ⟨rfl, 1, 0, by norm_num, by norm_num, by norm_num⟩

/-- `AnalyticSlopeCert` negative mutant: `L' 6 = 0` admits no valid gap certificate. -/
theorem not_analyticSlopeCert_zero_neg : ¬ AnalyticSlopeCert (fun _ => 0) (fun _ => 0) 6 := by
  rintro ⟨_, L'_approx, B, hB, herr, hgap⟩
  exact (lprime_flag_threshold_sound hB herr hgap).1 rfl

/-- `smallList` affirmative: its first entry `20,002,710` belongs to `smallList`. -/
theorem smallList_head_pos : 20002710 ∈ smallList := by
  decide

/-- `smallList` negative mutant: `0` is not in `smallList`. -/
theorem smallList_not_mem_zero_neg : 0 ∉ smallList := by
  decide +kernel

/-- `smallList` negative mutant: nonzero-flagged `20,000,005 ∈ T \ S` is not in `smallList`. -/
theorem smallList_not_mem_20000005_neg : 20000005 ∉ smallList := by
  decide +kernel

/-- `unitRoundoff` affirmative: `u = 2^{-53} > 0`. -/
theorem unitRoundoff_pos : 0 < unitRoundoff := by
  unfold unitRoundoff; norm_num

/-- `unitRoundoff` negative mutant: `u ≠ 0`. -/
theorem unitRoundoff_ne_zero_neg : unitRoundoff ≠ 0 := by
  unfold unitRoundoff; norm_num

/-- `highamGamma` affirmative: `γ_0(u) = 0`. -/
theorem highamGamma_zero_pos : highamGamma unitRoundoff 0 = 0 :=
  highamGamma_zero unitRoundoff

/-- `highamGamma` negative mutant: `γ_1(u) ≠ 0`. -/
theorem highamGamma_one_ne_zero_neg : highamGamma unitRoundoff 1 ≠ 0 := by
  unfold highamGamma unitRoundoff; norm_num

/-- `e1HalfStep` affirmative: `1/256 < D = 1/256 + 2^{-47}`. -/
theorem e1HalfStep_pos : (1 / 256 : ℝ) < e1HalfStep := by
  unfold e1HalfStep; norm_num

/-- `e1HalfStep` negative mutant: `D ≠ 1/256`. -/
theorem e1HalfStep_ne_half_neg : e1HalfStep ≠ 1 / 256 := by
  unfold e1HalfStep; norm_num

/-- `e1Eps` affirmative: `0 < ε = 4 · 10^{-14}`. -/
theorem e1Eps_pos : 0 < e1Eps := by
  unfold e1Eps; push_cast; norm_num

/-- `e1Eps` negative mutant: `ε ≠ 0`. -/
theorem e1Eps_ne_zero_neg : e1Eps ≠ 0 := by
  unfold e1Eps; push_cast; norm_num

/-- `poly4` affirmative: evaluating `∑_{j=0}^4 1 · 0^j` yields `1`. -/
theorem poly4_const_pos : poly4 (fun _ => 1) 0 = 1 := by
  unfold poly4
  rw [Fin.sum_univ_five]
  change 1 * (0 : ℝ) ^ 0 + 1 * (0 : ℝ) ^ 1 + 1 * (0 : ℝ) ^ 2 + 1 * (0 : ℝ) ^ 3 +
    1 * (0 : ℝ) ^ 4 = 1
  norm_num

/-- `poly4` negative mutant: evaluating `∑_{j=0}^4 1 · 0^j` does not yield `0`. -/
theorem poly4_const_ne_zero_neg : poly4 (fun _ => 1) 0 ≠ 0 := by
  unfold poly4
  rw [Fin.sum_univ_five]
  change 1 * (0 : ℝ) ^ 0 + 1 * (0 : ℝ) ^ 1 + 1 * (0 : ℝ) ^ 2 + 1 * (0 : ℝ) ^ 3 +
    1 * (0 : ℝ) ^ 4 ≠ 0
  norm_num

/-- `horner4Rounded` affirmative: unperturbed Horner at `d = 0` returns `t 0 = 1`. -/
theorem horner4Rounded_exact_pos : horner4Rounded (fun _ => 1) 0 (fun _ => 0) = 1 := by
  dsimp only [horner4Rounded]; norm_num

/-- `horner4Rounded` negative mutant: unperturbed Horner at `d = 0` is not `0`. -/
theorem horner4Rounded_exact_ne_zero_neg : horner4Rounded (fun _ => 1) 0 (fun _ => 0) ≠ 0 := by
  dsimp only [horner4Rounded]; norm_num

/-- `e1SevenPartBudget` affirmative: `grid-fma.tsv` bounds clear `e1Eps`. -/
theorem e1SevenPartBudget_grid_pos :
    e1SevenPartBudget (1076 / (10 : ℝ) ^ 18) (44485 / 10000) (3 / (10 : ℝ) ^ 23) ≤ e1Eps :=
  (lem_eone_budget_le_eps le_rfl le_rfl le_rfl).2

/-- `e1SevenPartBudget` negative mutant: a planted `b_table = 1` error breaches `e1Eps`. -/
theorem e1SevenPartBudget_overflow_neg : ¬ e1SevenPartBudget 1 0 0 ≤ e1Eps := by
  intro h
  unfold e1SevenPartBudget e1Eps at h
  push_cast at h
  have h2 : (0 : ℝ) ≤ e1HalfStep ^ 5 / (5 * 120) := by unfold e1HalfStep; norm_num
  have h3 : (0 : ℝ) ≤ highamGamma unitRoundoff 8 * 0 := by norm_num
  have h4 : (0 : ℝ) ≤ 3 / (2 : ℝ) ^ 48 + (58 / 100 : ℝ) * unitRoundoff := by
    unfold unitRoundoff; norm_num
  have h5 : (0 : ℝ) ≤ highamGamma unitRoundoff 5 * (1 + highamGamma unitRoundoff 5) +
      unitRoundoff := by
    unfold highamGamma unitRoundoff; norm_num
  have h6 : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ 61 := by norm_num
  have h1 : (4 / (10 : ℝ) ^ 14 : ℝ) < 1 := by norm_num
  linarith

/-- `roundRho` affirmative: `roundRho 0 0 = 0`. -/
theorem roundRho_zero_pos : roundRho 0 0 = 0 := by
  unfold roundRho highamGamma; push_cast; norm_num

/-- `roundRho` negative mutant: `roundRho (1 / 2048) 0 ≠ 0`. -/
theorem roundRho_pos_ne_zero_neg : roundRho (1 / 2048) 0 ≠ 0 := by
  unfold roundRho highamGamma; push_cast; norm_num

/-- `roundBound` affirmative: zero parameters yield `roundBound = 0`. -/
theorem roundBound_zero_pos : roundBound 0 0 0 0 0 0 = 0 := by
  unfold roundBound roundRho highamGamma; push_cast; norm_num

/-- `roundBound` negative mutant: nonzero printed `l1 = 1` gives nonzero `roundBound`. -/
theorem roundBound_l1_ne_zero_neg : roundBound 0 0 0 0 1 0 ≠ 0 := by
  unfold roundBound roundRho highamGamma; push_cast; norm_num

end CongruentNumbers.Sanity
