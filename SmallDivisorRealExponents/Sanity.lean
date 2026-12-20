/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SmallDivisorRealExponents
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace SmallDivisorRealExponents.Sanity

open SmallDivisorRealExponents

/-! ## Hypothesis-satisfiability witnesses for all 9 compared theorems -/

theorem witness_thm_closed_form :
    ∃ (r θ : ℝ) (_hr : 1 < r) (_hθ : 1 ≤ θ) (_hreg : 1 < θ ∨ (6 : ℝ) < (3 : ℝ) ^ r) (_n : ℕ), True :=
  ⟨2, 1, by norm_num, le_rfl, Or.inr (by norm_num), 4, trivial⟩

theorem witness_thm_exceptional_set_theta_one :
    ∃ (r : ℝ) (_hr1 : 1 < r) (_hr2 : (3 : ℝ) ^ r ≤ 6), True :=
  ⟨(3 : ℝ) / 2, by norm_num, by
    have h1 : ((3 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (3 : ℝ) ^ (3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    have h2 : (3 : ℝ) ^ (3 : ℝ) = 27 := by norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) ((3 : ℝ) / 2)], trivial⟩

theorem witness_thm_pod_formula_exact_and_finite :
    ∃ (r : ℝ) (_hr : 1 < r), True :=
  ⟨2, by norm_num, trivial⟩

theorem witness_thm_pod_formula_n3_n4 :
    ∃ (r : ℝ) (_hr : 1 < r), True :=
  ⟨2, by norm_num, trivial⟩

theorem witness_thm_pod_formula_n5_n6 :
    ∃ (x y : ℝ) (_hx : 1 < x) (_hxy : x < y), True :=
  ⟨2, 3, by norm_num, by norm_num, trivial⟩

theorem witness_thm_strict_closed_form :
    ∃ (r : ℝ) (_hr : 1 < r) (_n : ℕ), True :=
  ⟨2, by norm_num, 4, trivial⟩

theorem witness_thm_strict_int_cutoff :
    ∃ (r : ℕ) (_hr : 2 ≤ r) (n : ℕ) (_hn : 2 ≤ n), True :=
  ⟨2, le_rfl, 4, by omega, trivial⟩

theorem witness_thm_losing_positions :
    ∃ (r θ : ℝ) (_hr : 1 < r) (_hθ : 1 ≤ θ) (_n : ℕ), True :=
  ⟨2, 1, by norm_num, le_rfl, 2, trivial⟩

theorem witness_thm_saliquot_zone :
    ∃ (r θ : ℝ) (_hr : 1 < r) (_hθ0 : 0 < θ) (_hθ1 : θ < 1)
      (n : ℕ) (_hn1 : 1 ≤ n) (_hn : θ * (n : ℝ) ^ (r - 1) ≤ 1), True :=
  ⟨2, (1 : ℝ) / 2, by norm_num, by norm_num, by norm_num, 2, by omega, by norm_num, trivial⟩

/-! ## Affirmative and negative tests for every definition in Challenge.lean -/

theorem pos_mexAux : mexAux {0, 2} 0 2 = 1 := by decide
theorem neg_mexAux : mexAux {0, 2} 0 2 ≠ 0 := by decide

theorem pos_mex : mex {0, 2} = 1 := by decide
theorem neg_mex : mex {0, 1} ≠ 1 := by decide

theorem pos_legalDivs_four : 2 ∈ legalDivs 2 1 4 := by
  simp only [legalDivs, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
  norm_num

theorem neg_legalDivs_four : 4 ∉ legalDivs 2 1 4 := by
  simp only [legalDivs, Finset.mem_filter, Finset.mem_Icc, not_and]
  intro _ _
  norm_num

theorem pos_legalDivsStrict_two : 1 ∈ legalDivsStrict 2 2 := by
  simp only [legalDivsStrict, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
  norm_num

theorem neg_legalDivsStrict_four : 2 ∉ legalDivsStrict 2 4 := by
  simp only [legalDivsStrict, Finset.mem_filter, Finset.mem_Icc, not_and]
  intro _ _
  norm_num

theorem pos_grundyAux_zero : grundyAux (legalDivs 2 1) 0 0 = 0 := rfl
theorem neg_grundyAux_one : grundyAux (legalDivs 2 1) 1 1 ≠ 0 := by
  have h1 : legalDivs 2 1 1 = {1} := by
    ext d
    simp only [legalDivs, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, _, _⟩; omega
    · rintro rfl; exact ⟨⟨le_rfl, le_rfl⟩, dvd_refl 1, by norm_num⟩
  simp [grundyAux, h1, mex, mexAux]

theorem pos_grundy_zero : grundy 2 1 0 = 0 := rfl
theorem neg_grundy_one : grundy 2 1 1 ≠ 0 := neg_grundyAux_one

theorem pos_grundyStrict_one : grundyStrict 2 1 = 0 := by
  have h1 : legalDivsStrict 2 1 = ∅ := by
    ext d
    simp only [legalDivsStrict, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
    rintro ⟨h1, h2⟩ _
    have hd : d = 1 := by omega
    subst hd; norm_num
  simp [grundyStrict, grundyAux, h1, mex, mexAux]

theorem neg_grundyStrict_two : grundyStrict 2 2 ≠ 0 := by
  have h2 : legalDivsStrict 2 2 = {1} := by
    ext d
    simp only [legalDivsStrict, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, _, hlt⟩
      interval_cases d
      · rfl
      · norm_num at hlt
    · rintro rfl; exact ⟨⟨by omega, by omega⟩, one_dvd 2, by norm_num⟩
  have h1 : legalDivsStrict 2 1 = ∅ := by
    ext d
    simp only [legalDivsStrict, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
    rintro ⟨h1, h2⟩ _
    have hd : d = 1 := by omega
    subst hd; norm_num
  simp [grundyStrict, grundyAux, h2, h1, mex, mexAux]

theorem pos_ceilA : ceilA 2 1 1 = 2 := by
  unfold ceilA; norm_num

theorem neg_ceilA : ceilA 2 1 1 ≠ 1 := by
  rw [pos_ceilA]; decide

theorem pos_ceilB : ceilB 2 1 0 = 4 := by
  unfold ceilB; norm_num

theorem neg_ceilB : ceilB 2 1 0 ≠ 3 := by
  rw [pos_ceilB]; decide

theorem pos_levelLe_four : levelLe 2 1 4 = 1 := by
  have h : (Finset.range (4 + 1)).filter (fun k : ℕ => (2 : ℝ) ^ ((2 : ℝ) * (k : ℝ)) * 1 ≤ ((4 : ℕ) : ℝ)) = {0, 1} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hk, hle⟩; interval_cases k <;> simp_all <;> norm_num at hle
    · rintro (rfl | rfl) <;> refine ⟨by omega, by norm_num⟩
  unfold levelLe; rw [h]; decide

theorem neg_levelLe_four : levelLe 2 1 4 ≠ 2 := by
  rw [pos_levelLe_four]; decide

theorem pos_levelLt_four : levelLt 2 4 = 0 := by
  have h : (Finset.range (4 + 1)).filter (fun k : ℕ => (2 : ℝ) ^ ((2 : ℝ) * (k : ℝ)) < ((4 : ℕ) : ℝ)) = {0} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hk, hlt⟩; interval_cases k <;> simp_all <;> norm_num at hlt
    · rintro rfl; exact ⟨by omega, by norm_num⟩
  unfold levelLt; rw [h]; decide

theorem neg_levelLt_four : levelLt 2 4 ≠ 1 := by
  rw [pos_levelLt_four]; decide

theorem pos_closedFormCore : closedFormCore (fun _ => 2) (fun _ => 4) 1 4 = 2 := by
  have hv : padicValNat 2 4 = 2 := by
    have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h4, padicValNat.prime_pow]
  simp [closedFormCore, hv]

theorem neg_closedFormCore : closedFormCore (fun _ => 2) (fun _ => 4) 1 4 ≠ 1 := by
  rw [pos_closedFormCore]; decide

theorem pos_closedForm_zero : closedForm 2 1 0 = 0 := by
  unfold closedForm; norm_num

theorem neg_closedForm_one : closedForm 2 1 1 ≠ 0 := by
  have hL : levelLe 2 1 1 = 0 := by
    have h : (Finset.range (1 + 1)).filter (fun k : ℕ => (2 : ℝ) ^ ((2 : ℝ) * (k : ℝ)) * 1 ≤ ((1 : ℕ) : ℝ)) = {0} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hk, hle⟩; interval_cases k <;> simp_all
      · rintro rfl; exact ⟨by omega, by norm_num⟩
    unfold levelLe; rw [h]; decide
  have hA : ceilA 2 1 0 = 1 := by unfold ceilA; norm_num
  have hv : padicValNat 2 1 = 0 := by simp [padicValNat]
  simp [closedForm, closedFormCore, hL, hv, hA]

theorem pos_closedFormStrict_one : closedFormStrict 2 1 = 0 := by
  unfold closedFormStrict; decide

theorem neg_closedFormStrict_two : closedFormStrict 2 2 ≠ 0 := by
  have hL : levelLt 2 2 = 0 := by
    have h : (Finset.range (2 + 1)).filter (fun k : ℕ => (2 : ℝ) ^ ((2 : ℝ) * (k : ℝ)) < ((2 : ℕ) : ℝ)) = {0} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hk, hlt⟩; interval_cases k <;> simp_all <;> norm_num at hlt
      · rintro rfl; exact ⟨by omega, by norm_num⟩
    unfold levelLt; rw [h]; decide
  simp [closedFormStrict, closedFormCore, hL]

theorem pos_podFormula_three : podFormula 2 3 = 1 := by
  unfold podFormula; norm_num

theorem neg_podFormula_three : podFormula 2 3 ≠ 0 := by
  rw [pos_podFormula_three]; decide

theorem pos_inExcSet_six : inExcSet ((3 : ℝ) / 2) 6 := by
  refine ⟨?_, 0, ?_, Or.inl (by norm_num)⟩
  · have h1 : ((3 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (3 : ℝ) ^ (3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    have h2 : (3 : ℝ) ^ (3 : ℝ) = 27 := by norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) ((3 : ℝ) / 2)]
  · have h : Nat.floor (1 / ((3 : ℝ) / 2 - 1)) = 2 := by norm_num
    omega

theorem neg_inExcSet_two : ¬ inExcSet 2 6 := by
  rintro ⟨h, _⟩
  norm_num at h

end SmallDivisorRealExponents.Sanity
