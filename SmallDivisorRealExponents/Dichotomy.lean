/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SmallDivisorRealExponents.Exceptional
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace SmallDivisorRealExponents

open scoped Classical

/-! ## Theorem N1 & N2: Exact comparison and finiteness dichotomy -/

lemma grundy_eq_closedForm_of_not_inExcSet {r : ℝ} (hr : 1 < r) {n : ℕ} (hnot : ¬ inExcSet r n) :
    grundy r 1 n = closedForm r 1 n := by
  by_cases h6 : (6 : ℝ) < (3 : ℝ) ^ r
  · exact thm_closed_form r 1 hr le_rfl (Or.inr h6) n
  · push Not at h6
    exact (thm_exceptional_set_theta_one r hr h6).1 n hnot

lemma inExcSet_finite (r : ℝ) : { n : ℕ | inExcSet r n }.Finite := by
  set K := Nat.floor (1 / (r - 1))
  let S : Finset ℕ :=
    (Finset.range K).image (fun t => 6 * 2 ^ t) ∪
    (Finset.range K).image (fun t => 8 * 2 ^ t) ∪
    (Finset.range K).image (fun t => 10 * 2 ^ t)
  refine Set.Finite.subset S.finite_toSet ?_
  rintro n ⟨_, t, ht, hcase⟩
  simp only [S, Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  rcases hcase with rfl | rfl | rfl
  · left; left; exact ⟨t, ht, rfl⟩
  · left; right; exact ⟨t, ht, rfl⟩
  · right; exact ⟨t, ht, rfl⟩

lemma pod_N1 {r : ℝ} (hr : 1 < r) {n : ℕ} (hn1 : 1 ≤ n) (hnot : ¬ inExcSet r n) :
    grundy r 1 n ≠ podFormula r n ↔
      (1 ≤ levelLe r 1 n ∧ levelLe r 1 n ≤ padicValNat 2 n ∧ Odd (ceilA r 1 (levelLe r 1 n))) ∨
      (padicValNat 2 n < levelLe r 1 n ∧ Odd (ceilA r 1 (padicValNat 2 n)) ∧
        Odd (ceilB r 1 (padicValNat 2 n)) ∧ n = 2 ^ padicValNat 2 n * ceilB r 1 (padicValNat 2 n)) := by
  rw [grundy_eq_closedForm_of_not_inExcSet hr hnot]
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  unfold closedForm closedFormCore podFormula
  rw [if_neg (not_lt.mpr hn_ge1)]
  set v := padicValNat 2 n
  set L := levelLe r 1 n
  by_cases hlt : (n : ℝ) < (2 : ℝ) ^ r
  · rw [if_pos hlt]
    have hL0 : L = 0 := by
      rw [levelLe_eq_iff hr le_rfl hn_ge1]
      exact ⟨by simpa using hn_ge1, by simpa using hlt⟩
    rw [hL0]
    have hA0 : ceilA r 1 0 = 1 := by rw [ceilA_zero]; simp
    have hmod : (if v < 0 then v + if Odd (ceilA r 1 v) ∧ Odd (ceilB r 1 v) ∧ n = 2 ^ v * ceilB r 1 v then 1 else 0
        else if v = 0 then 0 + if Odd (ceilA r 1 0) then 1 else 0
        else 0 + if Even (ceilA r 1 0) then 1 else 0) = n % 2 := by
      rw [if_neg (by omega : ¬ v < 0), hA0]
      by_cases hv0 : v = 0
      · rw [if_pos hv0]
        have hodd_n : Odd n := by
          apply Nat.not_even_iff_odd.mp
          rintro ⟨m, rfl⟩
          have hm1 : 1 ≤ m := by omega
          have h2m : m + m = 2 * m := by omega
          have := padicValNat_two_mul hm1
          rw [← h2m] at this; omega
        simp [Nat.odd_iff.mp hodd_n]
      · rw [if_neg hv0]
        have hdvd : 2 ∣ n := dvd_trans (dvd_pow_self 2 hv0) pow_padicValNat_dvd
        obtain ⟨m, rfl⟩ := hdvd
        simp
    rw [hmod]
    simp
  · push Not at hlt
    rw [if_neg (not_lt.mpr hlt)]
    have hL1 : 1 ≤ L := (levelLe_spec hr le_rfl hn_ge1).2 1 (by simpa using hlt)
    by_cases hvL : v < L
    · rw [if_pos hvL, min_eq_left (by omega : v ≤ L + 1)]
      have hnot_ge : ¬ (1 ≤ L ∧ L ≤ v ∧ Odd (ceilA r 1 L)) := by omega
      simp only [hnot_ge, false_or, hvL, true_and]
      split_ifs with hc <;> simp [hc]
    · by_cases heq : v = L
      · rw [if_neg hvL, if_pos heq, min_eq_left (by omega : v ≤ L + 1), heq]
        have hnot_lt : ¬ (L < L ∧ Odd (ceilA r 1 L) ∧ Odd (ceilB r 1 L) ∧ n = 2 ^ L * ceilB r 1 L) := by omega
        simp only [hnot_lt, or_false, hL1, le_rfl, true_and]
        split_ifs with hc <;> simp [hc]
      · have hvgt : L < v := by omega
        rw [if_neg hvL, if_neg heq, min_eq_right (by omega : L + 1 ≤ v)]
        have hnot_lt : ¬ (v < L ∧ Odd (ceilA r 1 v) ∧ Odd (ceilB r 1 v) ∧ n = 2 ^ v * ceilB r 1 v) := by omega
        simp only [hnot_lt, or_false, hL1, show L ≤ v by omega, true_and]
        by_cases hAe : Even (ceilA r 1 L)
        · have hAo : ¬ Odd (ceilA r 1 L) := Nat.not_odd_iff_even.mpr hAe
          rw [if_pos hAe]; simp [hAo]
        · have hAo : Odd (ceilA r 1 L) := Nat.not_even_iff_odd.mp hAe
          rw [if_neg hAe]; simp [hAo]

lemma exists_multiple_in_level {r : ℝ} (hr : 1 < r) {L : ℕ} (hL : 1 ≤ L) :
    ∃ n : ℕ, 1 ≤ n ∧ 2 ^ L ≤ n ∧ L ≤ padicValNat 2 n ∧ levelLe r 1 n = L := by
  have h2L_pos : (0 : ℝ) < ((2 ^ L : ℕ) : ℝ) := by positivity
  set q : ℕ := Nat.ceil ((2 : ℝ) ^ (r * (L : ℝ)) / ((2 ^ L : ℕ) : ℝ))
  have hq1 : 1 ≤ q := by
    have hgt : (1 : ℝ) < (2 : ℝ) ^ (r * (L : ℝ)) / ((2 ^ L : ℕ) : ℝ) := by
      rw [one_lt_div h2L_pos]
      have hcast : ((2 ^ L : ℕ) : ℝ) = (2 : ℝ) ^ (L : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
      rw [hcast]
      apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
      nlinarith
    exact Nat.le_of_lt (Nat.lt_ceil.mpr (by simpa using hgt))
  refine ⟨q * 2 ^ L, by have := Nat.one_le_two_pow (n := L); nlinarith,
    Nat.le_mul_of_pos_left _ (by omega), ?_, ?_⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact (padicValNat_dvd_iff_le (by have := Nat.one_le_two_pow (n := L); positivity)).mp (dvd_mul_left (2 ^ L) q)
  · have hlo : (2 : ℝ) ^ (r * (L : ℝ)) * 1 ≤ ((q * 2 ^ L : ℕ) : ℝ) := by
      rw [mul_one, Nat.cast_mul]
      have := Nat.le_ceil ((2 : ℝ) ^ (r * (L : ℝ)) / ((2 ^ L : ℕ) : ℝ))
      exact (div_le_iff₀ h2L_pos).mp this
    have hhi : ((q * 2 ^ L : ℕ) : ℝ) < (2 : ℝ) ^ (r * ((L + 1 : ℕ) : ℝ)) * 1 := by
      rw [mul_one, Nat.cast_mul]
      have hq_lt : (q : ℝ) < (2 : ℝ) ^ (r * (L : ℝ)) / ((2 ^ L : ℕ) : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hmul : (q : ℝ) * ((2 ^ L : ℕ) : ℝ) < (2 : ℝ) ^ (r * (L : ℝ)) + ((2 ^ L : ℕ) : ℝ) := by
        have := mul_lt_mul_of_pos_right hq_lt h2L_pos
        rw [add_mul, div_mul_cancel₀ _ (ne_of_gt h2L_pos), one_mul] at this
        exact this
      have h2L_lt : ((2 ^ L : ℕ) : ℝ) < (2 : ℝ) ^ (r * (L : ℝ)) := by
        have hcast : ((2 ^ L : ℕ) : ℝ) = (2 : ℝ) ^ (L : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
        rw [hcast]
        apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
        have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
        nlinarith
      have h2r_gt2 : (2 : ℝ) < (2 : ℝ) ^ r := by
        have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hr; simpa using this
      have hnext : (2 : ℝ) ^ (r * ((L + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ (r * (L : ℝ)) * (2 : ℝ) ^ r := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; push_cast; ring
      rw [hnext]
      have hpos := two_rpow_pos (r * (L : ℝ))
      nlinarith
    have hn_ge1 : (1 : ℝ) ≤ ((q * 2 ^ L : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (r * (L : ℝ)) :=
        Real.one_le_rpow (by norm_num) (mul_nonneg (by linarith) (Nat.cast_nonneg L))
      linarith
    exact (levelLe_eq_iff hr le_rfl hn_ge1).mpr ⟨hlo, hhi⟩

theorem thm_pod_formula_exact_and_finite (r : ℝ) (hr : 1 < r) :
    (∀ n : ℕ, 1 ≤ n → ¬ inExcSet r n → (grundy r 1 n ≠ podFormula r n ↔
      (1 ≤ levelLe r 1 n ∧ levelLe r 1 n ≤ padicValNat 2 n ∧ Odd (ceilA r 1 (levelLe r 1 n))) ∨
      (padicValNat 2 n < levelLe r 1 n ∧ Odd (ceilA r 1 (padicValNat 2 n)) ∧
        Odd (ceilB r 1 (padicValNat 2 n)) ∧ n = 2 ^ padicValNat 2 n * ceilB r 1 (padicValNat 2 n)))) ∧
    ({ n : ℕ | grundy r 1 n ≠ podFormula r n }.Finite ↔ { i : ℕ | Odd (ceilA r 1 i) }.Finite) := by
  refine ⟨fun n hn1 hnot => pod_N1 hr hn1 hnot, ?_⟩
  constructor
  · intro hfin
    by_contra hinf
    rw [Set.not_finite] at hinf
    have hExc := inExcSet_finite r
    obtain ⟨B, hB⟩ := (hfin.union hExc).bddAbove
    obtain ⟨L, hLodd, hLgt⟩ := hinf.exists_gt (max B 1)
    have hL1 : 1 ≤ L := by omega
    obtain ⟨n, hn1, h2L_le, hLv, hLn⟩ := exists_multiple_in_level hr hL1
    have hngt : B < n := by
      have : L < 2 ^ L := Nat.lt_two_pow_self
      omega
    have hnot_exc : ¬ inExcSet r n := fun hx => by
      have := hB (Or.inr hx); omega
    have hne : grundy r 1 n ≠ podFormula r n :=
      (pod_N1 hr hn1 hnot_exc).mpr (Or.inl ⟨by rw [hLn]; exact hL1, by rw [hLn]; exact hLv, by rw [hLn]; exact hLodd⟩)
    have := hB (Or.inl hne)
    omega
  · intro hfin
    obtain ⟨I, hI⟩ := hfin.bddAbove
    let S1 : Finset ℕ := Finset.range (Nat.ceil ((2 : ℝ) ^ (r * ((I + 1 : ℕ) : ℝ))) + 1)
    let S2 : Finset ℕ := (Finset.range (I + 1)).image (fun v => 2 ^ v * ceilB r 1 v)
    refine ((S1 ∪ S2).finite_toSet.union (inExcSet_finite r)).subset ?_
    intro n hne
    by_cases hn0 : n = 0
    · left; simp only [S1, Finset.mem_coe, Finset.mem_union, Finset.mem_range]; left; omega
    · by_cases hexc : inExcSet r n
      · exact Or.inr hexc
      · left
        have hcond := (pod_N1 hr (by omega) hexc).mp hne
        simp only [Finset.mem_coe, Finset.mem_union, S1, S2, Finset.mem_range, Finset.mem_image]
        rcases hcond with ⟨_, _, hLodd⟩ | ⟨_, hvodd, _, hneq⟩
        · left
          have hLle : levelLe r 1 n ≤ I := hI hLodd
          have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          have hlt := levelLe_lt_succ hr le_rfl hn_ge1
          have hpow : (2 : ℝ) ^ (r * ((levelLe r 1 n + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (r * ((I + 1 : ℕ) : ℝ)) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have : ((levelLe r 1 n + 1 : ℕ) : ℝ) ≤ ((I + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : levelLe r 1 n + 1 ≤ I + 1)
            nlinarith
          have hn_lt : (n : ℝ) < (2 : ℝ) ^ (r * ((I + 1 : ℕ) : ℝ)) := by linarith
          have : n < Nat.ceil ((2 : ℝ) ^ (r * ((I + 1 : ℕ) : ℝ))) := Nat.lt_ceil.mpr hn_lt
          omega
        · right
          have hvle : padicValNat 2 n ≤ I := hI hvodd
          exact ⟨padicValNat 2 n, by omega, hneq.symm⟩

/-! ## Theorem N3 & N4: Verbatim survival and swapped law -/

theorem thm_pod_formula_n3_n4 (r : ℝ) (hr : 1 < r) :
    (∀ b : ℕ, 1 ≤ b → (2 : ℝ) ^ r = (4 * b : ℕ) → ∀ n : ℕ, 1 ≤ n → grundy r 1 n = podFormula r n) ∧
    (∀ a : ℕ, 3 ≤ a → Odd a → (2 : ℝ) ^ r = (2 * a : ℕ) → ∀ n : ℕ, 1 ≤ n → grundy r 1 n =
      if padicValNat 2 n < levelLe r 1 n then padicValNat 2 n
      else if padicValNat 2 n = levelLe r 1 n then levelLe r 1 n + 1 else levelLe r 1 n) := by
  constructor
  · intro b hb h2r n hn1
    have h2r_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ r := by
      rw [h2r]; exact_mod_cast (by omega : 4 ≤ 4 * b)
    have hr2 : 2 ≤ r := by
      by_contra hlt; push Not at hlt
      have : (2 : ℝ) ^ r < (2 : ℝ) ^ (2 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
      norm_num at this; linarith
    have h3r6 : (6 : ℝ) < (3 : ℝ) ^ r := by
      have : (9 : ℝ) ≤ (3 : ℝ) ^ r := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hr2
        norm_num at this; exact this
      linarith
    have hnot_exc : ¬ inExcSet r n := fun h => by linarith [h.1]
    have h2rm1 : (2 : ℝ) ^ (r - 1) = ((2 * b : ℕ) : ℝ) := by
      have h := two_mul_rpow_sub_one r
      rw [h2r] at h; push_cast at h ⊢; linarith
    have hA_eq : ∀ i : ℕ, ceilA r 1 i = (2 * b) ^ i := by
      intro i; unfold ceilA
      have hpow : (2 : ℝ) ^ ((r - 1) * (i : ℝ)) * 1 = (((2 * b) ^ i : ℕ) : ℝ) := by
        rw [mul_one, Real.rpow_mul (by norm_num), Real.rpow_natCast, h2rm1, Nat.cast_pow]
      rw [hpow, Nat.ceil_natCast]
    have hB_eq : ∀ i : ℕ, ceilB r 1 i = (2 * b) ^ i * (4 * b) := by
      intro i; unfold ceilB
      have hpow : (2 : ℝ) ^ ((r - 1) * (i : ℝ) + r) * 1 = (((2 * b) ^ i * (4 * b) : ℕ) : ℝ) := by
        rw [mul_one, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_mul (by norm_num),
          Real.rpow_natCast, h2rm1, h2r]
        push_cast; ring
      rw [hpow, Nat.ceil_natCast]
    by_contra hne
    have hcond := (pod_N1 hr hn1 hnot_exc).mp hne
    rcases hcond with ⟨hL1, _, hLodd⟩ | ⟨_, _, hBodd, _⟩
    · rw [hA_eq] at hLodd
      have hdvd : 2 ∣ (2 * b) ^ levelLe r 1 n := dvd_pow (dvd_mul_right 2 b) (by omega)
      obtain ⟨t, ht⟩ := hdvd; obtain ⟨u, hu⟩ := hLodd; omega
    · rw [hB_eq] at hBodd
      have hdvd : 2 ∣ (2 * b) ^ padicValNat 2 n * (4 * b) :=
        dvd_mul_of_dvd_right ⟨2 * b, by ring⟩ _
      obtain ⟨t, ht⟩ := hdvd; obtain ⟨u, hu⟩ := hBodd; omega
  · intro a ha ha_odd h2r n hn1
    have h2r_ge6 : (6 : ℝ) ≤ (2 : ℝ) ^ r := by
      rw [h2r]; exact_mod_cast (by omega : 6 ≤ 2 * a)
    have h3r6 : (6 : ℝ) < (3 : ℝ) ^ r := by
      have : (2 : ℝ) ^ r < (3 : ℝ) ^ r := Real.rpow_lt_rpow (by norm_num) (by norm_num) (by linarith)
      linarith
    have h2rm1 : (2 : ℝ) ^ (r - 1) = (a : ℝ) := by
      have h := two_mul_rpow_sub_one r
      rw [h2r] at h; push_cast at h ⊢; linarith
    have hA_eq : ∀ i : ℕ, ceilA r 1 i = a ^ i := by
      intro i; unfold ceilA
      have hpow : (2 : ℝ) ^ ((r - 1) * (i : ℝ)) * 1 = ((a ^ i : ℕ) : ℝ) := by
        rw [mul_one, Real.rpow_mul (by norm_num), Real.rpow_natCast, h2rm1, Nat.cast_pow]
      rw [hpow, Nat.ceil_natCast]
    have hB_eq : ∀ i : ℕ, ceilB r 1 i = a ^ i * (2 * a) := by
      intro i; unfold ceilB
      have hpow : (2 : ℝ) ^ ((r - 1) * (i : ℝ) + r) * 1 = ((a ^ i * (2 * a) : ℕ) : ℝ) := by
        rw [mul_one, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_mul (by norm_num),
          Real.rpow_natCast, h2rm1, h2r]
        push_cast; ring
      rw [hpow, Nat.ceil_natCast]
    have hA_odd : ∀ i : ℕ, Odd (ceilA r 1 i) := fun i => by rw [hA_eq]; exact Odd.pow ha_odd
    have hA_not_even : ∀ i : ℕ, ¬ Even (ceilA r 1 i) := fun i => Nat.not_even_iff_odd.mpr (hA_odd i)
    have hB_not_odd : ∀ i : ℕ, ¬ Odd (ceilB r 1 i) := fun i => by
      rw [hB_eq]; apply Nat.not_odd_iff_even.mpr
      exact ⟨a ^ i * a, by ring⟩
    rw [thm_closed_form r 1 hr le_rfl (Or.inr h3r6) n]
    unfold closedForm closedFormCore
    rw [if_neg (not_lt.mpr (by exact_mod_cast hn1 : (1 : ℝ) ≤ (n : ℝ)))]
    simp only [hA_odd, hA_not_even, hB_not_odd, and_false, false_and, ↓reduceIte, add_zero]

/-! ## Theorem N5 & N6: Dense No-Go class and `r = 3/2` -/

lemma floor_two_pow_sqrt_two_even_inf :
    { j : ℕ | Even (Nat.floor ((2 ^ j : ℕ) * Real.sqrt 2)) }.Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨J, hJ⟩ := hfin.bddAbove
  have hodd : ∀ k : ℕ, Odd (Nat.floor ((2 ^ (J + 1 + k) : ℕ) * Real.sqrt 2)) := by
    intro k
    apply Nat.not_even_iff_odd.mp
    intro hev
    have := hJ hev; omega
  let y : ℕ → ℝ := fun k =>
    ((Nat.floor ((2 ^ (J + 1 + k) : ℕ) * Real.sqrt 2) + 1 : ℕ) : ℝ) -
      ((2 ^ (J + 1 + k) : ℕ) : ℝ) * Real.sqrt 2
  have hy_pos : ∀ k : ℕ, 0 < y k := by
    intro k; simp only [y]
    have := Nat.lt_floor_add_one (((2 ^ (J + 1 + k) : ℕ) : ℝ) * Real.sqrt 2)
    rw [Nat.cast_add, Nat.cast_one]; linarith
  have hy_le : ∀ k : ℕ, y k ≤ 1 := by
    intro k; simp only [y]
    have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ ((2 ^ (J + 1 + k) : ℕ) : ℝ) * Real.sqrt 2)
    rw [Nat.cast_add, Nat.cast_one]; linarith
  have hy_double : ∀ k : ℕ, y (k + 1) = 2 * y k := by
    intro k
    set a := Nat.floor (((2 ^ (J + 1 + k) : ℕ) : ℝ) * Real.sqrt 2)
    set b := Nat.floor (((2 ^ (J + 1 + (k + 1)) : ℕ) : ℝ) * Real.sqrt 2)
    have hpow : ((2 ^ (J + 1 + (k + 1)) : ℕ) : ℝ) = 2 * ((2 ^ (J + 1 + k) : ℕ) : ℝ) := by
      have : J + 1 + (k + 1) = (J + 1 + k) + 1 := by omega
      rw [this, pow_succ]; push_cast; ring
    have ha_le : (a : ℝ) ≤ ((2 ^ (J + 1 + k) : ℕ) : ℝ) * Real.sqrt 2 :=
      Nat.floor_le (by positivity)
    have ha_lt : ((2 ^ (J + 1 + k) : ℕ) : ℝ) * Real.sqrt 2 < (a : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hb_ge : 2 * a ≤ b := by
      apply Nat.le_floor
      rw [hpow, Nat.cast_mul, Nat.cast_ofNat]; linarith
    have hb_lt : b < 2 * a + 2 := by
      have h1 : ((2 ^ (J + 1 + (k + 1)) : ℕ) : ℝ) * Real.sqrt 2 < ((2 * a + 2 : ℕ) : ℝ) := by
        rw [hpow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; linarith
      exact (Nat.floor_lt (by positivity)).mpr h1
    have hb_odd : Odd b := hodd (k + 1)
    have hb_eq : b = 2 * a + 1 := by obtain ⟨t, ht⟩ := hb_odd; omega
    dsimp only [y]
    change ((b + 1 : ℕ) : ℝ) - ((2 ^ (J + 1 + (k + 1)) : ℕ) : ℝ) * Real.sqrt 2 =
      2 * (((a + 1 : ℕ) : ℝ) - ((2 ^ (J + 1 + k) : ℕ) : ℝ) * Real.sqrt 2)
    rw [hb_eq, hpow]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  have hy_pow : ∀ k : ℕ, y k = ((2 ^ k : ℕ) : ℝ) * y 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [hy_double, ih, pow_succ]; push_cast; ring
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / y 0)
  have h2k : (k : ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
  have hgt1 : 1 < y k := by
    rw [hy_pow k]
    have h1 : 1 / y 0 < ((2 ^ k : ℕ) : ℝ) := lt_trans hk h2k
    have h2 := (div_lt_iff₀ (hy_pos 0)).mp h1
    linarith
  linarith [hy_le k]

theorem thm_pod_formula_n5_n6 (x y : ℝ) (hx : 1 < x) (hxy : x < y) :
    (∃ r : ℝ, x < r ∧ r < y ∧ { n : ℕ | grundy r 1 n ≠ podFormula r n }.Infinite) ∧
    ({ n : ℕ | grundy (3 / 2) 1 n ≠ podFormula (3 / 2) n }.Infinite ∧
     { n : ℕ | (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ (n : ℝ) ∧ levelLe (3 / 2) 1 n ≤ padicValNat 2 n ∧
       grundy (3 / 2) 1 n = podFormula (3 / 2) n }.Infinite) := by
  refine ⟨?_, ?_, ?_⟩
  · -- N5: dense No-Go class
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hratio : 1 < (2 : ℝ) ^ (y - x) := Real.one_lt_rpow (by norm_num) (by linarith)
    have hdelta : 0 < (2 : ℝ) ^ (y - x) - 1 := by linarith
    obtain ⟨k1, hk1⟩ := exists_nat_gt (1 / (x - 1))
    obtain ⟨k2, hk2⟩ := exists_nat_gt (2 / ((2 : ℝ) ^ (y - x) - 1))
    set k : ℕ := max (max k1 k2) 1
    have hk_pos : 1 ≤ k := le_max_right _ _
    have hk_real : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hkx : 1 < (k : ℝ) * (x - 1) := by
      have hk1' : 1 / (x - 1) < (k : ℝ) := lt_of_lt_of_le hk1 (by exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _))
      have := (div_lt_iff₀ (by linarith : 0 < x - 1)).mp hk1'; linarith
    have h2kx_gt2 : (2 : ℝ) < (2 : ℝ) ^ ((k : ℝ) * (x - 1)) := by
      have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hkx; simpa using this
    have hgap : (2 : ℝ) ^ ((k : ℝ) * (x - 1)) + 2 < (2 : ℝ) ^ ((k : ℝ) * (y - 1)) := by
      have hk2' : 2 / ((2 : ℝ) ^ (y - x) - 1) < (k : ℝ) :=
        lt_of_lt_of_le hk2 (by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _))
      have hpow_ge : (2 : ℝ) ^ ((k : ℝ) * (y - x)) ≥ (2 : ℝ) ^ (y - x) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
        nlinarith
      -- Wait: (2^(k*(y-1)) - 2^(k*(x-1))) = 2^(k*(x-1)) * (2^(k*(y-x)) - 1)
      -- Since 2^(k*(y-x)) = (2^(y-x))^k ≥ 1 + k * (2^(y-x) - 1) > 1 + 2 = 3!
      have hbern : 1 + (k : ℝ) * ((2 : ℝ) ^ (y - x) - 1) ≤ (2 : ℝ) ^ ((k : ℝ) * (y - x)) := by
        have h1 : (2 : ℝ) ^ ((k : ℝ) * (y - x)) = ((2 : ℝ) ^ (y - x)) ^ k := by
          rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
        rw [h1]
        have h2 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ (2 : ℝ) ^ (y - x) - 1) k
        simpa [add_sub_cancel] using h2
      have hk_prod : 2 < (k : ℝ) * ((2 : ℝ) ^ (y - x) - 1) := by
        have := (div_lt_iff₀ hdelta).mp hk2'; linarith
      have hsplit : (2 : ℝ) ^ ((k : ℝ) * (y - 1)) = (2 : ℝ) ^ ((k : ℝ) * (x - 1)) * (2 : ℝ) ^ ((k : ℝ) * (y - x)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      rw [hsplit]; nlinarith
    set m := Nat.floor ((2 : ℝ) ^ ((k : ℝ) * (x - 1))) + 1
    have hm_gt : (2 : ℝ) ^ ((k : ℝ) * (x - 1)) < (m : ℝ) := by
      exact_mod_cast Nat.lt_floor_add_one _
    have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * (x - 1)) + 1 := by
      have := Nat.floor_le (le_of_lt (two_rpow_pos ((k : ℝ) * (x - 1))))
      simp only [m]; push_cast; linarith
    let c : ℕ := if Odd m then m else m + 1
    have hc_odd : Odd c := by
      simp only [c]; split_ifs with ho
      · exact ho
      · obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp ho; exact ⟨t, by omega⟩
    have hc_lo : (2 : ℝ) ^ ((k : ℝ) * (x - 1)) < (c : ℝ) := by
      simp only [c]; split_ifs
      · exact hm_gt
      · push_cast; linarith
    have hc_hi : (c : ℝ) < (2 : ℝ) ^ ((k : ℝ) * (y - 1)) := by
      simp only [c]; split_ifs
      · linarith
      · push_cast; linarith
    have hc_pos : (0 : ℝ) < (c : ℝ) := lt_trans (two_rpow_pos _) hc_lo
    let r : ℝ := 1 + Real.log (c : ℝ) / ((k : ℝ) * Real.log 2)
    have hrx : x < r := by
      simp only [r]
      have h1 : Real.log ((2 : ℝ) ^ ((k : ℝ) * (x - 1))) < Real.log (c : ℝ) :=
        Real.log_lt_log (two_rpow_pos _) hc_lo
      rw [Real.log_rpow (by norm_num)] at h1
      have h2 : x - 1 < Real.log (c : ℝ) / ((k : ℝ) * Real.log 2) := by
        rw [lt_div_iff₀ (mul_pos hk_real hlog2)]; linarith
      linarith
    have hry : r < y := by
      simp only [r]
      have h1 : Real.log (c : ℝ) < Real.log ((2 : ℝ) ^ ((k : ℝ) * (y - 1))) :=
        Real.log_lt_log hc_pos hc_hi
      rw [Real.log_rpow (by norm_num)] at h1
      have h2 : Real.log (c : ℝ) / ((k : ℝ) * Real.log 2) < y - 1 := by
        rw [div_lt_iff₀ (mul_pos hk_real hlog2)]; linarith
      linarith
    have hr1 : 1 < r := lt_trans hx hrx
    have h2rk : (2 : ℝ) ^ ((r - 1) * (k : ℝ)) = (c : ℝ) := by
      have hexp : (r - 1) * (k : ℝ) = Real.log (c : ℝ) / Real.log 2 := by
        simp only [r]; field_simp; ring
      rw [hexp, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [mul_div_cancel₀ _ (ne_of_gt hlog2), Real.exp_log hc_pos]
    refine ⟨r, hrx, hry, ?_⟩
    rw [← Set.not_finite, (thm_pod_formula_exact_and_finite r hr1).2, Set.not_finite]
    apply Set.infinite_of_injective_forall_mem (f := fun j : ℕ => k * j)
    · intro a b hab; exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) hab
    · intro j
      simp only [Set.mem_setOf_eq]
      have hA : ceilA r 1 (k * j) = c ^ j := by
        unfold ceilA
        have hpow : (2 : ℝ) ^ ((r - 1) * ((k * j : ℕ) : ℝ)) * 1 = ((c ^ j : ℕ) : ℝ) := by
          rw [mul_one, Nat.cast_mul, ← mul_assoc, Real.rpow_mul (by norm_num), h2rk, Real.rpow_natCast, Nat.cast_pow]
        rw [hpow, Nat.ceil_natCast]
      rw [hA]; exact Odd.pow hc_odd
  · -- N6 part 1: infinitely many failures at r = 3/2
    have hr1 : (1 : ℝ) < 3 / 2 := by norm_num
    rw [← Set.not_finite, (thm_pod_formula_exact_and_finite (3 / 2) hr1).2, Set.not_finite]
    have hsqrt2 : (2 : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt 2 := (Real.sqrt_eq_rpow 2).symm
    have hA_odd_eq : ∀ j : ℕ, ceilA (3 / 2) 1 (2 * j + 1) = Nat.floor ((2 ^ j : ℕ) * Real.sqrt 2) + 1 := by
      intro j
      unfold ceilA
      have hval : (2 : ℝ) ^ (((3 : ℝ) / 2 - 1) * ((2 * j + 1 : ℕ) : ℝ)) * 1 = ((2 ^ j : ℕ) : ℝ) * Real.sqrt 2 := by
        rw [mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        have hexp : ((3 : ℝ) / 2 - 1) * (2 * (j : ℝ) + 1) = (j : ℝ) + (1 : ℝ) / 2 := by ring
        rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, hsqrt2, Nat.cast_pow, Nat.cast_ofNat]
      rw [hval]
      have hne_int : ((2 ^ j : ℕ) : ℝ) * Real.sqrt 2 ≠ (Nat.floor (((2 ^ j : ℕ) : ℝ) * Real.sqrt 2) : ℝ) := by
        intro heq
        set a : ℕ := 2 ^ j
        set b : ℕ := Nat.floor (((2 ^ j : ℕ) : ℝ) * Real.sqrt 2)
        have ha0 : a ≠ 0 := by positivity
        have hsq_r : ((2 * a ^ 2 : ℕ) : ℝ) = ((b ^ 2 : ℕ) : ℝ) := by
          have h1 : (((a : ℝ) * Real.sqrt 2) ^ 2) = (b : ℝ) ^ 2 := by rw [heq]
          rw [mul_pow, Real.sq_sqrt (by norm_num)] at h1
          push_cast; linarith
        have hsq : 2 * a ^ 2 = b ^ 2 := by exact_mod_cast hsq_r
        have hb0 : b ≠ 0 := by
          intro hb; rw [hb] at hsq; have : 0 < 2 * a ^ 2 := by positivity
          omega
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have hv1 : padicValNat 2 (2 * a ^ 2) = 1 + 2 * padicValNat 2 a := by
          rw [padicValNat.mul (by decide) (pow_ne_zero 2 ha0), padicValNat.self (by decide), pow_two,
            padicValNat.mul ha0 ha0]
          omega
        have hv2 : padicValNat 2 (b ^ 2) = 2 * padicValNat 2 b := by
          rw [pow_two, padicValNat.mul hb0 hb0]; omega
        rw [hsq, hv2] at hv1
        omega
      have hgt : (Nat.floor (((2 ^ j : ℕ) : ℝ) * Real.sqrt 2) : ℝ) < ((2 ^ j : ℕ) : ℝ) * Real.sqrt 2 :=
        lt_of_le_of_ne (Nat.floor_le (by positivity)) hne_int.symm
      have hlt : ((2 ^ j : ℕ) : ℝ) * Real.sqrt 2 < ((Nat.floor (((2 ^ j : ℕ) : ℝ) * Real.sqrt 2) + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_floor_add_one _
      have h1 : Nat.ceil (((2 ^ j : ℕ) : ℝ) * Real.sqrt 2) ≤ Nat.floor (((2 ^ j : ℕ) : ℝ) * Real.sqrt 2) + 1 :=
        Nat.ceil_le.mpr (le_of_lt hlt)
      have h2 : Nat.floor (((2 ^ j : ℕ) : ℝ) * Real.sqrt 2) < Nat.ceil (((2 ^ j : ℕ) : ℝ) * Real.sqrt 2) :=
        Nat.lt_ceil.mpr hgt
      omega
    have hsub : (fun j : ℕ => 2 * j + 1) '' { j : ℕ | Even (Nat.floor ((2 ^ j : ℕ) * Real.sqrt 2)) } ⊆
        { i : ℕ | Odd (ceilA (3 / 2) 1 i) } := by
      rintro _ ⟨j, hj, rfl⟩
      simp only [Set.mem_setOf_eq] at hj ⊢
      rw [hA_odd_eq j]
      obtain ⟨t, ht⟩ := hj; exact ⟨t, by omega⟩
    exact (floor_two_pow_sqrt_two_even_inf.image
      (fun a _ b _ h => by dsimp only at h; omega : Set.InjOn (fun j => 2 * j + 1) _)).mono hsub
  · -- N6 part 2: infinitely many agreements with n ≥ 2^(3/2) and L ≤ v (take n = 2^(3*j), j ≥ 2)
    have hr1 : (1 : ℝ) < 3 / 2 := by norm_num
    apply Set.infinite_of_injective_forall_mem (f := fun j : ℕ => 2 ^ (3 * (j + 2)))
    · intro a b hab
      have := Nat.pow_right_injective (by decide : 2 ≤ 2) hab
      omega
    · intro j
      set k := j + 2
      set n := 2 ^ (3 * k)
      have hn1 : 1 ≤ n := Nat.one_le_two_pow
      have hL : levelLe (3 / 2) 1 n = 2 * k := by
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        rw [levelLe_eq_iff hr1 le_rfl hn_ge1]
        have hlo : (2 : ℝ) ^ (((3 : ℝ) / 2) * ((2 * k : ℕ) : ℝ)) * 1 = (n : ℝ) := by
          rw [mul_one]
          have hexp : ((3 : ℝ) / 2) * ((2 * k : ℕ) : ℝ) = ((3 * k : ℕ) : ℝ) := by push_cast; ring
          rw [hexp, Real.rpow_natCast]; simp [n]
        have hhi : (n : ℝ) < (2 : ℝ) ^ (((3 : ℝ) / 2) * ((2 * k + 1 : ℕ) : ℝ)) * 1 := by
          rw [mul_one, ← hlo, mul_one]
          apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
          push_cast; linarith
        exact ⟨le_of_eq hlo, hhi⟩
      have hv : padicValNat 2 n = 3 * k := by
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        exact padicValNat.prime_pow (3 * k)
      have hnot_exc : ¬ inExcSet (3 / 2) n := by
        rintro ⟨_, t, ht, hcase⟩
        have hK : Nat.floor (1 / ((3 : ℝ) / 2 - 1)) = 2 := by norm_num
        rw [hK] at ht
        have h64 : 64 ≤ n := by
          calc 64 = 2 ^ 6 := by norm_num
            _ ≤ 2 ^ (3 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
        interval_cases t <;> rcases hcase with h | h | h <;> omega
      have hA_even : Even (ceilA (3 / 2) 1 (2 * k)) := by
        unfold ceilA
        have hpow : (2 : ℝ) ^ (((3 : ℝ) / 2 - 1) * ((2 * k : ℕ) : ℝ)) * 1 = ((2 ^ k : ℕ) : ℝ) := by
          rw [mul_one]
          have hexp : ((3 : ℝ) / 2 - 1) * ((2 * k : ℕ) : ℝ) = (k : ℝ) := by push_cast; ring
          rw [hexp, Real.rpow_natCast]; simp
        rw [hpow, Nat.ceil_natCast]
        have : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
        obtain ⟨t, ht⟩ := this; exact ⟨t, by omega⟩
      have hge232 : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ (n : ℝ) := by
        have h1 : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ (2 : ℝ) ^ ((3 * k : ℕ) : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have : (6 : ℝ) ≤ ((3 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 6 ≤ 3 * k)
          linarith
        rw [Real.rpow_natCast] at h1; simpa [n] using h1
      refine ⟨hge232, by omega, ?_⟩
      by_contra hne
      have hcond := (pod_N1 hr1 hn1 hnot_exc).mp hne
      rw [hL, hv] at hcond
      rcases hcond with ⟨_, _, hodd⟩ | ⟨hlt, _, _, _⟩
      · exact Nat.not_even_iff_odd.mpr hodd hA_even
      · omega

end SmallDivisorRealExponents
