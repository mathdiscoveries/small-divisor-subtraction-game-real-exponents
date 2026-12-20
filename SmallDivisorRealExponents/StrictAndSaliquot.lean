/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SmallDivisorRealExponents.Halving

@[expose] public section

namespace SmallDivisorRealExponents

open scoped Classical

/-! ## Theorem B3: Losing positions of the strict cutoff game -/

theorem strict_losing_iff {r : ℝ} (hr : 1 < r) :
    ∀ n : ℕ, grundyStrict r n = 0 ↔ n = 0 ∨ Odd n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · simp [grundyStrict_zero]
    · by_cases hodd : Odd (n + 1)
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or, hodd, iff_true]
        rw [grundyStrict_eq_mex, mex_eq_zero_iff]
        simp only [Finset.mem_image, not_exists, not_and]
        intro d hd hzero
        have hdb := mem_legalDivsStrict.mp hd
        have hd_lt : d < n + 1 := by
          by_contra hge; push Not at hge
          have hdeq : d = n + 1 := by omega
          subst hdeq
          have h1 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ r := by
            have := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n + 1) : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)) (le_of_lt hr)
            simpa using this
          linarith [hdb.2.2.2]
        have hd_odd : Odd d := Odd.of_dvd_nat hodd hdb.2.2.1
        have hnd_even : Even (n + 1 - d) := by
          obtain ⟨a, ha⟩ := hodd; obtain ⟨b, hb⟩ := hd_odd; exact ⟨a - b, by omega⟩
        have hnd_not_odd : ¬ Odd (n + 1 - d) := Nat.not_odd_iff_even.mpr hnd_even
        have h0 := (ih (n + 1 - d) (by omega)).mp hzero
        rcases h0 with h0 | h0
        · omega
        · exact hnd_not_odd h0
      · have hev : Even (n + 1) := Nat.not_odd_iff_even.mp hodd
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or, hodd, iff_false]
        have hn2 : 2 ≤ n + 1 := by obtain ⟨t, ht⟩ := hev; omega
        have h1mem : 1 ∈ legalDivsStrict r (n + 1) := by
          rw [mem_legalDivsStrict]
          refine ⟨le_rfl, by omega, one_dvd _, ?_⟩
          have : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn2
          simp; linarith
        have hpos : 1 ≤ grundyStrict r (n + 1) := by
          rw [grundyStrict_eq_mex, mex_pos_iff]
          simp only [Finset.mem_image]
          refine ⟨1, h1mem, (ih n (by omega)).mpr (Or.inr ?_)⟩
          obtain ⟨t, ht⟩ := hev; exact ⟨t - 1, by omega⟩
        omega

/-! ## Theorem B1: Closed form for strict cutoff `d^r < n` via `θ → 1⁺` limit -/

theorem strict_closed_form_eq {r : ℝ} (hr : 1 < r) (n : ℕ) :
    grundyStrict r n = closedFormStrict r n := by
  set N := max n 2
  have hN2 : 2 ≤ N := le_max_right n 2
  have hnN : n ≤ N := le_max_left n 2
  -- Build finite set of upper bounds > 1 for θ
  let R1 : Finset ℝ :=
    (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p => (p.1 : ℝ) ^ r < (p.2 : ℝ))).image
      (fun p => (p.2 : ℝ) / (p.1 : ℝ) ^ r)
  let R2 : Finset ℝ :=
    (Finset.range (N + 1)).image (fun i : ℕ =>
      ((Nat.floor ((2 : ℝ) ^ ((r - 1) * (i : ℝ))) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ ((r - 1) * (i : ℝ)))
  let R3 : Finset ℝ :=
    (Finset.range (N + 1)).image (fun i : ℕ =>
      ((Nat.floor ((2 : ℝ) ^ ((r - 1) * (i : ℝ) + r)) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ ((r - 1) * (i : ℝ) + r))
  let R4 : Finset ℝ :=
    (((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter
      (fun p => (2 : ℝ) ^ (r * (p.1 : ℝ)) < (p.2 : ℝ))).image
      (fun p => (p.2 : ℝ) / (2 : ℝ) ^ (r * (p.1 : ℝ)))
  let R : Finset ℝ := insert (2 : ℝ) (R1 ∪ R2 ∪ R3 ∪ R4)
  have hRne : R.Nonempty := ⟨2, Finset.mem_insert_self _ _⟩
  let θ : ℝ := R.min' hRne
  have hθ_gt1 : 1 < θ := by
    rw [Finset.lt_min'_iff]
    intro x hx
    simp only [R, Finset.mem_insert, Finset.mem_union] at hx
    rcases hx with rfl | (((hx1 | hx2) | hx3) | hx4)
    · norm_num
    · simp only [R1, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx1
      obtain ⟨⟨d, m⟩, ⟨⟨⟨hd1, _⟩, _⟩, hlt⟩, rfl⟩ := hx1
      have hpos : (0 : ℝ) < (d : ℝ) ^ r := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < d)) r
      exact (one_lt_div hpos).mpr hlt
    · simp only [R2, Finset.mem_image, Finset.mem_range] at hx2
      obtain ⟨i, _, rfl⟩ := hx2
      have hpos : (0 : ℝ) < (2 : ℝ) ^ ((r - 1) * (i : ℝ)) := two_rpow_pos _
      rw [one_lt_div hpos]
      exact_mod_cast Nat.lt_floor_add_one ((2 : ℝ) ^ ((r - 1) * (i : ℝ)))
    · simp only [R3, Finset.mem_image, Finset.mem_range] at hx3
      obtain ⟨i, _, rfl⟩ := hx3
      have hpos : (0 : ℝ) < (2 : ℝ) ^ ((r - 1) * (i : ℝ) + r) := two_rpow_pos _
      rw [one_lt_div hpos]
      exact_mod_cast Nat.lt_floor_add_one ((2 : ℝ) ^ ((r - 1) * (i : ℝ) + r))
    · simp only [R4, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx4
      obtain ⟨⟨k, m⟩, ⟨_, hlt⟩, rfl⟩ := hx4
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (r * (k : ℝ)) := two_rpow_pos _
      exact (one_lt_div hpos).mpr hlt
  have hθ_le2 : θ ≤ 2 := Finset.min'_le R 2 (Finset.mem_insert_self _ _)
  -- (a) Moves match on all m ≤ N
  have hmoves : ∀ m ≤ N, legalDivsStrict r m = legalDivs r θ m := by
    intro m hm
    ext d
    simp only [mem_legalDivsStrict, mem_legalDivs]
    constructor
    · rintro ⟨hd1, hdm, hdvd, hlt⟩
      refine ⟨hd1, hdm, hdvd, ?_⟩
      have hmem : (m : ℝ) / (d : ℝ) ^ r ∈ R := by
        apply Finset.mem_insert_of_mem
        apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_left
        simp only [R1, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨(d, m), ⟨⟨⟨hd1, by omega⟩, ⟨by omega, hm⟩⟩, hlt⟩, rfl⟩
      have hle := Finset.min'_le R _ hmem
      have hpos : (0 : ℝ) < (d : ℝ) ^ r := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < d)) r
      exact (le_div_iff₀ hpos).mp hle
    · rintro ⟨hd1, hdm, hdvd, hle⟩
      refine ⟨hd1, hdm, hdvd, ?_⟩
      have hpos : (0 : ℝ) < (d : ℝ) ^ r := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < d)) r
      nlinarith
  have hgeq : ∀ m ≤ N, grundyStrict r m = grundy r θ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      rw [grundyStrict_eq_mex, grundy_eq_mex, hmoves m hm]
      congr 1
      apply Finset.image_congr
      intro d hd
      have hdb := mem_legalDivs.mp hd
      exact ih (m - d) (by omega) (by omega)
  rw [hgeq n hnN, thm_closed_form r θ hr (le_of_lt hθ_gt1) (Or.inl hθ_gt1) n]
  -- Compare closedForm r θ n and closedFormStrict r n
  by_cases hn1 : n ≤ 1
  · have hlt : (n : ℝ) < θ := by
      have : (n : ℝ) ≤ 1 := by exact_mod_cast hn1
      linarith
    unfold closedForm closedFormStrict
    rw [if_pos hlt, if_pos hn1]
  · push Not at hn1
    have hge : θ ≤ (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    have hA_eq : ∀ i ≤ N, ceilA r θ i = Nat.floor ((2 : ℝ) ^ ((r - 1) * (i : ℝ))) + 1 := by
      intro i hi
      unfold ceilA
      have hpos : (0 : ℝ) < (2 : ℝ) ^ ((r - 1) * (i : ℝ)) := two_rpow_pos _
      have hmem : ((Nat.floor ((2 : ℝ) ^ ((r - 1) * (i : ℝ))) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ ((r - 1) * (i : ℝ)) ∈ R := by
        apply Finset.mem_insert_of_mem
        apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_right
        simp only [R2, Finset.mem_image, Finset.mem_range]
        exact ⟨i, by omega, rfl⟩
      have hle := Finset.min'_le R _ hmem
      have hupper : (2 : ℝ) ^ ((r - 1) * (i : ℝ)) * θ ≤ ((Nat.floor ((2 : ℝ) ^ ((r - 1) * (i : ℝ))) + 1 : ℕ) : ℝ) := by
        have := (le_div_iff₀ hpos).mp hle; linarith
      have hlower : (Nat.floor ((2 : ℝ) ^ ((r - 1) * (i : ℝ))) : ℝ) < (2 : ℝ) ^ ((r - 1) * (i : ℝ)) * θ := by
        have hfl := Nat.floor_le (le_of_lt hpos)
        nlinarith
      have h1 : Nat.ceil ((2 : ℝ) ^ ((r - 1) * (i : ℝ)) * θ) ≤ Nat.floor ((2 : ℝ) ^ ((r - 1) * (i : ℝ))) + 1 :=
        Nat.ceil_le.mpr hupper
      have h2 : Nat.floor ((2 : ℝ) ^ ((r - 1) * (i : ℝ))) < Nat.ceil ((2 : ℝ) ^ ((r - 1) * (i : ℝ)) * θ) :=
        Nat.lt_ceil.mpr hlower
      omega
    have hB_eq : ∀ i ≤ N, ceilB r θ i = Nat.floor ((2 : ℝ) ^ ((r - 1) * (i : ℝ) + r)) + 1 := by
      intro i hi
      unfold ceilB
      have hpos : (0 : ℝ) < (2 : ℝ) ^ ((r - 1) * (i : ℝ) + r) := two_rpow_pos _
      have hmem : ((Nat.floor ((2 : ℝ) ^ ((r - 1) * (i : ℝ) + r)) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ ((r - 1) * (i : ℝ) + r) ∈ R := by
        apply Finset.mem_insert_of_mem
        apply Finset.mem_union_left; apply Finset.mem_union_right
        simp only [R3, Finset.mem_image, Finset.mem_range]
        exact ⟨i, by omega, rfl⟩
      have hle := Finset.min'_le R _ hmem
      have hupper : (2 : ℝ) ^ ((r - 1) * (i : ℝ) + r) * θ ≤ ((Nat.floor ((2 : ℝ) ^ ((r - 1) * (i : ℝ) + r)) + 1 : ℕ) : ℝ) := by
        have := (le_div_iff₀ hpos).mp hle; linarith
      have hlower : (Nat.floor ((2 : ℝ) ^ ((r - 1) * (i : ℝ) + r)) : ℝ) < (2 : ℝ) ^ ((r - 1) * (i : ℝ) + r) * θ := by
        have hfl := Nat.floor_le (le_of_lt hpos)
        nlinarith
      have h1 : Nat.ceil ((2 : ℝ) ^ ((r - 1) * (i : ℝ) + r) * θ) ≤ Nat.floor ((2 : ℝ) ^ ((r - 1) * (i : ℝ) + r)) + 1 :=
        Nat.ceil_le.mpr hupper
      have h2 : Nat.floor ((2 : ℝ) ^ ((r - 1) * (i : ℝ) + r)) < Nat.ceil ((2 : ℝ) ^ ((r - 1) * (i : ℝ) + r) * θ) :=
        Nat.lt_ceil.mpr hlower
      omega
    have hL_eq : levelLe r θ n = levelLt r n := by
      unfold levelLe levelLt
      congr 1; ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hk, hle⟩
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (r * (k : ℝ)) := two_rpow_pos _
        exact ⟨hk, by nlinarith⟩
      · rintro ⟨hk, hlt⟩
        refine ⟨hk, ?_⟩
        have hmem : (n : ℝ) / (2 : ℝ) ^ (r * (k : ℝ)) ∈ R := by
          apply Finset.mem_insert_of_mem
          apply Finset.mem_union_right
          simp only [R4, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨(k, n), ⟨⟨by omega, by omega⟩, hlt⟩, rfl⟩
        have hle := Finset.min'_le R _ hmem
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (r * (k : ℝ)) := two_rpow_pos _
        have := (le_div_iff₀ hpos).mp hle; linarith
    have hL_le : levelLt r n ≤ N := by
      have h1 := (levelLt_spec hr hn1).1
      have h2 := nat_lt_two_rpow_mul hr (levelLt r n)
      have : ((levelLt r n : ℕ) : ℝ) < (n : ℝ) := lt_trans h2 h1
      have : levelLt r n < n := by exact_mod_cast this
      omega
    have hv_le : padicValNat 2 n ≤ N := by
      have h1 : 2 ^ padicValNat 2 n ≤ n := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
      have h2 : padicValNat 2 n < 2 ^ padicValNat 2 n := Nat.lt_two_pow_self
      omega
    unfold closedForm closedFormStrict closedFormCore
    rw [if_neg (not_lt.mpr hge), if_neg (not_le.mpr hn1), hL_eq]
    dsimp only
    rw [hA_eq _ hv_le, hB_eq _ hv_le, hA_eq _ hL_le]

theorem thm_strict_closed_form (r : ℝ) (hr : 1 < r) (n : ℕ) :
    grundyStrict r n = closedFormStrict r n ∧ (grundyStrict r n = 0 ↔ n = 0 ∨ Odd n) :=
  ⟨strict_closed_form_eq hr n, strict_losing_iff hr n⟩

/-! ## Theorem B2 & B4: Strict cutoff at integer `r ≥ 2` -/

theorem thm_strict_int_cutoff (r : ℕ) (hr : 2 ≤ r) (n : ℕ) (hn : 2 ≤ n) :
    (let v := padicValNat 2 n; let L := levelLt (r : ℝ) n
     grundyStrict (r : ℝ) n = if v < L then v + if 1 ≤ v ∧ n = 2 ^ (r * (v + 1)) + 2 ^ v then 1 else 0
       else if v = L then L + if 1 ≤ L then 1 else 0 else L + if L = 0 then 1 else 0) ∧
    ((2 ^ r < n ∧ ¬ ∃ k : ℕ, n = (2 ^ r) ^ k) → (grundyStrict (r : ℝ) n ≠ grundy (r : ℝ) 1 n ↔
      levelLe (r : ℝ) 1 n ≤ padicValNat 2 n ∨ (1 ≤ padicValNat 2 n ∧ n = 2 ^ (r * (padicValNat 2 n + 1)) + 2 ^ padicValNat 2 n))) := by
  have hr_real : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
  have hAs : ∀ i : ℕ, Nat.floor ((2 : ℝ) ^ (((r : ℝ) - 1) * (i : ℝ))) + 1 = 2 ^ ((r - 1) * i) + 1 := by
    intro i
    have hpow : (2 : ℝ) ^ (((r : ℝ) - 1) * (i : ℝ)) = ((2 ^ ((r - 1) * i) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      congr 1; rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    rw [hpow, Nat.floor_natCast]
  have hBs : ∀ i : ℕ, Nat.floor ((2 : ℝ) ^ (((r : ℝ) - 1) * (i : ℝ) + (r : ℝ))) + 1 = 2 ^ ((r - 1) * i + r) + 1 := by
    intro i
    have hpow : (2 : ℝ) ^ (((r : ℝ) - 1) * (i : ℝ) + (r : ℝ)) = ((2 ^ ((r - 1) * i + r) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      congr 1; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    rw [hpow, Nat.floor_natCast]
  have hAs_odd : ∀ i : ℕ, Odd (2 ^ ((r - 1) * i) + 1) ↔ 1 ≤ i := by
    intro i
    rcases i with _ | i
    · simp
    · simp only [Nat.succ_le_succ_iff, Nat.zero_le, iff_true]
      have hpos : 1 ≤ (r - 1) * (i + 1) := Nat.mul_pos (by omega) (by omega)
      have hdvd : 2 ∣ 2 ^ ((r - 1) * (i + 1)) := dvd_pow_self 2 (by omega)
      obtain ⟨t, ht⟩ := hdvd; exact ⟨t, by omega⟩
  have hAs_even : ∀ i : ℕ, Even (2 ^ ((r - 1) * i) + 1) ↔ i = 0 := by
    intro i
    rw [← not_iff_not, Nat.not_even_iff_odd, hAs_odd]; omega
  have hBs_odd : ∀ i : ℕ, Odd (2 ^ ((r - 1) * i + r) + 1) := by
    intro i
    have hdvd : 2 ∣ 2 ^ ((r - 1) * i + r) := dvd_pow_self 2 (by omega)
    obtain ⟨t, ht⟩ := hdvd; exact ⟨t, by omega⟩
  have hprod : ∀ v : ℕ, 2 ^ v * (2 ^ ((r - 1) * v + r) + 1) = 2 ^ (r * (v + 1)) + 2 ^ v := by
    intro v
    rw [mul_add, mul_one, ← pow_add]
    congr 2
    have h1 : v + ((r - 1) * v + r) = r * v + r := by
      have : v + (r - 1) * v = r * v := by
        calc v + (r - 1) * v = 1 * v + (r - 1) * v := by ring
          _ = (1 + (r - 1)) * v := by rw [← add_mul]
          _ = r * v := by rw [show 1 + (r - 1) = r by omega]
      omega
    linarith
  have hB2 : (let v := padicValNat 2 n; let L := levelLt (r : ℝ) n
     grundyStrict (r : ℝ) n = if v < L then v + if 1 ≤ v ∧ n = 2 ^ (r * (v + 1)) + 2 ^ v then 1 else 0
       else if v = L then L + if 1 ≤ L then 1 else 0 else L + if L = 0 then 1 else 0) := by
    dsimp only
    rw [strict_closed_form_eq hr_real n]
    unfold closedFormStrict closedFormCore
    rw [if_neg (by omega : ¬ n ≤ 1)]
    simp only [hAs, hBs, hAs_odd, hAs_even, hBs_odd, hprod, true_and]
  refine ⟨hB2, ?_⟩
  rintro ⟨hgt, hnotpow⟩
  have h3r6 : (6 : ℝ) < (3 : ℝ) ^ (r : ℝ) := by
    rw [Real.rpow_natCast]
    have h9 : (9 : ℕ) ≤ 3 ^ r := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    have : (9 : ℝ) ≤ ((3 ^ r : ℕ) : ℝ) := by exact_mod_cast h9
    push_cast at this; linarith
  have hg1 : grundy (r : ℝ) 1 n = closedForm (r : ℝ) 1 n :=
    thm_closed_form (r : ℝ) 1 hr_real le_rfl (Or.inr h3r6) n
  have hLe_eq_Lt : levelLt (r : ℝ) n = levelLe (r : ℝ) 1 n := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have ⟨hlo, hhi⟩ := (levelLe_eq_iff hr_real le_rfl hn1).mp rfl
    rw [levelLt_eq_iff hr_real hn]
    have hneq : (2 : ℝ) ^ ((r : ℝ) * (levelLe (r : ℝ) 1 n : ℝ)) ≠ (n : ℝ) := by
      intro heq
      apply hnotpow
      refine ⟨levelLe (r : ℝ) 1 n, ?_⟩
      have hpow : (2 : ℝ) ^ ((r : ℝ) * (levelLe (r : ℝ) 1 n : ℝ)) = (((2 ^ r) ^ levelLe (r : ℝ) 1 n : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← Real.rpow_natCast, Nat.cast_mul]
      rw [hpow] at heq
      exact_mod_cast heq.symm
    constructor
    · simp at hlo; exact lt_of_le_of_ne hlo hneq
    · simp only [mul_one, Nat.cast_add, Nat.cast_one] at hhi ⊢; exact le_of_lt hhi
  have hL_ge1 : 1 ≤ levelLe (r : ℝ) 1 n := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    apply (levelLe_spec hr_real le_rfl hn1).2 1
    have hpow : (2 : ℝ) ^ ((r : ℝ) * (1 : ℕ)) * 1 = ((2 ^ r : ℕ) : ℝ) := by
      simp [Real.rpow_natCast]
    rw [hpow]; exact_mod_cast le_of_lt hgt
  have hA_int : ∀ i : ℕ, ceilA (r : ℝ) 1 i = 2 ^ ((r - 1) * i) := by
    intro i; unfold ceilA
    have hpow : (2 : ℝ) ^ (((r : ℝ) - 1) * (i : ℝ)) * 1 = ((2 ^ ((r - 1) * i) : ℕ) : ℝ) := by
      rw [mul_one, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      congr 1; rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    rw [hpow, Nat.ceil_natCast]
  have hB_int : ∀ i : ℕ, ceilB (r : ℝ) 1 i = 2 ^ ((r - 1) * i + r) := by
    intro i; unfold ceilB
    have hpow : (2 : ℝ) ^ (((r : ℝ) - 1) * (i : ℝ) + (r : ℝ)) * 1 = ((2 ^ ((r - 1) * i + r) : ℕ) : ℝ) := by
      rw [mul_one, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      congr 1; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    rw [hpow, Nat.ceil_natCast]
  have hB_even : ∀ i : ℕ, ¬ Odd (2 ^ ((r - 1) * i + r)) := by
    intro i; apply Nat.not_odd_iff_even.mpr
    have : 2 ∣ 2 ^ ((r - 1) * i + r) := dvd_pow_self 2 (by omega)
    obtain ⟨t, ht⟩ := this; exact ⟨t, by omega⟩
  have hA_even_pos : ∀ i : ℕ, 1 ≤ i → Even (2 ^ ((r - 1) * i)) := by
    intro i hi
    have hpos : 1 ≤ (r - 1) * i := Nat.mul_pos (by omega) (by omega)
    have : 2 ∣ 2 ^ ((r - 1) * i) := dvd_pow_self 2 (by omega)
    obtain ⟨t, ht⟩ := this; exact ⟨t, by omega⟩
  have hA_not_odd_pos : ∀ i : ℕ, 1 ≤ i → ¬ Odd (2 ^ ((r - 1) * i)) := by
    intro i hi; exact Nat.not_odd_iff_even.mpr (hA_even_pos i hi)
  rw [hg1, hB2, hLe_eq_Lt]
  unfold closedForm closedFormCore
  have hnotlt : ¬ (n : ℝ) < 1 := not_lt.mpr (by exact_mod_cast (by omega : 1 ≤ n))
  rw [if_neg hnotlt]
  set v := padicValNat 2 n
  set L := levelLe (r : ℝ) 1 n
  simp only [hA_int, hB_int, hB_even, hA_even_pos L hL_ge1, hA_not_odd_pos L hL_ge1,
    and_false, false_and, ↓reduceIte, hL_ge1, show L ≠ 0 by omega]
  by_cases hvL : v < L
  · rw [if_pos hvL, if_pos hvL]
    have hnotge : ¬ L ≤ v := by omega
    simp only [hnotge, false_or]
    split_ifs with hsp <;> simp [hsp]
  · by_cases heq : v = L
    · rw [if_neg hvL, if_pos heq, if_neg hvL, if_pos heq]
      have hge : L ≤ v := by omega
      simp [hge]
    · rw [if_neg hvL, if_neg heq, if_neg hvL, if_neg heq]
      have hge : L ≤ v := by omega
      simp [hge]

/-! ## Lemma S: Saliquot zone for `0 < θ < 1` -/

lemma padicValNat_sub_of_lt {n d : ℕ} (hd : d < n) (hdpos : 1 ≤ d)
    (hlt : padicValNat 2 d < padicValNat 2 n) :
    padicValNat 2 (n - d) = padicValNat 2 d := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set j := padicValNat 2 d
  set v := padicValNat 2 n
  have hd_dvd : 2 ^ j ∣ d := pow_padicValNat_dvd
  have hn_dvd : 2 ^ v ∣ n := pow_padicValNat_dvd
  obtain ⟨e, he⟩ := hd_dvd
  obtain ⟨u, hu⟩ := hn_dvd
  have he_odd : ¬ 2 ∣ e := by
    intro h2
    have hpow : 2 ^ (j + 1) ∣ d := by
      obtain ⟨t, rfl⟩ := h2; refine ⟨t, ?_⟩; rw [he, pow_succ]; ring
    have := (padicValNat_dvd_iff_le (by omega : d ≠ 0)).mp hpow
    omega
  have hsub : n - d = 2 ^ j * (2 ^ (v - j) * u - e) := by
    have hpow : 2 ^ v = 2 ^ j * 2 ^ (v - j) := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
    rw [hu, hpow, mul_assoc, he, ← Nat.mul_sub_left_distrib]
  have hpos_rhs : 1 ≤ 2 ^ (v - j) * u - e := by
    have : 2 ^ j * e < 2 ^ j * (2 ^ (v - j) * u) := by
      have hpow : 2 ^ v = 2 ^ j * 2 ^ (v - j) := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
      rw [← mul_assoc, ← hpow, ← hu, ← he]; exact hd
    have := Nat.lt_of_mul_lt_mul_left this
    omega
  have hrhs_odd : ¬ 2 ∣ (2 ^ (v - j) * u - e) := by
    intro h2
    have h2pow : 2 ∣ 2 ^ (v - j) * u := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) u
    have hle' : e ≤ 2 ^ (v - j) * u := by omega
    have hadd : (2 ^ (v - j) * u - e) + e = 2 ^ (v - j) * u := Nat.sub_add_cancel hle'
    apply he_odd
    have : 2 ∣ (2 ^ (v - j) * u - e) + e := by rw [hadd]; exact h2pow
    exact (Nat.dvd_add_right h2).mp this
  rw [hsub, padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hrhs_odd, add_zero]

lemma padicValNat_sub_of_eq {n d : ℕ} (hd : d < n) (hdpos : 1 ≤ d)
    (heq : padicValNat 2 d = padicValNat 2 n) :
    padicValNat 2 n + 1 ≤ padicValNat 2 (n - d) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set v := padicValNat 2 n
  have hd_dvd : 2 ^ v ∣ d := by rw [← heq]; exact pow_padicValNat_dvd
  have hn_dvd : 2 ^ v ∣ n := pow_padicValNat_dvd
  obtain ⟨e, he⟩ := hd_dvd
  obtain ⟨u, hu⟩ := hn_dvd
  have he_odd : Odd e := by
    apply Nat.not_even_iff_odd.mp; intro h2
    obtain ⟨t, ht⟩ := h2
    have hpow : 2 ^ (v + 1) ∣ d := ⟨t, by rw [he, ht, pow_succ]; ring⟩
    have := (padicValNat_dvd_iff_le (by omega : d ≠ 0)).mp hpow
    omega
  have hu_odd : Odd u := by
    apply Nat.not_even_iff_odd.mp; intro h2
    obtain ⟨t, ht⟩ := h2
    have hpow : 2 ^ (v + 1) ∣ n := ⟨t, by rw [hu, ht, pow_succ]; ring⟩
    have := (padicValNat_dvd_iff_le (by omega : n ≠ 0)).mp hpow
    omega
  have heu : e < u := by
    have : 2 ^ v * e < 2 ^ v * u := by rw [← he, ← hu]; exact hd
    exact Nat.lt_of_mul_lt_mul_left this
  have hdiff_even : 2 ∣ (u - e) := by
    obtain ⟨a, ha⟩ := hu_odd; obtain ⟨b, hb⟩ := he_odd; exact ⟨a - b, by omega⟩
  obtain ⟨w, hw⟩ := hdiff_even
  have hpow : 2 ^ (v + 1) ∣ n - d := by
    refine ⟨w, ?_⟩
    rw [hu, he, ← Nat.mul_sub_left_distrib, hw, pow_succ]; ring
  exact (padicValNat_dvd_iff_le (by omega : n - d ≠ 0)).mp hpow

theorem thm_saliquot_zone (r θ : ℝ) (hr : 1 < r) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (n : ℕ) (hn1 : 1 ≤ n) (hn : θ * (n : ℝ) ^ (r - 1) ≤ 1) :
    grundy r θ n = padicValNat 2 n + 1 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hdivs : ∀ d : ℕ, d ∈ legalDivs r θ n ↔ 1 ≤ d ∧ d ≤ n ∧ d ∣ n := by
      intro d
      rw [mem_legalDivs]
      constructor
      · rintro ⟨h1, h2, h3, _⟩; exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, h2, h3, ?_⟩
        have hdn : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
        have hdr : (d : ℝ) ^ (r - 1) ≤ (n : ℝ) ^ (r - 1) :=
          Real.rpow_le_rpow (Nat.cast_nonneg d) hdn (by linarith)
        have hsplit : (d : ℝ) ^ r = (d : ℝ) * (d : ℝ) ^ (r - 1) := by
          have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
          conv_lhs => rw [show r = 1 + (r - 1) by ring, Real.rpow_add hdpos, Real.rpow_one]
        have hle1 : θ * (d : ℝ) ^ (r - 1) ≤ 1 := by nlinarith
        rw [hsplit]
        have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        nlinarith
    have hsub_ih : ∀ m : ℕ, 1 ≤ m → m < n → grundy r θ m = padicValNat 2 m + 1 := by
      intro m hm1 hmn
      have hmr : (m : ℝ) ^ (r - 1) ≤ (n : ℝ) ^ (r - 1) :=
        Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast le_of_lt hmn) (by linarith)
      exact ih m hmn hm1 (by nlinarith)
    rw [grundy_eq_mex, mex_eq_iff]
    set v := padicValNat 2 n
    constructor
    · simp only [Finset.mem_image, not_exists, not_and]
      intro d hd hval
      have ⟨hd1, hdn, hdvd⟩ := (hdivs d).mp hd
      by_cases hdeq : d = n
      · subst hdeq; simp [grundy_zero] at hval
      · have hdlt : d < n := by omega
        rw [hsub_ih (n - d) (by omega) (by omega)] at hval
        have hdv : padicValNat 2 d ≤ v :=
          (padicValNat_dvd_iff_le (by omega : n ≠ 0)).mp (dvd_trans pow_padicValNat_dvd hdvd)
        by_cases hlt : padicValNat 2 d < v
        · have := padicValNat_sub_of_lt hdlt hd1 hlt; omega
        · have heq : padicValNat 2 d = v := by omega
          have := padicValNat_sub_of_eq hdlt hd1 heq; omega
    · intro k hk
      simp only [Finset.mem_image]
      rcases k with _ | j
      · refine ⟨n, (hdivs n).mpr ⟨hn1, le_rfl, dvd_refl n⟩, ?_⟩
        simp [grundy_zero]
      · have hjv : j < v := by omega
        have hdvd : 2 ^ j ∣ n := dvd_trans (Nat.pow_dvd_pow 2 (le_of_lt hjv)) pow_padicValNat_dvd
        have h2j_le : 2 ^ j ≤ n := Nat.le_of_dvd (by omega) hdvd
        have h2j_lt : 2 ^ j < n := by
          have h1 : 2 ^ (j + 1) ≤ n := Nat.le_of_dvd (by omega) (dvd_trans (Nat.pow_dvd_pow 2 (by omega)) pow_padicValNat_dvd)
          have h2 : 2 ^ j < 2 ^ (j + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
          omega
        refine ⟨2 ^ j, (hdivs (2 ^ j)).mpr ⟨Nat.one_le_two_pow, h2j_le, hdvd⟩, ?_⟩
        rw [hsub_ih (n - 2 ^ j) (by omega) (by omega)]
        have hval_j : padicValNat 2 (2 ^ j) = j := padicValNat.prime_pow j
        rw [padicValNat_sub_of_lt h2j_lt Nat.one_le_two_pow (by rw [hval_j]; exact hjv), hval_j]

end SmallDivisorRealExponents
