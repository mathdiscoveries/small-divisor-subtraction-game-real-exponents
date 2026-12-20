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

/-! ## Helpers for the orbit `θ_i = 2^((r-1)i)` when `1 < r ≤ log_3 6` -/

private noncomputable def orb (r : ℝ) (i : ℕ) : ℝ := (2 : ℝ) ^ ((r - 1) * (i : ℝ))

private noncomputable def cFlag (r : ℝ) (i : ℕ) : ℕ :=
  if ((3 * 2 ^ i : ℕ) : ℝ) ^ r ≤ ((6 * 2 ^ i : ℕ) : ℝ) then 1 else 0

private lemma orb_zero (r : ℝ) : orb r 0 = 1 := by simp [orb]

private lemma orb_succ (r : ℝ) (i : ℕ) : orb r (i + 1) = (2 : ℝ) ^ (r - 1) * orb r i := by
  unfold orb
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1; push_cast; ring

private lemma orb_pos (r : ℝ) (i : ℕ) : 0 < orb r i := two_rpow_pos _

private lemma orb_gt_one {r : ℝ} (hr : 1 < r) {i : ℕ} (hi : 1 ≤ i) : 1 < orb r i := by
  unfold orb
  apply Real.one_lt_rpow (by norm_num)
  exact mul_pos (by linarith) (by exact_mod_cast (by omega : 0 < i))

private lemma r_lt_two_of_three_rpow_le_six {r : ℝ} (hr2 : (3 : ℝ) ^ r ≤ 6) : r < 2 := by
  by_contra hge; push Not at hge
  have : (9 : ℝ) ≤ (3 : ℝ) ^ r := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hge
    norm_num at this; exact this
  linarith

private lemma K_ge_one {r : ℝ} (hr1 : 1 < r) (hr2 : (3 : ℝ) ^ r ≤ 6) :
    1 ≤ Nat.floor (1 / (r - 1)) := by
  have hlt2 := r_lt_two_of_three_rpow_le_six hr2
  have h1 : (1 : ℝ) ≤ 1 / (r - 1) := (one_le_div (by linarith)).mpr (by linarith)
  exact Nat.le_floor (by simpa using h1)

private lemma orb_le_two {r : ℝ} (hr1 : 1 < r) {i : ℕ} (hi : i ≤ Nat.floor (1 / (r - 1))) :
    orb r i ≤ 2 := by
  unfold orb
  have h1 : (i : ℝ) ≤ 1 / (r - 1) := le_trans (by exact_mod_cast hi) (Nat.floor_le (by positivity))
  have h2 : (r - 1) * (i : ℝ) ≤ 1 := by
    have := (le_div_iff₀ (by linarith : 0 < r - 1)).mp h1; linarith
  have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h2
  simpa using this

private lemma ceil_orb_eq_two {r : ℝ} (hr1 : 1 < r) {i : ℕ}
    (hi1 : 1 ≤ i) (hiK : i ≤ Nat.floor (1 / (r - 1))) :
    Nat.ceil (orb r i) = 2 := by
  have h1 : 1 < orb r i := orb_gt_one hr1 hi1
  have h2 : orb r i ≤ 2 := orb_le_two hr1 hiK
  exact le_antisymm (Nat.ceil_le.mpr (by simpa using h2)) (Nat.lt_ceil.mpr (by simpa using h1))

private lemma orb_K_succ_bounds {r : ℝ} (hr1 : 1 < r) (hr2 : (3 : ℝ) ^ r ≤ 6) :
    2 < orb r (Nat.floor (1 / (r - 1)) + 1) ∧ orb r (Nat.floor (1 / (r - 1)) + 1) < 3 := by
  set K := Nat.floor (1 / (r - 1))
  have hK1 : 1 ≤ K := K_ge_one hr1 hr2
  have hgt1 : 1 < (r - 1) * ((K + 1 : ℕ) : ℝ) := by
    have hlt := Nat.lt_floor_add_one (1 / (r - 1))
    have := (div_lt_iff₀ (by linarith : 0 < r - 1)).mp hlt
    push_cast; linarith
  have hlo : 2 < orb r (K + 1) := by
    unfold orb
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hgt1
    simpa using this
  have hle32 : (r - 1) * ((K + 1 : ℕ) : ℝ) ≤ 3 / 2 := by
    by_cases hK2 : 2 ≤ K
    · have hK_le : (K : ℝ) ≤ 1 / (r - 1) := Nat.floor_le (by positivity)
      have h1 : (r - 1) * (K : ℝ) ≤ 1 := by
        have := (le_div_iff₀ (by linarith : 0 < r - 1)).mp hK_le; linarith
      have h2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
      push_cast; nlinarith
    · have hKeq : K = 1 := by omega
      rw [hKeq]; push_cast
      have h3sub : (3 : ℝ) ^ (r - 1) ≤ 2 := by
        have := rpow_split (x := (3 : ℝ)) (r := r) (by norm_num)
        linarith
      have hpow : (3 : ℝ) ^ ((r - 1) * 2) ≤ 4 := by
        rw [Real.rpow_mul (by norm_num), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (r - 1)]
      by_contra hgt; push Not at hgt
      have h1 : (3 : ℝ) ^ ((3 : ℝ) / 2) < (3 : ℝ) ^ ((r - 1) * 2) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      have h2 : (4 : ℝ) < (3 : ℝ) ^ ((3 : ℝ) / 2) := by
        have hsq : (4 : ℝ) ^ (2 : ℕ) < ((3 : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast ((3 : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)]
          norm_num
        by_contra hle; push Not at hle
        have := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hle 2
        linarith
      linarith
  have hhi : orb r (K + 1) < 3 := by
    unfold orb
    have h1 : (2 : ℝ) ^ ((r - 1) * ((K + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hle32
    have h2 : (2 : ℝ) ^ ((3 : ℝ) / 2) < 3 := by
      have hsq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) < (3 : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)]
        norm_num
      by_contra hge; push Not at hge
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hge 2
      linarith
    linarith
  exact ⟨hlo, hhi⟩

private lemma cFlag_iff {r : ℝ} (i : ℕ) :
    3 ∈ legalDivs r (orb r i) 6 ↔ cFlag r i = 1 := by
  have hmul : orb r i * (3 : ℝ) ^ r ≤ 6 ↔ ((3 * 2 ^ i : ℕ) : ℝ) ^ r ≤ ((6 * 2 ^ i : ℕ) : ℝ) := by
    have h2i_pos : (0 : ℝ) < (2 : ℝ) ^ (i : ℝ) := two_rpow_pos _
    have hcast3 : ((3 * 2 ^ i : ℕ) : ℝ) ^ r = (3 : ℝ) ^ r * ((2 : ℝ) ^ (i : ℝ) * orb r i) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (by positivity)]
      rw [← Real.rpow_natCast (2 : ℝ) i, ← Real.rpow_mul (by norm_num)]
      unfold orb
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; congr 1; ring
    have hcast6 : ((6 * 2 ^ i : ℕ) : ℝ) = 6 * (2 : ℝ) ^ (i : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, ← Real.rpow_natCast]
    rw [hcast3, hcast6]
    constructor <;> intro h <;> nlinarith
  unfold cFlag
  rw [mem_legalDivs]
  have h36 : 1 ≤ 3 ∧ 3 ≤ 6 ∧ 3 ∣ 6 := by decide
  constructor
  · intro h; rw [if_pos (hmul.mp (by simpa using h.2.2.2))]
  · intro h
    have hcond : ((3 * 2 ^ i : ℕ) : ℝ) ^ r ≤ ((6 * 2 ^ i : ℕ) : ℝ) := by
      by_contra hne; rw [if_neg hne] at h; omega
    exact ⟨h36.1, h36.2.1, h36.2.2, by simpa using hmul.mpr hcond⟩

private lemma cFlag_zero {r : ℝ} (hr2 : (3 : ℝ) ^ r ≤ 6) : cFlag r 0 = 1 := by
  unfold cFlag; rw [if_pos]; simpa using hr2

private lemma cFlag_anti {r : ℝ} (hr1 : 1 < r) {i j : ℕ} (hij : i ≤ j) :
    cFlag r j ≤ cFlag r i := by
  unfold cFlag
  split_ifs with hj hi
  · exact le_rfl
  · exfalso; apply hi
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((r - 1) * ((j - i : ℕ) : ℝ)) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg (by linarith) (Nat.cast_nonneg _))
    have h1 := (cFlag_iff (r := r) j).mpr (by unfold cFlag; rw [if_pos hj])
    have h1' : orb r j * (3 : ℝ) ^ r ≤ 6 := by simpa using (mem_legalDivs.mp h1).2.2.2
    have horb : orb r i ≤ orb r j := by
      unfold orb; apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      nlinarith
    have hmem : 3 ∈ legalDivs r (orb r i) 6 := by
      rw [mem_legalDivs]; refine ⟨by omega, by omega, by decide, ?_⟩
      have : (0 : ℝ) ≤ (3 : ℝ) ^ r := Real.rpow_nonneg (by norm_num) r
      push_cast; nlinarith
    have hci := (cFlag_iff (r := r) i).mp hmem
    unfold cFlag at hci
    rw [if_neg hi] at hci; omega
  · omega
  · exact le_rfl

private lemma cFlag_K_zero {r : ℝ} (hr1 : 1 < r) (hr2 : (3 : ℝ) ^ r ≤ 6) :
    cFlag r (Nat.floor (1 / (r - 1))) = 0 := by
  set K := Nat.floor (1 / (r - 1))
  unfold cFlag
  rw [if_neg]
  intro hle
  have h1 : 3 ∈ legalDivs r (orb r K) 6 := (cFlag_iff K).mpr (by unfold cFlag; rw [if_pos hle])
  have h2 : orb r K * (3 : ℝ) ^ r ≤ 6 := by simpa using (mem_legalDivs.mp h1).2.2.2
  have h3r : (3 : ℝ) ^ r = 3 * (3 : ℝ) ^ (r - 1) := rpow_split (by norm_num)
  have h23 : (2 : ℝ) ^ (r - 1) < (3 : ℝ) ^ (r - 1) :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) (by linarith)
  have hK1 := (orb_K_succ_bounds hr1 hr2).1
  rw [orb_succ] at hK1
  have horbpos := orb_pos r K
  nlinarith

private lemma two_mem_legalDivs_small {r : ℝ} (hr1 : 1 < r) (hr2 : (3 : ℝ) ^ r ≤ 6)
    {i m : ℕ} (hiK : i ≤ Nat.floor (1 / (r - 1))) (hm : 6 ≤ m) (h2m : 2 ∣ m) :
    2 ∈ legalDivs r (orb r i) m := by
  rw [mem_legalDivs]
  refine ⟨by omega, by omega, h2m, ?_⟩
  have h1 : orb r i * (2 : ℝ) ^ r = 2 * orb r (i + 1) := by
    rw [orb_succ, ← two_mul_rpow_sub_one r]; ring
  have h2 : orb r (i + 1) < 3 := by
    have hle : orb r (i + 1) ≤ orb r (Nat.floor (1 / (r - 1)) + 1) := by
      unfold orb; apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have : ((i + 1 : ℕ) : ℝ) ≤ ((Nat.floor (1 / (r - 1)) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ Nat.floor (1 / (r - 1)) + 1)
      nlinarith
    linarith [(orb_K_succ_bounds hr1 hr2).2]
  have hm6 : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  push_cast; linarith

private lemma proper_div_sub_ge_half {r : ℝ} (hr1 : 1 < r) {i m e : ℕ}
    (hi : 1 ≤ i) (he : e ∈ legalDivs r (orb r i) m) :
    m ≤ 2 * (m - e) := by
  have heb := mem_legalDivs.mp he
  obtain ⟨k, hk⟩ := heb.2.2.1
  have horb1 : 1 < orb r i := orb_gt_one hr1 hi
  have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
  have her : (1 : ℝ) ≤ (e : ℝ) ^ (r - 1) :=
    Real.one_le_rpow (by exact_mod_cast heb.1) (by linarith)
  have hk_ge : orb r i * (e : ℝ) ^ (r - 1) ≤ (k : ℝ) := by
    have h2 := heb.2.2.2; rw [rpow_split hepos, hk, Nat.cast_mul] at h2; nlinarith
  have hk2 : 2 ≤ k := by
    have : (1 : ℝ) < (k : ℝ) := by nlinarith
    have : 1 < k := by exact_mod_cast this
    omega
  have : 2 * e ≤ e * k := by nlinarith
  omega

/-! ## Seeded functions `h_{i, s}` (Steps 1–5 of Theorem X) -/

private noncomputable def seededAux (r : ℝ) (i s : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, m =>
    if m = 3 then s
    else if m = 4 then 0
    else if m = 5 then 1
    else if 6 ≤ m then mex ((legalDivs r (orb r i) m).image (fun e => seededAux r i s f (m - e)))
    else 0

private noncomputable def seeded (r : ℝ) (i s m : ℕ) : ℕ := seededAux r i s m m

private lemma seededAux_eq_of_ge {r : ℝ} (hr1 : 1 < r) {i s : ℕ} (hi : 1 ≤ i) :
    ∀ (m f₁ f₂ : ℕ), m ≤ f₁ → m ≤ f₂ → seededAux r i s f₁ m = seededAux r i s f₂ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro f₁ f₂ hf₁ hf₂
    rcases m with _ | m
    · rcases f₁ with _ | f₁ <;> rcases f₂ with _ | f₂ <;> simp [seededAux]
    · rcases f₁ with _ | f₁; · omega
      rcases f₂ with _ | f₂; · omega
      simp only [seededAux]
      split_ifs <;> try rfl
      congr 1
      apply Finset.image_congr
      intro e he
      have heb := mem_legalDivs.mp he
      exact ih (m + 1 - e) (by omega) f₁ f₂ (by omega) (by omega)

private lemma seeded_three (r : ℝ) (i s : ℕ) : seeded r i s 3 = s := by simp [seeded, seededAux]
private lemma seeded_four (r : ℝ) (i s : ℕ) : seeded r i s 4 = 0 := by simp [seeded, seededAux]
private lemma seeded_five (r : ℝ) (i s : ℕ) : seeded r i s 5 = 1 := by simp [seeded, seededAux]

private lemma seeded_ge_six {r : ℝ} (hr1 : 1 < r) {i s m : ℕ} (hi : 1 ≤ i) (hm : 6 ≤ m) :
    seeded r i s m = mex ((legalDivs r (orb r i) m).image (fun e => seeded r i s (m - e))) := by
  rcases m with _ | m; · omega
  unfold seeded
  simp only [seededAux, show m + 1 ≠ 3 by omega, show m + 1 ≠ 4 by omega,
    show m + 1 ≠ 5 by omega, hm, ↓reduceIte]
  congr 1
  apply Finset.image_congr
  intro e he
  have heb := mem_legalDivs.mp he
  exact seededAux_eq_of_ge hr1 hi (m + 1 - e) m (m + 1 - e) (by omega) le_rfl

private lemma seeded_unique {r : ℝ} (hr1 : 1 < r) {i s : ℕ} (hi : 1 ≤ i) (F : ℕ → ℕ)
    (h3 : F 3 = s) (h4 : F 4 = 0) (h5 : F 5 = 1)
    (hrec : ∀ m, 6 ≤ m → F m = mex ((legalDivs r (orb r i) m).image (fun e => F (m - e)))) :
    ∀ m, 3 ≤ m → F m = seeded r i s m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm3
    by_cases h6 : m < 6
    · interval_cases m
      · rw [h3, seeded_three]
      · rw [h4, seeded_four]
      · rw [h5, seeded_five]
    · push Not at h6
      rw [hrec m h6, seeded_ge_six hr1 hi h6]
      congr 1
      apply Finset.image_congr
      intro e he
      have heb := mem_legalDivs.mp he
      have hhalf := proper_div_sub_ge_half hr1 hi he
      exact ih (m - e) (by omega) (by omega)

-- Step 2: level K+1 is unseeded
private lemma step2_level_K_succ {r : ℝ} (hr1 : 1 < r) (hr2 : (3 : ℝ) ^ r ≤ 6) :
    let K := Nat.floor (1 / (r - 1))
    ∀ m, 3 ≤ m → grundy r (orb r (K + 1)) m = seeded r (K + 1) 1 m := by
  set K := Nat.floor (1 / (r - 1))
  have ⟨hlo, hhi⟩ := orb_K_succ_bounds hr1 hr2
  have hθpos : 0 < orb r (K + 1) := orb_pos r (K + 1)
  have hceil : Nat.ceil (orb r (K + 1)) = 3 :=
    le_antisymm (Nat.ceil_le.mpr (by push_cast; linarith)) (Nat.lt_ceil.mpr (by push_cast; linarith))
  have h2r : (2 : ℝ) < (2 : ℝ) ^ r := by
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hr1; simpa using this
  -- Direct check of g(3), g(4), g(5)
  have h0 : grundy r (orb r (K + 1)) 2 = 0 := lemma_L1_a hr1 hθpos (by push_cast; linarith)
  have hd3 : legalDivs r (orb r (K + 1)) 3 = {1} := by
    ext d; simp only [Finset.mem_singleton, mem_legalDivs]
    constructor
    · rintro ⟨hd1, hd3, hdvd, hle⟩
      interval_cases d
      · rfl
      · exfalso; omega
      · exfalso
        have : (3 : ℝ) ≤ (3 : ℝ) ^ r := by
          have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) (le_of_lt hr1); simpa using this
        push_cast at hle; nlinarith
    · rintro rfl; exact ⟨le_rfl, by omega, one_dvd 3, by simp only [Nat.cast_one, Real.one_rpow, mul_one]; push_cast; linarith⟩
  have hg3 : grundy r (orb r (K + 1)) 3 = 1 := by
    rw [grundy_eq_mex, hd3, Finset.image_singleton, show 3 - 1 = 2 by rfl, h0]; simp [mex, mexAux]
  have hd4 : legalDivs r (orb r (K + 1)) 4 = {1} := by
    ext d; simp only [Finset.mem_singleton, mem_legalDivs]
    constructor
    · rintro ⟨hd1, hd4, hdvd, hle⟩
      interval_cases d
      · rfl
      · exfalso; push_cast at hle; nlinarith
      · exfalso; omega
      · exfalso
        have : (4 : ℝ) ≤ (4 : ℝ) ^ r := by
          have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) (le_of_lt hr1); simpa using this
        push_cast at hle; nlinarith
    · rintro rfl; exact ⟨le_rfl, by omega, one_dvd 4, by simp only [Nat.cast_one, Real.one_rpow, mul_one]; push_cast; linarith⟩
  have hg4 : grundy r (orb r (K + 1)) 4 = 0 := by
    rw [grundy_eq_mex, hd4, Finset.image_singleton, show 4 - 1 = 3 by rfl, hg3]; simp [mex, mexAux]
  have hd5 : legalDivs r (orb r (K + 1)) 5 = {1} := by
    ext d; simp only [Finset.mem_singleton, mem_legalDivs]
    constructor
    · rintro ⟨hd1, hd5, hdvd, hle⟩
      interval_cases d
      · rfl
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso
        have : (5 : ℝ) ≤ (5 : ℝ) ^ r := by
          have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5) (le_of_lt hr1); simpa using this
        push_cast at hle; nlinarith
    · rintro rfl; exact ⟨le_rfl, by omega, one_dvd 5, by simp only [Nat.cast_one, Real.one_rpow, mul_one]; push_cast; linarith⟩
  have hg5 : grundy r (orb r (K + 1)) 5 = 1 := by
    rw [grundy_eq_mex, hd5, Finset.image_singleton, show 5 - 1 = 4 by rfl, hg4]; simp [mex, mexAux]
  exact seeded_unique hr1 (by omega) (grundy r (orb r (K + 1))) hg3 hg4 hg5
    (fun m _ => grundy_eq_mex r (orb r (K + 1)) m)

-- Step 3 (Lemma D1): one halving step of a seeded function
private lemma step3_D1 {r : ℝ} (hr1 : 1 < r) (hr2 : (3 : ℝ) ^ r ≤ 6)
    {i s : ℕ} (hi1 : 1 ≤ i) (hiK : i ≤ Nat.floor (1 / (r - 1))) (hs : s = 1 ∨ s = 2) :
    (∀ m, 6 ≤ m → (Odd m → seeded r i s m = 0) ∧ (Even m → 1 ≤ seeded r i s m)) ∧
    seeded r i s 6 = 2 + (if s = 2 ∧ cFlag r i = 1 then 1 else 0) ∧
    (∀ m, 3 ≤ m → seeded r i s (2 * m) = 1 + seeded r (i + 1) (seeded r i s 6 - 1) m) := by
  have hθ_le2 : orb r i ≤ 2 := orb_le_two hr1 hiK
  have hθ_pos : 0 < orb r i := orb_pos r i
  -- (b) h(6)
  have h6 : seeded r i s 6 = 2 + (if s = 2 ∧ cFlag r i = 1 then 1 else 0) := by
    rw [seeded_ge_six hr1 hi1 le_rfl]
    have h1 : 1 ∈ legalDivs r (orb r i) 6 := one_mem_legalDivs hθ_pos (by push_cast; linarith)
    have h2 : 2 ∈ legalDivs r (orb r i) 6 := two_mem_legalDivs_small hr1 hr2 hiK le_rfl (by decide)
    have h6_not : 6 ∉ legalDivs r (orb r i) 6 := fun h => by
      have := proper_div_sub_ge_half hr1 hi1 h; omega
    have hdivs : legalDivs r (orb r i) 6 = if cFlag r i = 1 then {1, 2, 3} else {1, 2} := by
      ext d
      by_cases hc : cFlag r i = 1
      · rw [if_pos hc]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hd
          obtain ⟨hd1, hd6, hdvd, _⟩ := mem_legalDivs.mp hd
          interval_cases d
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exfalso; omega
          · exfalso; omega
          · exfalso; exact h6_not hd
        · rintro (rfl | rfl | rfl)
          · exact h1
          · exact h2
          · exact (cFlag_iff i).mpr hc
      · rw [if_neg hc]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hd
          obtain ⟨hd1, hd6, hdvd, _⟩ := mem_legalDivs.mp hd
          interval_cases d
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exfalso; exact hc ((cFlag_iff i).mp hd)
          · exfalso; omega
          · exfalso; omega
          · exfalso; exact h6_not hd
        · rintro (rfl | rfl)
          · exact h1
          · exact h2
    rw [hdivs]
    by_cases hc : cFlag r i = 1
    · rw [if_pos hc]
      simp only [Finset.image_insert, Finset.image_singleton,
        show 6 - 1 = 5 by rfl, show 6 - 2 = 4 by rfl, show 6 - 3 = 3 by rfl,
        seeded_five, seeded_four, seeded_three]
      rcases hs with rfl | rfl
      · simp [hc, mex, mexAux]
      · simp [hc, mex, mexAux]
    · rw [if_neg hc]
      simp only [Finset.image_insert, Finset.image_singleton,
        show 6 - 1 = 5 by rfl, show 6 - 2 = 4 by rfl,
        seeded_five, seeded_four]
      simp [hc, mex, mexAux]
  -- (a) odd m ≥ 7 -> 0, even m ≥ 6 -> ≥ 1
  have ha : ∀ m, 6 ≤ m → (Odd m → seeded r i s m = 0) ∧ (Even m → 1 ≤ seeded r i s m) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm6
      constructor
      · intro ho
        rw [seeded_ge_six hr1 hi1 hm6, mex_eq_zero_iff]
        simp only [Finset.mem_image, not_exists, not_and]
        intro e he h0
        have heb := mem_legalDivs.mp he
        have hhalf := proper_div_sub_ge_half hr1 hi1 he
        have he_odd : Odd e := Odd.of_dvd_nat ho heb.2.2.1
        have hme_even : Even (m - e) := by
          obtain ⟨a, ha⟩ := ho; obtain ⟨b, hb⟩ := he_odd; exact ⟨a - b, by omega⟩
        have hme_ge6 : 6 ≤ m - e := by
          by_contra hlt; push Not at hlt
          have hme4 : m - e = 4 := by obtain ⟨t, ht⟩ := hme_even; omega
          have hdvd4 : e ∣ 4 := by
            have : e ∣ m - e := Nat.dvd_sub heb.2.2.1 (dvd_refl e)
            rwa [hme4] at this
          have he1 : e = 1 := by
            have he_le4 : e ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
            have he_ge1 : 1 ≤ e := heb.1
            interval_cases e
            · rfl
            · exact absurd he_odd (by decide)
            · exact absurd hdvd4 (by decide)
            · exact absurd he_odd (by decide)
          omega
        have := (ih (m - e) (by omega) hme_ge6).2 hme_even
        omega
      · intro hev
        by_cases hm6' : m = 6
        · subst hm6'; rw [h6]; omega
        · have hm8 : 8 ≤ m := by obtain ⟨t, ht⟩ := hev; omega
          rw [seeded_ge_six hr1 hi1 hm6, mex_pos_iff]
          simp only [Finset.mem_image]
          refine ⟨1, one_mem_legalDivs hθ_pos (by
            have : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm8
            linarith), ?_⟩
          have ho : Odd (m - 1) := by obtain ⟨t, ht⟩ := hev; exact ⟨t - 1, by omega⟩
          exact (ih (m - 1) (by omega) (by omega)).1 ho
  -- (c) halving for m ≥ 3
  have hc : ∀ m, 3 ≤ m → seeded r i s (2 * m) = 1 + seeded r (i + 1) (seeded r i s 6 - 1) m := by
    let F : ℕ → ℕ := fun m => seeded r i s (2 * m) - 1
    have hF3 : F 3 = seeded r i s 6 - 1 := rfl
    have h8 : seeded r i s 8 = 1 := by
      rw [seeded_ge_six hr1 hi1 (by omega : 6 ≤ 8), mex_eq_iff]
      have h1 : 1 ∈ legalDivs r (orb r i) 8 := one_mem_legalDivs hθ_pos (by push_cast; linarith)
      have h8_not : 8 ∉ legalDivs r (orb r i) 8 := fun h => by
        have := proper_div_sub_ge_half hr1 hi1 h; omega
      constructor
      · simp only [Finset.mem_image, not_exists, not_and]
        intro e he hval
        obtain ⟨he1, he_le, hdvd, _⟩ := mem_legalDivs.mp he
        interval_cases e
        · have h7 : seeded r i s 7 = 0 := (ha 7 (by omega)).1 ⟨3, rfl⟩
          rw [show 8 - 1 = 7 by rfl, h7] at hval; omega
        · rw [show 8 - 2 = 6 by rfl, h6] at hval; omega
        · exfalso; omega
        · rw [show 8 - 4 = 4 by rfl, seeded_four] at hval; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exact h8_not he
      · intro k hk
        have hk0 : k = 0 := by omega
        subst hk0
        simp only [Finset.mem_image]
        exact ⟨1, h1, (ha 7 (by omega)).1 ⟨3, rfl⟩⟩
    have hF4 : F 4 = 0 := by simp [F, h8]
    have h10 : seeded r i s 10 = 2 := by
      rw [seeded_ge_six hr1 hi1 (by omega : 6 ≤ 10), mex_eq_iff]
      have h1 : 1 ∈ legalDivs r (orb r i) 10 := one_mem_legalDivs hθ_pos (by push_cast; linarith)
      have h2 : 2 ∈ legalDivs r (orb r i) 10 := two_mem_legalDivs_small hr1 hr2 hiK (by omega) (by decide)
      have h10_not : 10 ∉ legalDivs r (orb r i) 10 := fun h => by
        have := proper_div_sub_ge_half hr1 hi1 h; omega
      constructor
      · simp only [Finset.mem_image, not_exists, not_and]
        intro e he hval
        obtain ⟨he1, he_le, hdvd, _⟩ := mem_legalDivs.mp he
        interval_cases e
        · have h9 : seeded r i s 9 = 0 := (ha 9 (by omega)).1 ⟨4, rfl⟩
          rw [show 10 - 1 = 9 by rfl, h9] at hval; omega
        · rw [show 10 - 2 = 8 by rfl, h8] at hval; omega
        · exfalso; omega
        · exfalso; omega
        · rw [show 10 - 5 = 5 by rfl, seeded_five] at hval; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exact h10_not he
      · intro k hk
        simp only [Finset.mem_image]
        interval_cases k
        · exact ⟨1, h1, (ha 9 (by omega)).1 ⟨4, rfl⟩⟩
        · exact ⟨2, h2, h8⟩
    have hF5 : F 5 = 1 := by simp [F, h10]
    have hFrec : ∀ m, 6 ≤ m → F m = mex ((legalDivs r (orb r (i + 1)) m).image (fun e => F (m - e))) := by
      intro m hm6
      have hpos_m : 1 ≤ seeded r i s (2 * m) := (ha (2 * m) (by omega)).2 ⟨m, by omega⟩
      have heq_mex : seeded r i s (2 * m) =
          mex (insert 0 (((legalDivs r (orb r (i + 1)) m).image (fun e => F (m - e))).image (fun x => x + 1))) := by
        rw [seeded_ge_six hr1 hi1 (by omega : 6 ≤ 2 * m)]
        congr 1
        ext y
        simp only [Finset.mem_image, Finset.mem_insert]
        constructor
        · rintro ⟨d, hd, rfl⟩
          by_cases hde : Even d
          · obtain ⟨e, he⟩ := hde
            have hd2 : d = 2 * e := by omega
            subst hd2
            have he_mem : e ∈ legalDivs r (orb r (i + 1)) m := by
              rw [orb_succ]; exact even_mem_legalDivs_iff.mp hd
            have heb := mem_legalDivs.mp he_mem
            have hhalf := proper_div_sub_ge_half hr1 (by omega : 1 ≤ i + 1) he_mem
            have hpos' : 1 ≤ seeded r i s (2 * (m - e)) := (ha (2 * (m - e)) (by omega)).2 ⟨m - e, by omega⟩
            have hsub : 2 * m - 2 * e = 2 * (m - e) := by omega
            right; refine ⟨F (m - e), ⟨e, he_mem, rfl⟩, ?_⟩
            simp only [F]; rw [hsub]; omega
          · have hdo : Odd d := Nat.not_even_iff_odd.mp hde
            have hdb := mem_legalDivs.mp hd
            have hhalf := proper_div_sub_ge_half hr1 hi1 hd
            have hodd' : Odd (2 * m - d) := by obtain ⟨b, hb⟩ := hdo; exact ⟨m - b - 1, by omega⟩
            left; exact (ha (2 * m - d) (by omega)).1 hodd'
        · rintro (rfl | ⟨x, ⟨e, he_mem, rfl⟩, rfl⟩)
          · refine ⟨1, one_mem_legalDivs hθ_pos (by
              have : (12 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 12 ≤ 2 * m)
              linarith), ?_⟩
            exact (ha (2 * m - 1) (by omega)).1 ⟨m - 1, by omega⟩
          · have hd_mem : 2 * e ∈ legalDivs r (orb r i) (2 * m) := by
              rw [even_mem_legalDivs_iff, ← orb_succ]; exact he_mem
            refine ⟨2 * e, hd_mem, ?_⟩
            have heb := mem_legalDivs.mp he_mem
            have hhalf := proper_div_sub_ge_half hr1 (by omega : 1 ≤ i + 1) he_mem
            have hpos' : 1 ≤ seeded r i s (2 * (m - e)) := (ha (2 * (m - e)) (by omega)).2 ⟨m - e, by omega⟩
            have hsub : 2 * m - 2 * e = 2 * (m - e) := by omega
            simp only [F]; rw [hsub]; omega
      rw [mex_insert_zero_image_succ] at heq_mex
      show seeded r i s (2 * m) - 1 = _
      rw [heq_mex]; omega
    have huniq := seeded_unique hr1 (by omega : 1 ≤ i + 1) F hF3 hF4 hF5 hFrec
    intro m hm3
    have hpos_m : 1 ≤ seeded r i s (2 * m) := (ha (2 * m) (by omega)).2 ⟨m, by omega⟩
    have := huniq m hm3
    simp only [F] at this; omega
  exact ⟨ha, h6, hc⟩

-- Step 4: True values at seeds 3, 4, 5 for levels 1 ≤ i ≤ K
private lemma step4_true_seeds {r : ℝ} (hr1 : 1 < r) (hr2 : (3 : ℝ) ^ r ≤ 6)
    {i : ℕ} (hi1 : 1 ≤ i) (hiK : i ≤ Nat.floor (1 / (r - 1))) :
    grundy r (orb r i) 3 = 0 ∧ grundy r (orb r i) 5 = 0 ∧
    grundy r (orb r i) 4 = if i < Nat.floor (1 / (r - 1)) then 2 else 1 := by
  have hceil : Nat.ceil (orb r i) = 2 := ceil_orb_eq_two hr1 hi1 hiK
  have hev : Even (Nat.ceil (orb r i)) := by rw [hceil]; exact ⟨1, rfl⟩
  have hLE := lemma_LE hr1 (orb_pos r i) hev
  have h3 : grundy r (orb r i) 3 = 0 := (hLE 3).1 ⟨1, rfl⟩
  have h5 : grundy r (orb r i) 5 = 0 := (hLE 5).1 ⟨2, rfl⟩
  have h4 : grundy r (orb r i) 4 = 1 + grundy r (orb r (i + 1)) 2 := by
    have h := (hLE 4).2 ⟨2, rfl⟩
    have h4ge : orb r i ≤ (4 : ℝ) := by linarith [orb_le_two hr1 hiK]
    rw [if_neg (not_lt.mpr (by simpa using h4ge)), ← orb_succ] at h
    simpa using h
  refine ⟨h3, h5, ?_⟩
  rw [h4]
  by_cases hlt : i < Nat.floor (1 / (r - 1))
  · rw [if_pos hlt]
    have hceil' : Nat.ceil (orb r (i + 1)) = 2 := ceil_orb_eq_two hr1 (by omega) (by omega)
    have h2lt : (2 : ℝ) < (2 : ℝ) ^ r * orb r (i + 1) := by
      have h1 : 1 < orb r (i + 1) := orb_gt_one hr1 (by omega)
      have h2 : (2 : ℝ) < (2 : ℝ) ^ r := by
        have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hr1; simpa using this
      nlinarith
    have hg2 := lemma_L1_c hr1 (orb_pos r (i + 1)) (by rw [hceil']) (by simpa using h2lt)
    rw [hceil'] at hg2; simp at hg2; omega
  · rw [if_neg hlt]
    have heq : i = Nat.floor (1 / (r - 1)) := by omega
    rw [heq]
    have hgt2 := (orb_K_succ_bounds hr1 hr2).1
    rw [lemma_L1_a hr1 (orb_pos r _) (by push_cast; linarith)]

-- Step 5 (Lemma D3): defect set for 1 ≤ i ≤ K + 1
private lemma step5_defect_set {r : ℝ} (hr1 : 1 < r) (hr2 : (3 : ℝ) ^ r ≤ 6) :
    ∀ d : ℕ, d ≤ Nat.floor (1 / (r - 1)) →
      ∀ s : ℕ, (s = 1 ∨ s = 2) → (d = 0 → s = 1) →
      ∀ m : ℕ, 3 ≤ m →
        (seeded r (Nat.floor (1 / (r - 1)) + 1 - d) s m ≠
          grundy r (orb r (Nat.floor (1 / (r - 1)) + 1 - d)) m ↔
         ∃ t < d, m = 3 * 2 ^ t ∨ m = 4 * 2 ^ t ∨ m = 5 * 2 ^ t) := by
  set K := Nat.floor (1 / (r - 1))
  intro d
  induction d with
  | zero =>
    intro _ s _ hs1 m hm3
    rw [hs1 rfl, Nat.sub_zero, step2_level_K_succ hr1 hr2 m hm3]
    constructor
    · exact fun h => absurd rfl h
    · rintro ⟨t, ht, _⟩; omega
  | succ d ih =>
    intro hd s hs _ m hm3
    set i := K + 1 - (d + 1)
    have hi1 : 1 ≤ i := by omega
    have hiK : i ≤ K := by omega
    have hi_succ : i + 1 = K + 1 - d := by omega
    have hD1 := step3_D1 hr1 hr2 hi1 hiK hs
    have hceil : Nat.ceil (orb r i) = 2 := ceil_orb_eq_two hr1 hi1 hiK
    have hLE := lemma_LE hr1 (orb_pos r i) (by rw [hceil]; exact ⟨1, rfl⟩)
    have hseeds := step4_true_seeds hr1 hr2 hi1 hiK
    by_cases hm6 : m < 6
    · interval_cases m
      · rw [seeded_three, hseeds.1]
        constructor
        · intro _; exact ⟨0, by omega, Or.inl rfl⟩
        · intro _; rcases hs with rfl | rfl <;> decide
      · rw [seeded_four, hseeds.2.2]
        constructor
        · intro _; exact ⟨0, by omega, Or.inr (Or.inl rfl)⟩
        · intro _; split_ifs <;> decide
      · rw [seeded_five, hseeds.2.1]
        constructor
        · intro _; exact ⟨0, by omega, Or.inr (Or.inr rfl)⟩
        · intro _; decide
    · push Not at hm6
      by_cases hm_odd : Odd m
      · rw [(hD1.1 m hm6).1 hm_odd, (hLE m).1 hm_odd]
        simp only [ne_eq, not_true_eq_false, false_iff, not_exists, not_and]
        intro t ht hcase
        rcases t with _ | t
        · rcases hcase with rfl | rfl | rfl <;> omega
        · obtain ⟨b, hb⟩ := hm_odd
          rcases hcase with h | h | h <;> (rw [pow_succ] at h; omega)
      · obtain ⟨u, rfl⟩ := Nat.not_odd_iff_even.mp hm_odd
        have h2u : u + u = 2 * u := by omega
        rw [h2u] at hm6 ⊢
        have hu3 : 3 ≤ u := by omega
        rw [hD1.2.2 u hu3]
        have hg2u : grundy r (orb r i) (2 * u) = 1 + grundy r (orb r (i + 1)) u := by
          have h := (hLE (2 * u)).2 ⟨u, by omega⟩
          have hge : orb r i ≤ ((2 * u : ℕ) : ℝ) := by
            have : (6 : ℝ) ≤ ((2 * u : ℕ) : ℝ) := by exact_mod_cast hm6
            linarith [orb_le_two hr1 hiK]
          rw [if_neg (not_lt.mpr hge), show 2 * u / 2 = u by omega, ← orb_succ] at h
          exact h
        rw [hg2u]
        set s' := seeded r i s 6 - 1
        have hs' : s' = 1 ∨ s' = 2 := by
          simp only [s']; rw [hD1.2.1]; split_ifs <;> omega
        have hs'0 : d = 0 → s' = 1 := by
          intro hd0
          have hi_eq : i = K := by omega
          simp only [s']; rw [hD1.2.1, hi_eq, cFlag_K_zero hr1 hr2]; simp
        have hih := ih (by omega) s' hs' hs'0 u hu3
        rw [← hi_succ] at hih
        have hne_iff : 1 + seeded r (i + 1) s' u ≠ 1 + grundy r (orb r (i + 1)) u ↔
            seeded r (i + 1) s' u ≠ grundy r (orb r (i + 1)) u := by omega
        rw [hne_iff, hih]
        constructor
        · rintro ⟨t, ht, hcase⟩
          refine ⟨t + 1, by omega, ?_⟩
          rcases hcase with rfl | rfl | rfl
          · left; rw [pow_succ]; ring
          · right; left; rw [pow_succ]; ring
          · right; right; rw [pow_succ]; ring
        · rintro ⟨t, ht, hcase⟩
          rcases t with _ | t
          · rcases hcase with h | h | h <;> omega
          · refine ⟨t, by omega, ?_⟩
            rcases hcase with h | h | h
            · left; rw [pow_succ] at h; omega
            · right; left; rw [pow_succ] at h; omega
            · right; right; rw [pow_succ] at h; omega

-- Step 6: Level 0 matches `1 + seeded r 1 2 m` for all m ≥ 3
private lemma step6_level_zero {r : ℝ} (hr1 : 1 < r) (hr2 : (3 : ℝ) ^ r ≤ 6) :
    ∀ m : ℕ, 3 ≤ m → grundy r 1 (2 * m) = 1 + seeded r 1 2 m := by
  have hA1 : Nat.ceil ((2 : ℝ) ^ (r - 1) * 1) = 2 := by
    have := ceil_orb_eq_two hr1 le_rfl (K_ge_one hr1 hr2)
    simpa [orb] using this
  have hO1 := lemma_LO1 hr1 le_rfl (by simp : Odd (Nat.ceil (1 : ℝ)))
  have hLO2 := lemma_LO2_a hr1 le_rfl (by simp : Odd (Nat.ceil (1 : ℝ)))
  have hθ1 : (2 : ℝ) ^ (r - 1) * 1 = orb r 1 := by simp [orb]
  have hg4 : grundy r 1 4 = 2 := by
    have := hO1.2.2.2.1; rw [hA1] at this; exact this
  have hstray : ∀ m, (∃ d k, strayPair r 1 d k ∧ 2 * m = d * k) ↔ m = 3 := by
    intro m; constructor
    · rintro ⟨d, k, hsp, h2m⟩
      rcases (cor_C2_stray_iff hr1 d k).mp hsp with ⟨_, rfl, rfl⟩
      omega
    · rintro rfl
      exact ⟨3, 2, (cor_C2_stray_iff hr1 3 2).mpr ⟨hr2, rfl, rfl⟩, rfl⟩
  let γ : ℕ → ℕ := fun m => grundy r 1 (2 * m) - 1
  have hpos : ∀ m, 2 ≤ m → 1 ≤ grundy r 1 (2 * m) := by
    intro m hm2
    exact hO1.2.2.2.2.2 (2 * m) (by rw [hA1]; omega) ⟨m, by omega⟩
  have hg6 : grundy r 1 6 = 3 := by
    have h := hLO2.2.2 3 (by rw [hA1]; omega)
    rw [hstray 3, if_pos rfl, hθ1] at h
    have hd3 : legalDivs r (orb r 1) 3 = {1} := by
      ext e; simp only [Finset.mem_singleton, mem_legalDivs]
      constructor
      · rintro ⟨he1, he3, hdvd, hle⟩
        interval_cases e
        · rfl
        · exfalso; omega
        · exfalso
          have := orb_gt_one hr1 le_rfl
          have : (3 : ℝ) ≤ (3 : ℝ) ^ r := by
            have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) (le_of_lt hr1); simpa using this
          push_cast at hle; nlinarith
      · rintro rfl
        have hle := orb_le_two hr1 (K_ge_one hr1 hr2)
        exact ⟨le_rfl, by omega, one_dvd 3, by simp only [Nat.cast_one, Real.one_rpow, mul_one]; push_cast; linarith⟩
    rw [hd3, Finset.image_singleton] at h
    simp only [show 2 * (3 - 1) = 4 by rfl, hg4] at h
    rw [h]; simp [mex, mexAux]
  have hγ3 : γ 3 = 2 := by simp [γ, hg6]
  have hg8 : grundy r 1 8 = 1 := by
    have h := hLO2.2.2 4 (by rw [hA1]; omega)
    rw [hstray 4, if_neg (by decide : 4 ≠ 3), Finset.union_empty, hθ1] at h
    rw [h, mex_eq_iff]
    constructor
    · simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
      refine ⟨by decide, fun e he hval => ?_⟩
      obtain ⟨he1, he4, hdvd, _⟩ := mem_legalDivs.mp he
      have h4not : 4 ∉ legalDivs r (orb r 1) 4 := fun hh => by
        have := proper_div_sub_ge_half hr1 le_rfl hh; omega
      interval_cases e
      · rw [show 2 * (4 - 1) = 6 by rfl, hg6] at hval; omega
      · rw [show 2 * (4 - 2) = 4 by rfl, hg4] at hval; omega
      · exfalso; omega
      · exact h4not he
    · intro k hk
      have : k = 0 := by omega
      subst this
      exact Finset.mem_insert_self 0 _
  have hγ4 : γ 4 = 0 := by simp [γ, hg8]
  have hg10 : grundy r 1 10 = 2 := by
    have h := hLO2.2.2 5 (by rw [hA1]; omega)
    rw [hstray 5, if_neg (by decide : 5 ≠ 3), Finset.union_empty, hθ1] at h
    have hd5 : legalDivs r (orb r 1) 5 = {1} := by
      ext e; simp only [Finset.mem_singleton, mem_legalDivs]
      constructor
      · rintro ⟨he1, he5, hdvd, hle⟩
        interval_cases e
        · rfl
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso
          have := orb_gt_one hr1 le_rfl
          have : (5 : ℝ) ≤ (5 : ℝ) ^ r := by
            have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5) (le_of_lt hr1); simpa using this
          push_cast at hle; nlinarith
      · rintro rfl
        have hle := orb_le_two hr1 (K_ge_one hr1 hr2)
        exact ⟨le_rfl, by omega, one_dvd 5, by simp only [Nat.cast_one, Real.one_rpow, mul_one]; push_cast; linarith⟩
    rw [hd5, Finset.image_singleton] at h
    simp only [show 2 * (5 - 1) = 8 by rfl, hg8] at h
    rw [h]; simp [mex, mexAux]
  have hγ5 : γ 5 = 1 := by simp [γ, hg10]
  have hγrec : ∀ m, 6 ≤ m → γ m = mex ((legalDivs r (orb r 1) m).image (fun e => γ (m - e))) := by
    intro m hm6
    have h := hLO2.2.2 m (by rw [hA1]; omega)
    rw [hstray m, if_neg (by omega : m ≠ 3), Finset.union_empty, hθ1] at h
    have himg : (legalDivs r (orb r 1) m).image (fun e => grundy r 1 (2 * (m - e))) =
        ((legalDivs r (orb r 1) m).image (fun e => γ (m - e))).image (fun x => x + 1) := by
      rw [Finset.image_image]
      apply Finset.image_congr
      intro e he
      have hhalf := proper_div_sub_ge_half hr1 le_rfl he
      have := hpos (m - e) (by omega)
      simp only [Function.comp_apply, γ]; omega
    rw [himg, mex_insert_zero_image_succ] at h
    show grundy r 1 (2 * m) - 1 = _
    rw [h]; omega
  have huniq := seeded_unique hr1 le_rfl γ hγ3 hγ4 hγ5 hγrec
  intro m hm3
  have := hpos m (by omega)
  have := huniq m hm3
  simp only [γ] at this; omega

-- Step 8: Iterated seeded values
private lemma step8_iter_seeded {r : ℝ} (hr1 : 1 < r) (hr2 : (3 : ℝ) ^ r ≤ 6) :
    ∀ t : ℕ, t < Nat.floor (1 / (r - 1)) →
      seeded r 1 2 (3 * 2 ^ t) = t + 1 + cFlag r t ∧
      seeded r 1 2 (4 * 2 ^ t) = t ∧
      seeded r 1 2 (5 * 2 ^ t) = t + 1 := by
  set K := Nat.floor (1 / (r - 1))
  -- Generalize to starting at level i with seed s_i = 1 + cFlag r (i - 1)
  have hgen : ∀ t : ℕ, ∀ i : ℕ, 1 ≤ i → i + t ≤ K →
      seeded r i (1 + cFlag r (i - 1)) (3 * 2 ^ t) = t + 1 + cFlag r (i + t - 1) ∧
      seeded r i (1 + cFlag r (i - 1)) (4 * 2 ^ t) = t ∧
      seeded r i (1 + cFlag r (i - 1)) (5 * 2 ^ t) = t + 1 := by
    intro t
    induction t with
    | zero =>
      intro i hi1 hiK
      simp [seeded_three, seeded_four, seeded_five]
    | succ t ih =>
      intro i hi1 hiK
      have hs : 1 + cFlag r (i - 1) = 1 ∨ 1 + cFlag r (i - 1) = 2 := by
        unfold cFlag; split_ifs <;> omega
      have hD1 := step3_D1 hr1 hr2 hi1 (by omega) hs
      have hs' : seeded r i (1 + cFlag r (i - 1)) 6 - 1 = 1 + cFlag r i := by
        rw [hD1.2.1]
        by_cases hci : cFlag r i = 1
        · have hci_prev : cFlag r (i - 1) = 1 := by
            have hle := cFlag_anti hr1 (show i - 1 ≤ i by omega)
            have hbound : cFlag r (i - 1) ≤ 1 := by unfold cFlag; split_ifs <;> omega
            omega
          rw [hci, hci_prev]; simp
        · have hci0 : cFlag r i = 0 := by unfold cFlag at hci ⊢; split_ifs at hci ⊢ <;> omega
          rw [hci0]; simp
      have h3 : 3 * 2 ^ (t + 1) = 2 * (3 * 2 ^ t) := by rw [pow_succ]; ring
      have h4 : 4 * 2 ^ (t + 1) = 2 * (4 * 2 ^ t) := by rw [pow_succ]; ring
      have h5 : 5 * 2 ^ (t + 1) = 2 * (5 * 2 ^ t) := by rw [pow_succ]; ring
      have hih := ih (i + 1) (by omega) (by omega)
      have hsub1 : i + 1 - 1 = i := by omega
      have hsub2 : i + 1 + t - 1 = i + (t + 1) - 1 := by omega
      rw [hsub1, hsub2] at hih
      refine ⟨?_, ?_, ?_⟩
      · rw [h3, hD1.2.2 (3 * 2 ^ t) (by have := Nat.one_le_two_pow (n := t); omega), hs', hih.1]; omega
      · rw [h4, hD1.2.2 (4 * 2 ^ t) (by have := Nat.one_le_two_pow (n := t); omega), hs', hih.2.1]; omega
      · rw [h5, hD1.2.2 (5 * 2 ^ t) (by have := Nat.one_le_two_pow (n := t); omega), hs', hih.2.2]; omega
  intro t ht
  have := hgen t 1 le_rfl (by omega)
  rw [Nat.sub_self, cFlag_zero hr2, show 1 + 1 = 2 by rfl, show 1 + t - 1 = t by omega] at this
  exact this

/-! ## Theorem X: Complete exceptional set at `θ = 1`, `1 < r ≤ log_3 6` -/

theorem thm_exceptional_set_theta_one (r : ℝ) (hr1 : 1 < r) (hr2 : (3 : ℝ) ^ r ≤ 6) :
    (∀ n : ℕ, ¬ inExcSet r n → grundy r 1 n = closedForm r 1 n) ∧
    (∀ t : ℕ, t < Nat.floor (1 / (r - 1)) →
      grundy r 1 (6 * 2 ^ t) = t + 2 + (if ((3 * 2 ^ t : ℕ) : ℝ) ^ r ≤ (6 * 2 ^ t : ℕ) then 1 else 0) ∧
      grundy r 1 (8 * 2 ^ t) = t + 1 ∧ grundy r 1 (10 * 2 ^ t) = t + 2 ∧
      grundy r 1 (6 * 2 ^ t) ≠ closedForm r 1 (6 * 2 ^ t) ∧
      grundy r 1 (8 * 2 ^ t) ≠ closedForm r 1 (8 * 2 ^ t) ∧
      grundy r 1 (10 * 2 ^ t) ≠ closedForm r 1 (10 * 2 ^ t)) := by
  set K := Nat.floor (1 / (r - 1))
  have hK1 : 1 ≤ K := K_ge_one hr1 hr2
  have hθ1_gt : 1 < orb r 1 := orb_gt_one hr1 le_rfl
  have hθ1_le2 : orb r 1 ≤ 2 := orb_le_two hr1 hK1
  have hθ1_eq : (2 : ℝ) ^ (r - 1) * 1 = orb r 1 := by simp [orb]
  have hg1_eq_T1 : ∀ m : ℕ, grundy r (orb r 1) m = closedForm r (orb r 1) m := fun m =>
    thm_closed_form r (orb r 1) hr1 (le_of_lt hθ1_gt) (Or.inl hθ1_gt) m
  have hT_half : ∀ m : ℕ, 2 ≤ m → closedForm r 1 (2 * m) = 1 + grundy r (orb r 1) m := by
    intro m hm2
    have hm_ge : (2 : ℝ) ^ (r - 1) * 1 ≤ (m : ℝ) := by
      rw [hθ1_eq]
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    rw [closedForm_S1 hr1 le_rfl hm_ge, hθ1_eq, hg1_eq_T1]
  have hdefect := step5_defect_set hr1 hr2 K le_rfl 2 (Or.inr rfl) (by omega)
  rw [show K + 1 - K = 1 by omega] at hdefect
  -- First prove the exact mismatch characterization: g(n) ≠ T(n) ↔ inExcSet r n
  have hmismatch : ∀ n : ℕ, grundy r 1 n ≠ closedForm r 1 n ↔ inExcSet r n := by
    intro n
    have hO1 := lemma_LO1 hr1 le_rfl (by simp : Odd (Nat.ceil (1 : ℝ)))
    have hA1 : Nat.ceil ((2 : ℝ) ^ (r - 1) * 1) = 2 := by
      have := ceil_orb_eq_two hr1 le_rfl hK1; simpa [orb] using this
    by_cases hn_odd : Odd n
    · have hg_eq : grundy r 1 n = closedForm r 1 n := by
        -- For odd n, g = T unconditionally (Step 2 of Theorem T)
        have hlo : (1 : ℝ) ≤ (n : ℝ) := by obtain ⟨b, hb⟩ := hn_odd; exact_mod_cast (by omega : 1 ≤ n)
        rw [closedForm_S3 hr1 le_rfl hn_odd hlo, ceilA_zero, if_pos (by simp : Odd (Nat.ceil (1 : ℝ)))]
        have h2r_gt2 : (2 : ℝ) < (2 : ℝ) ^ r := by
          have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hr1; simpa using this
        have h2r_lt4 : (2 : ℝ) ^ r < 4 := by
          have := r_lt_two_of_three_rpow_le_six hr2
          have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) this
          norm_num at this; exact this
        by_cases hlt : (n : ℝ) < (2 : ℝ) ^ r * 1
        · rw [if_pos hlt]
          have hn4 : n < 4 := by
            have : (n : ℝ) < 4 := by linarith
            exact_mod_cast this
          rw [hO1.2.2.1 n (by simp; obtain ⟨b, hb⟩ := hn_odd; omega) (by rw [hA1]; omega), if_pos hn_odd]
        · push Not at hlt
          rw [if_neg (not_lt.mpr hlt)]
          by_cases hn3 : n = 3
          · subst hn3
            have hB0 : ceilB r 1 0 = 3 := by
              rw [ceilB_zero]
              have hle : Nat.ceil ((2 : ℝ) ^ r * 1) ≤ 3 := Nat.ceil_le.mpr (by simpa using hlt)
              have hgt : 2 < Nat.ceil ((2 : ℝ) ^ r * 1) := Nat.lt_ceil.mpr (by push_cast; linarith)
              omega
            rw [hO1.2.2.1 3 (by simp) (by rw [hA1]; decide), if_pos ⟨1, rfl⟩,
              if_pos ⟨by simp, by rw [hB0]; exact ⟨1, rfl⟩, hB0.symm⟩]
          · have hn5 : 4 < n := by
              have : (2 : ℝ) < (n : ℝ) := by linarith
              have : 2 < n := by exact_mod_cast this
              obtain ⟨b, hb⟩ := hn_odd; omega
            rw [hO1.2.2.2.2.1 n (by rw [hA1]; omega) hn_odd]
            have hB0_le4 : ceilB r 1 0 ≤ 4 := by
              rw [ceilB_zero]; exact Nat.ceil_le.mpr (by push_cast; linarith)
            rw [if_neg (by intro h; omega)]
      rw [hg_eq]
      simp only [ne_eq, not_true_eq_false, false_iff]
      rintro ⟨_, t, _, hcase⟩
      obtain ⟨b, hb⟩ := hn_odd
      rcases hcase with h | h | h <;> (have := Nat.one_le_two_pow (n := t); omega)
    · obtain ⟨m, rfl⟩ := Nat.not_odd_iff_even.mp hn_odd
      have h2m : m + m = 2 * m := by omega
      rw [h2m]
      by_cases hm3 : m < 3
      · have hg_eq : grundy r 1 (2 * m) = closedForm r 1 (2 * m) := by
          interval_cases m
          · unfold closedForm; simp [grundy_zero]
          · have h2lt : ((2 : ℕ) : ℝ) < (2 : ℝ) ^ r * 1 := by
              have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hr1; simpa using this
            rw [hO1.2.2.1 2 (by simp) (by rw [hA1]; decide), if_neg (by decide : ¬ Odd 2)]
            rw [closedForm_S2 hr1 le_rfl (by norm_num) h2lt, ceilA_zero]; simp
          · rw [show 2 * 2 = 4 by rfl, hT_half 2 le_rfl]
            have hg4 := hO1.2.2.2.1; rw [hA1] at hg4
            have hL1c := lemma_L1_c hr1 (orb_pos r 1) (by rw [ceil_orb_eq_two hr1 le_rfl hK1]) (by
              have h2r : (2 : ℝ) < (2 : ℝ) ^ r := by
                have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hr1; simpa using this
              push_cast; nlinarith)
            rw [ceil_orb_eq_two hr1 le_rfl hK1] at hL1c; simp at hL1c
            rw [hg4, hL1c]
        rw [hg_eq]
        simp only [ne_eq, not_true_eq_false, false_iff]
        rintro ⟨_, t, _, hcase⟩
        have := Nat.one_le_two_pow (n := t)
        rcases hcase with h | h | h <;> omega
      · push Not at hm3
        rw [step6_level_zero hr1 hr2 m hm3, hT_half m (by omega)]
        have hne_iff : 1 + seeded r 1 2 m ≠ 1 + grundy r (orb r 1) m ↔
            seeded r 1 2 m ≠ grundy r (orb r 1) m := by omega
        rw [hne_iff, hdefect m hm3]
        unfold inExcSet
        simp only [hr2, true_and]
        constructor
        · rintro ⟨t, ht, hcase⟩
          refine ⟨t, ht, ?_⟩
          rcases hcase with rfl | rfl | rfl
          · left; ring
          · right; left; ring
          · right; right; ring
        · rintro ⟨t, ht, hcase⟩
          refine ⟨t, ht, ?_⟩
          rcases hcase with h | h | h
          · left; omega
          · right; left; omega
          · right; right; omega
  refine ⟨fun n hnot => by_contra fun hne => hnot ((hmismatch n).mp hne), ?_⟩
  intro t ht
  have hval := step8_iter_seeded hr1 hr2 t ht
  have h6 : 6 * 2 ^ t = 2 * (3 * 2 ^ t) := by ring
  have h8 : 8 * 2 ^ t = 2 * (4 * 2 ^ t) := by ring
  have h10 : 10 * 2 ^ t = 2 * (5 * 2 ^ t) := by ring
  have hpow1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hg6t : grundy r 1 (6 * 2 ^ t) = 1 + seeded r 1 2 (3 * 2 ^ t) := by
      rw [h6, step6_level_zero hr1 hr2 (3 * 2 ^ t) (by omega)]
    rw [hg6t, hval.1]; unfold cFlag; omega
  · rw [h8, step6_level_zero hr1 hr2 (4 * 2 ^ t) (by omega), hval.2.1]; omega
  · rw [h10, step6_level_zero hr1 hr2 (5 * 2 ^ t) (by omega), hval.2.2]; omega
  · exact (hmismatch _).mpr ⟨hr2, t, ht, Or.inl rfl⟩
  · exact (hmismatch _).mpr ⟨hr2, t, ht, Or.inr (Or.inl rfl)⟩
  · exact (hmismatch _).mpr ⟨hr2, t, ht, Or.inr (Or.inr rfl)⟩

end SmallDivisorRealExponents
