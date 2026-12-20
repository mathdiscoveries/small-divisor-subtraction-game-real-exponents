/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SmallDivisorRealExponents.MexGrundy

@[expose] public section

namespace SmallDivisorRealExponents

open scoped Classical

/-! ## Arithmetic & orbit helpers -/

lemma orbit_step (r θ : ℝ) (i : ℕ) :
    (2 : ℝ) ^ ((r - 1) * (i : ℝ)) * ((2 : ℝ) ^ (r - 1) * θ) =
      (2 : ℝ) ^ ((r - 1) * ((i + 1 : ℕ) : ℝ)) * θ := by
  have h : (2 : ℝ) ^ ((r - 1) * (i : ℝ)) * (2 : ℝ) ^ (r - 1) =
      (2 : ℝ) ^ ((r - 1) * ((i + 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; push_cast; ring
  calc (2 : ℝ) ^ ((r - 1) * (i : ℝ)) * ((2 : ℝ) ^ (r - 1) * θ)
      = ((2 : ℝ) ^ ((r - 1) * (i : ℝ)) * (2 : ℝ) ^ (r - 1)) * θ := by ring
    _ = (2 : ℝ) ^ ((r - 1) * ((i + 1 : ℕ) : ℝ)) * θ := by rw [h]

lemma ceilA_succ (r θ : ℝ) (i : ℕ) :
    ceilA r ((2 : ℝ) ^ (r - 1) * θ) i = ceilA r θ (i + 1) := by
  unfold ceilA; rw [orbit_step]

lemma ceilB_succ (r θ : ℝ) (i : ℕ) :
    ceilB r ((2 : ℝ) ^ (r - 1) * θ) i = ceilB r θ (i + 1) := by
  unfold ceilB
  congr 1
  have h : (2 : ℝ) ^ ((r - 1) * (i : ℝ) + r) * (2 : ℝ) ^ (r - 1) =
      (2 : ℝ) ^ ((r - 1) * ((i + 1 : ℕ) : ℝ) + r) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; push_cast; ring
  calc (2 : ℝ) ^ ((r - 1) * (i : ℝ) + r) * ((2 : ℝ) ^ (r - 1) * θ)
      = ((2 : ℝ) ^ ((r - 1) * (i : ℝ) + r) * (2 : ℝ) ^ (r - 1)) * θ := by ring
    _ = (2 : ℝ) ^ ((r - 1) * ((i + 1 : ℕ) : ℝ) + r) * θ := by rw [h]

lemma ceilA_zero (r θ : ℝ) : ceilA r θ 0 = Nat.ceil θ := by
  unfold ceilA; simp

lemma ceilB_zero (r θ : ℝ) : ceilB r θ 0 = Nat.ceil ((2 : ℝ) ^ r * θ) := by
  unfold ceilB; simp

lemma two_mul_rpow_sub_one (r : ℝ) : (2 : ℝ) * (2 : ℝ) ^ (r - 1) = (2 : ℝ) ^ r := by
  have h : (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (r - 1) = (2 : ℝ) ^ r := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  simpa [Real.rpow_one] using h

lemma two_mul_orbit (r θ : ℝ) :
    2 * ((2 : ℝ) ^ (r - 1) * θ) = (2 : ℝ) ^ r * θ := by
  calc 2 * ((2 : ℝ) ^ (r - 1) * θ) = (2 * (2 : ℝ) ^ (r - 1)) * θ := by ring
    _ = (2 : ℝ) ^ r * θ := by rw [two_mul_rpow_sub_one]

lemma theta_prime_gt {r θ : ℝ} (hr : 1 < r) (hθ : 0 < θ) :
    θ < (2 : ℝ) ^ (r - 1) * θ := by
  have h2 : (1 : ℝ) < (2 : ℝ) ^ (r - 1) := Real.one_lt_rpow (by norm_num) (by linarith)
  nlinarith

lemma mul_two_rpow {r θ : ℝ} (e : ℕ) :
    θ * ((2 * e : ℕ) : ℝ) ^ r = 2 * (((2 : ℝ) ^ (r - 1) * θ) * (e : ℝ) ^ r) := by
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg e)]
  rw [← two_mul_rpow_sub_one r]; ring

lemma even_mem_legalDivs_iff {r θ : ℝ} {m e : ℕ} :
    2 * e ∈ legalDivs r θ (2 * m) ↔ e ∈ legalDivs r ((2 : ℝ) ^ (r - 1) * θ) m := by
  simp only [mem_legalDivs]
  have hdvd : (2 * e ∣ 2 * m) ↔ (e ∣ m) := mul_dvd_mul_iff_left (by decide : 2 ≠ 0)
  have hle : θ * ((2 * e : ℕ) : ℝ) ^ r ≤ ((2 * m : ℕ) : ℝ) ↔
      ((2 : ℝ) ^ (r - 1) * θ) * (e : ℝ) ^ r ≤ (m : ℝ) := by
    rw [mul_two_rpow, Nat.cast_mul, Nat.cast_ofNat]
    constructor <;> intro h <;> linarith
  rw [hdvd, hle]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨by omega, by omega, h3, h4⟩

lemma one_mem_legalDivs {r θ : ℝ} {n : ℕ} (hθ : 0 < θ) (hn : θ ≤ (n : ℝ)) :
    1 ∈ legalDivs r θ n := by
  rw [mem_legalDivs]
  have hn1 : 1 ≤ n := by
    by_contra h0
    have : n = 0 := by omega
    subst this; simp at hn; linarith
  exact ⟨le_rfl, hn1, one_dvd n, by simp [hn]⟩

lemma padicValNat_two_mul {m : ℕ} (hm : 1 ≤ m) :
    padicValNat 2 (2 * m) = padicValNat 2 m + 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValNat.mul (by decide) (by omega), padicValNat.self (by decide)]
  omega

lemma padicValNat_odd {n : ℕ} (hn : Odd n) : padicValNat 2 n = 0 := by
  apply padicValNat.eq_zero_of_not_dvd
  intro h2
  obtain ⟨k, rfl⟩ := hn
  omega

lemma rpow_split {x r : ℝ} (hx : 0 < x) : x ^ r = x * x ^ (r - 1) := by
  have h : x ^ (1 : ℝ) * x ^ (r - 1) = x ^ r := by
    rw [← Real.rpow_add hx]; congr 1; ring
  simpa [Real.rpow_one] using h.symm

/-! ## Lemma L1: Zone lemma -/

theorem lemma_L1_a {r θ : ℝ} (hr : 1 < r) (hθ : 0 < θ) {n : ℕ} (hn : (n : ℝ) < θ) :
    grundy r θ n = 0 := by
  rw [grundy_eq_mex, mex_eq_zero_iff]
  simp only [Finset.mem_image, not_exists, not_and]
  intro d hd
  rw [mem_legalDivs] at hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd.1
  have hdr : (1 : ℝ) ≤ (d : ℝ) ^ r := Real.one_le_rpow hd1 (by linarith)
  have : θ ≤ θ * (d : ℝ) ^ r := le_mul_of_one_le_right (le_of_lt hθ) hdr
  linarith [hd.2.2.2]

theorem lemma_L1_b {r θ : ℝ} (hr : 1 < r) (hθ : 0 < θ) {n : ℕ}
    (hlo : θ ≤ (n : ℝ)) (hhi : (n : ℝ) < (2 : ℝ) ^ r * θ) :
    legalDivs r θ n = {1} := by
  ext d
  simp only [Finset.mem_singleton]
  constructor
  · intro hd
    rw [mem_legalDivs] at hd
    by_contra hne
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 ≤ d by omega)
    have hpow : (2 : ℝ) ^ r ≤ (d : ℝ) ^ r := Real.rpow_le_rpow (by norm_num) hd2 (by linarith)
    have : (2 : ℝ) ^ r * θ ≤ θ * (d : ℝ) ^ r := by nlinarith
    linarith [hd.2.2.2]
  · rintro rfl; exact one_mem_legalDivs hθ hlo

theorem lemma_L1_c {r θ : ℝ} (hr : 1 < r) (hθ : 0 < θ) {n : ℕ}
    (hlo : Nat.ceil θ ≤ n) (hhi : (n : ℝ) < (2 : ℝ) ^ r * θ) :
    grundy r θ n = if n % 2 = Nat.ceil θ % 2 then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn_ge : θ ≤ (n : ℝ) := Nat.ceil_le.mp hlo
    have hdivs := lemma_L1_b hr hθ hn_ge hhi
    rw [grundy_eq_mex, hdivs, Finset.image_singleton]
    by_cases heq : n = Nat.ceil θ
    · subst heq
      have hprev : ((Nat.ceil θ - 1 : ℕ) : ℝ) < θ := by
        have hpos : 1 ≤ Nat.ceil θ := Nat.one_le_iff_ne_zero.mpr (by
          intro h0; have := Nat.ceil_le.mp (le_of_eq h0); simp at this; linarith)
        exact Nat.lt_ceil.mp (by omega)
      rw [lemma_L1_a hr hθ hprev]
      simp [mex, mexAux]
    · have hgt : Nat.ceil θ < n := by omega
      have hprev_lo : Nat.ceil θ ≤ n - 1 := by omega
      have hprev_hi : ((n - 1 : ℕ) : ℝ) < (2 : ℝ) ^ r * θ := by
        have : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (show n - 1 < n by omega)
        linarith
      have hih := ih (n - 1) (by omega) hprev_lo hprev_hi
      rw [hih]
      by_cases hp : n % 2 = Nat.ceil θ % 2
      · have hp' : ¬ (n - 1) % 2 = Nat.ceil θ % 2 := by omega
        simp [hp, hp', mex, mexAux]
      · have hp' : (n - 1) % 2 = Nat.ceil θ % 2 := by omega
        simp [hp, hp', mex, mexAux]

/-! ## Lemma LE: Halving reduction when `⌈θ⌉` is even -/

lemma even_move_ge_theta {r θ : ℝ} (hr : 1 < r) (hθ1 : 1 < θ) {m e : ℕ}
    (he_mem : e ∈ legalDivs r ((2 : ℝ) ^ (r - 1) * θ) m) :
    θ ≤ ((2 * (m - e) : ℕ) : ℝ) := by
  have he_b := mem_legalDivs.mp he_mem
  obtain ⟨k, hk⟩ := he_b.2.2.1
  have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
  have hk_ge : ((2 : ℝ) ^ (r - 1) * θ) * (e : ℝ) ^ (r - 1) ≤ (k : ℝ) := by
    have h2 := he_b.2.2.2; rw [rpow_split hepos, hk, Nat.cast_mul] at h2
    have h3 : (e : ℝ) * (((2 : ℝ) ^ (r - 1) * θ) * (e : ℝ) ^ (r - 1)) ≤ (e : ℝ) * (k : ℝ) := by linarith
    exact le_of_mul_le_mul_left h3 hepos
  have h2r : (1 : ℝ) < (2 : ℝ) ^ (r - 1) := Real.one_lt_rpow (by norm_num) (by linarith)
  have her : (1 : ℝ) ≤ (e : ℝ) ^ (r - 1) :=
    Real.one_le_rpow (by exact_mod_cast he_b.1) (by linarith)
  have hk2 : 2 ≤ k := by
    have hθ'1 : (1 : ℝ) < (2 : ℝ) ^ (r - 1) * θ := by nlinarith
    have hk1 : (1 : ℝ) < (k : ℝ) := by nlinarith
    have : 1 < k := by exact_mod_cast hk1
    omega
  have hhalf : (m : ℝ) ≤ 2 * ((m - e : ℕ) : ℝ) := by
    have hle' : e ≤ e * k := Nat.le_mul_of_pos_right e (by omega)
    rw [hk, Nat.cast_sub hle', Nat.cast_mul]
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    nlinarith
  have hm_ge : (2 : ℝ) ^ (r - 1) * θ ≤ (m : ℝ) := by
    have her' : (1 : ℝ) ≤ (e : ℝ) ^ r := Real.one_le_rpow (by exact_mod_cast he_b.1) (by linarith)
    nlinarith [he_b.2.2.2]
  push_cast; nlinarith

theorem lemma_LE {r θ : ℝ} (hr : 1 < r) (hθ : 0 < θ) (heven : Even (Nat.ceil θ)) :
    ∀ n : ℕ, (Odd n → grundy r θ n = 0) ∧
      (Even n → grundy r θ n =
        if (n : ℝ) < θ then 0 else 1 + grundy r ((2 : ℝ) ^ (r - 1) * θ) (n / 2)) := by
  have hθ1 : 1 < θ := by
    by_contra hle; push Not at hle
    have hc : Nat.ceil θ = 1 := le_antisymm (Nat.ceil_le.mpr (by simpa using hle))
      (Nat.one_le_iff_ne_zero.mpr fun h0 => by
        have := Nat.ceil_le.mp (le_of_eq h0); simp at this; linarith)
    rw [hc] at heven; exact (by decide : ¬ Even 1) heven
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    constructor
    · intro hodd
      by_cases hlt : (n : ℝ) < θ
      · exact lemma_L1_a hr hθ hlt
      · push Not at hlt
        have hn_ge : Nat.ceil θ ≤ n := Nat.ceil_le.mpr hlt
        have hn_gt : Nat.ceil θ + 1 ≤ n := by
          obtain ⟨a, ha⟩ := heven; obtain ⟨b, hb⟩ := hodd; omega
        rw [grundy_eq_mex, mex_eq_zero_iff]
        simp only [Finset.mem_image, not_exists, not_and]
        intro d hd
        rw [mem_legalDivs] at hd
        have hd_odd : Odd d := Odd.of_dvd_nat hodd hd.2.2.1
        have hnd_even : Even (n - d) := by
          obtain ⟨a, ha⟩ := hodd; obtain ⟨b, hb⟩ := hd_odd
          exact ⟨a - b, by omega⟩
        have hnd_ge : θ ≤ ((n - d : ℕ) : ℝ) := by
          by_cases hd1 : d = 1
          · subst hd1; exact Nat.ceil_le.mp (by omega)
          · have hd3 : 3 ≤ d := by obtain ⟨b, hb⟩ := hd_odd; omega
            obtain ⟨k, hk⟩ := hd.2.2.1
            have hk_odd : Odd k := Odd.of_dvd_nat hodd ⟨d, by rw [hk, mul_comm]⟩
            have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
            have hdk : θ * (d : ℝ) ^ (r - 1) ≤ (k : ℝ) := by
              have h2 := hd.2.2.2; rw [rpow_split hdpos, hk, Nat.cast_mul] at h2
              have h3 : (d : ℝ) * (θ * (d : ℝ) ^ (r - 1)) ≤ (d : ℝ) * (k : ℝ) := by linarith
              exact le_of_mul_le_mul_left h3 hdpos
            have hk3 : 3 ≤ k := by
              have hd1' : (1 : ℝ) ≤ (d : ℝ) ^ (r - 1) :=
                Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ d)) (by linarith)
              have hk1 : (1 : ℝ) < (k : ℝ) := by nlinarith
              have hk2 : 1 < k := by exact_mod_cast hk1
              obtain ⟨b, hb⟩ := hk_odd; omega
            have hsub : ((n - d : ℕ) : ℝ) = (d : ℝ) * ((k : ℝ) - 1) := by
              have hle' : d ≤ d * k := Nat.le_mul_of_pos_right d (by omega)
              rw [hk, Nat.cast_sub hle', Nat.cast_mul]; ring
            have h3r : (1 : ℝ) ≤ (3 : ℝ) ^ (r - 1) := Real.one_le_rpow (by norm_num) (by linarith)
            have hdn : (2 : ℝ) / 3 * (n : ℝ) ≤ ((n - d : ℕ) : ℝ) := by
              rw [hsub, hk, Nat.cast_mul]
              have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
              nlinarith
            have h3pow : (3 : ℝ) ^ r ≤ (d : ℝ) ^ r :=
              Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hd3) (by linarith)
            have h3split : (3 : ℝ) ^ r = 3 * (3 : ℝ) ^ (r - 1) := rpow_split (by norm_num)
            have hge3 : θ * (3 : ℝ) ^ r ≤ (n : ℝ) := by nlinarith [hd.2.2.2]
            nlinarith
        have hih := (ih (n - d) (by omega)).2 hnd_even
        rw [hih, if_neg (not_lt.mpr hnd_ge)]
        omega
    · intro hev
      by_cases hlt : (n : ℝ) < θ
      · rw [if_pos hlt]; exact lemma_L1_a hr hθ hlt
      · rw [if_neg hlt]; push Not at hlt
        obtain ⟨m, rfl⟩ := hev
        have h2m : m + m = 2 * m := by omega
        rw [h2m] at hlt ⊢
        rw [show (2 * m) / 2 = m by omega]
        have hm1 : 1 ≤ m := by
          by_contra h0; have : m = 0 := by omega
          subst this; simp at hlt; linarith
        rw [grundy_eq_mex, grundy_eq_mex]
        have himg : (legalDivs r θ (2 * m)).image (fun d => grundy r θ (2 * m - d)) =
            insert 0 (((legalDivs r ((2 : ℝ) ^ (r - 1) * θ) m).image
              (fun e => grundy r ((2 : ℝ) ^ (r - 1) * θ) (m - e))).image (fun x => x + 1)) := by
          ext y
          simp only [Finset.mem_image, Finset.mem_insert]
          constructor
          · rintro ⟨d, hd, rfl⟩
            by_cases hd_even : Even d
            · obtain ⟨e, he⟩ := hd_even
              have hd2 : d = 2 * e := by omega
              subst hd2
              have he_mem : e ∈ legalDivs r ((2 : ℝ) ^ (r - 1) * θ) m := even_mem_legalDivs_iff.mp hd
              have he_b := mem_legalDivs.mp he_mem
              have hme_pos : 2 * m - 2 * e = 2 * (m - e) := by omega
              have hme_ge := even_move_ge_theta hr hθ1 he_mem
              have hih := (ih (2 * m - 2 * e) (by omega)).2 ⟨m - e, by omega⟩
              rw [hme_pos, if_neg (not_lt.mpr hme_ge), show 2 * (m - e) / 2 = m - e by omega] at hih
              right; refine ⟨grundy r ((2 : ℝ) ^ (r - 1) * θ) (m - e), ⟨e, he_mem, rfl⟩, ?_⟩
              rw [hme_pos]; omega
            · have hd_odd : Odd d := Nat.not_even_iff_odd.mp hd_even
              have hd_b := mem_legalDivs.mp hd
              have hodd' : Odd (2 * m - d) := by obtain ⟨b, hb⟩ := hd_odd; exact ⟨m - b - 1, by omega⟩
              left; exact (ih (2 * m - d) (by omega)).1 hodd'
          · rintro (rfl | ⟨x, ⟨e, he_mem, rfl⟩, rfl⟩)
            · refine ⟨1, one_mem_legalDivs hθ hlt, ?_⟩
              exact (ih (2 * m - 1) (by omega)).1 ⟨m - 1, by omega⟩
            · refine ⟨2 * e, even_mem_legalDivs_iff.mpr he_mem, ?_⟩
              have he_b := mem_legalDivs.mp he_mem
              have hme_pos : 2 * m - 2 * e = 2 * (m - e) := by omega
              have hme_ge := even_move_ge_theta hr hθ1 he_mem
              have hih := (ih (2 * m - 2 * e) (by omega)).2 ⟨m - e, by omega⟩
              rw [hme_pos, if_neg (not_lt.mpr hme_ge), show 2 * (m - e) / 2 = m - e by omega] at hih
              rw [hme_pos]; omega
        rw [himg, mex_insert_zero_image_succ]; omega

/-! ## Lemma LO1: Values when `⌈θ⌉` is odd (`θ ≥ 1`) -/

theorem lemma_LO1 {r θ : ℝ} (hr : 1 < r) (hθ : 1 ≤ θ) (hodd : Odd (Nat.ceil θ)) :
    Nat.ceil θ < 2 * Nat.ceil ((2 : ℝ) ^ (r - 1) * θ) ∧
    (∀ n : ℕ, (n : ℝ) < θ → grundy r θ n = 0) ∧
    (∀ n : ℕ, Nat.ceil θ ≤ n → n < 2 * Nat.ceil ((2 : ℝ) ^ (r - 1) * θ) →
      grundy r θ n = if Odd n then 1 else 0) ∧
    grundy r θ (2 * Nat.ceil ((2 : ℝ) ^ (r - 1) * θ)) = 2 ∧
    (∀ n : ℕ, 2 * Nat.ceil ((2 : ℝ) ^ (r - 1) * θ) < n → Odd n → grundy r θ n = 0) ∧
    (∀ n : ℕ, 2 * Nat.ceil ((2 : ℝ) ^ (r - 1) * θ) ≤ n → Even n → 1 ≤ grundy r θ n) := by
  set n2 := 2 * Nat.ceil ((2 : ℝ) ^ (r - 1) * θ)
  have hθpos : 0 < θ := by linarith
  have h2r_gt2 : (2 : ℝ) < (2 : ℝ) ^ r := by
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hr
    simpa using this
  have hn2_ge : (2 : ℝ) ^ r * θ ≤ (n2 : ℝ) := by
    have h1 : (2 : ℝ) ^ (r - 1) * θ ≤ (Nat.ceil ((2 : ℝ) ^ (r - 1) * θ) : ℝ) := Nat.le_ceil _
    have h2 := two_mul_orbit r θ
    have : (n2 : ℝ) = 2 * (Nat.ceil ((2 : ℝ) ^ (r - 1) * θ) : ℝ) := by simp [n2]
    linarith
  have hn2_sub2_lt : ((n2 - 2 : ℕ) : ℝ) < (2 : ℝ) ^ r * θ := by
    have hA' : 1 ≤ Nat.ceil ((2 : ℝ) ^ (r - 1) * θ) := Nat.one_le_iff_ne_zero.mpr (fun h0 => by
      have := Nat.ceil_le.mp (le_of_eq h0); simp at this
      have := mul_pos (two_rpow_pos (r - 1)) hθpos; linarith)
    have hlt : ((Nat.ceil ((2 : ℝ) ^ (r - 1) * θ) - 1 : ℕ) : ℝ) < (2 : ℝ) ^ (r - 1) * θ :=
      Nat.lt_ceil.mp (by omega)
    have h2 := two_mul_orbit r θ
    have hcast : ((n2 - 2 : ℕ) : ℝ) = 2 * ((Nat.ceil ((2 : ℝ) ^ (r - 1) * θ) - 1 : ℕ) : ℝ) := by
      have : n2 - 2 = 2 * (Nat.ceil ((2 : ℝ) ^ (r - 1) * θ) - 1) := by omega
      rw [this]; push_cast; ring
    linarith
  have hA_lt_n2 : Nat.ceil θ < n2 := by
    have hA_lt : (Nat.ceil θ : ℝ) < θ + 1 := Nat.ceil_lt_add_one (by linarith)
    have : (Nat.ceil θ : ℝ) < (n2 : ℝ) := by nlinarith
    exact_mod_cast this
  have hL1a : ∀ n : ℕ, (n : ℝ) < θ → grundy r θ n = 0 := fun n hn => lemma_L1_a hr hθpos hn
  have hmid : ∀ n : ℕ, Nat.ceil θ ≤ n → n < n2 → grundy r θ n = if Odd n then 1 else 0 := by
    intro n hlo hlt
    by_cases hlt2r : (n : ℝ) < (2 : ℝ) ^ r * θ
    · rw [lemma_L1_c hr hθpos hlo hlt2r]
      have hAp : Nat.ceil θ % 2 = 1 := Nat.odd_iff.mp hodd
      rw [hAp]
      by_cases ho : Odd n
      · rw [if_pos (Nat.odd_iff.mp ho), if_pos ho]
      · have he : n % 2 = 0 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)
        rw [if_neg (by omega), if_neg ho]
    · push Not at hlt2r
      have hn_eq : n = n2 - 1 := by
        have hgt : n2 - 2 < n := by
          by_contra hle; push Not at hle
          have : (n : ℝ) ≤ ((n2 - 2 : ℕ) : ℝ) := by exact_mod_cast hle
          linarith
        omega
      have hn_odd : Odd n := by rw [hn_eq]; exact ⟨Nat.ceil ((2 : ℝ) ^ (r - 1) * θ) - 1, by omega⟩
      rw [if_pos hn_odd, grundy_eq_mex, mex_eq_iff]
      constructor
      · simp only [Finset.mem_image, not_exists, not_and]
        intro d hd
        have hdb := mem_legalDivs.mp hd
        have hd_odd : Odd d := Odd.of_dvd_nat hn_odd hdb.2.2.1
        have hnd_even : Even (n - d) := by
          obtain ⟨a, ha⟩ := hn_odd; obtain ⟨b, hb⟩ := hd_odd; exact ⟨a - b, by omega⟩
        have hnd_lt : ((n - d : ℕ) : ℝ) < (2 : ℝ) ^ r * θ := by
          have : n - d ≤ n2 - 2 := by omega
          have : ((n - d : ℕ) : ℝ) ≤ ((n2 - 2 : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        by_cases hnd_small : ((n - d : ℕ) : ℝ) < θ
        · rw [hL1a _ hnd_small]; decide
        · push Not at hnd_small
          rw [lemma_L1_c hr hθpos (Nat.ceil_le.mpr hnd_small) hnd_lt]
          have hAp : Nat.ceil θ % 2 = 1 := Nat.odd_iff.mp hodd
          have hnp : (n - d) % 2 = 0 := Nat.even_iff.mp hnd_even
          rw [hAp, hnp]; decide
      · intro k hk
        have hk0 : k = 0 := by omega
        subst hk0
        simp only [Finset.mem_image]
        refine ⟨1, one_mem_legalDivs hθpos (Nat.ceil_le.mp hlo), ?_⟩
        have hnd_lt : ((n - 1 : ℕ) : ℝ) < (2 : ℝ) ^ r * θ := by
          have : n - 1 = n2 - 2 := by omega
          rw [this]; exact hn2_sub2_lt
        by_cases hnd_small : ((n - 1 : ℕ) : ℝ) < θ
        · exact hL1a _ hnd_small
        · push Not at hnd_small
          rw [lemma_L1_c hr hθpos (Nat.ceil_le.mpr hnd_small) hnd_lt]
          have hAp : Nat.ceil θ % 2 = 1 := Nat.odd_iff.mp hodd
          have hnp : (n - 1) % 2 = 0 := by omega
          rw [hAp, hnp]; decide
  have hn2_val : grundy r θ n2 = 2 := by
    rw [grundy_eq_mex, mex_eq_iff]
    constructor
    · simp only [Finset.mem_image, not_exists, not_and]
      intro d hd
      have hdb := mem_legalDivs.mp hd
      by_cases hlt : ((n2 - d : ℕ) : ℝ) < θ
      · rw [hL1a _ hlt]; decide
      · push Not at hlt
        rw [hmid (n2 - d) (Nat.ceil_le.mpr hlt) (by omega)]
        split_ifs <;> decide
    · intro k hk
      simp only [Finset.mem_image]
      interval_cases k
      · refine ⟨2, ?_, ?_⟩
        · rw [mem_legalDivs]
          refine ⟨by omega, by omega, ⟨Nat.ceil ((2 : ℝ) ^ (r - 1) * θ), rfl⟩, ?_⟩
          have : θ * (2 : ℝ) ^ r = (2 : ℝ) ^ r * θ := mul_comm _ _
          simpa [this] using hn2_ge
        · by_cases hlt : ((n2 - 2 : ℕ) : ℝ) < θ
          · exact hL1a _ hlt
          · push Not at hlt
            rw [hmid (n2 - 2) (Nat.ceil_le.mpr hlt) (by omega)]
            have : ¬ Odd (n2 - 2) := Nat.not_odd_iff_even.mpr ⟨Nat.ceil ((2 : ℝ) ^ (r - 1) * θ) - 1, by omega⟩
            rw [if_neg this]
      · refine ⟨1, one_mem_legalDivs hθpos (by nlinarith), ?_⟩
        rw [hmid (n2 - 1) (by omega) (by omega)]
        have : Odd (n2 - 1) := ⟨Nat.ceil ((2 : ℝ) ^ (r - 1) * θ) - 1, by omega⟩
        rw [if_pos this]
  have htail : ∀ n : ℕ, (n2 < n → Odd n → grundy r θ n = 0) ∧ (n2 ≤ n → Even n → 1 ≤ grundy r θ n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      constructor
      · intro hgt ho
        rw [grundy_eq_mex, mex_eq_zero_iff]
        simp only [Finset.mem_image, not_exists, not_and]
        intro d hd
        have hdb := mem_legalDivs.mp hd
        have hd_odd : Odd d := Odd.of_dvd_nat ho hdb.2.2.1
        have hnd_even : Even (n - d) := by
          obtain ⟨a, ha⟩ := ho; obtain ⟨b, hb⟩ := hd_odd; exact ⟨a - b, by omega⟩
        have hnd_ge : n2 ≤ n - d := by
          by_cases hd1 : d = 1
          · subst hd1; omega
          · have hd3 : 3 ≤ d := by obtain ⟨b, hb⟩ := hd_odd; omega
            obtain ⟨k, hk⟩ := hdb.2.2.1
            have hk_odd : Odd k := Odd.of_dvd_nat ho ⟨d, by rw [hk, mul_comm]⟩
            have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
            have hdk : θ * (d : ℝ) ^ (r - 1) ≤ (k : ℝ) := by
              have h2 := hdb.2.2.2; rw [rpow_split hdpos, hk, Nat.cast_mul] at h2
              have h3 : (d : ℝ) * (θ * (d : ℝ) ^ (r - 1)) ≤ (d : ℝ) * (k : ℝ) := by linarith
              exact le_of_mul_le_mul_left h3 hdpos
            have hk3 : 3 ≤ k := by
              have hdr : (1 : ℝ) < (d : ℝ) ^ (r - 1) :=
                Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < d)) (by linarith)
              have hk1 : (1 : ℝ) < (k : ℝ) := by nlinarith
              have hk2 : 1 < k := by exact_mod_cast hk1
              obtain ⟨b, hb⟩ := hk_odd; omega
            have hsub : ((n - d : ℕ) : ℝ) = (d : ℝ) * ((k : ℝ) - 1) := by
              have hle' : d ≤ d * k := Nat.le_mul_of_pos_right d (by omega)
              rw [hk, Nat.cast_sub hle', Nat.cast_mul]; ring
            have hdn : (2 : ℝ) / 3 * (n : ℝ) ≤ ((n - d : ℕ) : ℝ) := by
              rw [hsub, hk, Nat.cast_mul]
              have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
              nlinarith
            have h3pow : (3 : ℝ) ^ r ≤ (d : ℝ) ^ r :=
              Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hd3) (by linarith)
            have h3split : (3 : ℝ) ^ r = 3 * (3 : ℝ) ^ (r - 1) := rpow_split (by norm_num)
            have h23 : (2 : ℝ) ^ (r - 1) ≤ (3 : ℝ) ^ (r - 1) :=
              Real.rpow_le_rpow (by norm_num) (by norm_num) (by linarith)
            have h2split := two_mul_orbit r θ
            have hge3 : θ * (3 : ℝ) ^ r ≤ (n : ℝ) := by nlinarith [hdb.2.2.2]
            have hge_real : (2 : ℝ) ^ r * θ ≤ ((n - d : ℕ) : ℝ) := by nlinarith
            obtain ⟨t, ht⟩ := hnd_even
            have ht_ge : (2 : ℝ) ^ (r - 1) * θ ≤ (t : ℝ) := by
              have : ((n - d : ℕ) : ℝ) = 2 * (t : ℝ) := by rw [ht]; push_cast; ring
              linarith
            have ht_ceil : Nat.ceil ((2 : ℝ) ^ (r - 1) * θ) ≤ t := Nat.ceil_le.mpr ht_ge
            omega
        have hpos := (ih (n - d) (by omega)).2 hnd_ge hnd_even
        omega
      · intro hge hev
        by_cases heq : n = n2
        · subst heq; rw [hn2_val]; omega
        · have hgt : n2 < n := by omega
          rw [grundy_eq_mex, mex_pos_iff]
          simp only [Finset.mem_image]
          refine ⟨1, one_mem_legalDivs hθpos (by
            have : (n2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
            nlinarith), ?_⟩
          obtain ⟨t, ht⟩ := hev
          have hnm1_odd : Odd (n - 1) := ⟨t - 1, by omega⟩
          exact (ih (n - 1) (by omega)).1 (by omega) hnm1_odd
  exact ⟨hA_lt_n2, hL1a, hmid, hn2_val, fun n h1 h2 => (htail n).1 h1 h2, fun n h1 h2 => (htail n).2 h1 h2⟩

/-! ## Stray pairs, Lemma LO2, Lemma LH, and Corollary C -/

def strayPair (r θ : ℝ) (d k : ℕ) : Prop :=
  3 ≤ d ∧ Odd d ∧ 2 ≤ k ∧ Even k ∧ θ * (d : ℝ) ^ (r - 1) ≤ (k : ℝ) ∧
    2 * Nat.ceil ((2 : ℝ) ^ (r - 1) * θ) < d * k ∧
    d * (k - 1) < 2 * Nat.ceil ((2 : ℝ) ^ (r - 1) * θ)

def hasNoStray (r θ : ℝ) : Prop := ∀ d k, ¬ strayPair r θ d k

lemma lemma_LO2_sub_ge {r θ : ℝ} (hr : 1 < r) (hθ : 1 ≤ θ) {m e : ℕ}
    (hm : Nat.ceil ((2 : ℝ) ^ (r - 1) * θ) < m)
    (he : e ∈ legalDivs r ((2 : ℝ) ^ (r - 1) * θ) m) :
    Nat.ceil ((2 : ℝ) ^ (r - 1) * θ) ≤ m - e := by
  have hθ'1 : 1 < (2 : ℝ) ^ (r - 1) * θ := by
    have := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by linarith : 0 < r - 1)
    nlinarith
  have heb := mem_legalDivs.mp he
  by_cases he1 : e = 1
  · subst he1; omega
  · have he2 : 2 ≤ e := by omega
    obtain ⟨k, hk⟩ := heb.2.2.1
    have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
    have hk_ge : ((2 : ℝ) ^ (r - 1) * θ) * (e : ℝ) ^ (r - 1) ≤ (k : ℝ) := by
      have h2 := heb.2.2.2; rw [rpow_split hepos, hk, Nat.cast_mul] at h2
      have h3 : (e : ℝ) * (((2 : ℝ) ^ (r - 1) * θ) * (e : ℝ) ^ (r - 1)) ≤ (e : ℝ) * (k : ℝ) := by linarith
      exact le_of_mul_le_mul_left h3 hepos
    have her : (1 : ℝ) ≤ (e : ℝ) ^ (r - 1) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ e)) (by linarith)
    have hk2 : 2 ≤ k := by
      have hk1 : (1 : ℝ) < (k : ℝ) := by nlinarith
      have : 1 < k := by exact_mod_cast hk1
      omega
    by_cases hθ'2 : (2 : ℝ) ^ (r - 1) * θ ≤ 2
    · have hA'2 : Nat.ceil ((2 : ℝ) ^ (r - 1) * θ) ≤ 2 := Nat.ceil_le.mpr (by simpa using hθ'2)
      have hme : e ≤ m - e := by
        have : e * 2 ≤ e * k := Nat.mul_le_mul_left e hk2
        omega
      omega
    · push Not at hθ'2
      apply Nat.ceil_le.mpr
      by_contra hlt; push Not at hlt
      have hsub : ((m - e : ℕ) : ℝ) = (e : ℝ) * ((k : ℝ) - 1) := by
        have hle' : e ≤ e * k := Nat.le_mul_of_pos_right e (by omega)
        rw [hk, Nat.cast_sub hle', Nat.cast_mul]; ring
      have her_e : (e : ℝ) < (e : ℝ) ^ r := by
        have := Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < e) : (1 : ℝ) < (e : ℝ)) hr
        simpa using this
      have h1 : ((2 : ℝ) ^ (r - 1) * θ) * ((e : ℝ) ^ r - 1) ≤ ((m - e : ℕ) : ℝ) + (e : ℝ) - ((2 : ℝ) ^ (r - 1) * θ) := by
        have hsp := rpow_split (r := r) hepos
        have := heb.2.2.2; rw [hk, Nat.cast_mul] at this
        rw [hsub]; linarith
      have h2 : (e : ℝ) ≤ 2 * ((e : ℝ) - 1) := by
        have : (2 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he2
        linarith
      nlinarith

theorem lemma_LO2_a {r θ : ℝ} (hr : 1 < r) (hθ : 1 ≤ θ) (hodd : Odd (Nat.ceil θ)) :
    (∀ m < Nat.ceil ((2 : ℝ) ^ (r - 1) * θ), grundy r θ (2 * m) = 0) ∧
    grundy r θ (2 * Nat.ceil ((2 : ℝ) ^ (r - 1) * θ)) = 1 + grundy r ((2 : ℝ) ^ (r - 1) * θ) (Nat.ceil ((2 : ℝ) ^ (r - 1) * θ)) ∧
    (∀ m > Nat.ceil ((2 : ℝ) ^ (r - 1) * θ), grundy r θ (2 * m) =
      mex (insert 0
        (((legalDivs r ((2 : ℝ) ^ (r - 1) * θ) m).image (fun e => grundy r θ (2 * (m - e)))) ∪
         if ∃ d k, strayPair r θ d k ∧ 2 * m = d * k then {1} else ∅))) := by
  have hθpos : 0 < θ := by linarith
  have hθ'pos : 0 < (2 : ℝ) ^ (r - 1) * θ := mul_pos (two_rpow_pos _) hθpos
  obtain ⟨hO1_1, hO1_2, hO1_3, hO1_4, hO1_5, _⟩ := lemma_LO1 hr hθ hodd
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    by_cases hlt : ((2 * m : ℕ) : ℝ) < θ
    · exact hO1_2 (2 * m) hlt
    · push Not at hlt
      rw [hO1_3 (2 * m) (Nat.ceil_le.mpr hlt) (by omega)]
      have : ¬ Odd (2 * m) := Nat.not_odd_iff_even.mpr ⟨m, by omega⟩
      rw [if_neg this]
  · rw [hO1_4]
    have hA'lt : (Nat.ceil ((2 : ℝ) ^ (r - 1) * θ) : ℝ) < (2 : ℝ) ^ r * ((2 : ℝ) ^ (r - 1) * θ) := by
      have h1 : (Nat.ceil ((2 : ℝ) ^ (r - 1) * θ) : ℝ) < (2 : ℝ) ^ (r - 1) * θ + 1 :=
        Nat.ceil_lt_add_one (le_of_lt hθ'pos)
      have h2 : (2 : ℝ) < (2 : ℝ) ^ r := by
        have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hr
        simpa using this
      have hθ'1 : 1 < (2 : ℝ) ^ (r - 1) * θ := by
        have := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by linarith : 0 < r - 1)
        nlinarith
      nlinarith
    rw [lemma_L1_c hr hθ'pos le_rfl hA'lt]; simp
  · intro m hm
    rw [grundy_eq_mex]
    congr 1
    ext y
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨d, hd, rfl⟩
      by_cases hde : Even d
      · obtain ⟨e, he⟩ := hde
        have hd2 : d = 2 * e := by omega
        subst hd2
        have he_mem : e ∈ legalDivs r ((2 : ℝ) ^ (r - 1) * θ) m := even_mem_legalDivs_iff.mp hd
        have he_b := mem_legalDivs.mp he_mem
        have hsub : 2 * m - 2 * e = 2 * (m - e) := by omega
        right; left; exact ⟨e, he_mem, by rw [hsub]⟩
      · have hdo : Odd d := Nat.not_even_iff_odd.mp hde
        have hdb := mem_legalDivs.mp hd
        have hnd_odd : Odd (2 * m - d) := by obtain ⟨b, hb⟩ := hdo; exact ⟨m - b - 1, by omega⟩
        have hnd_ge : Nat.ceil θ ≤ 2 * m - d := by
          obtain ⟨k, hk⟩ := hdb.2.2.1
          have hk2 : 2 ≤ k := by
            by_contra hlt; push Not at hlt
            have hk0 : k ≠ 0 := by intro h0; rw [h0, mul_zero] at hk; omega
            have hk1 : k = 1 := by omega
            rw [hk1, mul_one] at hk
            have hd2 : 2 ≤ d := by omega
            have hdr : (d : ℝ) < (d : ℝ) ^ r := by
              have := Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < d) : (1 : ℝ) < (d : ℝ)) hr
              simpa using this
            have := hdb.2.2.2; rw [hk] at this; nlinarith
          have hhalf : m ≤ 2 * m - d := by
            have : d * 2 ≤ 2 * m := by rw [hk]; exact Nat.mul_le_mul_left d hk2
            omega
          have hA_le : Nat.ceil θ ≤ Nat.ceil ((2 : ℝ) ^ (r - 1) * θ) :=
            Nat.ceil_mono (le_of_lt (theta_prime_gt hr hθpos))
          omega
        by_cases hgt : 2 * Nat.ceil ((2 : ℝ) ^ (r - 1) * θ) < 2 * m - d
        · left; exact hO1_5 (2 * m - d) hgt hnd_odd
        · push Not at hgt
          have hlt : 2 * m - d < 2 * Nat.ceil ((2 : ℝ) ^ (r - 1) * θ) := by
            have : 2 * m - d ≠ 2 * Nat.ceil ((2 : ℝ) ^ (r - 1) * θ) := by obtain ⟨b, hb⟩ := hnd_odd; omega
            omega
          have hval : grundy r θ (2 * m - d) = 1 := by
            rw [hO1_3 (2 * m - d) hnd_ge hlt, if_pos hnd_odd]
          have hd3 : 3 ≤ d := by
            by_contra hlt3; have hd1 : d = 1 := by obtain ⟨b, hb⟩ := hdo; omega
            subst hd1; omega
          obtain ⟨k, hk⟩ := hdb.2.2.1
          have hk_even : Even k := by
            by_contra hko
            have : Odd (d * k) := Odd.mul hdo (Nat.not_even_iff_odd.mp hko)
            rw [← hk] at this; obtain ⟨b, hb⟩ := this; omega
          have hk2 : 2 ≤ k := by
            have hk0 : k ≠ 0 := by intro h0; rw [h0, mul_zero] at hk; omega
            obtain ⟨t, ht⟩ := hk_even; omega
          have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
          have hdk : θ * (d : ℝ) ^ (r - 1) ≤ (k : ℝ) := by
            have h2 := hdb.2.2.2; rw [rpow_split hdpos, hk, Nat.cast_mul] at h2
            have h3 : (d : ℝ) * (θ * (d : ℝ) ^ (r - 1)) ≤ (d : ℝ) * (k : ℝ) := by linarith
            exact le_of_mul_le_mul_left h3 hdpos
          have hsp : strayPair r θ d k := by
            refine ⟨hd3, hdo, hk2, hk_even, hdk, by omega, ?_⟩
            have : d * (k - 1) = 2 * m - d := by rw [Nat.mul_sub_left_distrib, mul_one, ← hk]
            omega
          right; right
          rw [if_pos ⟨d, k, hsp, hk⟩, Finset.mem_singleton]
          exact hval
    · rintro (rfl | ⟨e, he_mem, rfl⟩ | hx)
      · refine ⟨1, one_mem_legalDivs hθpos (by
          have h1 : (Nat.ceil ((2 : ℝ) ^ (r - 1) * θ) : ℝ) < (m : ℝ) := by exact_mod_cast hm
          have h2 : (2 : ℝ) ^ (r - 1) * θ ≤ (Nat.ceil ((2 : ℝ) ^ (r - 1) * θ) : ℝ) := Nat.le_ceil _
          have h3 := theta_prime_gt hr hθpos
          push_cast; linarith), ?_⟩
        exact hO1_5 (2 * m - 1) (by omega) ⟨m - 1, by omega⟩
      · refine ⟨2 * e, even_mem_legalDivs_iff.mpr he_mem, ?_⟩
        have : 2 * m - 2 * e = 2 * (m - e) := by
          have := (mem_legalDivs.mp he_mem).2.1; omega
        rw [this]
      · split_ifs at hx with hex
        · rw [Finset.mem_singleton] at hx; subst hx
          obtain ⟨d, k, hsp, h2m⟩ := hex
          have hd3 := hsp.1; have hk2 := hsp.2.2.1
          have hdn : d ≤ 2 * m := by
            rw [h2m]; exact Nat.le_mul_of_pos_right d (by omega)
          refine ⟨d, ?_, ?_⟩
          · rw [mem_legalDivs]
            refine ⟨by omega, hdn, ⟨k, h2m⟩, ?_⟩
            have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
            rw [rpow_split hdpos, h2m, Nat.cast_mul]
            nlinarith [hsp.2.2.2.2.1]
          · have hnd : 2 * m - d = d * (k - 1) := by rw [h2m, Nat.mul_sub_left_distrib, mul_one]
            have hnd_odd : Odd (2 * m - d) := by
              obtain ⟨a, ha⟩ := hsp.2.1; exact ⟨m - a - 1, by omega⟩
            have hnd_ge : Nat.ceil θ ≤ 2 * m - d := by
              have hhalf : m ≤ 2 * m - d := by
                have : d * 2 ≤ 2 * m := by rw [h2m]; exact Nat.mul_le_mul_left d hk2
                omega
              have hA_le : Nat.ceil θ ≤ Nat.ceil ((2 : ℝ) ^ (r - 1) * θ) :=
                Nat.ceil_mono (le_of_lt (theta_prime_gt hr hθpos))
              omega
            rw [hO1_3 (2 * m - d) hnd_ge (by rw [hnd]; exact hsp.2.2.2.2.2.2), if_pos hnd_odd]
        · exact absurd hx (Finset.notMem_empty _)

theorem lemma_LO2_b {r θ : ℝ} (hr : 1 < r) (hθ : 1 ≤ θ) (hodd : Odd (Nat.ceil θ))
    (hH : hasNoStray r θ) :
    ∀ m : ℕ, Nat.ceil ((2 : ℝ) ^ (r - 1) * θ) ≤ m →
      grundy r θ (2 * m) = 1 + grundy r ((2 : ℝ) ^ (r - 1) * θ) m := by
  obtain ⟨_, hbase, hstep⟩ := lemma_LO2_a hr hθ hodd
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases heq : m = Nat.ceil ((2 : ℝ) ^ (r - 1) * θ)
    · subst heq; exact hbase
    · have hgt : m > Nat.ceil ((2 : ℝ) ^ (r - 1) * θ) := by omega
      rw [hstep m hgt]
      have hno : ¬ ∃ d k, strayPair r θ d k ∧ 2 * m = d * k := fun ⟨d, k, hs, _⟩ => hH d k hs
      rw [if_neg hno, Finset.union_empty]
      have himg : (legalDivs r ((2 : ℝ) ^ (r - 1) * θ) m).image (fun e => grundy r θ (2 * (m - e))) =
          ((legalDivs r ((2 : ℝ) ^ (r - 1) * θ) m).image
            (fun e => grundy r ((2 : ℝ) ^ (r - 1) * θ) (m - e))).image (fun x => x + 1) := by
        rw [Finset.image_image]
        apply Finset.image_congr
        intro e he
        have heb := mem_legalDivs.mp he
        have hme := lemma_LO2_sub_ge hr hθ hgt he
        have hih := ih (m - e) (by omega) hme
        simp only [Function.comp_apply]
        omega
      rw [himg, mex_insert_zero_image_succ, ← grundy_eq_mex]; omega

lemma strayPair_ineq {r θ : ℝ} {d k : ℕ} (hr : 1 < r) (hθ : 1 ≤ θ) (hsp : strayPair r θ d k) :
    θ * ((d : ℝ) ^ r - (2 : ℝ) ^ r) < (d : ℝ) + 1 := by
  have hd3 := hsp.1; have hk2 := hsp.2.2.1
  have hA'_lt : (Nat.ceil ((2 : ℝ) ^ (r - 1) * θ) : ℝ) < (2 : ℝ) ^ (r - 1) * θ + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hn2_lt : 2 * (Nat.ceil ((2 : ℝ) ^ (r - 1) * θ) : ℝ) < (2 : ℝ) ^ r * θ + 2 := by
    have := two_mul_orbit r θ; linarith
  have hdk_le : ((d * (k - 1) : ℕ) : ℝ) ≤ 2 * (Nat.ceil ((2 : ℝ) ^ (r - 1) * θ) : ℝ) - 1 := by
    have hlt : d * (k - 1) + 1 ≤ 2 * Nat.ceil ((2 : ℝ) ^ (r - 1) * θ) := hsp.2.2.2.2.2.2
    have hcast : ((d * (k - 1) : ℕ) : ℝ) + 1 ≤ 2 * (Nat.ceil ((2 : ℝ) ^ (r - 1) * θ) : ℝ) := by
      have : ((d * (k - 1) + 1 : ℕ) : ℝ) ≤ ((2 * Nat.ceil ((2 : ℝ) ^ (r - 1) * θ) : ℕ) : ℝ) := by
        exact_mod_cast hlt
      simpa [Nat.cast_add, Nat.cast_mul] using this
    linarith
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hdk_ge : θ * (d : ℝ) ^ r - (d : ℝ) ≤ ((d * (k - 1) : ℕ) : ℝ) := by
    have hcast : ((d * (k - 1) : ℕ) : ℝ) = (d : ℝ) * ((k : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [hcast, rpow_split hdpos]
    nlinarith [hsp.2.2.2.2.1]
  linarith

lemma rpow_sub_two_gt {x r : ℝ} (hx : 2 < x) (hr : 1 < r) : x - 2 < x ^ r - (2 : ℝ) ^ r := by
  have hx2 : 1 < x / 2 := by linarith
  have h1 : x / 2 < (x / 2) ^ r := by
    have := Real.rpow_lt_rpow_of_exponent_lt hx2 hr
    simpa using this
  have h2 : (2 : ℝ) < (2 : ℝ) ^ r := by
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hr
    simpa using this
  have hmul : (2 : ℝ) ^ r * (x / 2) ^ r = x ^ r := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    congr 1; ring
  nlinarith

lemma three_rpow_sub_two_rpow_mono {r₁ r₂ : ℝ} (hr1 : 0 ≤ r₁) (hle : r₁ ≤ r₂) :
    (3 : ℝ) ^ r₁ - (2 : ℝ) ^ r₁ ≤ (3 : ℝ) ^ r₂ - (2 : ℝ) ^ r₂ := by
  have h2le : (2 : ℝ) ^ r₁ ≤ (2 : ℝ) ^ r₂ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
  have h32le : (3 / 2 : ℝ) ^ r₁ ≤ (3 / 2 : ℝ) ^ r₂ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
  have h32ge1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ r₁ := Real.one_le_rpow (by norm_num) hr1
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ r₁ := two_rpow_pos r₁
  have hmul : ∀ r : ℝ, (3 : ℝ) ^ r - (2 : ℝ) ^ r = (2 : ℝ) ^ r * ((3 / 2 : ℝ) ^ r - 1) := by
    intro r
    rw [mul_sub, mul_one, ← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  rw [hmul r₁, hmul r₂]
  nlinarith

lemma three_rpow_seven_fifths_gt : (464 / 100 : ℝ) < (3 : ℝ) ^ ((7 : ℝ) / 5) := by
  have hpow : ((464 / 100 : ℝ) ^ (5 : ℕ)) < ((3 : ℝ) ^ ((7 : ℝ) / 5)) ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast ((3 : ℝ) ^ ((7 : ℝ) / 5)) 5, ← Real.rpow_mul (by norm_num)]
    norm_num
  by_contra hle; push Not at hle
  have := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hle 5
  linarith

lemma two_rpow_seven_fifths_lt : (2 : ℝ) ^ ((7 : ℝ) / 5) < (264 / 100 : ℝ) := by
  have hpow : ((2 : ℝ) ^ ((7 : ℝ) / 5)) ^ (5 : ℕ) < (264 / 100 : ℝ) ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((7 : ℝ) / 5)) 5, ← Real.rpow_mul (by norm_num)]
    norm_num
  by_contra hge; push Not at hge
  have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 264 / 100) hge 5
  linarith

lemma two_rpow_two_fifths_lt : (2 : ℝ) ^ ((2 : ℝ) / 5) < (4 / 3 : ℝ) := by
  have hpow : ((2 : ℝ) ^ ((2 : ℝ) / 5)) ^ (5 : ℕ) < (4 / 3 : ℝ) ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((2 : ℝ) / 5)) 5, ← Real.rpow_mul (by norm_num)]
    norm_num
  by_contra hge; push Not at hge
  have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4 / 3) hge 5
  linarith

theorem lemma_LH {r θ : ℝ} (hr : 1 < r) (hθ2 : 2 < θ) (hodd : Odd (Nat.ceil θ)) :
    hasNoStray r θ := by
  intro d k hsp
  have hd3_ge := hsp.1
  have hineq := strayPair_ineq hr (by linarith) hsp
  by_cases hd5 : 5 ≤ d
  · have h1 := rpow_sub_two_gt (by exact_mod_cast (by omega : 2 < d) : (2 : ℝ) < (d : ℝ)) hr
    have : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd5
    nlinarith
  · have hd3 : d = 3 := by obtain ⟨b, hb⟩ := hsp.2.1; omega
    subst hd3
    have hf1 : (1 : ℝ) < (3 : ℝ) ^ r - (2 : ℝ) ^ r := by
      have := rpow_sub_two_gt (by norm_num : (2 : ℝ) < 3) hr; linarith
    by_cases hθ4 : 4 < θ
    · push_cast at hineq; nlinarith
    · push Not at hθ4
      have hθ3 : θ ≤ 3 := by
        have hceil_le : Nat.ceil θ ≤ 4 := Nat.ceil_le.mpr (by simpa using hθ4)
        have hceil_ne4 : Nat.ceil θ ≠ 4 := fun h4 => by rw [h4] at hodd; exact (by decide : ¬ Odd 4) hodd
        have hceil_le3 : Nat.ceil θ ≤ 3 := by omega
        have := Nat.ceil_le.mp hceil_le3
        simpa using this
      have hlt2 : (3 : ℝ) ^ r - (2 : ℝ) ^ r < 2 := by
        push_cast at hineq; nlinarith
      have hr_lt : r < 7 / 5 := by
        by_contra hge; push Not at hge
        have hmono := three_rpow_sub_two_rpow_mono (by norm_num : (0 : ℝ) ≤ 7 / 5) hge
        have hgt2 : (2 : ℝ) < (3 : ℝ) ^ ((7 : ℝ) / 5) - (2 : ℝ) ^ ((7 : ℝ) / 5) := by
          linarith [three_rpow_seven_fifths_gt, two_rpow_seven_fifths_lt]
        linarith
      have hA'_le4 : Nat.ceil ((2 : ℝ) ^ (r - 1) * θ) ≤ 4 := by
        apply Nat.ceil_le.mpr
        have h2r : (2 : ℝ) ^ (r - 1) < (2 : ℝ) ^ ((2 : ℝ) / 5) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
        have hlt43 := two_rpow_two_fifths_lt
        push_cast; nlinarith
      have hk4 : 4 ≤ k := by
        have h3r : (1 : ℝ) < (3 : ℝ) ^ (r - 1) := Real.one_lt_rpow (by norm_num) (by linarith)
        have hk2 : (2 : ℝ) < (k : ℝ) := by
          have := hsp.2.2.2.2.1; push_cast at this; nlinarith
        have hk3 : 2 < k := by exact_mod_cast hk2
        obtain ⟨t, ht⟩ := hsp.2.2.2.1; omega
      have := hsp.2.2.2.2.2.2
      omega

theorem cor_C1 {r θ : ℝ} (hr : 1 < r) (hθ : 1 < θ) (i : ℕ) (hodd : Odd (ceilA r θ i)) :
    hasNoStray r ((2 : ℝ) ^ ((r - 1) * (i : ℝ)) * θ) := by
  apply lemma_LH hr _ hodd
  have h1 : 1 < (2 : ℝ) ^ ((r - 1) * (i : ℝ)) * θ := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ ((r - 1) * (i : ℝ)) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg (by linarith) (Nat.cast_nonneg i))
    nlinarith
  have hA2 : 2 ≤ ceilA r θ i := by
    have hgt1 : 1 < ceilA r θ i := Nat.lt_ceil.mpr (by simpa using h1)
    omega
  have hA3 : 3 ≤ ceilA r θ i := by obtain ⟨b, hb⟩ := hodd; omega
  exact Nat.lt_ceil.mp (by omega : 2 < ceilA r θ i)

theorem cor_C2_stray_iff {r : ℝ} (hr : 1 < r) (d k : ℕ) :
    strayPair r 1 d k ↔ (3 : ℝ) ^ r ≤ 6 ∧ d = 3 ∧ k = 2 := by
  constructor
  · intro hsp
    by_cases hr2 : 2 ≤ r
    · exfalso
      have hineq := strayPair_ineq hr le_rfl hsp
      have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hsp.1
      have h5 : (5 : ℝ) ≤ (3 : ℝ) ^ r - (2 : ℝ) ^ r := by
        have := three_rpow_sub_two_rpow_mono (by norm_num : (0 : ℝ) ≤ 2) hr2
        norm_num at this; exact this
      have hphi : (d : ℝ) - 3 ≤ (d : ℝ) ^ r - (3 : ℝ) ^ r := by
        have hd3' : 1 ≤ (d : ℝ) / 3 := by linarith
        have h1 : (d : ℝ) / 3 ≤ ((d : ℝ) / 3) ^ r := by
          have := Real.rpow_le_rpow_of_exponent_le hd3' (le_of_lt hr); simpa using this
        have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ r := by
          have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) (le_of_lt hr); simpa using this
        have hmul : (3 : ℝ) ^ r * ((d : ℝ) / 3) ^ r = (d : ℝ) ^ r := by
          rw [← Real.mul_rpow (by norm_num) (by linarith)]; congr 1; ring
        nlinarith
      linarith
    · push Not at hr2
      have hA' : Nat.ceil ((2 : ℝ) ^ (r - 1) * 1) = 2 := by
        have h1 : (1 : ℝ) < (2 : ℝ) ^ (r - 1) := Real.one_lt_rpow (by norm_num) (by linarith)
        have h2 : (2 : ℝ) ^ (r - 1) < 2 := by
          have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith : r - 1 < 1)
          simpa using this
        exact le_antisymm (Nat.ceil_le.mpr (by push_cast; linarith)) (Nat.lt_ceil.mpr (by simpa using h1))
      have hlt4 : d * (k - 1) < 4 := by have := hsp.2.2.2.2.2.2; rw [hA'] at this; omega
      have hd3 : d = 3 := by
        have h1 := hsp.1; have h2 := hsp.2.2.1
        have hle : d * 1 ≤ d * (k - 1) := Nat.mul_le_mul_left d (by omega)
        omega
      have hk2 : k = 2 := by subst hd3; have := hsp.2.2.1; omega
      subst hd3; subst hk2
      refine ⟨?_, rfl, rfl⟩
      have h3r : (3 : ℝ) ^ r = 3 * (3 : ℝ) ^ (r - 1) := rpow_split (by norm_num)
      have := hsp.2.2.2.2.1; norm_num at this; linarith
  · rintro ⟨hr6, rfl, rfl⟩
    have hr2 : r < 2 := by
      by_contra hge; push Not at hge
      have : (9 : ℝ) ≤ (3 : ℝ) ^ r := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hge
        norm_num at this; exact this
      linarith
    have hA' : Nat.ceil ((2 : ℝ) ^ (r - 1) * 1) = 2 := by
      have h1 : (1 : ℝ) < (2 : ℝ) ^ (r - 1) := Real.one_lt_rpow (by norm_num) (by linarith)
      have h2 : (2 : ℝ) ^ (r - 1) < 2 := by
        have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith : r - 1 < 1)
        simpa using this
      exact le_antisymm (Nat.ceil_le.mpr (by push_cast; linarith)) (Nat.lt_ceil.mpr (by simpa using h1))
    refine ⟨le_rfl, ⟨1, rfl⟩, le_rfl, ⟨1, rfl⟩, ?_, by rw [hA']; omega, by rw [hA']; omega⟩
    have h3r : (3 : ℝ) ^ r = 3 * (3 : ℝ) ^ (r - 1) := rpow_split (by norm_num)
    norm_num; linarith

/-! ## Theorem T: Closed form -/

lemma closedForm_S1 {r θ : ℝ} (hr : 1 < r) (hθ : 1 ≤ θ) {m : ℕ}
    (hm : (2 : ℝ) ^ (r - 1) * θ ≤ (m : ℝ)) :
    closedForm r θ (2 * m) = 1 + closedForm r ((2 : ℝ) ^ (r - 1) * θ) m := by
  set θ' := (2 : ℝ) ^ (r - 1) * θ
  have hθ'1 : 1 ≤ θ' := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (r - 1) := Real.one_le_rpow (by norm_num) (by linarith)
    nlinarith
  have hm1 : 1 ≤ m := by
    by_contra h0; have : m = 0 := by omega
    subst this; simp at hm; linarith
  have h2m_ge : θ ≤ ((2 * m : ℕ) : ℝ) := by
    have := theta_prime_gt hr (by linarith : 0 < θ)
    push_cast; linarith
  unfold closedForm
  rw [if_neg (not_lt.mpr h2m_ge), if_neg (not_lt.mpr hm)]
  unfold closedFormCore
  rw [padicValNat_two_mul hm1, levelLe_two_mul hr hθ hm]
  set v' := padicValNat 2 m
  set L' := levelLe r θ' m
  have hA : ∀ i, ceilA r θ' i = ceilA r θ (i + 1) := ceilA_succ r θ
  have hB : ∀ i, ceilB r θ' i = ceilB r θ (i + 1) := ceilB_succ r θ
  have hpow : 2 ^ (v' + 1) * ceilB r θ' v' = 2 * (2 ^ v' * ceilB r θ' v') := by
    rw [pow_succ]; ring
  by_cases hlt : v' < L'
  · have hlt' : v' + 1 < L' + 1 := by omega
    rw [if_pos hlt', if_pos hlt, ← hA v', ← hB v', hpow]
    have heq : (2 * m = 2 * (2 ^ v' * ceilB r θ' v')) ↔ (m = 2 ^ v' * ceilB r θ' v') := by omega
    simp only [heq]; split_ifs <;> omega
  · by_cases heq : v' = L'
    · have heq' : v' + 1 = L' + 1 := by omega
      rw [if_neg (by omega), if_pos heq', if_neg hlt, if_pos heq, ← hA L']
      split_ifs <;> omega
    · rw [if_neg (by omega), if_neg (by omega), if_neg hlt, if_neg heq, ← hA L']
      split_ifs <;> omega

lemma closedForm_S2 {r θ : ℝ} (hr : 1 < r) (hθ : 1 ≤ θ) {m : ℕ}
    (hlo : θ ≤ ((2 * m : ℕ) : ℝ)) (hhi : ((2 * m : ℕ) : ℝ) < (2 : ℝ) ^ r * θ) :
    closedForm r θ (2 * m) = if Even (ceilA r θ 0) then 1 else 0 := by
  have hm1 : 1 ≤ m := by
    by_contra h0; have : m = 0 := by omega
    subst this; simp at hlo; linarith
  have hL : levelLe r θ (2 * m) = 0 := by
    rw [levelLe_eq_iff hr hθ hlo]
    push_cast at hlo hhi
    simpa using ⟨hlo, hhi⟩
  have hv : 1 ≤ padicValNat 2 (2 * m) := by rw [padicValNat_two_mul hm1]; omega
  unfold closedForm closedFormCore
  rw [if_neg (not_lt.mpr hlo), hL, if_neg (by omega), if_neg (by omega)]
  simp

lemma closedForm_S3 {r θ : ℝ} (hr : 1 < r) (hθ : 1 ≤ θ) {n : ℕ}
    (hodd : Odd n) (hlo : θ ≤ (n : ℝ)) :
    closedForm r θ n =
      if (n : ℝ) < (2 : ℝ) ^ r * θ then (if Odd (ceilA r θ 0) then 1 else 0)
      else (if Odd (ceilA r θ 0) ∧ Odd (ceilB r θ 0) ∧ n = ceilB r θ 0 then 1 else 0) := by
  have hv : padicValNat 2 n = 0 := padicValNat_odd hodd
  unfold closedForm closedFormCore
  rw [if_neg (not_lt.mpr hlo), hv]
  by_cases hlt : (n : ℝ) < (2 : ℝ) ^ r * θ
  · have hL : levelLe r θ n = 0 := by
      rw [levelLe_eq_iff hr hθ hlo]; simpa using ⟨hlo, hlt⟩
    rw [if_pos hlt, hL]; simp
  · push Not at hlt
    have hL : 1 ≤ levelLe r θ n := (levelLe_spec hr hθ hlo).2 1 (by simpa using hlt)
    rw [if_neg (not_lt.mpr hlt), if_pos (by omega : 0 < levelLe r θ n)]
    simp

theorem thm_closed_form_general {r : ℝ} (hr : 1 < r) :
    ∀ (n : ℕ) (θ : ℝ), 1 ≤ θ →
      (∀ i : ℕ, Odd (ceilA r θ i) → hasNoStray r ((2 : ℝ) ^ ((r - 1) * (i : ℝ)) * θ)) →
      grundy r θ n = closedForm r θ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro θ hθ hH
    have hθpos : 0 < θ := by linarith
    by_cases hlt : (n : ℝ) < θ
    · rw [lemma_L1_a hr hθpos hlt]; unfold closedForm; rw [if_pos hlt]
    · push Not at hlt
      set θ' := (2 : ℝ) ^ (r - 1) * θ
      have hθ'1 : 1 ≤ θ' := by
        have := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by linarith : 0 ≤ r - 1)
        nlinarith
      have hH' : ∀ i : ℕ, Odd (ceilA r θ' i) → hasNoStray r ((2 : ℝ) ^ ((r - 1) * (i : ℝ)) * θ') := by
        intro i hi
        rw [ceilA_succ] at hi
        rw [orbit_step]
        exact hH (i + 1) hi
      by_cases hAeven : Even (Nat.ceil θ)
      · have hLE := lemma_LE hr hθpos hAeven n
        by_cases hn_odd : Odd n
        · rw [hLE.1 hn_odd, closedForm_S3 hr hθ hn_odd hlt]
          have hnot : ¬ Odd (ceilA r θ 0) := by rw [ceilA_zero]; exact Nat.not_odd_iff_even.mpr hAeven
          simp [hnot]
        · obtain ⟨m, rfl⟩ := Nat.not_odd_iff_even.mp hn_odd
          have h2m : m + m = 2 * m := by omega
          rw [h2m] at hlt hLE ⊢
          have hm1 : 1 ≤ m := by
            by_contra h0; have : m = 0 := by omega
            subst this; simp at hlt; linarith
          rw [hLE.2 ⟨m, by omega⟩, if_neg (not_lt.mpr hlt), show 2 * m / 2 = m by omega]
          by_cases hm_lt : (m : ℝ) < θ'
          · rw [lemma_L1_a hr (by linarith) hm_lt]
            have h2m_lt : ((2 * m : ℕ) : ℝ) < (2 : ℝ) ^ r * θ := by
              have := two_mul_orbit r θ; push_cast; linarith
            rw [closedForm_S2 hr hθ hlt h2m_lt, ceilA_zero, if_pos hAeven]
          · push Not at hm_lt
            rw [closedForm_S1 hr hθ hm_lt, ih m (by omega) θ' hθ'1 hH']
      · have hAodd : Odd (Nat.ceil θ) := Nat.not_even_iff_odd.mp hAeven
        obtain ⟨_, _, hO1_3, _, hO1_5, _⟩ := lemma_LO1 hr hθ hAodd
        set A' := Nat.ceil θ'
        set n2 := 2 * A'
        by_cases hn_odd : Odd n
        · rw [closedForm_S3 hr hθ hn_odd hlt, ceilA_zero, if_pos hAodd]
          have hB0 : ceilB r θ 0 = Nat.ceil ((2 : ℝ) ^ r * θ) := ceilB_zero r θ
          have hn2_ge : (2 : ℝ) ^ r * θ ≤ (n2 : ℝ) := by
            have := Nat.le_ceil θ'; have h2 := two_mul_orbit r θ
            have : (n2 : ℝ) = 2 * (A' : ℝ) := by simp [n2]
            linarith
          have hn2_sub2_lt : ((n2 - 2 : ℕ) : ℝ) < (2 : ℝ) ^ r * θ := by
            have hA'pos : 1 ≤ A' := Nat.one_le_iff_ne_zero.mpr (fun h0 => by
              have := Nat.ceil_le.mp (le_of_eq h0); simp at this; linarith)
            have hlt' : ((A' - 1 : ℕ) : ℝ) < θ' := Nat.lt_ceil.mp (by omega)
            have h2 := two_mul_orbit r θ
            have : ((n2 - 2 : ℕ) : ℝ) = 2 * ((A' - 1 : ℕ) : ℝ) := by
              have : n2 - 2 = 2 * (A' - 1) := by omega
              rw [this]; push_cast; ring
            linarith
          by_cases hlt2r : (n : ℝ) < (2 : ℝ) ^ r * θ
          · rw [if_pos hlt2r]
            have hn_lt : n < n2 := by exact_mod_cast (lt_of_lt_of_le hlt2r hn2_ge)
            rw [hO1_3 n (Nat.ceil_le.mpr hlt) hn_lt, if_pos hn_odd]
          · push Not at hlt2r
            rw [if_neg (not_lt.mpr hlt2r)]
            by_cases hlt_n2 : n < n2
            · have hn_eq : n = n2 - 1 := by
                have : n2 - 2 < n := by
                  by_contra hle; push Not at hle
                  have : (n : ℝ) ≤ ((n2 - 2 : ℕ) : ℝ) := by exact_mod_cast hle
                  linarith
                omega
              have hB_eq : ceilB r θ 0 = n := by
                rw [hB0]
                have hle1 : Nat.ceil ((2 : ℝ) ^ r * θ) ≤ n := Nat.ceil_le.mpr hlt2r
                have hgt1 : n2 - 2 < Nat.ceil ((2 : ℝ) ^ r * θ) := Nat.lt_ceil.mpr hn2_sub2_lt
                omega
              rw [hO1_3 n (Nat.ceil_le.mpr hlt) hlt_n2, if_pos hn_odd]
              rw [if_pos ⟨hAodd, by rw [hB_eq]; exact hn_odd, hB_eq.symm⟩]
            · push Not at hlt_n2
              have hgt_n2 : n2 < n := by obtain ⟨b, hb⟩ := hn_odd; omega
              rw [hO1_5 n hgt_n2 hn_odd]
              have hB_le : ceilB r θ 0 ≤ n2 := by rw [hB0]; exact Nat.ceil_le.mpr hn2_ge
              rw [if_neg (by intro h; omega)]
        · obtain ⟨m, rfl⟩ := Nat.not_odd_iff_even.mp hn_odd
          have h2m : m + m = 2 * m := by omega
          rw [h2m] at hlt ⊢
          by_cases hm_lt : m < A'
          · have h2m_lt : ((2 * m : ℕ) : ℝ) < (2 : ℝ) ^ r * θ := by
              have hlt' : (m : ℝ) < θ' := Nat.lt_ceil.mp hm_lt
              have h2 := two_mul_orbit r θ
              push_cast; linarith
            rw [hO1_3 (2 * m) (Nat.ceil_le.mpr hlt) (by omega), if_neg (Nat.not_odd_iff_even.mpr ⟨m, by omega⟩)]
            rw [closedForm_S2 hr hθ hlt h2m_lt, ceilA_zero, if_neg hAeven]
          · push Not at hm_lt
            have hm_ge_real : θ' ≤ (m : ℝ) := Nat.ceil_le.mp hm_lt
            have hH0 : hasNoStray r θ := by
              have := hH 0 (by rw [ceilA_zero]; exact hAodd)
              simpa using this
            rw [lemma_LO2_b hr hθ hAodd hH0 m hm_lt]
            rw [closedForm_S1 hr hθ hm_ge_real]
            have hm1 : 1 ≤ m := by
              by_contra h0; have : m = 0 := by omega
              subst this; simp at hm_ge_real; linarith
            rw [ih m (by omega) θ' hθ'1 hH']

theorem thm_closed_form (r θ : ℝ) (hr : 1 < r) (hθ : 1 ≤ θ)
    (hreg : 1 < θ ∨ (6 : ℝ) < (3 : ℝ) ^ r) (n : ℕ) :
    grundy r θ n = closedForm r θ n := by
  apply thm_closed_form_general hr n θ hθ
  intro i hi
  rcases hreg with hθgt | h3r6
  · exact cor_C1 hr hθgt i hi
  · rcases i with _ | i
    · simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, one_mul]
      by_cases hθ1 : θ = 1
      · subst hθ1
        intro d k hsp
        have := (cor_C2_stray_iff hr d k).mp hsp
        linarith
      · simpa using cor_C1 hr (lt_of_le_of_ne hθ (Ne.symm hθ1)) 0 hi
    · have hθ'gt : 1 < (2 : ℝ) ^ ((r - 1) * ((i + 1 : ℕ) : ℝ)) * θ := by
        have h1 : (1 : ℝ) < (2 : ℝ) ^ ((r - 1) * ((i + 1 : ℕ) : ℝ)) :=
          Real.one_lt_rpow (by norm_num) (mul_pos (by linarith) (by positivity))
        nlinarith
      have hA2 : 2 ≤ ceilA r θ (i + 1) := by
        have hgt1 : 1 < ceilA r θ (i + 1) := Nat.lt_ceil.mpr (by simpa using hθ'gt)
        omega
      have hA3 : 3 ≤ ceilA r θ (i + 1) := by obtain ⟨b, hb⟩ := hi; omega
      exact lemma_LH hr (Nat.lt_ceil.mp (by omega : 2 < ceilA r θ (i + 1))) hi

/-! ## Theorem A1: Losing positions for `θ ≥ 1` -/

theorem thm_losing_positions (r θ : ℝ) (hr : 1 < r) (hθ : 1 ≤ θ) (n : ℕ) :
    grundy r θ n = 0 ↔ (n : ℝ) < θ ∨ (Even (Nat.ceil θ) ∧ Odd n) ∨
      (Odd (Nat.ceil θ) ∧ let n2 := 2 * Nat.ceil ((2 : ℝ) ^ (r - 1) * θ)
       ((Even n ∧ n < n2) ∨ (Odd n ∧ n2 < n))) := by
  have hθpos : 0 < θ := by linarith
  by_cases hlt : (n : ℝ) < θ
  · simp [lemma_L1_a hr hθpos hlt, hlt]
  · push Not at hlt
    have hceil_le : Nat.ceil θ ≤ n := Nat.ceil_le.mpr hlt
    by_cases hAe : Even (Nat.ceil θ)
    · have hAo : ¬ Odd (Nat.ceil θ) := Nat.not_odd_iff_even.mpr hAe
      have hLE := lemma_LE hr hθpos hAe n
      simp only [not_lt.mpr hlt, hAe, hAo, false_or, true_and, false_and, or_false]
      constructor
      · intro h0
        by_contra hne
        have hev := Nat.not_odd_iff_even.mp hne
        have := hLE.2 hev
        rw [if_neg (not_lt.mpr hlt)] at this; omega
      · exact hLE.1
    · have hAo : Odd (Nat.ceil θ) := Nat.not_even_iff_odd.mp hAe
      obtain ⟨_, _, hO1_3, hO1_4, hO1_5, hO1_6⟩ := lemma_LO1 hr hθ hAo
      set n2 := 2 * Nat.ceil ((2 : ℝ) ^ (r - 1) * θ)
      simp only [not_lt.mpr hlt, hAe, hAo, false_or, false_and, true_and]
      rcases lt_trichotomy n n2 with h1 | rfl | h2
      · rw [hO1_3 n hceil_le h1]
        by_cases ho : Odd n
        · have he : ¬ Even n := Nat.not_even_iff_odd.mpr ho
          simp [ho, he, h1, not_lt.mpr (le_of_lt h1)]
        · have he : Even n := Nat.not_odd_iff_even.mp ho
          simp [ho, he, h1]
      · rw [hO1_4]; simp
      · by_cases ho : Odd n
        · rw [hO1_5 n h2 ho]; simp [ho, h2]
        · have he : Even n := Nat.not_odd_iff_even.mp ho
          have hpos := hO1_6 n (le_of_lt h2) he
          simp [ho, he, not_lt.mpr (le_of_lt h2)]
          omega

end SmallDivisorRealExponents
