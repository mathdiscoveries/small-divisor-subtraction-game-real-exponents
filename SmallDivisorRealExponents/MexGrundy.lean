/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SmallDivisorRealExponents.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace SmallDivisorRealExponents

open scoped Classical

/-! ## Core `mex` properties -/

lemma mexAux_ge (S : Finset ℕ) (k f : ℕ) : k ≤ mexAux S k f := by
  induction f generalizing k with
  | zero => exact le_rfl
  | succ f ih =>
    simp only [mexAux]
    split_ifs
    · exact le_trans (Nat.le_succ k) (ih (k + 1))
    · exact le_rfl

lemma lt_mexAux_mem (S : Finset ℕ) (k f m : ℕ) (hk : k ≤ m) (hm : m < mexAux S k f) : m ∈ S := by
  induction f generalizing k with
  | zero => simp [mexAux] at hm; omega
  | succ f ih =>
    simp only [mexAux] at hm
    split_ifs at hm with hmem
    · by_cases heq : m = k
      · subst heq; exact hmem
      · exact ih (k + 1) (by omega) hm
    · omega

lemma mexAux_notMem (S : Finset ℕ) (k f : ℕ) (hcard : (S.filter (fun x => k ≤ x)).card ≤ f) :
    mexAux S k f ∉ S := by
  induction f generalizing k with
  | zero =>
    have h0 : S.filter (fun x => k ≤ x) = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    simp only [mexAux]
    intro hk
    have : k ∈ S.filter (fun x => k ≤ x) := Finset.mem_filter.mpr ⟨hk, le_rfl⟩
    rw [h0] at this; exact Finset.notMem_empty k this
  | succ f ih =>
    simp only [mexAux]
    split_ifs with hk
    · apply ih (k + 1)
      have hsub : S.filter (fun x => k + 1 ≤ x) ⊆ (S.filter (fun x => k ≤ x)).erase k := by
        intro x hx
        simp only [Finset.mem_erase, Finset.mem_filter] at hx ⊢
        exact ⟨by omega, hx.1, by omega⟩
      have hmem : k ∈ S.filter (fun x => k ≤ x) := Finset.mem_filter.mpr ⟨hk, le_rfl⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_erase_of_mem hmem
      omega
    · exact hk

theorem mex_notMem (S : Finset ℕ) : mex S ∉ S := by
  apply mexAux_notMem
  exact Finset.card_filter_le S _

theorem lt_mex_mem (S : Finset ℕ) {m : ℕ} (hm : m < mex S) : m ∈ S :=
  lt_mexAux_mem S 0 S.card m (Nat.zero_le m) hm

theorem mex_eq_iff (S : Finset ℕ) (m : ℕ) : mex S = m ↔ m ∉ S ∧ ∀ k < m, k ∈ S := by
  constructor
  · rintro rfl; exact ⟨mex_notMem S, fun _ hk => lt_mex_mem S hk⟩
  · rintro ⟨hnot, hlt⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact mex_notMem S (hlt _ h1)
    · exact hnot (lt_mex_mem S h2)

theorem mex_empty : mex ∅ = 0 := by
  rw [mex_eq_iff]; simp

theorem mex_eq_zero_iff (S : Finset ℕ) : mex S = 0 ↔ 0 ∉ S := by
  rw [mex_eq_iff]; simp

theorem mex_pos_iff (S : Finset ℕ) : 1 ≤ mex S ↔ 0 ∈ S := by
  constructor
  · intro h; exact lt_mex_mem S (by omega)
  · intro h
    by_contra hlt
    have h0 : mex S = 0 := by omega
    exact (mex_eq_zero_iff S).mp h0 h

theorem mex_ge_of_forall (S : Finset ℕ) (m : ℕ) (h : ∀ k < m, k ∈ S) : m ≤ mex S := by
  by_contra hlt
  exact mex_notMem S (h _ (by omega))

theorem mex_le_of_notMem (S : Finset ℕ) {m : ℕ} (h : m ∉ S) : mex S ≤ m := by
  by_contra hgt
  exact h (lt_mex_mem S (by omega))

theorem mex_insert_zero_image_succ (T : Finset ℕ) :
    mex (insert 0 (T.image (fun x => x + 1))) = mex T + 1 := by
  rw [mex_eq_iff]
  constructor
  · simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
    refine ⟨by omega, fun x hx heq => ?_⟩
    have : x = mex T := by omega
    subst this; exact mex_notMem T hx
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_image]
    rcases k with _ | k
    · exact Or.inl rfl
    · exact Or.inr ⟨k, lt_mex_mem T (by omega), rfl⟩

/-! ## Fuel independence for `grundyAux`, `grundy`, and `grundyStrict` -/

lemma grundyAux_eq_of_ge (moves : ℕ → Finset ℕ)
    (h0 : moves 0 = ∅) (hdec : ∀ n d, d ∈ moves n → 1 ≤ d ∧ d ≤ n) :
    ∀ (n f₁ f₂ : ℕ), n ≤ f₁ → n ≤ f₂ → grundyAux moves f₁ n = grundyAux moves f₂ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f₁ f₂ hf₁ hf₂
    rcases n with _ | n
    · rcases f₁ with _ | f₁ <;> rcases f₂ with _ | f₂ <;> simp [grundyAux, h0, mex_empty]
    · rcases f₁ with _ | f₁; · omega
      rcases f₂ with _ | f₂; · omega
      simp only [grundyAux]
      congr 1
      apply Finset.image_congr
      intro d hd
      have ⟨hd1, hdn⟩ := hdec (n + 1) d hd
      exact ih (n + 1 - d) (by omega) f₁ f₂ (by omega) (by omega)

lemma legalDivs_zero (r θ : ℝ) : legalDivs r θ 0 = ∅ := by
  ext d; simp [legalDivs]

lemma legalDivs_bounds (r θ : ℝ) (n d : ℕ) (hd : d ∈ legalDivs r θ n) : 1 ≤ d ∧ d ≤ n := by
  simp only [legalDivs, Finset.mem_filter, Finset.mem_Icc] at hd
  exact hd.1

lemma legalDivsStrict_zero (r : ℝ) : legalDivsStrict r 0 = ∅ := by
  ext d; simp [legalDivsStrict]

lemma legalDivsStrict_bounds (r : ℝ) (n d : ℕ) (hd : d ∈ legalDivsStrict r n) : 1 ≤ d ∧ d ≤ n := by
  simp only [legalDivsStrict, Finset.mem_filter, Finset.mem_Icc] at hd
  exact hd.1

theorem grundy_zero (r θ : ℝ) : grundy r θ 0 = 0 := rfl

theorem grundy_eq_mex (r θ : ℝ) (n : ℕ) :
    grundy r θ n = mex ((legalDivs r θ n).image (fun d => grundy r θ (n - d))) := by
  rcases n with _ | n
  · simp [grundy, grundyAux, legalDivs_zero, mex_empty]
  · unfold grundy
    simp only [grundyAux]
    congr 1
    apply Finset.image_congr
    intro d hd
    have ⟨hd1, hdn⟩ := legalDivs_bounds r θ (n + 1) d hd
    exact grundyAux_eq_of_ge (legalDivs r θ) (legalDivs_zero r θ) (legalDivs_bounds r θ)
      (n + 1 - d) n (n + 1 - d) (by omega) le_rfl

theorem grundyStrict_zero (r : ℝ) : grundyStrict r 0 = 0 := rfl

theorem grundyStrict_eq_mex (r : ℝ) (n : ℕ) :
    grundyStrict r n = mex ((legalDivsStrict r n).image (fun d => grundyStrict r (n - d))) := by
  rcases n with _ | n
  · simp [grundyStrict, grundyAux, legalDivsStrict_zero, mex_empty]
  · unfold grundyStrict
    simp only [grundyAux]
    congr 1
    apply Finset.image_congr
    intro d hd
    have ⟨hd1, hdn⟩ := legalDivsStrict_bounds r (n + 1) d hd
    exact grundyAux_eq_of_ge (legalDivsStrict r) (legalDivsStrict_zero r) (legalDivsStrict_bounds r)
      (n + 1 - d) n (n + 1 - d) (by omega) le_rfl

theorem mem_legalDivs {r θ : ℝ} {n d : ℕ} :
    d ∈ legalDivs r θ n ↔ 1 ≤ d ∧ d ≤ n ∧ d ∣ n ∧ θ * (d : ℝ) ^ r ≤ (n : ℝ) := by
  simp [legalDivs, and_assoc]

theorem mem_legalDivsStrict {r : ℝ} {n d : ℕ} :
    d ∈ legalDivsStrict r n ↔ 1 ≤ d ∧ d ≤ n ∧ d ∣ n ∧ (d : ℝ) ^ r < (n : ℝ) := by
  simp [legalDivsStrict, and_assoc]

/-! ## Power and `levelLe` / `levelLt` properties -/

lemma two_rpow_pos (x : ℝ) : (0 : ℝ) < (2 : ℝ) ^ x :=
  Real.rpow_pos_of_pos (by norm_num) x

lemma nat_lt_two_rpow_mul {r : ℝ} (hr : 1 < r) (k : ℕ) :
    (k : ℝ) < (2 : ℝ) ^ (r * (k : ℝ)) := by
  have h1 : (k : ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
  have h2 : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ (k : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  have h3 : (2 : ℝ) ^ (k : ℝ) ≤ (2 : ℝ) ^ (r * (k : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  linarith

lemma levelLe_le_of_lt {r θ : ℝ} (hr : 1 < r) (hθ : 1 ≤ θ) {n k : ℕ}
    (hk : (2 : ℝ) ^ (r * (k : ℝ)) * θ ≤ (n : ℝ)) : k ≤ n := by
  have h1 := nat_lt_two_rpow_mul hr k
  have h2 : (2 : ℝ) ^ (r * (k : ℝ)) ≤ (2 : ℝ) ^ (r * (k : ℝ)) * θ :=
    le_mul_of_one_le_right (le_of_lt (two_rpow_pos _)) hθ
  have h3 : (k : ℝ) < (n : ℝ) := lt_of_lt_of_le h1 (le_trans h2 hk)
  exact_mod_cast le_of_lt h3

lemma levelLe_spec {r θ : ℝ} (hr : 1 < r) (hθ : 1 ≤ θ) {n : ℕ} (hn : θ ≤ (n : ℝ)) :
    (2 : ℝ) ^ (r * (levelLe r θ n : ℝ)) * θ ≤ (n : ℝ) ∧
    (∀ k : ℕ, (2 : ℝ) ^ (r * (k : ℝ)) * θ ≤ (n : ℝ) → k ≤ levelLe r θ n) := by
  set S := (Finset.range (n + 1)).filter (fun k : ℕ => (2 : ℝ) ^ (r * (k : ℝ)) * θ ≤ (n : ℝ))
  have h0 : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.succ_pos n, by simp [hn]⟩
  have hne : S.Nonempty := ⟨0, h0⟩
  have hmem : S.sup id ∈ S := by
    obtain ⟨m, hmS, hmax⟩ := Finset.exists_max_image S id hne
    have hsup : S.sup id = m := le_antisymm (Finset.sup_le fun x hx => hmax x hx) (Finset.le_sup (f := id) hmS)
    rw [hsup]; exact hmS
  refine ⟨(Finset.mem_filter.mp hmem).2, fun k hk => ?_⟩
  have hkn : k ≤ n := levelLe_le_of_lt hr hθ hk
  have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk⟩
  exact Finset.le_sup (f := id) hkS

lemma levelLe_lt_succ {r θ : ℝ} (hr : 1 < r) (hθ : 1 ≤ θ) {n : ℕ} (hn : θ ≤ (n : ℝ)) :
    (n : ℝ) < (2 : ℝ) ^ (r * ((levelLe r θ n + 1 : ℕ) : ℝ)) * θ := by
  by_contra hle
  push Not at hle
  have := (levelLe_spec hr hθ hn).2 (levelLe r θ n + 1) hle
  omega

lemma levelLe_eq_iff {r θ : ℝ} (hr : 1 < r) (hθ : 1 ≤ θ) {n L : ℕ} (hn : θ ≤ (n : ℝ)) :
    levelLe r θ n = L ↔
      (2 : ℝ) ^ (r * (L : ℝ)) * θ ≤ (n : ℝ) ∧ (n : ℝ) < (2 : ℝ) ^ (r * ((L + 1 : ℕ) : ℝ)) * θ := by
  constructor
  · rintro rfl; exact ⟨(levelLe_spec hr hθ hn).1, levelLe_lt_succ hr hθ hn⟩
  · rintro ⟨hle, hlt⟩
    have h1 : L ≤ levelLe r θ n := (levelLe_spec hr hθ hn).2 L hle
    have h2 : levelLe r θ n < L + 1 := by
      by_contra hge
      push Not at hge
      have hpow : (2 : ℝ) ^ (r * ((L + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (r * (levelLe r θ n : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have : ((L + 1 : ℕ) : ℝ) ≤ (levelLe r θ n : ℝ) := by exact_mod_cast hge
        nlinarith
      have hmul : (2 : ℝ) ^ (r * ((L + 1 : ℕ) : ℝ)) * θ ≤ (2 : ℝ) ^ (r * (levelLe r θ n : ℝ)) * θ :=
        mul_le_mul_of_nonneg_right hpow (by linarith)
      linarith [(levelLe_spec hr hθ hn).1]
    omega

lemma levelLe_two_mul {r θ : ℝ} (hr : 1 < r) (hθ : 1 ≤ θ) {m : ℕ}
    (hm : (2 : ℝ) ^ (r - 1) * θ ≤ (m : ℝ)) :
    levelLe r θ (2 * m) = levelLe r ((2 : ℝ) ^ (r - 1) * θ) m + 1 := by
  have hθ' : 1 ≤ (2 : ℝ) ^ (r - 1) * θ := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (r - 1) := Real.one_le_rpow (by norm_num) (by linarith)
    nlinarith
  have h2m : θ ≤ ((2 * m : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (r - 1) := Real.one_le_rpow (by norm_num) (by linarith)
    push_cast; nlinarith
  rw [levelLe_eq_iff hr hθ h2m]
  have ⟨hlo, hhi⟩ := (levelLe_eq_iff hr hθ' hm).mp rfl
  have hexp : ∀ k : ℕ, (2 : ℝ) ^ (r * ((k + 1 : ℕ) : ℝ)) * θ = 2 * ((2 : ℝ) ^ (r * (k : ℝ)) * ((2 : ℝ) ^ (r - 1) * θ)) := by
    intro k
    have h1 : (2 : ℝ) * ((2 : ℝ) ^ (r * (k : ℝ)) * (2 : ℝ) ^ (r - 1)) = (2 : ℝ) ^ (r * ((k + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_one_add' (by norm_num : (0 : ℝ) ≤ 2)]
      · congr 1; push_cast; ring
      · have : (0 : ℝ) ≤ r * (k : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg k)
        linarith
    calc (2 : ℝ) ^ (r * ((k + 1 : ℕ) : ℝ)) * θ
        = (2 * ((2 : ℝ) ^ (r * (k : ℝ)) * (2 : ℝ) ^ (r - 1))) * θ := by rw [← h1]
      _ = 2 * ((2 : ℝ) ^ (r * (k : ℝ)) * ((2 : ℝ) ^ (r - 1) * θ)) := by ring
  constructor
  · rw [hexp]; push_cast; linarith
  · rw [hexp]; push_cast at hhi ⊢; linarith

lemma levelLt_spec {r : ℝ} (hr : 1 < r) {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℝ) ^ (r * (levelLt r n : ℝ)) < (n : ℝ) ∧
    (∀ k : ℕ, (2 : ℝ) ^ (r * (k : ℝ)) < (n : ℝ) → k ≤ levelLt r n) := by
  set S := (Finset.range (n + 1)).filter (fun k : ℕ => (2 : ℝ) ^ (r * (k : ℝ)) < (n : ℝ))
  have h0 : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simp; linarith
  have hne : S.Nonempty := ⟨0, h0⟩
  have hmem : S.sup id ∈ S := by
    obtain ⟨m, hmS, hmax⟩ := Finset.exists_max_image S id hne
    have hsup : S.sup id = m := le_antisymm (Finset.sup_le fun x hx => hmax x hx) (Finset.le_sup (f := id) hmS)
    rw [hsup]; exact hmS
  refine ⟨(Finset.mem_filter.mp hmem).2, fun k hk => ?_⟩
  have hkn : k ≤ n := by
    have := nat_lt_two_rpow_mul hr k
    exact_mod_cast le_of_lt (lt_trans this hk)
  have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk⟩
  exact Finset.le_sup (f := id) hkS

lemma levelLt_eq_iff {r : ℝ} (hr : 1 < r) {n L : ℕ} (hn : 2 ≤ n) :
    levelLt r n = L ↔
      (2 : ℝ) ^ (r * (L : ℝ)) < (n : ℝ) ∧ (n : ℝ) ≤ (2 : ℝ) ^ (r * ((L + 1 : ℕ) : ℝ)) := by
  constructor
  · rintro rfl
    refine ⟨(levelLt_spec hr hn).1, ?_⟩
    by_contra hgt; push Not at hgt
    have := (levelLt_spec hr hn).2 (levelLt r n + 1) hgt
    omega
  · rintro ⟨hlt, hle⟩
    have h1 : L ≤ levelLt r n := (levelLt_spec hr hn).2 L hlt
    have h2 : levelLt r n < L + 1 := by
      by_contra hge; push Not at hge
      have hpow : (2 : ℝ) ^ (r * ((L + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (r * (levelLt r n : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have : ((L + 1 : ℕ) : ℝ) ≤ (levelLt r n : ℝ) := by exact_mod_cast hge
        nlinarith
      linarith [(levelLt_spec hr hn).1]
    omega

end SmallDivisorRealExponents
