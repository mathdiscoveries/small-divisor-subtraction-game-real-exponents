/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
namespace SmallDivisorRealExponents
open scoped Classical

def mexAux (S : Finset ℕ) : ℕ → ℕ → ℕ
  | k, 0 => k | k, f + 1 => if k ∈ S then mexAux S (k + 1) f else k
def mex (S : Finset ℕ) : ℕ := mexAux S 0 S.card
noncomputable def grundyAux (moves : ℕ → Finset ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0 | f + 1, n => mex ((moves n).image (fun d => grundyAux moves f (n - d)))
noncomputable def legalDivs (r θ : ℝ) (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ θ * (d : ℝ) ^ r ≤ (n : ℝ))
noncomputable def legalDivsStrict (r : ℝ) (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ (d : ℝ) ^ r < (n : ℝ))
noncomputable def grundy (r θ : ℝ) (n : ℕ) : ℕ := grundyAux (legalDivs r θ) n n
noncomputable def grundyStrict (r : ℝ) (n : ℕ) : ℕ := grundyAux (legalDivsStrict r) n n
noncomputable def ceilA (r θ : ℝ) (i : ℕ) : ℕ := Nat.ceil ((2 : ℝ) ^ ((r - 1) * (i : ℝ)) * θ)
noncomputable def ceilB (r θ : ℝ) (i : ℕ) : ℕ := Nat.ceil ((2 : ℝ) ^ ((r - 1) * (i : ℝ) + r) * θ)
noncomputable def levelLe (r θ : ℝ) (n : ℕ) : ℕ := ((Finset.range (n + 1)).filter (fun k : ℕ => (2 : ℝ) ^ (r * (k : ℝ)) * θ ≤ (n : ℝ))).sup id
noncomputable def levelLt (r : ℝ) (n : ℕ) : ℕ := ((Finset.range (n + 1)).filter (fun k : ℕ => (2 : ℝ) ^ (r * (k : ℝ)) < (n : ℝ))).sup id
noncomputable def closedFormCore (A B : ℕ → ℕ) (L n : ℕ) : ℕ :=
  let v := padicValNat 2 n
  if v < L then v + if Odd (A v) ∧ Odd (B v) ∧ n = 2 ^ v * B v then 1 else 0
  else if v = L then L + if Odd (A L) then 1 else 0 else L + if Even (A L) then 1 else 0
noncomputable def closedForm (r θ : ℝ) (n : ℕ) : ℕ := if (n : ℝ) < θ then 0 else closedFormCore (ceilA r θ) (ceilB r θ) (levelLe r θ n) n
noncomputable def closedFormStrict (r : ℝ) (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else closedFormCore (fun i => Nat.floor ((2 : ℝ) ^ ((r - 1) * (i : ℝ))) + 1)
    (fun i => Nat.floor ((2 : ℝ) ^ ((r - 1) * (i : ℝ) + r)) + 1) (levelLt r n) n
noncomputable def podFormula (r : ℝ) (n : ℕ) : ℕ := if (n : ℝ) < (2 : ℝ) ^ r then n % 2 else min (padicValNat 2 n) (levelLe r 1 n + 1)
def inExcSet (r : ℝ) (n : ℕ) : Prop := (3 : ℝ) ^ r ≤ 6 ∧ ∃ t : ℕ, t < Nat.floor (1 / (r - 1)) ∧ (n = 6 * 2 ^ t ∨ n = 8 * 2 ^ t ∨ n = 10 * 2 ^ t)

theorem thm_closed_form (r θ : ℝ) (hr : 1 < r) (hθ : 1 ≤ θ)
    (hreg : 1 < θ ∨ (6 : ℝ) < (3 : ℝ) ^ r) (n : ℕ) : grundy r θ n = closedForm r θ n := by sorry
theorem thm_exceptional_set_theta_one (r : ℝ) (hr1 : 1 < r) (hr2 : (3 : ℝ) ^ r ≤ 6) :
    (∀ n : ℕ, ¬ inExcSet r n → grundy r 1 n = closedForm r 1 n) ∧
    (∀ t : ℕ, t < Nat.floor (1 / (r - 1)) →
      grundy r 1 (6 * 2 ^ t) = t + 2 + (if ((3 * 2 ^ t : ℕ) : ℝ) ^ r ≤ (6 * 2 ^ t : ℕ) then 1 else 0) ∧
      grundy r 1 (8 * 2 ^ t) = t + 1 ∧ grundy r 1 (10 * 2 ^ t) = t + 2 ∧
      grundy r 1 (6 * 2 ^ t) ≠ closedForm r 1 (6 * 2 ^ t) ∧
      grundy r 1 (8 * 2 ^ t) ≠ closedForm r 1 (8 * 2 ^ t) ∧
      grundy r 1 (10 * 2 ^ t) ≠ closedForm r 1 (10 * 2 ^ t)) := by sorry
theorem thm_pod_formula_exact_and_finite (r : ℝ) (hr : 1 < r) :
    (∀ n : ℕ, 1 ≤ n → ¬ inExcSet r n → (grundy r 1 n ≠ podFormula r n ↔
      (1 ≤ levelLe r 1 n ∧ levelLe r 1 n ≤ padicValNat 2 n ∧ Odd (ceilA r 1 (levelLe r 1 n))) ∨
      (padicValNat 2 n < levelLe r 1 n ∧ Odd (ceilA r 1 (padicValNat 2 n)) ∧
        Odd (ceilB r 1 (padicValNat 2 n)) ∧ n = 2 ^ padicValNat 2 n * ceilB r 1 (padicValNat 2 n)))) ∧
    ({ n : ℕ | grundy r 1 n ≠ podFormula r n }.Finite ↔ { i : ℕ | Odd (ceilA r 1 i) }.Finite) := by sorry
theorem thm_pod_formula_n3_n4 (r : ℝ) (hr : 1 < r) :
    (∀ b : ℕ, 1 ≤ b → (2 : ℝ) ^ r = (4 * b : ℕ) → ∀ n : ℕ, 1 ≤ n → grundy r 1 n = podFormula r n) ∧
    (∀ a : ℕ, 3 ≤ a → Odd a → (2 : ℝ) ^ r = (2 * a : ℕ) → ∀ n : ℕ, 1 ≤ n → grundy r 1 n =
      if padicValNat 2 n < levelLe r 1 n then padicValNat 2 n
      else if padicValNat 2 n = levelLe r 1 n then levelLe r 1 n + 1 else levelLe r 1 n) := by sorry
theorem thm_pod_formula_n5_n6 (x y : ℝ) (hx : 1 < x) (hxy : x < y) :
    (∃ r : ℝ, x < r ∧ r < y ∧ { n : ℕ | grundy r 1 n ≠ podFormula r n }.Infinite) ∧
    ({ n : ℕ | grundy (3 / 2) 1 n ≠ podFormula (3 / 2) n }.Infinite ∧
     { n : ℕ | (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ (n : ℝ) ∧ levelLe (3 / 2) 1 n ≤ padicValNat 2 n ∧
       grundy (3 / 2) 1 n = podFormula (3 / 2) n }.Infinite) := by sorry
theorem thm_strict_closed_form (r : ℝ) (hr : 1 < r) (n : ℕ) :
    grundyStrict r n = closedFormStrict r n ∧ (grundyStrict r n = 0 ↔ n = 0 ∨ Odd n) := by sorry
theorem thm_strict_int_cutoff (r : ℕ) (hr : 2 ≤ r) (n : ℕ) (hn : 2 ≤ n) :
    (let v := padicValNat 2 n; let L := levelLt (r : ℝ) n
     grundyStrict (r : ℝ) n = if v < L then v + if 1 ≤ v ∧ n = 2 ^ (r * (v + 1)) + 2 ^ v then 1 else 0
       else if v = L then L + if 1 ≤ L then 1 else 0 else L + if L = 0 then 1 else 0) ∧
    ((2 ^ r < n ∧ ¬ ∃ k : ℕ, n = (2 ^ r) ^ k) → (grundyStrict (r : ℝ) n ≠ grundy (r : ℝ) 1 n ↔
      levelLe (r : ℝ) 1 n ≤ padicValNat 2 n ∨ (1 ≤ padicValNat 2 n ∧ n = 2 ^ (r * (padicValNat 2 n + 1)) + 2 ^ padicValNat 2 n))) := by sorry
theorem thm_losing_positions (r θ : ℝ) (hr : 1 < r) (hθ : 1 ≤ θ) (n : ℕ) :
    grundy r θ n = 0 ↔ (n : ℝ) < θ ∨ (Even (Nat.ceil θ) ∧ Odd n) ∨
      (Odd (Nat.ceil θ) ∧ let n2 := 2 * Nat.ceil ((2 : ℝ) ^ (r - 1) * θ)
       ((Even n ∧ n < n2) ∨ (Odd n ∧ n2 < n))) := by sorry
theorem thm_saliquot_zone (r θ : ℝ) (hr : 1 < r) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (n : ℕ) (hn1 : 1 ≤ n) (hn : θ * (n : ℝ) ^ (r - 1) ≤ 1) : grundy r θ n = padicValNat 2 n + 1 := by sorry
end SmallDivisorRealExponents
