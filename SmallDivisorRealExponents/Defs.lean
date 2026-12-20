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

end SmallDivisorRealExponents
