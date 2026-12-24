/-
Copyright 2026 The Formal Conjectures Authors (OEIS definitions).
Portions of Left to Solve, Copyright 2026 Guillaume Baud and contributors.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# A planar norm criterion for nonnegative square, pentagonal and hexagonal sums

The definitions reproduce FormalConjectures/OEIS/160324.lean, lines 30–48.
The elementary conversion to the count follows @perturbedmuffin via @vubui
(Left to Solve PR 195310) and Ranbaixin (PR 247552). The planar certificate
and its applications are independent of the earlier square-divisor theorem.
-/

@[expose] public section

namespace OeisA160324

/-- $p_k(x) = \frac{(k-2)x(x-1)}{2} + x$ is the $x$-th $k$-gonal number. -/
def polygonalNumber (k x : ℕ) : ℕ :=
  (k - 2) * (x * (x - 1) / 2) + x

/-- $p_5(y) = \frac{3y^2 - y}{2}$ is the $y$-th pentagonal number. -/
def pentagonal (y : ℕ) : ℕ := polygonalNumber 5 y

/-- $p_6(z) = 2z^2 - z$ is the $z$-th hexagonal number. -/
def hexagonal (z : ℕ) : ℕ := polygonalNumber 6 z

/-- Number of representations of $n$ as sum of square, pentagonal, and hexagonal numbers. -/
def a (n : ℕ) : ℕ :=
  let max_coord_bound := n.sqrt + 2
  ∑ x ∈ Finset.range max_coord_bound,
    ∑ y ∈ Finset.range max_coord_bound,
      ∑ z ∈ Finset.range max_coord_bound,
        if x ^ 2 + pentagonal y + hexagonal z = n then 1 else 0

end OeisA160324

namespace PlanarTransfer

open OeisA160324 (a)

theorem orient (r s e : ℤ) (hs : 0 ≤ s) (hrs : s ≤ r) (he : e % 2 = 0)
    (h : (40885 * (r^2 + s^2) + e^2) % 12 = 2) :
    ∃ B C : ℤ, B^2 + C^2 = 40885 * (r^2 + s^2) ∧ 0 ≤ C ∧ C ≤ 2*B ∧
      (B - 2*e) % 6 = 1 ∧ (C - 5*e) % 12 = 5 := by sorry

theorem slice (n t u v : ℕ) (h : 6*n+1 = 40885*(u^2 + v^2) + 2*t^2) :
    ∃ x y z : ℤ, 0 < y ∧ 0 < z ∧ 3*y + 2*z + 2*x - 1 = 2*(t : ℤ) ∧
      24*x^2 + (6*y-1)^2 + 3*(4*z-1)^2 = 24*(n : ℤ)+4 := by sorry

theorem positive (n t u v : ℕ) (h : 6*n+1 = 40885*(u^2 + v^2) + 2*t^2) : 0 < a n := by sorry

theorem positive_of_valuations (n t m : ℕ) (h : 6*n+1 = 40885*m + 2*t^2)
    (hm : ∀ p ∈ m.primeFactors, p % 4 = 3 → Even (padicValNat p m)) : 0 < a n := by sorry

theorem unbounded_tail (b : ℕ) :
    ∃ n p : ℕ, b < n ∧ 1000000 < n ∧ p.Prime ∧ p % 12 = 1 ∧
      6*n+1 = 40885*p ∧ Squarefree (6*n+1) ∧ 0 < a n := by sorry

theorem avoid_seven (m : ℕ) (hm : m%7 = 1 ∨ m%7 = 2 ∨ m%7 = 4) (z : ℤ) :
    ¬ (7 : ℤ) ∣ (m : ℤ) - 6*z^2 := by sorry

theorem separate_tail (b : ℕ) :
    ∃ n p q : ℕ, b < n ∧ 1000000 < n ∧ p.Prime ∧ p%12 = 1 ∧ (q = 1 ∨ q = 61) ∧
      6*n+1 = 40885*q*p ∧ Squarefree (6*n+1) ∧
      (∀ z : ℤ, ¬ (7 : ℤ) ∣ 6*(n : ℤ)+1-6*z^2) ∧ 0 < a n := by sorry

theorem project (n t q : ℕ) (h : 6*n+1 = q + 2*t^2) (x y z : ℤ)
    (hl : 3*y + 2*z + 2*x - 1 = 2*(t : ℤ))
    (hf : 24*x^2 + (6*y-1)^2 + 3*(4*z-1)^2 = 24*(n : ℤ)+4) :
    ∃ u v : ℕ, q = u^2 + v^2 := by sorry

theorem slice_iff (n t m : ℕ) (h : 6*n+1 = 40885*m + 2*t^2) :
    (∃ u v : ℕ, m = u^2 + v^2) ↔
      ∃ x y z : ℤ, 0 < y ∧ 0 < z ∧ 3*y + 2*z + 2*x - 1 = 2*(t : ℤ) ∧
        24*x^2 + (6*y-1)^2 + 3*(4*z-1)^2 = 24*(n : ℤ)+4 := by sorry

theorem signed_slice_iff (n t m : ℕ) (h : 6*n+1 = 40885*m + 2*t^2) :
    (∃ u v : ℕ, m = u^2 + v^2) ↔
      ∃ x y z : ℤ, 3*y + 2*z + 2*x - 1 = 2*(t : ℤ) ∧
        24*x^2 + (6*y-1)^2 + 3*(4*z-1)^2 = 24*(n : ℤ)+4 := by sorry

theorem avoid_five_forms (m : ℕ) (hd : 17 ∣ m) (hs : Squarefree m)
    (h7 : ∀ z : ℤ, ¬ (7 : ℤ) ∣ (m : ℤ)-6*z^2)
    (k x y : ℤ) (hk : k = 1 ∨ k = 7 ∨ k = 13 ∨ k = 19 ∨ k = 91) :
    (m : ℤ) ≠ k*x^2 + 6*y^2 := by sorry

theorem separate_five (b : ℕ) :
    ∃ n : ℕ, b < n ∧ 1000000 < n ∧ Squarefree (6*n+1) ∧
      (∀ z : ℤ, ¬ (7 : ℤ) ∣ 6*(n : ℤ)+1-6*z^2) ∧
      (∀ k x y : ℤ, (k = 1 ∨ k = 7 ∨ k = 13 ∨ k = 19 ∨ k = 91) →
        6*(n : ℤ)+1 ≠ k*x^2 + 6*y^2) ∧ 0 < a n := by sorry

end PlanarTransfer
