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

/-- A real-linear map of the Gaussian plane written in integral coordinates. -/
structure Map2 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def X (M : Map2) (r s : ℤ) := M.a*r + M.b*s
def Y (M : Map2) (r s : ℤ) := M.c*r + M.d*s

abbrev Gram (M : Map2) : Prop :=
  M.a^2 + M.c^2 = 40885 ∧ M.b^2 + M.d^2 = 40885 ∧ M.a*M.b + M.c*M.d = 0

abbrev Sector (M : Map2) (r s : ℤ) : Prop :=
  0 ≤ Y M r s ∧ 0 ≤ 2 * X M r s - Y M r s

abbrev Matches (M : Map2) (r s e : ℤ) : Prop :=
  (X M r s - 2*e) % 6 = 1 ∧ (Y M r s - 5*e) % 12 = 5

/-- Two linear maps with a common boundary ray (k,j). -/
structure Cut where
  lo : Map2
  hi : Map2
  j : ℤ
  k : ℤ

abbrev Valid (D : Cut) : Prop :=
  0 < D.j ∧ D.j < D.k ∧ Gram D.lo ∧ Gram D.hi ∧
    Sector D.lo 1 0 ∧ Sector D.lo D.k D.j ∧ Sector D.hi D.k D.j ∧ Sector D.hi 1 1

def cuts : List Cut :=
  [⟨⟨103, -174, 174, 103⟩, ⟨86, 183, 183, -86⟩, 32, 451⟩,
   ⟨⟨103, 174, 174, -103⟩, ⟨103, 174, 174, -103⟩, 1, 2⟩,
   ⟨⟨114, 167, 167, -114⟩, ⟨114, 167, 167, -114⟩, 1, 2⟩,
   ⟨⟨121, 162, 162, -121⟩, ⟨121, 162, 162, -121⟩, 1, 2⟩,
   ⟨⟨162, -121, 121, 162⟩, ⟨41, 198, 198, -41⟩, 203, 404⟩,
   ⟨⟨162, -121, 121, 162⟩, ⟨57, 194, 194, -57⟩, 203, 404⟩,
   ⟨⟨162, 121, 121, -162⟩, ⟨9, 202, 202, -9⟩, 121, 162⟩,
   ⟨⟨167, -114, 114, 167⟩, ⟨41, 198, 198, -41⟩, 44, 79⟩,
   ⟨⟨167, 114, 114, -167⟩, ⟨86, 183, 183, -86⟩, 114, 167⟩,
   ⟨⟨174, -103, 103, 174⟩, ⟨9, 202, 202, -9⟩, 49, 76⟩,
   ⟨⟨174, -103, 103, 174⟩, ⟨41, 198, 198, -41⟩, 49, 76⟩,
   ⟨⟨174, 103, 103, -174⟩, ⟨-9, 202, 202, 9⟩, 103, 174⟩,
   ⟨⟨174, 103, 103, -174⟩, ⟨9, 202, 202, -9⟩, 103, 174⟩,
   ⟨⟨183, -86, 86, 183⟩, ⟨9, 202, 202, -9⟩, 56, 71⟩,
   ⟨⟨194, -57, 57, 194⟩, ⟨194, -57, 57, 194⟩, 1, 2⟩,
   ⟨⟨198, -41, 41, 198⟩, ⟨198, -41, 41, 198⟩, 1, 2⟩,
   ⟨⟨201, -22, 22, 201⟩, ⟨201, -22, 22, 201⟩, 1, 2⟩,
   ⟨⟨202, -9, 9, 202⟩, ⟨202, -9, 9, 202⟩, 1, 2⟩]

set_option maxHeartbeats 2000000 in
theorem cut_valid : ∀ D ∈ cuts, Valid D := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem residue_cover : ∀ i j k : Fin 12,
    (k.val : ℤ) % 2 = 0 →
    (40885 * ((i.val : ℤ)^2 + (j.val : ℤ)^2) + (k.val : ℤ)^2) % 12 = 2 →
    ∃ D ∈ cuts, Matches D.lo i.val j.val k.val ∧ Matches D.hi i.val j.val k.val := by
  decide +kernel

theorem map_norm {M : Map2} (h : Gram M) (r s : ℤ) :
    X M r s ^ 2 + Y M r s ^ 2 = 40885 * (r^2 + s^2) := by
  unfold X Y
  linear_combination r^2 * h.1 + s^2 * h.2.1 + 2*r*s * h.2.2

theorem move_residues {M : Map2} {i j k r s e : ℤ} (h : Matches M i j k)
    (hr : i ≡ r [ZMOD 12]) (hs : j ≡ s [ZMOD 12]) (he : k ≡ e [ZMOD 12]) :
    Matches M r s e := by
  have a := ((hr.mul_left M.a).add (hs.mul_left M.b)).sub (he.mul_left 2)
  have b := ((hr.mul_left M.c).add (hs.mul_left M.d)).sub (he.mul_left 5)
  exact ⟨(a.of_dvd (by decide : (6 : ℤ) ∣ 12)).symm.eq.trans h.1, b.symm.eq.trans h.2⟩

theorem lift_cover (r s e : ℤ) (he : e % 2 = 0)
    (h : (40885 * (r^2 + s^2) + e^2) % 12 = 2) :
    ∃ D ∈ cuts, Matches D.lo r s e ∧ Matches D.hi r s e := by
  have rep (x : ℤ) : ∃ i : Fin 12, (i.val : ℤ) ≡ x [ZMOD 12] := by
    refine ⟨⟨(x%12).toNat, by omega⟩, ?_⟩
    change ((x%12).toNat : ℤ) ≡ x [ZMOD 12]
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ x % 12)]
    exact Int.mod_modEq _ _
  obtain ⟨i, hi⟩ := rep r
  obtain ⟨j, hj⟩ := rep s
  obtain ⟨k, hk⟩ := rep e
  have h1 := (hk.of_dvd (by decide : (2 : ℤ) ∣ 12)).eq.trans he
  have h2 := ((((hi.pow 2).add (hj.pow 2)).mul_left 40885).add (hk.pow 2)).eq.trans h
  obtain ⟨D, hD, hL, hH⟩ := residue_cover i j k h1 h2
  exact ⟨D, hD, move_residues hL hi hj hk, move_residues hH hi hj hk⟩

theorem sector_mix {M : Map2} {r s i j k l : ℤ} (u v w : ℤ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 < w)
    (hr : w*r = u*i + v*k) (hs : w*s = u*j + v*l)
    (h : Sector M i j) (g : Sector M k l) : Sector M r s := by
  have comb (a b : ℤ) (h1 : 0 ≤ a*i + b*j) (h2 : 0 ≤ a*k + b*l) : 0 ≤ a*r + b*s := by
    apply nonneg_of_mul_nonneg_right _ hw
    calc
      0 ≤ u * (a*i + b*j) + v * (a*k + b*l) :=
        add_nonneg (mul_nonneg hu h1) (mul_nonneg hv h2)
      _ = w * (a*r + b*s) := by linear_combination -a*hr - b*hs
  refine ⟨comb M.c M.d h.1 g.1, ?_⟩
  have eq (x y : ℤ) : 2 * X M x y - Y M x y =
      (2*M.a - M.c)*x + (2*M.b - M.d)*y := by unfold X Y; ring
  rw [eq]
  exact comb _ _ ((eq i j) ▸ h.2) ((eq k l) ▸ g.2)

/-- On every horizontal slice the last two coordinates can be oriented into
the sector 0 ≤ C ≤ 2B, with the residues prescribed by the first coordinate. -/
theorem orient (r s e : ℤ) (hs : 0 ≤ s) (hrs : s ≤ r) (he : e % 2 = 0)
    (h : (40885 * (r^2 + s^2) + e^2) % 12 = 2) :
    ∃ B C : ℤ, B^2 + C^2 = 40885 * (r^2 + s^2) ∧ 0 ≤ C ∧ C ≤ 2*B ∧
      (B - 2*e) % 6 = 1 ∧ (C - 5*e) % 12 = 5 := by
  obtain ⟨D, hD, hL, hH⟩ := lift_cover r s e he h
  obtain ⟨hj, hk, gl, gh, sl, xl, xh, sh⟩ := cut_valid D hD
  by_cases hside : D.k*s ≤ D.j*r
  · have g : Sector D.lo r s :=
      sector_mix (D.j*r-D.k*s) s D.j (by omega) hs hj (by ring) (by ring) sl xl
    exact ⟨_, _, map_norm gl r s, g.1, sub_nonneg.mp g.2, hL⟩
  · have g : Sector D.hi r s :=
      sector_mix (r-s) (D.k*s-D.j*r) (D.k-D.j) (by omega) (by omega)
        (by omega) (by ring) (by ring) xh sh
    exact ⟨_, _, map_norm gh r s, g.1, sub_nonneg.mp g.2, hH⟩

open OeisA160324 (a polygonalNumber hexagonal)

private theorem polygonal_identity (k t : ℕ) :
    2 * (polygonalNumber k t : ℤ) =
      ((k - 2 : ℕ) : ℤ) * (t : ℤ) * ((t : ℤ) - 1) + 2 * (t : ℤ) := by
  have hd : 2 * (t * (t - 1) / 2) = t * (t - 1) :=
    Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one t)
  have hd' : 2 * ((t * (t - 1) / 2 : ℕ) : ℤ) = ((t * (t - 1) : ℕ) : ℤ) := by
    exact_mod_cast hd
  have hprod : ((t * (t - 1) : ℕ) : ℤ) = (t : ℤ) * ((t : ℤ) - 1) := by
    cases t with
    | zero => norm_num
    | succ t =>
      push_cast [Nat.cast_sub (Nat.succ_pos t)]
      ring
  calc
    _ = ((k - 2 : ℕ) : ℤ) * (2 * ((t * (t - 1) / 2 : ℕ) : ℤ)) + 2 * (t : ℤ) := by
      simp only [polygonalNumber, Nat.cast_add, Nat.cast_mul]
      ring
    _ = _ := by rw [hd', hprod]; ring

private theorem pentagonal_bound (t : ℕ) : t ^ 2 ≤ OeisA160324.pentagonal t := by
  have ht : (t : ℤ) ≤ (t : ℤ) ^ 2 := by
    exact_mod_cast (by simpa [pow_two] using Nat.le_mul_self t : t ≤ t ^ 2)
  have hp := polygonal_identity 5 t
  change 2 * (OeisA160324.pentagonal t : ℤ) = 3 * (t : ℤ) * ((t : ℤ) - 1) + 2 * (t : ℤ) at hp
  exact_mod_cast (show (t : ℤ) ^ 2 ≤ (OeisA160324.pentagonal t : ℤ) by nlinarith)

private theorem hexagonal_bound (t : ℕ) : t ^ 2 ≤ hexagonal t := by
  have ht : (t : ℤ) ≤ (t : ℤ) ^ 2 := by
    exact_mod_cast (by simpa [pow_two] using Nat.le_mul_self t : t ≤ t ^ 2)
  have hp := polygonal_identity 6 t
  change 2 * (hexagonal t : ℤ) = 4 * (t : ℤ) * ((t : ℤ) - 1) + 2 * (t : ℤ) at hp
  exact_mod_cast (show (t : ℤ) ^ 2 ≤ (hexagonal t : ℤ) by nlinarith)

theorem of_quadrant {n : ℕ} {x y z : ℤ}
    (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hf : 24 * x ^ 2 + (6 * y - 1) ^ 2 + 3 * (4 * z - 1) ^ 2 = 24 * (n : ℤ) + 4) :
    0 < a n := by
  let X := x.natAbs
  let Y := y.toNat
  let Z := z.toNat
  have hY : (Y : ℤ) = y := Int.toNat_of_nonneg hy
  have hZ : (Z : ℤ) = z := Int.toNat_of_nonneg hz
  have hX : (X : ℤ) ^ 2 = x ^ 2 := by
    change ((x.natAbs : ℕ) : ℤ) ^ 2 = x ^ 2
    rw [Int.natCast_natAbs, sq_abs]
  have hp := polygonal_identity 5 Y
  have hh := polygonal_identity 6 Z
  change 2 * (OeisA160324.pentagonal Y : ℤ) = 3 * (Y : ℤ) * ((Y : ℤ) - 1) + 2 * (Y : ℤ) at hp
  change 2 * (hexagonal Z : ℤ) = 4 * (Z : ℤ) * ((Z : ℤ) - 1) + 2 * (Z : ℤ) at hh
  rw [hY] at hp
  rw [hZ] at hh
  have hval : X ^ 2 + OeisA160324.pentagonal Y + hexagonal Z = n := by
    exact_mod_cast (show (X : ℤ) ^ 2 + (OeisA160324.pentagonal Y : ℤ) + (hexagonal Z : ℤ) = (n : ℤ) by
      rw [hX]
      nlinarith only [hf, hp, hh])
  have hxle : X ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
  have hyle : Y ≤ n.sqrt := Nat.le_sqrt'.mpr ((pentagonal_bound Y).trans (by omega))
  have hzle : Z ≤ n.sqrt := Nat.le_sqrt'.mpr ((hexagonal_bound Z).trans (by omega))
  unfold a
  dsimp only
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨X, Finset.mem_range.mpr (by omega), ?_⟩
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨Y, Finset.mem_range.mpr (by omega), ?_⟩
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨Z, Finset.mem_range.mpr (by omega), ?_⟩
  simp [hval]

theorem to_slice {n : ℕ} {e B C : ℤ} (he : 0 ≤ e) (hC : 0 ≤ C) (hB : C ≤ 2*B)
    (hb : (B - 2*e)%6 = 1) (hc : (C - 5*e)%12 = 5)
    (hn : B^2 + C^2 + e^2 = 12*(n : ℤ)+2) :
    ∃ x y z : ℤ, 0 < y ∧ 0 < z ∧ 3*y + 2*z + 2*x - 1 = e ∧
      24*x^2 + (6*y-1)^2 + 3*(4*z-1)^2 = 24*(n : ℤ)+4 := by
  obtain ⟨q, hq⟩ := Int.modEq_iff_add_fac.mp (show 1 ≡ B-2*e [ZMOD 6] from hb.symm)
  obtain ⟨l, hl⟩ := Int.modEq_iff_add_fac.mp (show 5 ≡ C-5*e [ZMOD 12] from hc.symm)
  have eb : B = 2*e+1+6*q := by omega
  have ec : C = 5*e+5+12*l := by omega
  subst B C
  refine ⟨-e-1-q-2*l, e+1+2*l, q-l, by omega, by omega, by ring, ?_⟩
  linear_combination 2*hn

private theorem norm_input (c n t u v : ℕ) (h : 6*n+1 = c*(u^2 + v^2) + 2*t^2) :
    (c : ℤ) * (((u : ℤ)+v)^2 + |(u : ℤ)-v|^2) + (2*(t : ℤ))^2 = 12*(n : ℤ)+2 := by
  have h' : 6*(n : ℤ)+1 = (c : ℤ)*((u : ℤ)^2 + (v : ℤ)^2) + 2*(t : ℤ)^2 := by
    exact_mod_cast h
  rw [sq_abs]
  linear_combination -2*h'

private theorem use_orient (n : ℕ) (r s e : ℤ) (hs : 0 ≤ s) (hrs : s ≤ r) (he : 0 ≤ e)
    (he2 : e%2 = 0) (hn : 40885 * (r^2 + s^2) + e^2 = 12*(n : ℤ)+2) :
    ∃ x y z : ℤ, 0 < y ∧ 0 < z ∧ 3*y + 2*z + 2*x - 1 = e ∧
      24*x^2 + (6*y-1)^2 + 3*(4*z-1)^2 = 24*(n : ℤ)+4 := by
  obtain ⟨B, C, hBC, hC, hB, hb, hc⟩ := orient r s e hs hrs he2 (by rw [hn]; omega)
  exact to_slice he hC hB hb hc (by rw [hBC, hn])

/-- The counted polygonal indices can both be taken strictly positive.
The first sphere coordinate remains prescribed throughout the construction. -/
theorem slice (n t u v : ℕ) (h : 6*n+1 = 40885*(u^2 + v^2) + 2*t^2) :
    ∃ x y z : ℤ, 0 < y ∧ 0 < z ∧ 3*y + 2*z + 2*x - 1 = 2*(t : ℤ) ∧
      24*x^2 + (6*y-1)^2 + 3*(4*z-1)^2 = 24*(n : ℤ)+4 := by
  apply use_orient n ((u : ℤ)+v) |(u : ℤ)-v| (2*(t : ℤ)) (abs_nonneg _)
    (by rw [abs_le]; omega) (by omega) (by omega)
  exact norm_input 40885 n t u v h

/-- A sufficient ternary representation with no angular or congruence
restrictions on its three variables. -/
theorem positive (n t u v : ℕ) (h : 6*n+1 = 40885*(u^2 + v^2) + 2*t^2) : 0 < a n := by
  obtain ⟨x, y, z, hy, hz, _, hf⟩ := slice n t u v h
  exact of_quadrant hy.le hz.le hf

/-- The two-square condition can be tested just by valuations. -/
theorem positive_of_valuations (n t m : ℕ) (h : 6*n+1 = 40885*m + 2*t^2)
    (hm : ∀ p ∈ m.primeFactors, p % 4 = 3 → Even (padicValNat p m)) : 0 < a n := by
  obtain ⟨u, v, huv⟩ := Nat.eq_sq_add_sq_iff.mpr hm
  exact positive n t u v (by rw [h, huv])

/-- Elementary special case of infinitude of primes one modulo twelve.
A prime of the twelfth cyclotomic value admits a square root of -1 and a
nontrivial cube root of unity. -/
theorem prime12 (b : ℕ) (hb : 3 ≤ b) : ∃ p : ℕ, p.Prime ∧ b < p ∧ p % 12 = 1 := by
  let x := 2 * Nat.factorial b
  have hx : 2 ≤ x := by have := Nat.factorial_pos b; unfold x; omega
  have hx2 : 1 < x^2 := by nlinarith
  have hne : x^2*(x^2-1)+1 ≠ 1 := by
    have := Nat.mul_pos (show 0 < x^2 by omega) (show 0 < x^2-1 by omega)
    omega
  obtain ⟨p, hp, hdiv⟩ := Nat.exists_prime_and_dvd hne
  have hgt : b < p := by
    by_contra! hle
    have hpx : p ∣ x := dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos hle) 2
    have hpd := dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpx 2) (x^2-1)
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_trans (dvd_pow_self p two_ne_zero) hpd)).mp hdiv)
  have : Fact p.Prime := ⟨hp⟩
  have hf : (x : ZMod p)^2 * ((x : ZMod p)^2 - 1) + 1 = 0 := by
    have he := (CharP.cast_eq_zero_iff (ZMod p) p _).mpr hdiv
    push_cast [Nat.cast_sub hx2.le] at he
    exact he
  have h4 := ZMod.mod_four_ne_three_of_sq_eq_neg_one
    (show ((x : ZMod p)^3)^2 = -1 by linear_combination ((x : ZMod p)^2+1)*hf)
  let z : ZMod p := -(x : ZMod p)^2
  have ht : z^2 + z + 1 = 0 := by unfold z; linear_combination hf
  have hz0 : z ≠ 0 := by intro h; rw [h] at ht; simp at ht
  have hz1 : z ≠ 1 := by
    intro h
    rw [h] at ht
    have h3 : ((3 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination ht
    have := Nat.le_of_dvd (by decide : 0 < 3) ((CharP.cast_eq_zero_iff (ZMod p) p _).mp h3)
    omega
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have ho := orderOf_eq_prime (show z^3 = 1 by linear_combination (z-1)*ht) hz1
  have h3 := ZMod.orderOf_dvd_card_sub_one hz0
  rw [ho] at h3
  have h2 := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  exact ⟨p, hp, hgt, by omega⟩

/-- This family includes arbitrarily large indices in the squarefree tail. -/
theorem unbounded_tail (b : ℕ) :
    ∃ n p : ℕ, b < n ∧ 1000000 < n ∧ p.Prime ∧ p % 12 = 1 ∧
      6*n+1 = 40885*p ∧ Squarefree (6*n+1) ∧ 0 < a n := by
  obtain ⟨p, hp, hgt, hmod⟩ := prime12 (b+1000000) (by omega)
  let n := 40885*p/6
  have hn : 6*n+1 = 40885*p := by unfold n; omega
  have hcop : Nat.Coprime 40885 p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hdiv
    have := Nat.le_of_dvd (by decide : 0 < 40885) hdiv
    omega
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, v, huv⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  refine ⟨n, p, by omega, by omega, hp, hmod, hn, ?_, positive n 0 u v ?_⟩
  · rw [hn]
    exact (Nat.squarefree_mul hcop).mpr ⟨by decide +kernel, hp.squarefree⟩
  · rw [hn, huv]
    simp


/-- Nonzero quadratic residues modulo seven exclude multiples
of seven in the remainder left after removing six times a square. -/
theorem avoid_seven (m : ℕ) (hm : m%7 = 1 ∨ m%7 = 2 ∨ m%7 = 4) (z : ℤ) :
    ¬ (7 : ℤ) ∣ (m : ℤ) - 6*z^2 := by
  intro h
  have h1 : 6*z^2 ≡ (m : ℤ) [ZMOD 7] := Int.modEq_iff_dvd.mpr h
  have h2 := (((Int.mod_modEq z 7).pow 2).mul_left 6).eq.trans h1.eq
  have hz : z%7 = 0 ∨ z%7 = 1 ∨ z%7 = 2 ∨ z%7 = 3 ∨ z%7 = 4 ∨ z%7 = 5 ∨ z%7 = 6 := by omega
  rcases hz with hz | hz | hz | hz | hz | hz | hz <;>
    rw [hz] at h2 <;> norm_num at h2 <;> omega

private theorem choose_factor (p : ℕ) (hne : p%7 ≠ 0) :
    ∃ q : ℕ, (q = 1 ∨ q = 61) ∧
      ((40885*q*p)%7 = 1 ∨ (40885*q*p)%7 = 2 ∨ (40885*q*p)%7 = 4) := by
  by_cases h : p%7 = 1 ∨ p%7 = 2 ∨ p%7 = 4
  · refine ⟨61, .inr rfl, ?_⟩
    rw [Nat.mul_mod (40885 * 61) p 7]
    change 4*(p%7)%7 = 1 ∨ 4*(p%7)%7 = 2 ∨ 4*(p%7)%7 = 4
    omega
  · refine ⟨1, .inl rfl, ?_⟩
    rw [Nat.mul_mod (40885 * 1) p 7]
    have he : p%7 = 3 ∨ p%7 = 5 ∨ p%7 = 6 := by omega
    rcases he with he | he | he <;> rw [he] <;> decide

/-- The squarefree family avoids every test requiring 7 | 6n+1-6z²,
even when one may choose a different integer z for each n. -/
theorem separate_tail (b : ℕ) :
    ∃ n p q : ℕ, b < n ∧ 1000000 < n ∧ p.Prime ∧ p%12 = 1 ∧ (q = 1 ∨ q = 61) ∧
      6*n+1 = 40885*q*p ∧ Squarefree (6*n+1) ∧
      (∀ z : ℤ, ¬ (7 : ℤ) ∣ 6*(n : ℤ)+1-6*z^2) ∧ 0 < a n := by
  obtain ⟨p, hp, hgt, hmod⟩ := prime12 (b+3000000) (by omega)
  have hne : p%7 ≠ 0 := by
    intro h
    have := hp.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h)
    omega
  obtain ⟨q, hq, hm⟩ := choose_factor p hne
  let n := 40885*q*p/6
  have hn : 6*n+1 = 40885*q*p := by
    unfold n
    rcases hq with rfl | rfl <;> omega
  have hlo : 6*p ≤ 40885*q*p :=
    Nat.mul_le_mul_right p (by rcases hq with rfl | rfl <;> decide)
  have hcop : Nat.Coprime (40885*q) p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hle := Nat.le_of_dvd (show 0 < 40885*q by omega) hd
    omega
  have hsf : Squarefree (40885*q) := by rcases hq with rfl | rfl <;> decide +kernel
  refine ⟨n, p, q, by omega, by omega, hp, hmod, hq, hn, ?_, ?_, ?_⟩
  · rw [hn]
    exact (Nat.squarefree_mul hcop).mpr ⟨hsf, hp.squarefree⟩
  · intro z
    have h7 := avoid_seven (6*n+1) (by rw [hn]; exact hm) z
    push_cast at h7
    exact h7
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨u, v, huv⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
    obtain ⟨x, y, hxy⟩ : ∃ x y : ℕ, q = x^2 + y^2 := by
      rcases hq with rfl | rfl
      · exact ⟨1, 0, by decide⟩
      · exact ⟨5, 6, by decide⟩
    obtain ⟨U, V, hUV⟩ := Nat.sq_add_sq_mul hxy huv.symm
    exact positive n 0 U V (by rw [hn, ← hUV]; ring)

/-- A signed point on a slice gives a two-square decomposition of the remainder. -/
theorem project (n t q : ℕ) (h : 6*n+1 = q + 2*t^2) (x y z : ℤ)
    (hl : 3*y + 2*z + 2*x - 1 = 2*(t : ℤ))
    (hf : 24*x^2 + (6*y-1)^2 + 3*(4*z-1)^2 = 24*(n : ℤ)+4) :
    ∃ u v : ℕ, q = u^2 + v^2 := by
  have he : 6*y - 1 = 4*(t : ℤ)+1-4*z-4*x := by omega
  rw [he] at hf
  have hq : 6*(n : ℤ)+1 = q + 2*(t : ℤ)^2 := by exact_mod_cast h
  have hs : (q : ℤ) = (t-3*x)^2 + (4*z+x-t-1)^2 := by
    apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
    linear_combination -hf - 4*hq
  refine ⟨((t : ℤ)-3*x).natAbs, (4*z+x-t-1).natAbs, ?_⟩
  apply Int.ofNat_inj.mp
  simpa only [Nat.cast_add, Nat.cast_pow, Int.natCast_natAbs, sq_abs] using hs

private theorem remove_factor (m : ℕ) (hs : ∃ u v : ℕ, 40885*m = u^2 + v^2) :
    ∃ u v : ℕ, m = u^2 + v^2 := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hp h4
  obtain ⟨hprime, hd, hm⟩ := Nat.mem_primeFactors.mp hp
  have : Fact p.Prime := ⟨hprime⟩
  have hno : ¬ p ∣ 40885 := by
    intro hd'
    have hmem : p ∈ Nat.primeFactors 40885 :=
      Nat.mem_primeFactors.mpr ⟨hprime, hd', by decide⟩
    have hsq := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime
      (show 40885 = 201^2 + 22^2 by decide) (by decide)
    exact Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one hmem hsq h4
  have hmem : p ∈ (40885*m).primeFactors := Nat.mem_primeFactors.mpr
    ⟨hprime, dvd_mul_of_dvd_right hd _, mul_ne_zero (by decide) hm⟩
  have hv := Nat.eq_sq_add_sq_iff.mp hs p hmem h4
  rw [padicValNat.mul (by decide : (40885 : ℕ) ≠ 0) hm,
    padicValNat.eq_zero_of_not_dvd hno, zero_add] at hv
  exact hv

/-- On a fixed slice the norm test is both necessary and sufficient.
A point can be chosen with both polygonal indices positive. -/
theorem slice_iff (n t m : ℕ) (h : 6*n+1 = 40885*m + 2*t^2) :
    (∃ u v : ℕ, m = u^2 + v^2) ↔
      ∃ x y z : ℤ, 0 < y ∧ 0 < z ∧ 3*y + 2*z + 2*x - 1 = 2*(t : ℤ) ∧
        24*x^2 + (6*y-1)^2 + 3*(4*z-1)^2 = 24*(n : ℤ)+4 := by
  constructor
  · rintro ⟨u, v, huv⟩
    exact slice n t u v (by rw [h, huv])
  · rintro ⟨x, y, z, _, _, hl, hf⟩
    exact remove_factor m (project n t _ h x y z hl hf)

/-- Allowing signed pentagonal and hexagonal indices gives the same set of slices. -/
theorem signed_slice_iff (n t m : ℕ) (h : 6*n+1 = 40885*m + 2*t^2) :
    (∃ u v : ℕ, m = u^2 + v^2) ↔
      ∃ x y z : ℤ, 3*y + 2*z + 2*x - 1 = 2*(t : ℤ) ∧
        24*x^2 + (6*y-1)^2 + 3*(4*z-1)^2 = 24*(n : ℤ)+4 := by
  constructor
  · intro hm
    obtain ⟨x, y, z, _, _, hl, hf⟩ := (slice_iff n t m h).mp hm
    exact ⟨x, y, z, hl, hf⟩
  · rintro ⟨x, y, z, hl, hf⟩
    exact remove_factor m (project n t _ h x y z hl hf)

private theorem anisotropic_seventeen : ∀ x y : ZMod 17,
    (x^2 + 6*y^2 = 0 ∨ 13*x^2 + 6*y^2 = 0 ∨ 19*x^2 + 6*y^2 = 0) →
      x = 0 ∧ y = 0 := by decide +kernel

private theorem block_seventeen (m : ℕ) (hd : 17 ∣ m) (hs : Squarefree m)
    (k x y : ℤ) (hk : k = 1 ∨ k = 13 ∨ k = 19)
    (he : (m : ℤ) = k*x^2 + 6*y^2) : False := by
  have h : ((m : ℤ) : ZMod 17) = 0 := by
    push_cast
    exact (CharP.cast_eq_zero_iff (ZMod 17) 17 m).mpr hd
  rw [he] at h
  push_cast at h
  obtain ⟨hx, hy⟩ := anisotropic_seventeen x y (by
    rcases hk with rfl | rfl | rfl
    · exact .inl (by simpa only [Int.cast_one, one_mul] using h)
    · exact .inr (.inl (by push_cast at h; exact h))
    · exact .inr (.inr (by push_cast at h; exact h)))
  have hx' := (ZMod.intCast_zmod_eq_zero_iff_dvd x 17).mp hx
  have hy' := (ZMod.intCast_zmod_eq_zero_iff_dvd y 17).mp hy
  norm_num at hx' hy'
  obtain ⟨a, rfl⟩ := hx'
  obtain ⟨b, rfl⟩ := hy'
  have hm : (17 : ℤ)*17 ∣ (m : ℤ) := ⟨k*a^2+6*b^2, by rw [he]; ring⟩
  have hu : IsUnit (17 : ℕ) := hs 17 (by exact_mod_cast hm)
  exact (show Nat.Prime 17 by decide).not_isUnit hu

/-- Simultaneous exclusion of the five specific coefficients in the K family
of iLvoznyi, Zenodo 24763614, version 1.0.0. -/
theorem avoid_five_forms (m : ℕ) (hd : 17 ∣ m) (hs : Squarefree m)
    (h7 : ∀ z : ℤ, ¬ (7 : ℤ) ∣ (m : ℤ)-6*z^2)
    (k x y : ℤ) (hk : k = 1 ∨ k = 7 ∨ k = 13 ∨ k = 19 ∨ k = 91) :
    (m : ℤ) ≠ k*x^2 + 6*y^2 := by
  intro he
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact block_seventeen m hd hs 1 x y (.inl rfl) he
  · exact h7 y ⟨x^2, by rw [he]; ring⟩
  · exact block_seventeen m hd hs 13 x y (.inr (.inl rfl)) he
  · exact block_seventeen m hd hs 19 x y (.inr (.inr rfl)) he
  · exact h7 y ⟨13*x^2, by rw [he]; ring⟩

/-- Arbitrarily large squarefree examples evade all five forms and every
criterion requiring divisibility by seven after removing six times a square. -/
theorem separate_five (b : ℕ) :
    ∃ n : ℕ, b < n ∧ 1000000 < n ∧ Squarefree (6*n+1) ∧
      (∀ z : ℤ, ¬ (7 : ℤ) ∣ 6*(n : ℤ)+1-6*z^2) ∧
      (∀ k x y : ℤ, (k = 1 ∨ k = 7 ∨ k = 13 ∨ k = 19 ∨ k = 91) →
        6*(n : ℤ)+1 ≠ k*x^2 + 6*y^2) ∧ 0 < a n := by
  obtain ⟨n, p, q, hb, ht, _, _, _, hn, hs, h7, ha⟩ := separate_tail b
  refine ⟨n, hb, ht, hs, h7, ?_, ha⟩
  have hd : 17 ∣ 6*n+1 := by
    rw [hn]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 17 ∣ 40885) _) _
  have hr := avoid_five_forms (6*n+1) hd hs (by push_cast; exact h7)
  push_cast at hr
  exact hr

end PlanarTransfer
