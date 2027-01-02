/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.NeighbourMoves
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Incident moves from a binary quadratic

At a prime `p`, label moves by the projective line. A single identity of Gram matrices
makes their incidence condition a binary quadratic with discriminant equal to the signed
residual times a fixed nonzero square. It suffices to certify one implication from a root
to a legal move; no count of all projective lines of the ternary quadric is needed.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Neighbour

/- A homogeneous binary quadratic evaluated at infinity or in the affine chart. -/
def binary {K : Type*} [Field K] (a b c : K) : Option K → K
  | none => a
  | some t => a * t ^ 2 + b * t + c

/- There is a projective root for a square discriminant, and two if its square root is nonzero. -/
private theorem binary_roots {K : Type*} [Field K] {a b c s : K} (h2 : (2 : K) ≠ 0)
    (hs : b ^ 2 - 4 * a * c = s ^ 2) :
    ∃ u, binary a b c u = 0 ∧ (s ≠ 0 → ∃ v, binary a b c v = 0 ∧ u ≠ v) := by
  by_cases ha : a = 0
  · subst a
    refine ⟨none, rfl, fun hn => ?_⟩
    have hb : b ≠ 0 := by
      intro h
      apply pow_ne_zero 2 hn
      rw [← hs, h]; ring
    refine ⟨some (-c / b), ?_, by simp⟩
    rw [binary, zero_mul, zero_add, mul_div_cancel₀ _ hb, neg_add_cancel]
  · have : NeZero (2 : K) := ⟨h2⟩
    have root (t : K) (ht : t = (-b + s) / (2 * a) ∨ t = (-b - s) / (2 * a)) :
        binary a b c (some t) = 0 := by
      rw [binary, sq]
      exact (quadratic_eq_zero_iff ha (hs.trans (sq s)) t).mpr ht
    refine ⟨some _, root _ (.inl rfl), fun hn => ⟨some _, root _ (.inr rfl), fun he => ?_⟩⟩
    have h := (div_left_inj₀ (mul_ne_zero h2 ha)).mp (Option.some.inj he)
    exact (mul_ne_zero h2 hn) (by linear_combination h)

/- Three row vectors, giving a linear family of binary quadratics. -/
structure Chart where
  /- Leading coefficients. -/
  a : Fin 3 → ℤ
  /- Middle coefficients. -/
  b : Fin 3 → ℤ
  /- Constant coefficients. -/
  c : Fin 3 → ℤ

namespace Chart

local notation "Gram3" => Matrix (Fin 3) (Fin 3) ℤ
local notation "Vec3" => Fin 3 → ℤ

/- The matrix identity making the discriminant a prescribed multiple of the norm. -/
def identity (C : Chart) (B : Gram3) (d p : ℤ) : Prop :=
  ∀ i j, p ∣ C.b i * C.b j - 2 * (C.a i * C.c j + C.c i * C.a j) + d * B i j

private theorem discr {C : Chart} {B : Gram3} {d p : ℤ} (h : C.identity B d p) (y : Vec3) :
    p ∣ (C.b ⬝ᵥ y) ^ 2 - 4 * (C.a ⬝ᵥ y) * (C.c ⬝ᵥ y) + d * (y ⬝ᵥ B *ᵥ y) := by
  have hh : p ∣ ∑ i, ∑ j, (C.b i * C.b j - 2 * (C.a i * C.c j + C.c i * C.a j) +
      d * B i j) * y i * y j := by
    exact Finset.dvd_sum fun i _ => Finset.dvd_sum fun j _ =>
      ((h i j).mul_right (y i)).mul_right (y j)
  convert hh using 1
  simp only [dotProduct, mulVec, Fin.sum_univ_three]
  ring

/- The row at the point of the projective line labelled by `t`. -/
def line (C : Chart) {p : ℕ} (t : Option (ZMod p)) : Vec3 :=
  match t with
  | none => C.a
  | some u => fun i => C.a i * (u.val : ℤ) ^ 2 + C.b i * (u.val : ℤ) + C.c i

/- Divisibility by a prime is the binary root condition in its residue field. -/
private theorem line_root (C : Chart) {p : ℕ} [Fact p.Prime] (t : Option (ZMod p)) (y : Vec3) :
    (p : ℤ) ∣ C.line t ⬝ᵥ y ↔
      binary ((C.a ⬝ᵥ y : ℤ) : ZMod p) ((C.b ⬝ᵥ y : ℤ) : ZMod p)
        ((C.c ⬝ᵥ y : ℤ) : ZMod p) t = 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  cases t with
  | none => rfl
  | some u =>
    have he : C.line (some u) ⬝ᵥ y =
        (C.a ⬝ᵥ y) * (u.val : ℤ) ^ 2 + (C.b ⬝ᵥ y) * u.val + C.c ⬝ᵥ y := by
      simp only [line, dotProduct, Fin.sum_univ_three]
      ring
    rw [he, binary]
    push_cast
    rw [ZMod.natCast_zmod_val]

/- For an odd prime not dividing `d` and a verified chart, a square `g` modulo that prime
gives a label annihilating the vector of norm `-d*g` modulo the prime, and a nonzero square
gives two distinct labels. -/
theorem incident {C : Chart} {B : Gram3} {d g : ℤ} {p : ℕ} [Fact p.Prime]
    (h : C.identity B d p) (hodd : p ≠ 2) (hd : ¬ (p : ℤ) ∣ d)
    (hs : ∃ r : ℤ, (p : ℤ) ∣ g - r ^ 2) {y : Vec3} (hy : y ⬝ᵥ B *ᵥ y = -d * g) :
    ∃ t : Option (ZMod p), (p : ℤ) ∣ C.line t ⬝ᵥ y ∧
      (¬ (p : ℤ) ∣ g → ∃ u : Option (ZMod p), (p : ℤ) ∣ C.line u ⬝ᵥ y ∧ t ≠ u) := by
  obtain ⟨r, hr⟩ := hs
  have h1 := discr h y
  rw [hy] at h1
  have hz : (p : ℤ) ∣ (C.b ⬝ᵥ y) ^ 2 - 4 * (C.a ⬝ᵥ y) * (C.c ⬝ᵥ y) - (d * r) ^ 2 := by
    convert dvd_add h1 (hr.mul_left (d ^ 2)) using 1
    ring
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hz
  push_cast at he
  have htwo : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ringChar.eq (ZMod p) p]; exact hodd)
  obtain ⟨t, ht, hmore⟩ := binary_roots htwo (sub_eq_zero.mp he)
  refine ⟨t, (C.line_root t y).mpr ht, fun hn => ?_⟩
  have hr0 : (r : ZMod p) ≠ 0 := by
    intro h0
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hr
    rw [Int.cast_sub, Int.cast_pow, h0, zero_pow (by decide : 2 ≠ 0), sub_zero] at hh
    exact hn ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh)
  have hd0 : (d : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hd
  obtain ⟨u, hu, htu⟩ := hmore (mul_ne_zero hd0 hr0)
  exact ⟨u, (C.line_root u y).mpr hu, htu⟩

end Chart

end NumberTheory.QuadraticForms.Internal.Neighbour
