/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.PrimeBlock
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Changing the parameter of an incident line

Fix a move and a prime other than the moving prime. A fractional linear substitution that
passes the check at this prime sends every incident label at the source to an incident
label at the destination. The check asks that the substitution is nonsingular modulo the
prime, and compares the three coefficients of a binary quadratic, each a three-component
row. We neither need nor prove that all incident labels at the destination arise this way.
At two, `NeighbourChannels` checks the three labels one by one instead.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Neighbour

local notation "Vec3" => Fin 3 → ℤ
local notation "Gram3" => Matrix (Fin 3) (Fin 3) ℤ

/- A fractional linear substitution, including the scalar in the quadratic identity. -/
structure Substitution where
  /- Top left entry. -/
  a : ℕ
  /- Top right entry. -/
  b : ℕ
  /- Bottom left entry. -/
  c : ℕ
  /- Bottom right entry. -/
  d : ℕ
  /- Proportionality constant. -/
  scale : ℕ

namespace Substitution

/- First homogeneous coordinate, at infinity and at affine points. -/
def x : ℕ → ℕ
  | 0 => 1
  | t + 1 => t

/- Second homogeneous coordinate. -/
def y : ℕ → ℕ
  | 0 => 0
  | _ + 1 => 1

/- Normalise a nonzero pair using the inverse of its second coordinate when possible. -/
def normal (q u v : ℕ) : ℕ := if v % q = 0 then 0 else (u * v ^ (q - 2)) % q + 1

/- The image of a projective index. -/
def image (f : Substitution) (q t : ℕ) : ℕ :=
  normal q (f.a * x t + f.b * y t) (f.c * x t + f.d * y t)

/- The image is always a legal projective index. -/
theorem image_le (f : Substitution) {q : ℕ} (hq : 0 < q) (t : ℕ) : f.image q t ≤ q := by
  unfold image normal
  split
  · exact Nat.zero_le _
  · exact Nat.mod_lt _ hq

private theorem normal_form {q : ℕ} [Fact q.Prime] (u v : ℕ)
    (hn : (u : ZMod q) = 0 → (v : ZMod q) ≠ 0) :
    ∃ s : ZMod q, s ≠ 0 ∧ (u : ZMod q) = s * x (normal q u v) ∧
      (v : ZMod q) = s * y (normal q u v) := by
  unfold normal
  split
  next h =>
    have hv := (ZMod.natCast_eq_zero_iff v q).mpr (Nat.dvd_of_mod_eq_zero h)
    exact ⟨u, fun hu => hn hu hv, by simp [x], by simp [y, hv]⟩
  next h =>
    have hv : (v : ZMod q) ≠ 0 := fun hz => h (Nat.mod_eq_zero_of_dvd
      ((ZMod.natCast_eq_zero_iff _ _).mp hz))
    have hq := (Fact.out : q.Prime).two_le
    have hpow : (v : ZMod q) ^ (q - 2) * v = 1 := by
      rw [← pow_succ, show q - 2 + 1 = q - 1 by omega, ZMod.pow_card_sub_one_eq_one hv]
    refine ⟨v, hv, ?_, by simp [y]⟩
    rw [x, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow]
    calc
      _ = (u : ZMod q) * ((v : ZMod q) ^ (q - 2) * v) := by rw [hpow, mul_one]
      _ = _ := by ring

private theorem scaled (f : Substitution) {q : ℕ} [Fact q.Prime]
    (hdet : ¬ (q : ℤ) ∣ (f.a : ℤ) * f.d - (f.b : ℤ) * f.c) (t : ℕ) :
    ∃ s : ZMod q, s ≠ 0 ∧
      (f.a : ZMod q) * x t + (f.b : ZMod q) * y t = s * x (f.image q t) ∧
      (f.c : ZMod q) * x t + (f.d : ZMod q) * y t = s * y (f.image q t) := by
  have hne := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hdet
  push_cast at hne
  unfold image
  have hn : ((f.a * x t + f.b * y t : ℕ) : ZMod q) = 0 →
      ((f.c * x t + f.d * y t : ℕ) : ZMod q) ≠ 0 := by
    push_cast
    intro hu hv
    apply hne
    cases t with
    | zero =>
      simp only [x, y, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, add_zero] at hu hv
      rw [hu, hv]; ring
    | succ t =>
      simp only [x, y, Nat.cast_one, mul_one] at hu hv
      linear_combination (f.a : ZMod q) * hv - (f.c : ZMod q) * hu
  simpa only [Nat.cast_add, Nat.cast_mul] using normal_form _ _ hn

/- Evaluate a homogeneous quadratic with coefficients obtained by pairing with a vector. -/
def eval (C : Chart) (u v : ℤ) (z : Vec3) : ℤ :=
  u ^ 2 * (C.a ⬝ᵥ z) + u * v * (C.b ⬝ᵥ z) + v ^ 2 * (C.c ⬝ᵥ z)

/- The homogeneous description agrees with the covector in the encoded chart. -/
theorem eval_eq (b : Block) (t : ℕ) (z : Vec3) :
    eval b.chart (x t) (y t) z = b.covector t ⬝ᵥ z := by
  cases t <;> simp [eval, x, y, Block.covector, dotProduct, Fin.sum_univ_three]
  ring

private theorem of_scaled (f : Substitution) {q : ℕ} [Fact q.Prime]
    (hdet : ¬ (q : ℤ) ∣ (f.a : ℤ) * f.d - (f.b : ℤ) * f.c) (t : ℕ) (b : Block) (z : Vec3)
    (h : (q : ℤ) ∣ eval b.chart ((f.a : ℤ) * x t + (f.b : ℤ) * y t)
      ((f.c : ℤ) * x t + (f.d : ℤ) * y t) z) : (q : ℤ) ∣ b.covector (f.image q t) ⬝ᵥ z := by
  rw [← eval_eq, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  obtain ⟨s, hs, hu, hv⟩ := f.scaled hdet t
  unfold eval at h ⊢
  push_cast at h ⊢
  rw [hu, hv] at h
  apply (mul_eq_zero.mp (show s ^ 2 * _ = 0 from ?_)).resolve_left (pow_ne_zero 2 hs)
  linear_combination h

/- A component of a row multiplied on the right by a numerator matrix. -/
def post (v : Vec3) (P : Gram3) (j : Fin 3) : ℤ :=
  v 0 * P 0 j + v 1 * P 1 j + v 2 * P 2 j

/- The three components form the product of the row with the matrix. -/
theorem post_eq (v : Vec3) (P : Gram3) : post v P = v ᵥ* P := by
  ext j
  simp only [post, vecMul, dotProduct, Fin.sum_univ_three]

/- The three coefficient congruences at a fixed component. -/
def coeff (f : Substitution) (q : ℤ) (C C' : Chart) (P : Gram3) (j : Fin 3) : Bool :=
  let a : ℤ := f.a
  let b : ℤ := f.b
  let c : ℤ := f.c
  let d : ℤ := f.d
  let u := post C'.a P j
  let v := post C'.b P j
  let w := post C'.c P j
  decide (q ∣ a*a*u + a*c*v + c*c*w - f.scale * C.a j) &&
  decide (q ∣ 2*a*b*u + (a*d+b*c)*v + 2*c*d*w - f.scale * C.b j) &&
  decide (q ∣ b*b*u + b*d*v + d*d*w - f.scale * C.c j)

/- Check a nonsingular substitution and all nine scalar identities. -/
def check (f : Substitution) (q : ℕ) (C C' : Chart) (P : Gram3) : Bool :=
  decide (¬ (q : ℤ) ∣ (f.a : ℤ) * f.d - (f.b : ℤ) * f.c) &&
    Receiver.every (f.coeff q C C' P)

private theorem combine {f : Substitution} {q : ℕ} {C C' : Chart} {P : Gram3}
    (h : f.check q C C' P = true) (z : Vec3) (u v : ℤ) :
    (q : ℤ) ∣ eval C' ((f.a : ℤ) * u + f.b * v) ((f.c : ℤ) * u + f.d * v) (P *ᵥ z) -
      f.scale * eval C u v z := by
  simp only [check, coeff, Receiver.every_iff, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold eval
  rw [dotProduct_mulVec, dotProduct_mulVec, dotProduct_mulVec, ← post_eq, ← post_eq, ← post_eq]
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  obtain ⟨⟨ha,hb⟩,hc⟩ := h.2 i
  convert dvd_add (dvd_add (ha.mul_right (z i * u^2)) (hb.mul_right (z i * u*v)))
    (hc.mul_right (z i * v^2)) using 1
  ring

/- An incident root at a coprime prime remains incident at its new projective index. -/
theorem transfer {f : Substitution} {q : ℕ} [Fact q.Prime] {b b' : Block} {P : Gram3}
    (h : f.check q b.chart b'.chart P = true) {p : ℤ} (hp : IsCoprime (q : ℤ) p)
    {z w : Vec3} (he : P *ᵥ z = p • w) {t : ℕ} (ht : (q : ℤ) ∣ b.covector t ⬝ᵥ z) :
    (q : ℤ) ∣ b'.covector (f.image q t) ⬝ᵥ w := by
  have h' := h
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h'
  apply of_scaled f h'.1 t b' w
  have hd := combine h z (x t) (y t)
  rw [eval_eq b, he] at hd
  have hh := dvd_add hd (ht.mul_left (f.scale : ℤ))
  rw [sub_add_cancel] at hh
  apply hp.dvd_of_dvd_mul_left
  convert hh using 1
  simp only [eval, dotProduct_smul, smul_eq_mul]
  ring

end Substitution

end NumberTheory.QuadraticForms.Internal.Neighbour
