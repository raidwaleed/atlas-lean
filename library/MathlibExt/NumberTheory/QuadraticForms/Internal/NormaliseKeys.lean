/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.CanonicalExtension
public import MathlibExt.NumberTheory.QuadraticForms.Internal.ReceiverCertificate
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite test for normalising a fourth vector

Positivity bounds all three pairings. Replacing the fourth vector by its negative
lets us take the first pairing nonnegative. A certificate on this half-box suffices
provided it supplies a canonical row of the right determinant and signed shift.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal

local notation "Gram3" => Matrix (Fin 3) (Fin 3) ℤ
local notation "Vec3" => Fin 3 → ℤ

structure Keys where
  stage : Stage
  radius : Vec3
  count : ℕ
  rows : ℕ

namespace Keys

/- Decode the three signed pairings and the norm of the canonical fourth vector. -/
def row (K : Keys) (i : ℕ) : Extension :=
  let n := K.rows >>> (12 * i)
  ⟨K.stage.T, ![((n % 2 : ℕ) : ℤ), (((n >>> 1) % 4 : ℕ) : ℤ),
    (((n >>> 3) % 16 : ℕ) : ℤ) - 5], (((n >>> 7) % 32 : ℕ) : ℤ)⟩

def adj (A : Gram3) : Gram3 :=
  !![A 1 1 * A 2 2 - A 1 2 * A 2 1, -(A 0 1 * A 2 2) + A 0 2 * A 2 1,
      A 0 1 * A 1 2 - A 0 2 * A 1 1;
    -(A 1 0 * A 2 2) + A 1 2 * A 2 0, A 0 0 * A 2 2 - A 0 2 * A 2 0,
      -(A 0 0 * A 1 2) + A 0 2 * A 1 0;
    A 1 0 * A 2 1 - A 1 1 * A 2 0, -(A 0 0 * A 2 1) + A 0 1 * A 2 0,
      A 0 0 * A 1 1 - A 0 1 * A 1 0]

theorem adj_eq (A : Gram3) : adj A = A.adjugate := by
  exact (Matrix.adjugate_fin_three A).symm

def shift (T : Gram3) (b : Vec3) : Vec3 := Receiver.row (adj T) b

def box (K : Keys) (test : ℕ → ℕ → ℕ → Bool) : Bool :=
  (Receiver.every fun i => decide (0 ≤ K.radius i ∧
    2 * (K.stage.test : ℤ) * K.stage.T i i < (K.radius i + 1) ^ 2)) &&
  (List.range (K.radius 0).toNat.succ).all fun i =>
    (List.range (2 * (K.radius 1).toNat + 1)).all fun j =>
      (List.range (2 * (K.radius 2).toNat + 1)).all (test i j)

private theorem pairing_bounds {A : Extension} (ht : A.T.PosDef) (hd : 0 < A.discriminant)
    (i : Fin 3) : A.b i ^ 2 ≤ 2 * A.t * A.T i i := by
  let u := A.T.adjugate *ᵥ A.b
  have he : A.T *ᵥ u = A.T.det • A.b := mulVec_adjugate_mulVec _ _
  have hc := ht.star_dotProduct_mulVec_mul_le (Pi.single i 1) u
  simp only [star_trivial, he, dotProduct_smul] at hc
  have hbound : A.T.det * A.b i * (A.T.det * A.b i) ≤
      A.T i i * (A.T.det * (u ⬝ᵥ A.b)) := by simpa using hc
  have hne : 0 < A.T.det := ht.det_pos
  have hp : 0 < A.T i i := ht.diag_pos
  have hval : A.b ⬝ᵥ u < 2 * A.t * A.T.det := sub_pos.mp hd
  have hmul := mul_le_mul_of_nonneg_left hval.le (mul_pos hp hne).le
  apply le_of_mul_le_mul_left _ (pow_pos hne 2)
  rw [dotProduct_comm A.b] at hmul
  linarith only [hbound, hmul]

theorem in_box {K : Keys} {test : ℕ → ℕ → ℕ → Bool} (hc : K.box test = true)
    (b : Vec3) (h0 : 0 ≤ b 0) (hb : ∀ i, b i ^ 2 ≤ 2 * (K.stage.test : ℤ) * K.stage.T i i) :
    ∃ i j k, test i j k = true ∧ ![(i : ℤ), (j : ℤ) - K.radius 1, (k : ℤ) - K.radius 2] = b := by
  rw [box, Bool.and_eq_true] at hc
  have hbound (i : Fin 3) : -K.radius i ≤ b i ∧ b i ≤ K.radius i := by
    have h := of_decide_eq_true ((Receiver.every_iff _).mp hc.1 i)
    constructor <;> nlinarith [hb i, h.1, h.2]
  have hx := hbound 0
  have hy := hbound 1
  have hz := hbound 2
  have hi : (b 0).toNat ∈ List.range (K.radius 0).toNat.succ := by rw [List.mem_range]; omega
  have hj : (b 1 + K.radius 1).toNat ∈ List.range (2 * (K.radius 1).toNat + 1) := by
    rw [List.mem_range]; omega
  have hk : (b 2 + K.radius 2).toNat ∈ List.range (2 * (K.radius 2).toNat + 1) := by
    rw [List.mem_range]; omega
  refine ⟨_, _, _, List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp hc.2 _ hi) _ hj) _ hk, ?_⟩
  ext i
  fin_cases i <;> simp <;> omega

def Valid (K : Keys) : Prop := ∀ b : Vec3, 0 ≤ b 0 →
  (∀ i, b i ^ 2 ≤ 2 * (K.stage.test : ℤ) * K.stage.T i i) → K.stage.T.PosDef →
  0 < (Extension.mk K.stage.T b K.stage.test).discriminant →
  ∃ i < K.count, (Extension.mk K.stage.T b K.stage.test).sameKey (K.row i)

theorem normalise {K : Keys} (hc : K.Valid) {A : Extension}
    (ha : K.stage.admits A) (ht : A.T.PosDef) : ∃ i < K.count, A.sameKey (K.row i) := by
  obtain ⟨T,b,t⟩ := A
  obtain ⟨hT, ht', hd⟩ := ha
  change T = _ at hT
  change t = _ at ht'
  subst T t
  have hb := pairing_bounds ht hd
  rcases le_total 0 (b 0) with h | h
  · exact hc b h hb ht hd
  have hn : ∀ i, (-b) i ^ 2 ≤ 2 * (K.stage.test : ℤ) * K.stage.T i i := by
    intro i; simpa using hb i
  have hd' : (Extension.mk K.stage.T (-b) K.stage.test).discriminant =
      (Extension.mk K.stage.T b K.stage.test).discriminant := by
    simp only [Extension.discriminant, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  obtain ⟨i, hi, hT, hD, e, he, hshift⟩ := hc (-b) (by simpa using h) hn ht (hd' ▸ hd)
  refine ⟨i, hi, hT, hD.trans hd', -e, by rwa [neg_sq], ?_⟩
  intro j
  specialize hshift j
  simp only [Extension.shift, one_smul, mulVec_neg, Pi.neg_apply] at hshift ⊢
  convert (dvd_neg.mpr hshift) using 1
  ring

end Keys

end NumberTheory.QuadraticForms.Internal
