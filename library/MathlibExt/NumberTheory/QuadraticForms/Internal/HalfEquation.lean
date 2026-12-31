/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.HalfResidual
public import MathlibExt.NumberTheory.QuadraticForms.Internal.LocalSlope
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Local points for the halved equation

Away from two we may divide the translated coordinates by two. At two we use
nonsingular solutions modulo two in the original polynomial of the auxiliary form.
Only the three pairings and the constant coefficient modulo two enter that test.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Dyadic

local notation "Vec" => Fin 3 → ℤ
local notation "Gram" => Matrix (Fin 3) (Fin 3) ℤ

variable {A C : Extension} {m : ℕ} {w q : ℤ} {p : Vec}

theorem Half.shift (h : Half A m w C p) :
    (2 : ℤ) • C.shift 1 = A.shift w - A.T.det • p := by
  rw [Extension.shift, Extension.shift, one_smul, h.1, ← mulVec_smul, h.2.1,
    mulVec_sub, mulVec_smul, adjugate_mulVec_mulVec]

theorem Half.residual (h : Half A m w C p) (hs : A.T.IsSymm) :
    4 * C.residual 0 1 = A.residual m w := by
  have he : 4 * (C.b ⬝ᵥ A.T.adjugate *ᵥ C.b) =
      w^2 * (A.b ⬝ᵥ A.T.adjugate *ᵥ A.b) -
        2 * w * A.T.det * (A.b ⬝ᵥ p) + A.T.det * (p ⬝ᵥ A.T *ᵥ p) := by
    calc
      _ = ((2 : ℤ) • C.b) ⬝ᵥ A.T.adjugate *ᵥ ((2 : ℤ) • C.b) := by
        rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        ring
      _ = _ := by
        rw [h.2.1, mulVec_sub, mulVec_smul, adjugate_mulVec_mulVec, sub_dotProduct,
          dotProduct_sub, dotProduct_sub]
        have hz : (A.T *ᵥ p) ⬝ᵥ A.T.adjugate *ᵥ A.b = A.T.det * (A.b ⬝ᵥ p) := by
          rw [dotProduct_comm, hs.dotProduct_mulVec_comm, mulVec_adjugate_mulVec, dotProduct_smul,
            smul_eq_mul, dotProduct_comm]
        simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hz, dotProduct_comm (A.T *ᵥ p) p]
        ring
  have ht := h.2.2
  simp only [Extension.value, mulVec_neg, neg_dotProduct, dotProduct_neg] at ht
  simp only [Extension.residual, Extension.discriminant, h.1, Nat.cast_zero]
  linear_combination A.T.det * ht - he

private theorem cast_vec {R : Type*} [CommRing R] (T : Gram) (x : Vec) :
    (fun i => ((T *ᵥ x) i : R)) = (T.map fun a => (a : R)) *ᵥ (fun i => (x i : R)) := by
  exact funext (RingHom.map_mulVec (Int.castRingHom R) T x)

private theorem cast_dot {R : Type*} [CommRing R] (x y : Vec) :
    ((x ⬝ᵥ y : ℤ) : R) = (fun i => (x i : R)) ⬝ᵥ (fun i => (y i : R)) := by
  exact RingHom.map_dotProduct (Int.castRingHom R) x y

private theorem change_value {R : Type*} [CommRing R] (h : Half A m w C p) (hs : A.T.IsSymm)
    (z : Fin 3 → R) :
    let x := (2 : R) • z - fun i => (p i : R)
    x ⬝ᵥ (A.T.map fun a => (a : R)) *ᵥ x + 2 * (w : R) * ((fun i => (A.b i : R)) ⬝ᵥ x) +
      2 * (A.t : R) * (w : R)^2 - 2 * (m : R) =
        4 * (z ⬝ᵥ (C.T.map fun a => (a : R)) *ᵥ z + 2 * ((fun i => (C.b i : R)) ⬝ᵥ z) +
          2 * (C.t : R)) := by
  let T := A.T.map fun a => (a : R)
  let P := fun i => (p i : R)
  have hs' : T.IsSymm := hs.map fun a => (a : R)
  have hb : (2 : R) • (fun i => (C.b i : R)) =
      (w : R) • (fun i => (A.b i : R)) - T *ᵥ P := by
    rw [← show (fun i => ((A.T *ᵥ p) i : R)) = T *ᵥ P from cast_vec A.T p]
    ext i
    have he := congrArg (fun t : ℤ => (t : R)) (congrFun h.2.1 i)
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_ofNat,
      Int.cast_sub] using he
  have hb' := congrArg (fun x : Fin 3 → R => x ⬝ᵥ z) hb
  have ht := congrArg (fun t : ℤ => (t : R)) h.2.2
  simp only [Extension.value, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg,
    Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_sub, Int.cast_neg, Int.cast_pow,
    Int.cast_natCast, cast_dot, cast_vec] at ht
  dsimp only [P,T] at hb' hs'
  simp only [h.1, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, dotProduct_comm (_ *ᵥ _) z,
    hs'.dotProduct_mulVec_comm (x := z) (y := fun i => (p i : R))] at hb' ⊢
  linear_combination -ht - 4 * hb'

theorem Half.odd_local (h : Half A m w C p) (hs : A.T.IsSymm)
    (l : ℕ) [Fact l.Prime] (ho : l ≠ 2) (hx : A.solubleAt l m w) : C.solubleAt l 0 1 := by
  obtain ⟨x,hx⟩ := hx
  have hu : IsUnit (2 : ℤ_[l]) := by
    have hcop : l.Coprime 2 := Nat.coprime_two_right.mpr ((Fact.out : l.Prime).odd_of_ne_two ho)
    exact PadicInt.isUnit_iff.mpr (by
      simpa only [Nat.cast_ofNat] using (PadicInt.norm_natCast_eq_one_iff (p := l)).mpr hcop)
  obtain ⟨z,hz⟩ : ∃ z : Fin 3 → ℤ_[l], (2 : ℤ_[l]) • z = x + fun i => (p i : ℤ_[l]) := by
    refine ⟨(↑hu.unit⁻¹ : ℤ_[l]) • (x + fun i => (p i : ℤ_[l])), ?_⟩
    rw [smul_smul, hu.mul_val_inv, one_smul]
  have H := change_value h hs z
  dsimp only at H
  rw [hz, add_sub_cancel_right, hx, sub_self] at H
  refine ⟨z, ?_⟩
  simpa using (mul_eq_zero.mp H.symm).resolve_left (by norm_num : (4 : ℤ_[l]) ≠ 0)

end NumberTheory.QuadraticForms.Internal.Dyadic
