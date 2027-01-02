/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.MarkedTernary
import MathlibExt.NumberTheory.QuadraticForms.TernaryGenus.Neighbor
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# An integral ternary lattice containing a given rational vector

Let a vector have an integral value on the lattice, and a denominator prime to the
determinant. The library's descent through neighbouring lattices ends in an integral lattice of
the same determinant that contains the vector. We ask in addition for a common divisor `l` of
the new coordinates, by starting from the vector divided by `l`. At the primes of the
determinant the two lattices agree, so the residue is transported.
-/

open Matrix
open MathlibExt.NumberTheory.TernaryGenus (castQ castV castQ_mul castQ_mulVec castQ_injective
  det_castQ exists_neighbor_descent qform_eq_dotProduct)

namespace NumberTheory.QuadraticForms.Internal

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℤ
private abbrev Vec := Fin 3 → ℤ

/- An even diagonal makes the value of the symmetric integral polar matrix even. -/
public theorem even_value {B : Matrix (Fin 3) (Fin 3) ℤ} (hs : B.IsSymm)
    (he : ∀ i, 2 ∣ B i i) (x : Fin 3 → ℤ) :
    2 ∣ x ⬝ᵥ B *ᵥ x := by
  obtain ⟨a, ha⟩ := he 0
  obtain ⟨b, hb⟩ := he 1
  obtain ⟨c, hc⟩ := he 2
  refine ⟨a * x 0 ^ 2 + b * x 1 ^ 2 + c * x 2 ^ 2 + B 0 1 * x 0 * x 1 +
    B 0 2 * x 0 * x 2 + B 1 2 * x 1 * x 2, ?_⟩
  simp only [dotProduct, mulVec, Fin.sum_univ_three, ha, hb, hc, hs.apply 0 1,
    hs.apply 0 2, hs.apply 1 2]
  ring

/- Pulling a symmetric integral matrix with even diagonal back along an integral matrix
preserves evenness of the diagonal. -/
public theorem even_diagonal {T : Matrix (Fin 3) (Fin 3) ℤ} (hs : T.IsSymm)
    (he : ∀ i, 2 ∣ T i i) (A : Matrix (Fin 3) (Fin 3) ℤ) :
    ∀ i, 2 ∣ (Aᵀ * T * A) i i := by
  intro i
  have h := even_value hs he (fun j => A j i)
  rw [Matrix.mul_assoc]
  simpa only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec] using h

/- Pulling the form back by a nonsingular integral matrix preserves positivity. -/
public theorem pull_pos {T : Matrix (Fin 3) (Fin 3) ℤ} (ht : T.PosDef)
    (A : Matrix (Fin 3) (Fin 3) ℤ) (ha : A.det ≠ 0) :
    (Aᵀ * T * A).PosDef := by
  simpa using ht.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_det_ne_zero ha)

private theorem pos_cancel {A : Mat} {a : ℤ} (ha : 0 < a) (hp : (a • A).PosDef) : A.PosDef := by
  have h : A.IsSymm := by
    ext i j
    exact mul_left_cancel₀ ha.ne' (hp.isHermitian.isSymm.apply i j)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr h) ?_
  intro x hx
  have hh := hp.dotProduct_mulVec_pos hx
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hh
  exact pos_of_mul_pos_right hh ha.le

/- The library's neighbour descent with the denominators of the change of lattice cleared: the new
lattice has matrix `K`, and `S / s` and `P / s` are the change of lattice and its inverse. -/
private theorem descend {T : Mat} (hT : T.IsSymm) {D : ℕ} (hD : 0 < D)
    (hc : IsCoprime (D : ℤ) T.det) {v : Vec} (hv : (D : ℤ) ^ 2 ∣ v ⬝ᵥ T *ᵥ v) :
    ∃ (K S P : Mat) (s : ℤ) (z : Vec), 0 < s ∧ IsCoprime s T.det ∧ K.det = T.det ∧
      S * P = s ^ 2 • (1 : Mat) ∧ Sᵀ * T * S = s ^ 2 • K ∧ Pᵀ * K * P = s ^ 2 • T ∧
      P *ᵥ v = s • (D : ℤ) • z := by
  obtain ⟨R, R', hR, hdet, ⟨s, hs, hsc, ⟨S, hS⟩, ⟨P, hP⟩⟩, ⟨K, hK⟩, ⟨z, hz⟩⟩ :=
    exists_neighbor_descent T.det.natAbs D hD (Int.isCoprime_iff_gcd_eq_one.mp hc) T hT dvd_rfl v
      (by rwa [qform_eq_dotProduct])
  have cast (c : ℤ) (M : Mat) : castQ (c • M) = (c : ℚ) • castQ M := by
    ext i j; exact Int.cast_mul c (M i j)
  have tr (M : Mat) : castQ Mᵀ = (castQ M)ᵀ := transpose_map
  refine ⟨K, S, P, s, z, by exact_mod_cast hs, Int.isCoprime_iff_gcd_eq_one.mpr hsc, ?_, ?_, ?_,
    ?_, ?_⟩
  · have h := congrArg Matrix.det hK
    change _ = (castQ K).det at h
    rw [det_mul, det_mul, det_transpose, det_castQ, det_castQ] at h
    have h' : (K.det : ℚ) = T.det := by linear_combination (T.det : ℚ) * hdet - h
    exact_mod_cast h'
  · apply castQ_injective
    rw [castQ_mul, ← hS, ← hP, cast, Matrix.smul_mul, Matrix.mul_smul, hR, smul_smul]
    congr 1
    · push_cast; ring
    · ext i j; simp [Matrix.one_apply]
  · apply castQ_injective
    rw [castQ_mul, castQ_mul, tr, ← hS, cast, ← hK]
    simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    push_cast; ring_nf
  · apply castQ_injective
    rw [castQ_mul, castQ_mul, tr, ← hP, cast, ← hK]
    simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [show R'ᵀ * (Rᵀ * castQ T * R) * R' = (R * R')ᵀ * castQ T * (R * R') by
      simp only [transpose_mul, Matrix.mul_assoc], hR, transpose_one, Matrix.one_mul,
      Matrix.mul_one]
    push_cast; ring_nf
  · have h : castV (P *ᵥ v) = castV (s • (D : ℤ) • z) := by
      have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
      rw [← castQ_mulVec, ← hP, smul_mulVec, show castV v = (D : ℚ) • (D : ℚ)⁻¹ • castV v by
        rw [smul_inv_smul₀ hD'], mulVec_smul, hz]
      ext i; simp [castV]
    exact funext fun i => by exact_mod_cast congrFun h i

/- A rational point with a common denominator prime to the determinant. -/
@[expose] public def Extension.rationalPoint (A : Extension) (m : ℕ) (w : ℤ) : Prop :=
  ∃ (a : ℤ) (v : Fin 3 → ℤ), 0 < a ∧ IsCoprime a A.T.det ∧
    v ⬝ᵥ A.T *ᵥ v = a ^ 2 * (-A.T.det * A.residual m w) ∧
    ∀ i, A.T.det ∣ v i - a * A.shift w i

/- Let the ternary part be positive definite with even diagonal and even determinant, and let
`l > 0` be prime to the determinant, with `l ^ 2` dividing the residual. Then a rational point
gives a receiving matrix whose vector is divisible by `l`. -/
public theorem Extension.receive_of_point {A : Extension} {m : ℕ} {w l : ℤ}
    (ht : A.T.PosDef) (he : ∀ i, 2 ∣ A.T i i) (h2 : 2 ∣ A.T.det) (h : A.rationalPoint m w)
    (hl : 0 < l) (hcop : IsCoprime l A.T.det) (hdiv : l ^ 2 ∣ A.residual m w) :
    ∃ B, A.carries m w l B := by
  obtain ⟨a, v, ha, hc, hv, hmark⟩ := h
  obtain ⟨r, hr⟩ := hdiv
  obtain ⟨D, hD⟩ := Int.eq_ofNat_of_zero_le (mul_pos ha hl).le
  have hD0 : 0 < D := by exact_mod_cast hD ▸ mul_pos ha hl
  obtain ⟨K, S, P, s, z, hs, hsc, hdet, hSP, hS, hP, hz⟩ :=
    descend ht.isHermitian.isSymm hD0 (hD ▸ hc.mul_left hcop) (v := v)
      ⟨-A.T.det * r, by rw [hv, hr, ← hD]; ring⟩
  have hn : S.det ≠ 0 := by
    intro h0
    have h' := congrArg Matrix.det hSP
    rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one] at h'
    exact pow_ne_zero _ (pow_ne_zero 2 hs.ne') h'.symm
  refine ⟨K, pos_cancel (pow_pos hs 2) (hS ▸ pull_pos ht S hn), fun i => ?_, hdet, l • z,
    ⟨P, s, hs, hsc, hP, fun i => ?_⟩, ?_, fun i => dvd_mul_right l (z i)⟩
  · have h' := even_diagonal ht.isHermitian.isSymm he S i
    rw [hS] at h'
    exact (hsc.of_isCoprime_of_dvd_right h2).symm.pow_right.dvd_of_dvd_mul_left h'
  · apply hc.symm.dvd_of_dvd_mul_left
    have h' : A.T.det ∣ (P *ᵥ (v - a • A.shift w)) i := by
      change A.T.det ∣ ∑ j, P i j * (v j - a * A.shift w j)
      exact Finset.dvd_sum fun j _ => (hmark j).mul_left _
    rw [mulVec_sub, mulVec_smul, hz, ← hD] at h'
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h' ⊢
    convert h' using 1
    ring
  · have h' := scaled_value hs.ne' hP hz
    rw [hv, ← hD] at h'
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h' ⊢
    exact mul_left_cancel₀ (pow_ne_zero 2 ha.ne') (by linear_combination h')

end NumberTheory.QuadraticForms.Internal
