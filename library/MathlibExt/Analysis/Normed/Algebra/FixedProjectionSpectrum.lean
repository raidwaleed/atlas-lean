/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum

/-! # Spectrum of an operator fixing an idempotent range -/

public section

namespace spectrum

variable {B : Type*}

section Algebra

variable [Ring B] [Algebra ℂ B]

private noncomputable def fixedIdempotentFactorUnit
    (P : B) (hP : P * P = P) {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) : Bˣ := by
  have hprod (u v : ℂ) :
      (1 + u • P) * (1 + v • P) = 1 + (u + v + u * v) • P := by
    rw [mul_add, mul_one, add_mul, one_mul, smul_mul_assoc, mul_smul_comm, hP, smul_smul,
      add_assoc (1 : B), ← add_assoc (u • P), ← add_smul u v P, ← add_smul (u + v) (u * v) P]
  let u := -z⁻¹
  let v := (z - 1)⁻¹
  have huv : u + v + u * v = 0 := by
    dsimp [u, v]
    field_simp [hz0, sub_ne_zero.mpr hz1]
    ring
  have hvu : v + u + v * u = 0 := by rw [add_comm v u, mul_comm v u, huv]
  refine ⟨1 + u • P, 1 + v • P, ?_, ?_⟩
  · rw [hprod, huv, zero_smul ℂ P, add_zero]
  · rw [hprod, hvu, zero_smul ℂ P, add_zero]

private theorem algebraMap_sub_eq_mul_fixedIdempotentFactorUnit
    {A P : B} (hP : P * P = P) (hAP : A * P = P) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    algebraMap ℂ B z - A =
      (algebraMap ℂ B z - (A - P)) * (fixedIdempotentFactorUnit P hP hz0 hz1 : B) := by
  let L : B := algebraMap ℂ B z - (A - P)
  have hLP : L * P = z • P := by
    dsimp [L]
    rw [sub_mul, sub_mul, hAP, hP, sub_self, sub_zero]
    exact (Algebra.smul_def z P).symm
  change algebraMap ℂ B z - A = L * (1 + (-z⁻¹) • P)
  rw [mul_add, mul_one, mul_smul_comm, hLP, smul_smul, neg_mul, inv_mul_cancel₀ hz0,
    neg_one_smul ℂ P]
  dsimp [L]
  abel

/-- In a complex algebra, let `P` be idempotent and `A * P = P`. For `z ≠ 0, 1`, membership
of `z` in the spectrum of `A` is equivalent to membership in the spectrum of `A - P`. -/
theorem mem_iff_sub_mem_of_mul_eq_idempotent
    {A P : B} (hP : P * P = P) (hAP : A * P = P) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    z ∈ spectrum ℂ A ↔ z ∈ spectrum ℂ (A - P) := by
  let U := fixedIdempotentFactorUnit P hP hz0 hz1
  have hfactor := algebraMap_sub_eq_mul_fixedIdempotentFactorUnit hP hAP hz0 hz1
  have hiff : IsUnit (algebraMap ℂ B z - A) ↔ IsUnit (algebraMap ℂ B z - (A - P)) := by
    rw [hfactor]
    constructor
    · intro h
      change IsUnit ((algebraMap ℂ B z - (A - P)) * (U : B)) at h
      simpa [mul_assoc] using h.mul U⁻¹.isUnit
    · exact fun h => h.mul U.isUnit
  rw [spectrum.mem_iff, spectrum.mem_iff, hiff]

/-- In a complex algebra, let `P` be idempotent and `A * P = P`. At `z ≠ 0, 1` in the
resolvent set of `A - P`, the resolvent of `A` is the resolvent of `A - P` multiplied on
the left by `1 + (z - 1)⁻¹ • P`. -/
theorem resolvent_eq_mul_sub_of_mul_eq_idempotent
    {A P : B} (hP : P * P = P) (hAP : A * P = P) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz : z ∈ resolventSet ℂ (A - P)) :
    resolvent A z = (1 + (z - 1)⁻¹ • P) * resolvent (A - P) z := by
  let U := fixedIdempotentFactorUnit P hP hz0 hz1
  have hfactor : algebraMap ℂ B z - A = ((hz.unit * U : Bˣ) : B) := by
    rw [Units.val_mul, hz.unit_spec]
    exact algebraMap_sub_eq_mul_fixedIdempotentFactorUnit hP hAP hz0 hz1
  calc
    resolvent A z = ((hz.unit * U)⁻¹ : Bˣ) := by
      unfold resolvent
      rw [hfactor, Ring.inverse_unit]
    _ = (1 + (z - 1)⁻¹ • P) * resolvent (A - P) z := by
      rw [mul_inv_rev, Units.val_mul, resolvent_eq hz]
      rfl

/-- In a complex algebra, let `P` be idempotent and `A * P = P * A = P`. For nonzero `z` in
the resolvent set of `A - P`, multiplying its resolvent by `P` on either side gives `z⁻¹ • P`. -/
theorem resolvent_sub_mul_idempotent
    {A P : B} (hP : P * P = P) (hAP : A * P = P) (hPA : P * A = P)
    {z : ℂ} (hz0 : z ≠ 0) (hz : z ∈ resolventSet ℂ (A - P)) :
    resolvent (A - P) z * P = z⁻¹ • P ∧ P * resolvent (A - P) z = z⁻¹ • P := by
  let L := algebraMap ℂ B z - (A - P)
  let R := resolvent (A - P) z
  have hL : (hz.unit : B) = L := hz.unit_spec
  have hR : (↑hz.unit⁻¹ : B) = R := (resolvent_eq hz).symm
  have hRL : R * L = 1 := by
    calc
      R * L = ((hz.unit⁻¹ * hz.unit : Bˣ) : B) := by rw [Units.val_mul, hL, hR]
      _ = 1 := by simp
  have hLR : L * R = 1 := by
    calc
      L * R = ((hz.unit * hz.unit⁻¹ : Bˣ) : B) := by rw [Units.val_mul, hL, hR]
      _ = 1 := by simp
  have hLP : L * P = z • P := by
    dsimp [L]
    rw [sub_mul, sub_mul, hAP, hP, sub_self, sub_zero]
    exact (Algebra.smul_def z P).symm
  have hPL : P * L = z • P := by
    dsimp [L]
    rw [mul_sub, mul_sub, hPA, hP, sub_self, sub_zero]
    exact (Algebra.commutes z P).symm.trans (Algebra.smul_def z P).symm
  have hleft : z • (R * P) = P := by
    rw [← mul_smul_comm, ← hLP, ← mul_assoc, hRL, one_mul]
  have hright : z • (P * R) = P := by
    rw [← smul_mul_assoc, ← hPL, mul_assoc, hLR, mul_one]
  constructor
  · change R * P = z⁻¹ • P
    calc R * P = z⁻¹ • (z • (R * P)) := by rw [smul_smul, inv_mul_cancel₀ hz0, one_smul]
      _ = _ := by rw [hleft]
  · change P * R = z⁻¹ • P
    calc P * R = z⁻¹ • (z • (P * R)) := by rw [smul_smul, inv_mul_cancel₀ hz0, one_smul]
      _ = _ := by rw [hright]

/-- In a complex algebra, let `P` be idempotent and `A * P = P * A = P`. At `z ≠ 0, 1` in the
resolvent set of `A - P`, the resolvent of `A` is the sum of `(z - 1)⁻¹ • P` and the
resolvent of `A - P` multiplied on the right by `1 - P`. -/
theorem resolvent_eq_smul_add_mul_one_sub_of_mul_eq_idempotent
    {A P : B} (hP : P * P = P) (hAP : A * P = P) (hPA : P * A = P)
    {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz : z ∈ resolventSet ℂ (A - P)) :
    resolvent A z = (z - 1)⁻¹ • P + resolvent (A - P) z * (1 - P) := by
  obtain ⟨hRP, hPR⟩ := resolvent_sub_mul_idempotent hP hAP hPA hz0 hz
  have hs : (z - 1)⁻¹ * z⁻¹ = (z - 1)⁻¹ - z⁻¹ := by
    field_simp [hz0, sub_ne_zero.mpr hz1]
    ring
  rw [resolvent_eq_mul_sub_of_mul_eq_idempotent hP hAP hz0 hz1 hz, add_mul, one_mul,
    smul_mul_assoc, hPR, smul_smul, hs, sub_smul, mul_sub, mul_one, hRP]
  abel

/-- In a complex algebra, `1` belongs to the spectrum of `A` if `A * P = P` for some nonzero
`P`. No idempotence assumption on `P` is needed. -/
theorem one_mem_of_mul_eq_nonzero
    {A P : B} (hne : P ≠ 0) (hAP : A * P = P) : (1 : ℂ) ∈ spectrum ℂ A := by
  by_contra h
  have hunit := spectrum.notMem_iff.mp h
  have hzero : (algebraMap ℂ B 1 - A) * P = 0 := by
    rw [map_one, sub_mul, one_mul, hAP, sub_self]
  exact hne (hunit.mul_right_injective (hzero.trans (mul_zero _).symm))

/-- In a complex algebra, let `P` be a nonzero idempotent with `A * P = P`. Adjoining `0` to
the spectrum of `A` gives the same set as adjoining `1` to the spectrum of `A - P`. -/
theorem union_zero_eq_sub_union_one_of_mul_eq_nonzero_idempotent
    {A P : B} (hP : P * P = P) (hne : P ≠ 0) (hAP : A * P = P) :
    spectrum ℂ A ∪ {0} = spectrum ℂ (A - P) ∪ {1} := by
  have hzero : (0 : ℂ) ∈ spectrum ℂ (A - P) := by
    rw [spectrum.mem_iff]
    intro hunit
    have hzero' : (algebraMap ℂ B 0 - (A - P)) * P = 0 := by
      rw [map_zero, zero_sub, neg_mul, sub_mul, hAP, hP, sub_self, neg_zero]
    exact hne (hunit.mul_right_injective (hzero'.trans (mul_zero _).symm))
  ext z
  by_cases hz0 : z = 0
  · subst z
    simp [hzero]
  by_cases hz1 : z = 1
  · subst z
    simp [one_mem_of_mul_eq_nonzero hne hAP]
  simp only [Set.mem_union, Set.mem_singleton_iff, hz0, hz1, or_false]
  exact mem_iff_sub_mem_of_mul_eq_idempotent hP hAP hz0 hz1

end Algebra

variable [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [NormOneClass B]

/-- In a complex Banach algebra with `‖1‖ = 1`, let `P` be idempotent and `A * P = P`. Each
spectral value of `A` other than `1` has modulus at most `‖A - P‖`. -/
theorem norm_le_norm_sub_of_mem_ne_one_of_mul_eq
    {A P : B} (hP : P * P = P) (hAP : A * P = P) {z : ℂ}
    (hz : z ∈ spectrum ℂ A) (hz1 : z ≠ 1) : ‖z‖ ≤ ‖A - P‖ := by
  by_cases hz0 : z = 0
  · simp [hz0]
  exact spectrum.norm_le_norm_of_mem ((mem_iff_sub_mem_of_mul_eq_idempotent hP hAP hz0 hz1).1 hz)

/-- In a complex Banach algebra with `‖1‖ = 1`, let `P` be a nonzero idempotent with `A * P = P`.
Then `1` belongs to the spectrum of `A`, and every other spectral value has distance at least
`1 - ‖A - P‖` from `1`. This lower bound is positive when `‖A - P‖ < 1`. -/
theorem one_mem_and_dist_of_mul_eq_nonzero_idempotent
    {A P : B}
    (hP : P * P = P) (hne : P ≠ 0) (hAP : A * P = P) :
    (1 : ℂ) ∈ spectrum ℂ A ∧
      ∀ z ∈ spectrum ℂ A, z ≠ 1 → 1 - ‖A - P‖ ≤ dist z 1 := by
  constructor
  · exact one_mem_of_mul_eq_nonzero hne hAP
  · intro z hz hne1
    have hzNorm := norm_le_norm_sub_of_mem_ne_one_of_mul_eq hP hAP hz hne1
    have htri : (1 : ℝ) ≤ ‖z‖ + dist z 1 := by
      rw [dist_eq_norm, norm_sub_rev, add_comm]
      simpa only [sub_add_cancel, norm_one] using norm_add_le (1 - z) z
    linarith

end spectrum
