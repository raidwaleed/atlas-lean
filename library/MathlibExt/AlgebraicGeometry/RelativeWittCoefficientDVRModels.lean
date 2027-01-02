/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RelativeWittLatticeModels
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# General ramified Witt coefficients over a perfect residue field

The coefficient ring is a genuine complete discrete valuation ring,
finite over the original `W(k)`. Its displayed residue identification
commutes with the actual residue map and Witt constant coefficient.
The uniformizer and ramification index are fixed by the actual maximal
and principal ideals. The associated coefficient field is its native
fraction field, not a separately chosen field carrier.

This retains arbitrary perfect characteristic-p residue fields, rather
than restricting Zhu's geometry to finite extensions of `Q_p`. The
residue ring `k` is only assumed commutative: the residue identification
makes it a field, and its characteristic `p`, the nonvanishing of the
uniformizer and the positivity of the ramification index are derived
from the remaining data rather than assumed.

Source: Zhu, arXiv:1407.8519v3, Section 0.5, pp. 6--7, and
Proposition 1.20, p. 16. No lattice representation or Satake conclusion
is included among these coefficient hypotheses.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.RelativeWittCoefficientDVRModels

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k]
  (B : Type) [CommRing B] [IsDomain B] [Algebra (WittVector p k) B] (pi : B)

/-- The original complete, finite, totally ramified Witt coefficient data. Zhu's setting, a
perfect field `k` of characteristic `p`, is the special case of a field `k`: for any commutative
ring `k` carrying this data, the residue identification makes `k` a field, of characteristic `p`
(`CoefficientData.residueCharacteristic`). The uniformizer is nonzero
(`CoefficientData.uniformizer_nonzero`) and the ramification index is positive
(`CoefficientData.ramification_positive`); these follow from the other fields and are not
assumed. -/
structure CoefficientData where
  perfect : Function.Bijective (fun x : k ↦ x ^ p)
  [discrete : IsDiscreteValuationRing B]
  [complete : IsAdicComplete (Ideal.span {pi}) B]
  [finite : Module.Finite (WittVector p k) B]
  maximal : IsLocalRing.maximalIdeal B = Ideal.span {pi}
  residue : IsLocalRing.ResidueField B ≃+* k
  residue_normalized :
    (residue.toRingHom.comp (IsLocalRing.residue B)).comp
      (algebraMap (WittVector p k) B) = WittVector.constantCoeff
  ramification : ℕ
  ramification_ideal : Ideal.span {(p : B)} = Ideal.span {pi} ^ ramification

namespace CoefficientData

variable {p k B pi}

/-- The residue identification makes `k` a field. -/
private theorem isField_k (D : CoefficientData p k B pi) : IsField k := by
  have := D.discrete
  exact MulEquiv.isField (Field.toIsField (IsLocalRing.ResidueField B)) D.residue.symm.toMulEquiv

/-- `p` is not a unit of `B`: otherwise the ghost map would make the image of `W(k)` a field
over which `B` is integral, so `B` would be a field. -/
private theorem p_not_isUnit (D : CoefficientData p k B pi) : ¬ IsUnit (p : B) := by
  classical
  have := D.discrete
  have := D.finite
  intro hu
  have hk : IsUnit (p : k) := by
    let φ : B →+* k := D.residue.toRingHom.comp (IsLocalRing.residue B)
    have h := hu.map φ
    rwa [map_natCast] at h
  have hz : ∀ a : k, ¬ IsUnit a → a = 0 := by
    intro a ha
    by_contra h0
    obtain ⟨b, hb⟩ := (isField_k D).mul_inv_cancel h0
    exact ha (IsUnit.of_mul_eq_one b hb)
  let : Invertible (p : k) := hk.invertible
  let g : WittVector p k ≃+* (ℕ → k) := WittVector.ghostEquiv p k
  have key : ∀ x : WittVector p k, algebraMap _ B x = 0 ∨
      ∃ y : WittVector p k, algebraMap _ B y * algebraMap _ B x = 1 := by
    intro x
    let e : ℕ → k := fun i ↦ if IsUnit (g x i) then 1 else 0
    let v : ℕ → k := fun i ↦ if h : IsUnit (g x i) then ↑(h.unit⁻¹) else 0
    have he : IsIdempotentElem (g.symm e) := by
      unfold IsIdempotentElem
      apply g.injective
      rw [map_mul, RingEquiv.apply_symm_apply]
      funext i
      simp only [Pi.mul_apply, e]
      split_ifs <;> simp
    have hxe : x * g.symm e = x := by
      apply g.injective
      rw [map_mul, RingEquiv.apply_symm_apply]
      funext i
      simp only [Pi.mul_apply, e]
      split_ifs with h
      · exact mul_one _
      · rw [hz _ h, mul_zero]
    have hvx : g.symm v * x = g.symm e := by
      apply g.injective
      rw [map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
      funext i
      simp only [Pi.mul_apply, e, v]
      split_ifs with h
      · exact h.val_inv_mul
      · exact zero_mul _
    have heB : IsIdempotentElem (algebraMap _ B (g.symm e)) := by
      unfold IsIdempotentElem
      rw [← map_mul, he.eq]
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp heB with h0 | h1
    · left
      rw [← hxe, map_mul, h0, mul_zero]
    · right
      exact ⟨g.symm v, by rw [← map_mul, hvx, h1]⟩
  let F : Subalgebra (WittVector p k) B := (Algebra.ofId (WittVector p k) B).range
  have : Algebra.IsIntegral (WittVector p k) B := inferInstance
  have : Algebra.IsIntegral F B := Algebra.IsIntegral.tower_top (R := WittVector p k)
  have hF : IsField F := by
    refine ⟨⟨0, 1, zero_ne_one⟩, fun a b ↦ mul_comm a b, ?_⟩
    intro a ha
    obtain ⟨x, hx⟩ := a.2
    rcases key x with h0 | ⟨y, hy⟩
    · exact absurd (Subtype.ext (by rw [← hx]; exact h0)) ha
    · refine ⟨⟨algebraMap _ B y, ⟨y, rfl⟩⟩, Subtype.ext ?_⟩
      change a.1 * algebraMap _ B y = 1
      rw [← hx, mul_comm]
      exact hy
  have hB : IsField B :=
    (Algebra.IsIntegral.isField_iff_isField (R := F) (S := B) Subtype.val_injective).mp hF
  exact IsDiscreteValuationRing.not_isField B hB

/-- The residue ring `k` has characteristic `p`. -/
theorem residueCharacteristic (D : CoefficientData p k B pi) : CharP k p := by
  have := D.discrete
  have hm : (p : B) ∈ IsLocalRing.maximalIdeal B :=
    (IsLocalRing.mem_maximalIdeal _).mpr (p_not_isUnit D)
  have hF0 : (p : IsLocalRing.ResidueField B) = 0 := by
    have h1 := (IsLocalRing.residue_eq_zero_iff (p : B)).mpr hm
    simpa only [map_natCast] using h1
  have : CharP (IsLocalRing.ResidueField B) p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr hF0
  refine ⟨fun n ↦ ?_⟩
  rw [← CharP.cast_eq_zero_iff (IsLocalRing.ResidueField B) p n,
    ← map_natCast D.residue.symm n, map_eq_zero_iff _ D.residue.symm.injective]

/-- The ramification index is positive. -/
theorem ramification_positive (D : CoefficientData p k B pi) : 0 < D.ramification := by
  rcases Nat.eq_zero_or_pos D.ramification with h0 | h
  · exfalso
    have hspan := D.ramification_ideal
    rw [h0, pow_zero, Ideal.one_eq_top, Ideal.span_singleton_eq_top] at hspan
    exact p_not_isUnit D hspan
  · exact h

/-- The uniformizer is nonzero. -/
theorem uniformizer_nonzero (D : CoefficientData p k B pi) : pi ≠ 0 := by
  have := D.discrete
  intro h
  have hb := (inferInstance : IsDiscreteValuationRing B).not_a_field'
  rw [D.maximal, h, Ideal.span_singleton_eq_bot.mpr rfl] at hb
  exact hb rfl

end CoefficientData

/-- The coefficient field is the actual fraction field of the given DVR. -/
abbrev CoefficientField := FractionRing B

/-- The original Witt fraction field `W(k)[1/p]`, before the ramified extension. For Zhu's
perfect field `k` of characteristic `p` it is the fraction field of the discrete valuation ring
`W(k)`; the definition itself only needs a commutative ring `k`. -/
abbrev WittFractionField := Localization.Away (p : WittVector p k)

end MathlibExt.AlgebraicGeometry.RelativeWittCoefficientDVRModels
