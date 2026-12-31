/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Kaehler.Basic
public import MathlibExt.AlgebraicGeometry.EllipticCurve.DifferentialsAtInfinity
public import MathlibExt.AlgebraicGeometry.EllipticCurve.VariableChangePolynomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The invariant differential on the overlap of the charts at infinity

Let `W` be a Weierstrass curve over a field `F` with coefficients `a₁, a₂, a₃, a₄, a₆`, with affine
coordinate ring `A_W = F[x, y] / (g)`, `g = y² + a₁ x y + a₃ y - x³ - a₂ x² - a₄ x - a₆`, and
coordinate ring at infinity `B_W = F[z, w] / (h)`,
`h = w + a₁ z w + a₃ w² - z³ - a₂ z² w - a₄ z w² - a₆ w³`, glued along
`A_W[1 / y] ≃ B_W[1 / w]`, `x ↦ z / w`, `y ↦ 1 / w` (`WeierstrassCurve.awayYEquivAwayW`).
Write `P = 2 y + a₁ x + a₃` and `Q = 3 x² + 2 a₂ x + a₄ - a₁ y`, and
`h_z = ∂h / ∂z = a₁ w - 3 z² - 2 a₂ z w - a₄ w²`,
`h_w = ∂h / ∂w = 1 + a₁ z + 2 a₃ w - a₂ z² - 2 a₄ z w - 3 a₆ w²`.

This file carries out the overlap calculation toward the planned statement that the invariant
differential `ω_W` of `A_W`, characterized by `P ω_W = dx` and `Q ω_W = dy`, satisfies
`h_w ω_W = -dz` and `h_z ω_W = dw` near the point at infinity. It works in the module of Kähler
differentials `Ω¹` of the overlap `S = B_W[1 / w]` over `F`, with `x` and `y` read in `S` through
the isomorphism, and proves, when the discriminant is nonzero:

* there is exactly one `θ ∈ Ω¹_{S/F}` with `P θ = dx` and `Q θ = dy`, namely `p dx + q dy` for any
  `p, q` with `p P + q Q = 1` (`WeierstrassCurve.existsUnique_invariantDifferential_atInfinity`);
* every such `θ` satisfies `h_w θ = -dz` and `h_z θ = dw`
  (`WeierstrassCurve.invariantDifferential_atInfinity`).

Here `h_z` and `h_w` are `WeierstrassCurve.partialZAtInfinity` and
`WeierstrassCurve.partialWAtInfinity`, the classes in `B_W` of the partial derivatives of `h`,
mapped to `S`.

The identities `h_w dx = -P dz`, `h_w dy = -Q dz`, `h_z dx = P dw`, `h_z dy = Q dw` behind them hold
for every Weierstrass curve (`WeierstrassCurve.kaehler_identities_atInfinity`).

The statements concern forms on `S` with these defining identities. No form on `A_W` is mapped to
`S` here, and the identity `ω_W = -dz / h_w` on `B_W[1 / (w h_w)]` is not stated.

## References

* J. S. Milne, *Elliptic Curves*, second edition, World Scientific, 2021, author's version
  <https://jmilne.org/math/Books/EC2.pdf>, Chapter V, §6, p. 211, as motivation: for
  `y² = x³ + a x + b` over `ℂ`, Milne shows that `dx / 2y` is holomorphic on the affine curve and
  leaves its holomorphy at the point at infinity as a check; the calculation here is an algebraic
  form of that check on the overlap of the two charts.
-/

@[expose] public section

namespace WeierstrassCurve

variable {F : Type*} [Field F] (W : WeierstrassCurve F)

/-! ### The overlap of the two charts -/

/-- The chart map `A_W → B_W[1 / w]`, the composite of `A_W → A_W[1 / y]` and the isomorphism
`A_W[1 / y] ≃ B_W[1 / w]`; it sends `x ↦ z / w` and `y ↦ 1 / w`. -/
noncomputable def affineToOverlap : W.toAffine.CoordinateRing →ₐ[F] W.AtInfinityAwayW :=
  W.awayYEquivAwayW.toAlgHom.comp (IsScalarTower.toAlgHom F _ W.AffineAwayY)

/-- The chart map `A_W → B_W[1 / w]` sends `x` to `z / w`. -/
theorem affineToOverlap_affineX :
    W.affineToOverlap W.affineX =
      algebraMap _ _ W.zAtInfinity * IsLocalization.Away.invSelf W.wAtInfinity :=
  W.awayYEquivAwayW_affineX

/-- The chart map `A_W → B_W[1 / w]` sends `y` to `1 / w`. -/
theorem affineToOverlap_affineY :
    W.affineToOverlap W.affineY = IsLocalization.Away.invSelf W.wAtInfinity :=
  W.awayYEquivAwayW_affineY

private lemma algebraMap_mk_C (c : F) :
    algebraMap W.CoordinateRingAtInfinity W.AtInfinityAwayW
      (Ideal.Quotient.mk _ (MvPolynomial.C c)) = algebraMap F _ c := by
  rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap,
    ← IsScalarTower.algebraMap_apply]

private lemma partialZAtInfinity_eq :
    algebraMap _ W.AtInfinityAwayW W.partialZAtInfinity =
      algebraMap F _ W.a₁ * algebraMap _ _ W.wAtInfinity -
        3 * algebraMap _ _ W.zAtInfinity ^ 2 -
        2 * algebraMap F _ W.a₂ * algebraMap _ _ W.zAtInfinity * algebraMap _ _ W.wAtInfinity -
        algebraMap F _ W.a₄ * algebraMap _ _ W.wAtInfinity ^ 2 := by
  rw [partialZAtInfinity, polynomialAtInfinityZ]
  simp only [map_sub, map_mul, map_pow, map_ofNat, algebraMap_mk_C]
  rfl

private lemma partialWAtInfinity_eq :
    algebraMap _ W.AtInfinityAwayW W.partialWAtInfinity =
      1 + algebraMap F _ W.a₁ * algebraMap _ _ W.zAtInfinity +
        2 * algebraMap F _ W.a₃ * algebraMap _ _ W.wAtInfinity -
        algebraMap F _ W.a₂ * algebraMap _ _ W.zAtInfinity ^ 2 -
        2 * algebraMap F _ W.a₄ * algebraMap _ _ W.zAtInfinity * algebraMap _ _ W.wAtInfinity -
        3 * algebraMap F _ W.a₆ * algebraMap _ _ W.wAtInfinity ^ 2 := by
  rw [partialWAtInfinity, polynomialAtInfinityW]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, algebraMap_mk_C]
  rfl

-- `module` needs the generic `ℕ`- and `ℤ`-algebra structures on the localization `B_W[1 / w]`.
attribute [local instance 2000] Semiring.toNatAlgebra Ring.toIntAlgebra

open KaehlerDifferential in
/-- **The differentials of the chart coordinates on the overlap.** Let `W` be a Weierstrass curve
over a field `F`, let `S = B_W[1 / w]` be the overlap of its two charts, and read
`x = z / w` and `y = 1 / w` in `S` through the chart isomorphism
(`WeierstrassCurve.affineToOverlap`). Let `P = 2 y + a₁ x + a₃`,
`Q = 3 x² + 2 a₂ x + a₄ - a₁ y`, `h_z = ∂h / ∂z` and `h_w = ∂h / ∂w` for
`h = w + a₁ z w + a₃ w² - z³ - a₂ z² w - a₄ z w² - a₆ w³`. Then in the module `Ω¹_{S/F}` of Kähler
differentials,
`h_w dx = -P dz`, `h_w dy = -Q dz`, `h_z dx = P dw` and `h_z dy = Q dw`.

No hypothesis on the discriminant is needed. These identities are the overlap calculation toward
the planned statement that the invariant differential `ω_W` satisfies `h_w ω_W = -dz` and
`h_z ω_W = dw`. -/
theorem kaehler_identities_atInfinity :
    let x := W.affineToOverlap W.affineX
    let y := W.affineToOverlap W.affineY
    let P := 2 * y + algebraMap F _ W.a₁ * x + algebraMap F _ W.a₃
    let Q := 3 * x ^ 2 + 2 * algebraMap F _ W.a₂ * x + algebraMap F _ W.a₄ -
      algebraMap F _ W.a₁ * y
    let z : W.AtInfinityAwayW := algebraMap _ _ W.zAtInfinity
    let w : W.AtInfinityAwayW := algebraMap _ _ W.wAtInfinity
    algebraMap _ W.AtInfinityAwayW W.partialWAtInfinity • D F _ x = -(P • D F _ z) ∧
      algebraMap _ W.AtInfinityAwayW W.partialWAtInfinity • D F _ y = -(Q • D F _ z) ∧
      algebraMap _ W.AtInfinityAwayW W.partialZAtInfinity • D F _ x = P • D F _ w ∧
      algebraMap _ W.AtInfinityAwayW W.partialZAtInfinity • D F _ y = Q • D F _ w := by
  intro x y P Q z w
  have hrel := congrArg (algebraMap W.CoordinateRingAtInfinity W.AtInfinityAwayW)
    W.relation_atInfinity
  simp only [map_sub, map_add, map_mul, map_pow, map_zero,
    ← IsScalarTower.algebraMap_apply] at hrel
  have hd : algebraMap _ W.AtInfinityAwayW W.partialZAtInfinity • D F _ z +
      algebraMap _ W.AtInfinityAwayW W.partialWAtInfinity • D F _ w = 0 := by
    have h := congrArg (KaehlerDifferential.map F F _ W.AtInfinityAwayW) W.relation_D_atInfinity
    rw [map_add, map_smul, map_smul, map_zero, map_D, map_D] at h
    rwa [algebraMap_smul, algebraMap_smul]
  have hx : x = z * y := by simp only [x, y, z, affineToOverlap_affineX, affineToOverlap_affineY]
  have hv : w * y = 1 := by
    simp only [y, affineToOverlap_affineY]
    exact IsLocalization.Away.mul_invSelf W.wAtInfinity
  have hdy : D F _ y = -(y ^ 2 • D F _ w) := by
    have h := congrArg (D F _) hv
    simp only [Derivation.leibniz, Derivation.map_one_eq_zero] at h
    linear_combination (norm := module) y • h - hv • D F _ y
  have hdx : D F _ x = z • D F _ y + y • D F _ z := by rw [hx, Derivation.leibniz]
  have hP : z * y ^ 2 * algebraMap _ _ W.partialZAtInfinity +
      y * algebraMap _ _ W.partialWAtInfinity + P = 0 := by
    simp only [P, hx]
    linear_combination z * y ^ 2 * W.partialZAtInfinity_eq + w * y ^ 2 * W.partialWAtInfinity_eq +
      3 * y ^ 2 * hrel - ((2 + algebraMap F _ W.a₁ * z) * y + algebraMap F _ W.a₃ * (1 + y * w) +
        y * algebraMap _ _ W.partialWAtInfinity) * hv
  have hQ : y ^ 2 * algebraMap _ _ W.partialZAtInfinity + Q = 0 := by
    simp only [Q, hx]
    linear_combination y ^ 2 * W.partialZAtInfinity_eq + (algebraMap F _ W.a₁ * y -
      2 * algebraMap F _ W.a₂ * z * y - algebraMap F _ W.a₄ * (y * w + 1)) * hv
  rw [hdx, hdy]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (norm := module) (-(z * y ^ 2)) • hd + hP • D F _ z
  · linear_combination (norm := module) (-(y ^ 2)) • hd + hQ • D F _ z
  · linear_combination (norm := module) y • hd - hP • D F _ w
  · linear_combination (norm := module) -(hQ • D F _ w)

/-- The partial derivatives `P = 2 y + a₁ x + a₃` and `Q = 3 x² + 2 a₂ x + a₄ - a₁ y` generate the
unit ideal of the overlap `B_W[1 / w]` when the discriminant is nonzero. -/
private lemma exists_mul_add_mul_eq_one_overlap (hΔ : W.Δ ≠ 0) :
    ∃ p q : W.AtInfinityAwayW,
      p * (2 * W.affineToOverlap W.affineY + algebraMap F _ W.a₁ * W.affineToOverlap W.affineX +
          algebraMap F _ W.a₃) +
        q * (3 * W.affineToOverlap W.affineX ^ 2 +
          2 * algebraMap F _ W.a₂ * W.affineToOverlap W.affineX + algebraMap F _ W.a₄ -
          algebraMap F _ W.a₁ * W.affineToOverlap W.affineY) = 1 := by
  obtain ⟨p, q, hpq⟩ := Affine.CoordinateRing.exists_mul_add_mul_eq_one_of_Δ_ne_zero W hΔ
  refine ⟨W.affineToOverlap p, W.affineToOverlap q, ?_⟩
  have h := congrArg W.affineToOverlap hpq
  have hC : ∀ c : F, AdjoinRoot.mk W.toAffine.polynomial (Polynomial.C (Polynomial.C c)) =
      algebraMap F W.toAffine.CoordinateRing c := fun c ↦ by
    simp [IsScalarTower.algebraMap_apply F (Polynomial F) (AdjoinRoot _),
      AdjoinRoot.algebraMap_eq]
  simp only [Affine.polynomialY, Affine.polynomialX, map_add, map_sub, map_mul, map_neg,
    map_pow, AdjoinRoot.mk_X, hC] at h
  rw [map_one] at h
  have hX : AdjoinRoot.mk W.toAffine.polynomial (Polynomial.C Polynomial.X) = W.affineX :=
    AdjoinRoot.mk_C _
  have hY : AdjoinRoot.root W.toAffine.polynomial = W.affineY := rfl
  simp only [hX, hY, AlgHom.commutes,
    map_ofNat] at h
  linear_combination h

open KaehlerDifferential in
/-- **Forms on the overlap with the defining identities of the invariant differential.** Let `W` be
a Weierstrass curve over a field `F` with discriminant `Δ_W ≠ 0`, let `S = B_W[1 / w]` be the
overlap of its two charts, and read `x = z / w` and `y = 1 / w` in `S` through the chart isomorphism
(`WeierstrassCurve.affineToOverlap`). Let `P = 2 y + a₁ x + a₃`, `Q = 3 x² + 2 a₂ x + a₄ - a₁ y`,
`h_z = ∂h / ∂z` and `h_w = ∂h / ∂w` for `h = w + a₁ z w + a₃ w² - z³ - a₂ z² w - a₄ z w² - a₆ w³`.
If `θ ∈ Ω¹_{S/F}` satisfies `P θ = dx` and `Q θ = dy`, then `h_w θ = -dz` and `h_z θ = dw`.

By `existsUnique_invariantDifferential_atInfinity` there is exactly one such `θ`. This is the
overlap calculation toward the planned statement `h_w ω_W = -dz`, `h_z ω_W = dw` for the invariant
differential `ω_W` of the affine chart: the theorem does not map a form on `A_W` to `S`, and it does
not state the identity `ω_W = -dz / h_w` on `(B_W)_{w h_w}`. The basis `dz` of `Ω¹` of
`(B_W)_{h_w}` is `WeierstrassCurve.basisAwayPartialW`.

Motivation: J. S. Milne, *Elliptic Curves*, second edition, World Scientific, 2021, author's version
<https://jmilne.org/math/Books/EC2.pdf>, Chapter V, §6, p. 211, for `y² = x³ + a x + b` over `ℂ`:
`ω = dx / 2y` is holomorphic on the affine curve, and "One can check that it also holomorphic at
the point at infinity". Milne leaves that check to the reader; this theorem is an algebraic form
of the calculation on the overlap. -/
theorem invariantDifferential_atInfinity (hΔ : W.Δ ≠ 0)
    (θ : KaehlerDifferential F W.AtInfinityAwayW)
    (hP : (2 * W.affineToOverlap W.affineY + algebraMap F _ W.a₁ * W.affineToOverlap W.affineX +
        algebraMap F _ W.a₃) • θ = D F _ (W.affineToOverlap W.affineX))
    (hQ : (3 * W.affineToOverlap W.affineX ^ 2 +
        2 * algebraMap F _ W.a₂ * W.affineToOverlap W.affineX + algebraMap F _ W.a₄ -
        algebraMap F _ W.a₁ * W.affineToOverlap W.affineY) • θ =
        D F _ (W.affineToOverlap W.affineY)) :
    algebraMap _ W.AtInfinityAwayW W.partialWAtInfinity • θ =
        -D F _ (algebraMap _ W.AtInfinityAwayW W.zAtInfinity) ∧
      algebraMap _ W.AtInfinityAwayW W.partialZAtInfinity • θ =
        D F _ (algebraMap _ W.AtInfinityAwayW W.wAtInfinity) := by
  obtain ⟨p, q, hpq⟩ := W.exists_mul_add_mul_eq_one_overlap hΔ
  obtain ⟨h₁, h₂, h₃, h₄⟩ := W.kaehler_identities_atInfinity
  set hw := algebraMap _ W.AtInfinityAwayW W.partialWAtInfinity
  set hz := algebraMap _ W.AtInfinityAwayW W.partialZAtInfinity
  constructor
  · linear_combination (norm := module) (p * hw) • hP + (q * hw) • hQ + p • h₁ + q • h₂ -
      hpq • (hw • θ + D F _ (algebraMap _ W.AtInfinityAwayW W.zAtInfinity))
  · linear_combination (norm := module) (p * hz) • hP + (q * hz) • hQ + p • h₃ + q • h₄ -
      hpq • (hz • θ - D F _ (algebraMap _ W.AtInfinityAwayW W.wAtInfinity))

open KaehlerDifferential in
/-- **The invariant differential on the overlap exists and is unique.** Let `W` be a Weierstrass
curve over a field `F` with discriminant `Δ_W ≠ 0`, let `S = B_W[1 / w]` be the overlap of its two
charts, and read `x = z / w` and `y = 1 / w` in `S` through the chart isomorphism. Let
`P = 2 y + a₁ x + a₃` and `Q = 3 x² + 2 a₂ x + a₄ - a₁ y`. Then there is exactly one
`θ ∈ Ω¹_{S/F}` with `P θ = dx` and `Q θ = dy`: for `p, q ∈ S` with `p P + q Q = 1`, it is
`θ = p dx + q dy`.

No form on `A_W` is mapped to `S` here. Uniqueness shows that the image in `Ω¹_{S/F}` of any form
on `A_W` with these defining identities, such as the invariant differential `ω_W`, would be this
`θ`. -/
theorem existsUnique_invariantDifferential_atInfinity (hΔ : W.Δ ≠ 0) :
    ∃! θ : KaehlerDifferential F W.AtInfinityAwayW,
      (2 * W.affineToOverlap W.affineY + algebraMap F _ W.a₁ * W.affineToOverlap W.affineX +
          algebraMap F _ W.a₃) • θ = D F _ (W.affineToOverlap W.affineX) ∧
        (3 * W.affineToOverlap W.affineX ^ 2 +
          2 * algebraMap F _ W.a₂ * W.affineToOverlap W.affineX + algebraMap F _ W.a₄ -
          algebraMap F _ W.a₁ * W.affineToOverlap W.affineY) • θ =
          D F _ (W.affineToOverlap W.affineY) := by
  obtain ⟨p, q, hpq⟩ := W.exists_mul_add_mul_eq_one_overlap hΔ
  have hg := congrArg (D F _) (congrArg W.affineToOverlap W.relation_affine)
  simp only [map_sub, map_add, map_mul, map_pow, map_zero, AlgHom.commutes, Derivation.leibniz,
    Derivation.leibniz_pow, Derivation.map_algebraMap, smul_zero, add_zero] at hg
  refine ⟨p • D F _ (W.affineToOverlap W.affineX) + q • D F _ (W.affineToOverlap W.affineY),
    ⟨?_, ?_⟩, fun θ ⟨hP, hQ⟩ ↦ ?_⟩
  · linear_combination (norm := module) hpq • D F _ (W.affineToOverlap W.affineX) + q • hg
  · linear_combination (norm := module) hpq • D F _ (W.affineToOverlap W.affineY) - p • hg
  · linear_combination (norm := module) p • hP + q • hQ - hpq • θ

end WeierstrassCurve
