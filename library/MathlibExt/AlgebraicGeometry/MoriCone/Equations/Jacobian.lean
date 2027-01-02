/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.RingHom.Locally
public import Mathlib.RingTheory.Smooth.Basic
import MathlibExt.AlgebraicGeometry.DFSectionPullback
public import MathlibExt.AlgebraicGeometry.Modules.KaehlerDifferentialLocallyFree
public import MathlibExt.AlgebraicGeometry.MoriCone.CurveDegrees
public import MathlibExt.AlgebraicGeometry.MoriCone.Equations.Embedding
public import MathlibExt.AlgebraicGeometry.MoriCone.LineBundleSections
public import MathlibExt.AlgebraicGeometry.MoriCone.NormalVectors
public import MathlibExt.AlgebraicGeometry.MoriCone.PolynomialMaps.RationalCurves
public import MathlibExt.AlgebraicGeometry.MoriCone.PolynomialTuples
public import MathlibExt.AlgebraicGeometry.MoriCone.ProjectiveCharts
public import MathlibExt.AlgebraicGeometry.MoriCone.ProjectiveCoordinates

/-!
# Jacobian

Homogeneous equations of an embedded scheme and, where it is smooth, the space of normal vectors at
a point as the span of the Jacobian columns, and its dimension. This file belongs to chapter 8 of
the proof of the cone theorem, which is told in `MoriCone/Equations/NormalData.lean`.
-/

open CategoryTheory Opposite AlgebraicGeometry

universe u

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MoriCone.Internal.Equations

open LineBundleSections CurveDegrees ProjectiveCoordinates ProjectiveCharts NormalVectors
open PolynomialTuples PolynomialMaps

/-! ### Equations of one degree for a compatible family of charts -/

section

open MvPolynomial

variable {k σ : Type*} [Field k]

/-- The polynomial `∑ X i ^ (D - d) * f_d`, summed over `d ≤ D`, where `f_d` is the homogeneous
component of degree `d` of `f`. -/
private def homogenize (i : σ) (D : ℕ) (f : MvPolynomial σ k) : MvPolynomial σ k :=
  ∑ d ∈ Finset.range (D + 1), X i ^ (D - d) * homogeneousComponent d f

private theorem homogenize_isHomogeneous (i : σ) (D : ℕ) (f : MvPolynomial σ k) :
    (homogenize i D f).IsHomogeneous D := by
  refine IsHomogeneous.sum _ _ _ fun d hd ↦ ?_
  have h := (isHomogeneous_X_pow (R := k) i (D - d)).mul (homogeneousComponent_isHomogeneous d f)
  rwa [Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hd))] at h

private theorem sum_components {D : ℕ} {f : MvPolynomial σ k} (h : f.totalDegree ≤ D) :
    ∑ d ∈ Finset.range (D + 1), homogeneousComponent d f = f := by
  conv_rhs => rw [← sum_homogeneousComponent f]
  refine (Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun d _ hd ↦ ?_).symm
  exact homogeneousComponent_eq_zero _ _ (by simpa [Finset.mem_range, not_lt] using hd)

private theorem map_homogenize {B : Type*} [CommRing B] [Algebra k B] (φ : MvPolynomial σ k →ₐ[k] B)
    {i : σ} (hi : φ (X i) = 1) {D : ℕ} {f : MvPolynomial σ k} (h : f.totalDegree ≤ D) :
    φ (homogenize i D f) = φ f := by
  conv_rhs => rw [← sum_components h]
  simp only [homogenize, map_sum, map_mul, map_pow, hi, one_pow, one_mul]

/-- For `f` of total degree at most `D` and a point `z` with `z i ≠ 0`, the value of
`homogenize i D f` at `z` is `z i ^ D` times the value of `f` at `(z i)⁻¹ * z`. -/
private theorem eval_homogenize {i : σ} {z : σ → k} (hz : z i ≠ 0) {D : ℕ} {f : MvPolynomial σ k}
    (h : f.totalDegree ≤ D) :
    eval z (homogenize i D f) = z i ^ D * eval (fun j ↦ (z i)⁻¹ * z j) f := by
  conv_rhs => rw [← sum_components h]
  simp only [homogenize, map_sum, map_mul, map_pow, eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd' : d ≤ D := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
  have e := (homogeneousComponent_isHomogeneous d f).eval_smul (z i)⁻¹ z
  rw [show (fun j ↦ (z i)⁻¹ * z j) = (z i)⁻¹ • z from rfl, e, ← mul_assoc]
  congr 1
  rw [← Nat.sub_add_cancel hd', pow_add, Nat.add_sub_cancel, mul_assoc, ← mul_pow,
    mul_inv_cancel₀ hz, one_pow, mul_one]

private theorem pow_sub_one_mem (i : σ) (n : ℕ) :
    (X i ^ n - 1 : MvPolynomial σ k) ∈ Ideal.span {X i - 1} := by
  rw [Ideal.mem_span_singleton]
  simpa using sub_dvd_pow_sub_pow (X i : MvPolynomial σ k) 1 n

private theorem homogenize_sub_mem (i : σ) {D : ℕ} {f : MvPolynomial σ k} (h : f.totalDegree ≤ D) :
    homogenize i D f - f ∈ Ideal.span {(X i - 1 : MvPolynomial σ k)} := by
  have e : homogenize i D f - f =
      ∑ d ∈ Finset.range (D + 1), homogeneousComponent d f * (X i ^ (D - d) - 1) := by
    nth_rw 2 [← sum_components h]
    rw [homogenize, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ ↦ by ring
  rw [e]
  exact Ideal.sum_mem _ fun d _ ↦ Ideal.mul_mem_left _ _ (pow_sub_one_mem i _)

variable {M : ℕ} {B : Fin M → Type*} [∀ i, CommRing (B i)] [∀ i, Algebra k (B i)]
  (φ : ∀ i, MvPolynomial (Fin M) k →ₐ[k] B i)

/-- Let `φ i` be homomorphisms from a polynomial ring in `M` variables with `φ i (X i) = 1`, such
that `φ j (X i * f) = 0` whenever `f` is homogeneous and `φ i f = 0`. Finitely many homogeneous
polynomials of one positive degree lie in all the kernels and generate, together with `X i - 1`,
an ideal containing the kernel of `φ i`, for every `i`. -/
private theorem exists_equations (h1 : ∀ i, φ i (X i) = 1)
    (h : ∀ i j f d, f.IsHomogeneous d → φ i f = 0 → φ j (X i * f) = 0) :
    ∃ (w : ℕ) (E : Set (MvPolynomial (Fin M) k)), E.Finite ∧ 0 < w ∧
      (∀ e ∈ E, e.IsHomogeneous w) ∧ (∀ i, ∀ e ∈ E, φ i e = 0) ∧
      ∀ i f, φ i f = 0 → f ∈ Ideal.span E ⊔ Ideal.span {X i - 1} := by
  classical
  let S : Set (MvPolynomial (Fin M) k) := {f | ∃ d, f.IsHomogeneous d ∧ ∀ j, φ j f = 0}
  obtain ⟨T, hTS, hT⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp
    (isNoetherianRing_iff_ideal_fg _ |>.mp MvPolynomial.isNoetherianRing (Ideal.span S))
  have hTS' : ∀ t ∈ T, ∃ d, t.IsHomogeneous d ∧ ∀ j, φ j t = 0 := fun t ht ↦ hTS ht
  choose! d hd hz using hTS'
  let w := T.sup d + 1
  have hw : ∀ t ∈ T, d t ≤ w := fun t ht ↦ (Finset.le_sup ht).trans (Nat.le_succ _)
  let E : Set (MvPolynomial (Fin M) k) :=
    (fun p : Fin M × MvPolynomial (Fin M) k ↦ X p.1 ^ (w - d p.2) * p.2) '' (Set.univ ×ˢ T)
  have hTE (i) (t) (ht : t ∈ T) : t ∈ Ideal.span E ⊔ Ideal.span {X i - 1} := by
    have e : t = X i ^ (w - d t) * t - t * (X i ^ (w - d t) - 1) := by ring
    rw [e]
    refine Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.subset_span ⟨(i, t), ⟨trivial, ht⟩, rfl⟩))
      (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (pow_sub_one_mem i _)))
  refine ⟨w, E, (Set.finite_univ.prod T.finite_toSet).image _, Nat.succ_pos _, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨i, t⟩, ⟨-, ht⟩, rfl⟩
    have e := (isHomogeneous_X_pow (R := k) i (w - d t)).mul (hd t ht)
    rwa [Nat.sub_add_cancel (hw t ht)] at e
  · rintro j _ ⟨⟨i, t⟩, ⟨-, ht⟩, rfl⟩
    simp only [map_mul, hz t ht j, mul_zero]
  · intro i f hf
    let g := X i * homogenize i f.totalDegree f
    have hgS : g ∈ S := by
      refine ⟨_, (isHomogeneous_X k i).mul (homogenize_isHomogeneous i _ f), fun j ↦ ?_⟩
      exact h i j _ _ (homogenize_isHomogeneous i _ f)
        ((map_homogenize (φ i) (h1 i) le_rfl).trans hf)
    have hg : g ∈ Ideal.span E ⊔ Ideal.span {X i - 1} := by
      have hle : Ideal.span S ≤ Ideal.span E ⊔ Ideal.span {X i - 1} := by
        have : Ideal.span S = Ideal.span (T : Set (MvPolynomial (Fin M) k)) := hT
        rw [this, Ideal.span_le]
        exact fun t ht ↦ hTE i t ht
      exact hle (Ideal.subset_span hgS)
    have e : f = g - (homogenize i f.totalDegree f * (X i - 1) +
        (homogenize i f.totalDegree f - f)) := by unfold g; ring
    rw [e]
    refine Ideal.sub_mem _ hg (Ideal.mem_sup_right (Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_)
      (homogenize_sub_mem i le_rfl)))
    exact Ideal.subset_span rfl

end

/-! ### The Jacobian criterion on a chart of a projective scheme -/

section

open MvPolynomial KaehlerDifferential TensorProduct

variable {k : Type*} [Field k] {M : ℕ} {B : Type*} [CommRing B] [Algebra k B]

/- The gradient of a polynomial at a tuple `r` of elements of a commutative `k`-algebra. -/
def gradientAt (r : Fin M → B) (e : MvPolynomial (Fin M) k) (j : Fin M) : B := aeval r (pderiv j e)

private theorem D_eq_sum (F : MvPolynomial (Fin M) k) :
    D k (MvPolynomial (Fin M) k) F = ∑ j, pderiv j F • D k (MvPolynomial (Fin M) k) (X j) := by
  conv_lhs => rw [← (mvPolynomialBasis k (Fin M)).sum_repr (D k _ F)]
  simp only [mvPolynomialBasis_repr_apply, mvPolynomialBasis_apply]

section Conormal

variable {r : Fin M → B} (hr : Function.Surjective (aeval (R := k) r)) {i : Fin M} (hi : r i = 1)
  {E : Set (MvPolynomial (Fin M) k)} (hE : ∀ e ∈ E, aeval r e = 0)
  (hker : ∀ f, aeval r f = 0 → f ∈ Ideal.span E ⊔ Ideal.span {X i - 1})

/- The linear map sending the `j`th basis vector to the differential of `r j`. -/
def diffMap (r : Fin M → B) : (Fin M → B) →ₗ[B] Ω[B⁄k] :=
  Fintype.linearCombination B fun j ↦ D k B (r j)

/- The image of `u` under `diffMap r` is the combination of the differentials of the `r j` with
coefficients `u j`. -/
theorem diffMap_apply (u : Fin M → B) : diffMap (k := k) r u = ∑ j, u j • D k B (r j) := rfl

/-- The map `diffMap r` sends the gradient of `e` at `r` to the differential of `e(r)`. -/
private theorem diffMap_gradientAt (e : MvPolynomial (Fin M) k) :
    diffMap (k := k) r (gradientAt r e) = D k B (aeval r e) := by
  let _ : Algebra (MvPolynomial (Fin M) k) B := (aeval r).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin M) k) B :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((aeval r).commutes c).symm
  have h := congrArg (KaehlerDifferential.map k k (MvPolynomial (Fin M) k) B) (D_eq_sum e)
  rw [map_D, map_sum] at h
  refine Eq.trans ?_ h.symm
  rw [diffMap_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [_root_.map_smul, map_D, ← algebraMap_smul B]
  change _ = aeval r (pderiv j e) • D k B (aeval r (X j))
  rw [aeval_X]; rfl

include hr hi hE hker in
/-- The relations between the differentials of the generators are generated by the gradients of
the equations and the relation `d (r i) = 0`. -/
private theorem mem_span_rows {u : Fin M → B} (hu : diffMap (k := k) r u = 0) :
    u ∈ Submodule.span B (gradientAt r '' E) ⊔ Submodule.span B {Pi.single i 1} := by
  let _ : Algebra (MvPolynomial (Fin M) k) B := (aeval r).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin M) k) B :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((aeval r).commutes c).symm
  have hsurj : Function.Surjective (algebraMap (MvPolynomial (Fin M) k) B) := hr
  let x : B ⊗[MvPolynomial (Fin M) k] Ω[MvPolynomial (Fin M) k⁄k] :=
    ∑ j, u j ⊗ₜ D k _ (X j)
  have hx : KaehlerDifferential.mapBaseChange k (MvPolynomial (Fin M) k) B x = 0 := by
    rw [← hu, diffMap_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mapBaseChange_tmul, map_D]
    change u j • D k B (aeval r (X j)) = _
    rw [aeval_X]
  obtain ⟨y, hy⟩ := (exact_kerCotangentToTensor_mapBaseChange k _ B hsurj x).mp hx
  obtain ⟨F, rfl⟩ := Ideal.toCotangent_surjective _ y
  rw [kerCotangentToTensor_toCotangent] at hy
  let b := (mvPolynomialBasis k (Fin M)).baseChange B
  have hcoord : u = gradientAt r F.1 := by
    funext j
    have h := DFunLike.congr_fun (congrArg b.repr hy) j
    simp only [x, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, b,
      Module.Basis.baseChange_repr_tmul, mvPolynomialBasis_repr_apply, pderiv_X] at h
    rw [Finset.sum_eq_single j (fun l _ hl ↦ by
      rw [Pi.single_eq_of_ne hl, zero_smul]) (fun h ↦ (h (Finset.mem_univ _)).elim),
      Pi.single_eq_same, one_smul, Algebra.smul_def, mul_one] at h
    exact h.symm
  rw [hcoord]
  have key : ∀ F ∈ Ideal.span E ⊔ Ideal.span {X i - 1}, aeval r F = 0 ∧
      gradientAt r F ∈ Submodule.span B (gradientAt r '' E) ⊔ Submodule.span B {Pi.single i 1} := by
    have hmul (g G : MvPolynomial (Fin M) k) (hG : aeval r G = 0) :
        gradientAt r (g * G) = aeval r g • gradientAt r G := by
      funext j
      simp only [gradientAt, pderiv_mul, map_add, map_mul, hG, mul_zero, zero_add, Pi.smul_apply,
        smul_eq_mul]
    have hadd (F G : MvPolynomial (Fin M) k) : gradientAt r (F + G) =
      gradientAt r F + gradientAt r G := by
      funext j; simp only [gradientAt, map_add, Pi.add_apply]
    intro F hF
    rw [← Ideal.span_union] at hF
    induction hF using Submodule.span_induction with
    | mem e he =>
      rcases he with he | he
      · exact ⟨hE e he, Submodule.mem_sup_left (Submodule.subset_span ⟨e, he, rfl⟩)⟩
      · rw [Set.mem_singleton_iff.mp he]
        refine ⟨by rw [map_sub, aeval_X, hi, map_one, sub_self],
          Submodule.mem_sup_right (Submodule.subset_span ?_)⟩
        rw [Set.mem_singleton_iff]
        funext j
        simp only [gradientAt, map_sub, pderiv_X, pderiv_one, sub_zero]
        rcases eq_or_ne j i with rfl | hj
        · simp
        · simp [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne' hj]
    | zero => exact ⟨map_zero _, by
        rw [show gradientAt r (0 : MvPolynomial (Fin M) k) = 0 by funext j; simp [gradientAt]]
        exact Submodule.zero_mem _⟩
    | add F G _ _ hF hG =>
      exact ⟨by rw [map_add, hF.1, hG.1, add_zero], by
        rw [hadd]; exact Submodule.add_mem _ hF.2 hG.2⟩
    | smul g G _ hG =>
      rw [smul_eq_mul]
      exact ⟨by rw [map_mul, hG.1, mul_zero], by
        rw [hmul g G hG.1]; exact Submodule.smul_mem _ _ hG.2⟩
  exact (key F.1 (hker _ F.2)).2

end Conormal

/- The differentials of generators of a commutative `k`-algebra generate its module of
differentials. -/
theorem diffMap_surjective {r : Fin M → B} (hr : Function.Surjective (aeval (R := k) r)) :
    Function.Surjective (diffMap (k := k) r) := by
  rw [← LinearMap.range_eq_top, ← top_le_iff, ← span_range_derivation k B, Submodule.span_le]
  rintro _ ⟨b, rfl⟩
  obtain ⟨F, rfl⟩ := hr b
  exact ⟨_, diffMap_gradientAt F⟩

section Rank

variable {κ : Type*} [Field κ] [Algebra B κ]

/-- The linear map sending the `j`th basis vector to the value of the differential of `r j` in the
fibre of the module of differentials. -/
private def diffMapAt (κ : Type*) [Field κ] [Algebra B κ] (r : Fin M → B) :
    (Fin M → κ) →ₗ[κ] κ ⊗[B] Ω[B⁄k] :=
  Fintype.linearCombination κ fun j ↦ (1 : κ) ⊗ₜ[B] D k B (r j)

private theorem diffMapAt_map (r u : Fin M → B) :
    diffMapAt (k := k) κ r (fun j ↦ algebraMap B κ (u j)) = 1 ⊗ₜ diffMap (k := k) r u := by
  rw [diffMap_apply, TensorProduct.tmul_sum]
  change ∑ j, algebraMap B κ (u j) • (1 : κ) ⊗ₜ[B] D k B (r j) = _
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [algebraMap_smul, TensorProduct.tmul_smul]

private theorem diffMapAt_surjective {r : Fin M → B} (hr : Function.Surjective (aeval (R := k) r)) :
    Function.Surjective (diffMapAt (k := k) κ r) := by
  rw [← LinearMap.range_eq_top, ← top_le_iff]
  rintro x -
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | tmul c y =>
    obtain ⟨u, rfl⟩ := diffMap_surjective hr y
    refine ⟨c • fun j ↦ algebraMap B κ (u j), ?_⟩
    rw [_root_.map_smul, diffMapAt_map, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private theorem map_single (i : Fin M) :
    (fun j ↦ algebraMap B κ ((Pi.single i 1 : Fin M → B) j)) = Pi.single i 1 := by
  rw [← Pi.single_op (fun _ ↦ algebraMap B κ) (fun _ ↦ map_zero _), map_one]

/- The span of the values in a field `κ` over `B` of the gradients at `r` of the polynomials in
`E`. -/
def rowsAt (κ : Type*) [Field κ] [Algebra B κ] (r : Fin M → B)
    (E : Set (MvPolynomial (Fin M) k)) : Submodule κ (Fin M → κ) :=
  Submodule.span κ ((fun e j ↦ algebraMap B κ (gradientAt r e j)) '' E)

variable {r : Fin M → B} (hr : Function.Surjective (aeval (R := k) r)) {i : Fin M} (hi : r i = 1)
  {E : Set (MvPolynomial (Fin M) k)} (hE : ∀ e ∈ E, aeval r e = 0)
  (hker : ∀ f, aeval r f = 0 → f ∈ Ideal.span E ⊔ Ideal.span {X i - 1})

include hr hi hE hker in
private theorem ker_diffMapAt : LinearMap.ker (diffMapAt (k := k) κ r) =
    rowsAt κ r E ⊔ Submodule.span κ {Pi.single i 1} := by
  refine le_antisymm ?_ (sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_))
  · let V := rowsAt κ r E ⊔ Submodule.span κ {Pi.single i 1}
    let g : (Fin M → B) →ₗ[B] (Fin M → κ) ⧸ V :=
      (V.mkQ.restrictScalars B).comp ((Algebra.linearMap B κ).compLeft (Fin M))
    have hg : LinearMap.ker (diffMap (k := k) r) ≤ LinearMap.ker g := by
      intro u hu
      have h := mem_span_rows hr hi hE hker hu
      refine (sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_) :
        Submodule.span B (gradientAt r '' E) ⊔ Submodule.span B {Pi.single i 1} ≤ LinearMap.ker g) h
      · rintro _ ⟨e, he, rfl⟩
        exact (Submodule.Quotient.mk_eq_zero _).mpr
          (Submodule.mem_sup_left (Submodule.subset_span ⟨e, he, rfl⟩))
      · rintro _ rfl
        refine (Submodule.Quotient.mk_eq_zero _).mpr
          (Submodule.mem_sup_right (Submodule.subset_span ?_))
        exact Set.mem_singleton_iff.mpr (map_single i)
    let l : Ω[B⁄k] →ₗ[B] (Fin M → κ) ⧸ V := ((LinearMap.ker (diffMap (k := k) r)).liftQ g hg).comp
      ((diffMap (k := k) r).quotKerEquivOfSurjective (diffMap_surjective hr)).symm.toLinearMap
    have hl (u : Fin M → B) : l (diffMap r u) = g u := by
      have e : ((diffMap (k := k) r).quotKerEquivOfSurjective (diffMap_surjective hr)).symm
          (diffMap r u) = Submodule.Quotient.mk u := by
        rw [LinearEquiv.symm_apply_eq]; rfl
      change Submodule.liftQ _ g hg _ = _
      rw [LinearEquiv.coe_coe, e]; rfl
    have key (u : Fin M → κ) : l.liftBaseChange κ (diffMapAt κ r u) = V.mkQ u := by
      have e : diffMapAt (k := k) κ r u = ∑ j, u j • (1 : κ) ⊗ₜ[B] D k B (r j) := rfl
      have e' (j : Fin M) : l (D k B (r j)) = V.mkQ (Pi.single j 1) := by
        have : D k B (r j) = diffMap (k := k) r (Pi.single j 1) := by
          rw [diffMap, Fintype.linearCombination_apply_single, one_smul]
        rw [this, hl]
        exact congrArg V.mkQ (map_single j)
      rw [e, map_sum]
      simp only [_root_.map_smul, LinearMap.liftBaseChange_tmul, one_smul, e']
      have hu : u = ∑ x, u x • (Pi.single x 1 : Fin M → κ) := by
        funext t; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hu, map_sum]
      simp only [_root_.map_smul]
    intro u hu
    have h := key u
    rw [LinearMap.mem_ker.mp hu, map_zero] at h
    exact (Submodule.Quotient.mk_eq_zero V).mp h.symm
  · rintro _ ⟨e, he, rfl⟩
    change diffMapAt κ r (fun j ↦ algebraMap B κ (gradientAt r e j)) = 0
    rw [diffMapAt_map, diffMap_gradientAt, hE e he, map_zero, TensorProduct.tmul_zero]
  · rintro _ rfl
    change diffMapAt κ r (Pi.single i 1) = 0
    rw [diffMapAt, Fintype.linearCombination_apply_single, hi, Derivation.map_one_eq_zero,
      TensorProduct.tmul_zero, smul_zero]

variable {w : ℕ} (hhom : ∀ e ∈ E, e.IsHomogeneous w)

/- Euler's relation: for `e` homogeneous of degree `w`, the pairing of `r` with the gradient of `e`
at `r` is `w • e(r)`. -/
theorem sum_mul_gradientAt {e : MvPolynomial (Fin M) k} (he : e.IsHomogeneous w) :
    ∑ j, r j * gradientAt r e j = w • aeval r e := by
  have h := congrArg (aeval r) he.sum_X_mul_pderiv
  simpa only [map_sum, map_mul, aeval_X, map_nsmul, gradientAt] using h

include hr hi hE hker hhom in
/- Let `r` be `M` generators of an algebra `B` with `r i = 1`, and let `E` be homogeneous
polynomials of one degree vanishing at `r` which generate, together with `X i - 1`, the relations
between the `r j`. At every point of `B` with values in a field `κ`, the dimension of the span of
the gradients of `E`, the dimension of the fibre of the differentials of `B` and one add up
to `M`. -/
theorem finrank_rowsAt :
    Module.finrank κ (rowsAt κ r E) + Module.finrank κ (κ ⊗[B] Ω[B⁄k]) + 1 = M := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (diffMapAt (k := k) κ r)
  rw [LinearMap.range_eq_top.mpr (diffMapAt_surjective hr), finrank_top, Module.finrank_fin_fun,
    ker_diffMapAt hr hi hE hker] at h1
  let χ : (Fin M → κ) →ₗ[κ] κ := Fintype.linearCombination κ fun j ↦ algebraMap B κ (r j)
  have hχ : rowsAt κ r E ≤ LinearMap.ker χ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨e, he, rfl⟩
    have h := congrArg (algebraMap B κ) (sum_mul_gradientAt (r := r) (hhom e he))
    rw [hE e he, smul_zero, map_zero, map_sum] at h
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← h]
    change ∑ j, algebraMap B κ (gradientAt r e j) • algebraMap B κ (r j) = _
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, mul_comm, smul_eq_mul]
  have hinf : rowsAt κ r E ⊓ Submodule.span κ {Pi.single i 1} = ⊥ := by
    rw [eq_bot_iff]
    rintro u ⟨hu, hu'⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu'
    have h := LinearMap.mem_ker.mp (hχ hu)
    rw [_root_.map_smul, Fintype.linearCombination_apply_single, hi, map_one, smul_eq_mul,
      smul_eq_mul, mul_one, mul_one] at h
    rw [h, zero_smul]; exact Submodule.zero_mem _
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (rowsAt κ r E)
    (Submodule.span κ {(Pi.single i 1 : Fin M → κ)})
  rw [hinf, finrank_bot, finrank_span_singleton (by
    intro h; simpa using congrFun h i)] at h2
  omega

end Rank

private theorem exists_mul_sup {R : Type*} [CommRing R] {E : Set R} [Fintype E] {I : Ideal R}
    {F c : R}
    (h : F ∈ I * (Ideal.span E ⊔ Ideal.span {c})) :
    ∃ (p : E → R) (b : R), (∀ e, p e ∈ I) ∧ F = ∑ e, p e * e.val + b * c := by
  rw [Ideal.mul_sup] at h
  obtain ⟨F₁, h₁, F₂, h₂, rfl⟩ := Submodule.mem_sup.mp h
  have h₂' : F₂ ∈ Ideal.span {c} := Ideal.mul_le_right h₂
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp h₂'
  have h₁' : F₁ ∈ I • Submodule.span R (Set.range fun e : E ↦ e.val) := by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq]
    exact h₁
  obtain ⟨p, hp, rfl⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum I _ F₁).mp h₁'
  refine ⟨p, b, hp, ?_⟩
  congr 1
  exact Finsupp.sum_fintype _ _ fun e ↦ zero_smul R e.val

section Fibre

variable {r : Fin M → B} (hr : Function.Surjective (aeval (R := k) r)) {i : Fin M} (hi : r i = 1)
  {E : Set (MvPolynomial (Fin M) k)} (hE : ∀ e ∈ E, aeval r e = 0)
  (hker : ∀ f, aeval r f = 0 → f ∈ Ideal.span E ⊔ Ideal.span {X i - 1})
  {w : ℕ} (hhom : ∀ e ∈ E, e.IsHomogeneous w)

include hr in
/-- A relation between the generators of a smooth algebra whose gradient vanishes at a point lies
in the product of the ideal of the point and the ideal of relations. -/
private theorem mem_mul_ker [Algebra.FormallySmooth k B] (𝔪 : Ideal B) {F : MvPolynomial (Fin M) k}
    (hF : aeval r F = 0) (hd : ∀ j, gradientAt r F j ∈ 𝔪) :
    F ∈ 𝔪.comap (aeval (R := k) r) *
      RingHom.ker (RingHomClass.toRingHom (aeval (R := k) r)) := by
  let _ : Algebra (MvPolynomial (Fin M) k) B := (aeval r).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin M) k) B :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((aeval r).commutes c).symm
  let I : Ideal (MvPolynomial (Fin M) k) := RingHom.ker (algebraMap (MvPolynomial (Fin M) k) B)
  obtain ⟨l, hl⟩ := (Algebra.FormallySmooth.iff_split_injection (R := k)
    (P := MvPolynomial (Fin M) k) (A := B) hr).mp inferInstance
  choose G hG using fun j ↦ I.toCotangent_surjective
    (l ((1 : B) ⊗ₜ D k (MvPolynomial (Fin M) k) (X j)))
  have hFI : F ∈ I := hF
  have h : I.toCotangent (⟨F, hFI⟩ - ∑ j, pderiv j F • G j) = 0 := by
    rw [map_sub, map_sum, sub_eq_zero]
    have e := LinearMap.congr_fun hl (I.toCotangent ⟨F, hFI⟩)
    rw [LinearMap.comp_apply, kerCotangentToTensor_toCotangent, LinearMap.id_apply] at e
    rw [← e, D_eq_sum, TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TensorProduct.tmul_smul, _root_.map_smul, _root_.map_smul, hG]
  rw [Ideal.toCotangent_eq_zero, pow_two] at h
  have hle : I ≤ 𝔪.comap (aeval (R := k) r) := fun f hf ↦ by
    change aeval r f ∈ 𝔪
    rw [show aeval r f = 0 from hf]
    exact Ideal.zero_mem _
  have e : F = (F - ∑ j, pderiv j F * (G j).1) + ∑ j, pderiv j F * (G j).1 := by ring
  rw [e]
  refine Ideal.add_mem _ (Ideal.mul_mono_left hle ?_) (Ideal.sum_mem _ fun j _ ↦
    Ideal.mul_mem_mul (hd j) (G j).2)
  have h' : F - ∑ j, pderiv j F * (G j).1 ∈ I * I := by
    simpa only [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
      smul_eq_mul] using h
  exact h'

variable [Fintype E]

include hhom in
/-- Homogenizing an expression of a homogeneous polynomial in terms of homogeneous equations and
`X i - 1`. -/
private theorem exists_homogeneous_relation [Infinite k] {F : MvPolynomial (Fin M) k}
    (hF : F.IsHomogeneous w) (a : E → MvPolynomial (Fin M) k) (b : MvPolynomial (Fin M) k)
    (h : F = ∑ e, a e * e.val + b * (X i - 1)) :
    ∃ (N : ℕ) (a' : E → MvPolynomial (Fin M) k), X i ^ N * F = ∑ e, a' e * e.val ∧
      ∀ e (z : Fin M → k), z i ≠ 0 →
        eval z (a' e) = z i ^ N * eval (fun j ↦ (z i)⁻¹ * z j) (a e) := by
  let N := Finset.univ.sup fun e ↦ (a e).totalDegree
  have hN (e : E) : (a e).totalDegree ≤ N :=
    Finset.le_sup (f := fun e ↦ (a e).totalDegree) (Finset.mem_univ e)
  refine ⟨N, fun e ↦ homogenize i N (a e), ?_, fun e z hz ↦ eval_homogenize hz (hN e)⟩
  apply mul_left_cancel₀ (X_ne_zero (R := k) i)
  apply MvPolynomial.funext
  intro z
  have hX (G : MvPolynomial (Fin M) k) : eval z (X i * G) = z i * eval z G := by
    rw [map_mul, eval_X]
  rw [hX, hX]
  by_cases hz : z i = 0
  · rw [hz, zero_mul, zero_mul]
  congr 1
  let z' : Fin M → k := fun j ↦ (z i)⁻¹ * z j
  have hz' : z = z i • z' := by
    funext j; simp only [z', Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hz]
  have hzi : z' i = 1 := inv_mul_cancel₀ hz
  have hsc {G : MvPolynomial (Fin M) k} (hG : G.IsHomogeneous w) :
      eval z G = z i ^ w * eval z' G := by
    conv_lhs => rw [hz']
    exact hG.eval_smul _ _
  have hz'' : eval z' F = ∑ e, eval z' (a e) * eval z' e.val := by
    conv_lhs => rw [h]
    simp only [map_add, map_sum, map_mul, map_sub, eval_X, hzi, map_one, sub_self, mul_zero,
      add_zero]
  simp only [map_mul, map_pow, eval_X, map_sum, eval_homogenize hz (hN _), hsc hF, hz'',
    hsc (hhom _ (Subtype.property _)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by ring

variable (ε : B →ₐ[k] k) {z : Fin M → k} {c : k} (hc : c ≠ 0) (hz : ∀ j, z j = c * ε (r j))

include hz in
/- Let `z` be `c` times the values of `r` under a homomorphism `ε : B → k` of `k`-algebras. A
homogeneous polynomial `F` of degree `d` takes at `z` the value `c ^ d * ε (F(r))`. -/
theorem eval_point (F : MvPolynomial (Fin M) k) {d : ℕ} (hF : F.IsHomogeneous d) :
    eval z F = c ^ d * ε (aeval r F) := by
  have e : z = c • fun j ↦ ε (r j) := funext hz
  rw [e, hF.eval_smul, comp_aeval_apply, aeval_eq_eval]

include hr hi hE hker hhom hc hz in
/-- If `B` is formally smooth, then at a nonzero multiple of a `k`-point of `B` the fibre of the
normal module lies in the span of the columns of the Jacobian. -/
private theorem fibre_le_span [Infinite k] [Algebra.FormallySmooth k B] :
    fibre E z ≤ Submodule.span k (Set.range (column E z)) := by
  classical
  intro v hv
  by_contra hn
  obtain ⟨l, hl, hl'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  let a (e : E) : k := l (Pi.single e 1)
  have hla (u : E → k) : l u = ∑ e, a e * u e := by
    conv_lhs => rw [show u = ∑ e, u e • (Pi.single e 1 : E → k) by
      funext t; simp [Finset.sum_apply, Pi.single_apply]]
    simp only [map_sum, _root_.map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun e _ ↦ mul_comm _ _
  have hcol (j : Fin M) : ∑ e, a e * eval z (pderiv j e.val) = 0 := by
    have h : l (column E z j) = 0 := by
      have := Submodule.mem_map_of_mem (f := l) (Submodule.subset_span (Set.mem_range_self j) :
        column E z j ∈ Submodule.span k (Set.range (column E z)))
      rwa [hl', Submodule.mem_bot] at this
    simpa only [hla, column_apply] using h
  let F : MvPolynomial (Fin M) k := ∑ e : E, C (a e) * e.val
  have hFh : F.IsHomogeneous w := IsHomogeneous.sum _ _ _ fun e _ ↦ (hhom e e.2).C_mul _
  have hF0 : aeval r F = 0 := by
    simp only [F, map_sum, map_mul, hE _ (Subtype.property _), mul_zero, Finset.sum_const_zero]
  have hzi : z i = c := by rw [hz, hi, map_one, mul_one]
  have hd (j : Fin M) : gradientAt r F j ∈ RingHom.ker ε.toRingHom := by
    have h := eval_point ε hz (pderiv j F) (hFh.pderiv (i := j))
    have h0 : eval z (pderiv j F) = 0 := by
      rw [← hcol j]
      simp only [F, map_sum, pderiv_C_mul, map_mul, eval_C]
    rw [h0] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hc)
  have hmem := mem_mul_ker hr (RingHom.ker ε.toRingHom) hF0 hd
  have hker' : RingHom.ker (RingHomClass.toRingHom (aeval (R := k) r)) ≤
      Ideal.span E ⊔ Ideal.span {X i - 1} := hker
  have hmem' := Ideal.mul_mono_right hker' hmem
  obtain ⟨p, b, hp, hF⟩ := exists_mul_sup hmem'
  obtain ⟨N, a', hrel, ha'⟩ := exists_homogeneous_relation (i := i) hhom hFh p b hF
  have hz0 : z i ≠ 0 := hzi ▸ hc
  have hv0 := mem_fibre.mp hv (fun e ↦ X i ^ N * C (a e) - a' e) (by
    simp only [sub_mul, Finset.sum_sub_distrib, ← hrel, F, Finset.mul_sum, mul_assoc, sub_self])
  have ha0 (e : E) : eval z (a' e) = 0 := by
    rw [ha' e z hz0]
    have e' : (fun j ↦ (z i)⁻¹ * z j) = fun j ↦ ε (r j) := by
      funext j; rw [hzi, hz, inv_mul_cancel_left₀ hc]
    have h : ε (aeval r (p e)) = 0 := hp e
    rw [e']
    rw [comp_aeval_apply, aeval_eq_eval] at h
    rw [h, mul_zero]
  simp only [map_sub, map_mul, map_pow, eval_X, eval_C, ha0, sub_zero, mul_assoc,
    ← Finset.mul_sum] at hv0
  apply hl
  rw [hla]
  exact (mul_eq_zero.mp hv0).resolve_left (pow_ne_zero _ hz0)

include hr hi hE hker hhom hc hz in
/-- Let `r` be generators of a formally smooth algebra `B` over an infinite field with `r i = 1`,
and let `E` be finitely many homogeneous polynomials of one degree vanishing at `r` which generate,
together with `X i - 1`, the relations between the `r j`. At a nonzero multiple `z` of a `k`-point
of `B`, the fibre of the normal module of `E` is the span of the columns of the Jacobian. -/
private theorem fibre_eq_span [Infinite k] [Algebra.FormallySmooth k B] :
    fibre E z = Submodule.span k (Set.range (column E z)) := by
  refine le_antisymm (fibre_le_span hr hi hE hker hhom ε hc hz) (Submodule.span_le.mpr ?_)
  rintro _ ⟨j, rfl⟩
  refine column_mem_fibre (fun e he ↦ ?_) j
  rw [eval_point ε hz e (hhom e he), hE e he, map_zero, mul_zero]

include hr hi hE hker hhom hc hz in
/-- Let `r` be `M` generators of a formally smooth algebra `B` over an infinite field with
`r i = 1`, and let `E` be finitely many homogeneous polynomials of one degree vanishing at `r` which
generate, together with `X i - 1`, the relations between the `r j`. At a nonzero multiple `z` of a
`k`-point of `B`, the dimensions of the fibre of the normal module of `E` at `z` and of the fibre of
the differentials of `B` at the point, and one, add up to `M`. -/
private theorem finrank_fibre [Infinite k] [Algebra.FormallySmooth k B] [Algebra B k]
    (hε : ∀ b, algebraMap B k b = ε b) :
    Module.finrank k (fibre E z) + Module.finrank k (k ⊗[B] Ω[B⁄k]) + 1 = M := by
  classical
  let A : Matrix E (Fin M) k := Matrix.of fun e j ↦ column E z j e
  have h1 : Module.finrank k (fibre E z) = A.rank := by
    rw [fibre_eq_span hr hi hE hker hhom ε hc hz, ← A.finrank_span_range_col]
    rfl
  have h2 : Submodule.span k (Set.range A.row) = rowsAt k r E := by
    have he (e : E) : A.row e = c ^ (w - 1) • fun j ↦ algebraMap B k (gradientAt r e.val j) := by
      funext j
      change column E z j e = _
      rw [column_apply, eval_point ε hz _ ((hhom e e.2).pderiv (i := j)), Pi.smul_apply, hε,
        smul_eq_mul]
      rfl
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨e, rfl⟩
      rw [he]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, e.2, rfl⟩)
    · rintro _ ⟨e, he', rfl⟩
      have h := Submodule.smul_mem _ (c ^ (w - 1))⁻¹
        (Submodule.subset_span (R := k) (Set.mem_range_self (f := A.row) ⟨e, he'⟩))
      rwa [he, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hc), one_smul] at h
  rw [h1, A.rank_eq_finrank_span_row, h2]
  exact finrank_rowsAt hr hi hE hker hhom

end Fibre

end

/-! ### Functions on affine opens of a smooth variety -/

section

open TensorProduct

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}

private theorem smooth_sections [Smooth X.hom] {U : X.left.Opens} (hU : IsAffineOpen U) :
    (X.hom.constToPresheaf.app (op U)).hom.Smooth := by
  have h := X.hom.smooth_appLE (isAffineOpen_top (Spec (.of k))) hU (by simp)
  change ((Scheme.ΓSpecIso (.of k)).inv ≫ X.hom.appLE ⊤ U _).hom.Smooth
  rw [CommRingCat.hom_comp]
  exact (RingHom.Smooth.of_bijective (f := (Scheme.ΓSpecIso (.of k)).inv.hom)
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv)).comp h

/-- The functions on an affine open subset of a smooth scheme over a field form a formally smooth
algebra. -/
private theorem formallySmooth_sections [Smooth X.hom] {U : X.left.Opens} (hU : IsAffineOpen U) :
    letI := X.hom.sectionsAlgebra U
    Algebra.FormallySmooth k Γ(X.left, U) :=
  (smooth_sections hU).formallySmooth

/- On an affine open subset of a scheme smooth of relative dimension `n` over a field `k`, the
fibre of the differentials of the functions at every `k`-point has dimension `n`. -/
theorem finrank_cotangent (n : ℕ) [SmoothOfRelativeDimension n X.hom] {U : X.left.Opens}
    (hU : IsAffineOpen U) (ε : letI := X.hom.sectionsAlgebra U; Γ(X.left, U) →ₐ[k] k) :
    letI := X.hom.sectionsAlgebra U; letI := ε.toRingHom.toAlgebra
    Module.finrank k (k ⊗[Γ(X.left, U)] Ω[Γ(X.left, U)⁄k]) = n := by
  let := X.hom.sectionsAlgebra U
  let := ε.toRingHom.toAlgebra
  let φ := X.hom.appLE ⊤ U (by simp)
  obtain ⟨s, hs, hst⟩ := HasRingHomProperty.appLE (P := @SmoothOfRelativeDimension n) X.hom
    inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ (by simp)
  obtain ⟨t, ht, hεt⟩ : ∃ t ∈ s, ε t ≠ 0 := by
    by_contra! h
    have hle : Ideal.span s ≤ RingHom.ker ε.toRingHom := Ideal.span_le.mpr fun t ht ↦ h t ht
    rw [hs] at hle
    have h1 := hle (Submodule.mem_top : (1 : Γ(X.left, U)) ∈ ⊤)
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  let Bt := Localization.Away t
  let εt : Bt →+* k := IsLocalization.Away.lift t (isUnit_iff_ne_zero.mpr hεt)
  let : Algebra Bt k := εt.toAlgebra
  have : IsScalarTower Γ(X.left, U) Bt k := IsScalarTower.of_algebraMap_eq fun b ↦
    (IsLocalization.Away.lift_eq t (isUnit_iff_ne_zero.mpr hεt) b).symm
  have : Nontrivial Bt := εt.domain_nontrivial
  let R' := Γ(Spec (CommRingCat.of k), ⊤)
  let : Algebra R' Bt := ((algebraMap Γ(X.left, U) Bt).comp φ.hom).toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension n R' Bt := hst t ht
  have : Algebra.IsStandardSmooth R' Bt :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  let : Algebra k R' := (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.toAlgebra
  have : IsScalarTower k R' Bt := IsScalarTower.of_algebraMap_eq fun c ↦ rfl
  have : Algebra.FormallyUnramified k R' :=
    RingHom.FormallyUnramified.of_surjective (f := (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2
  have : Algebra.FormallyEtale Γ(X.left, U) Bt :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers t)
  let e₁ := AlgebraTensorModule.cancelBaseChange Γ(X.left, U) Bt k k Ω[Γ(X.left, U)⁄k]
  let e₂ := AlgebraTensorModule.congr (LinearEquiv.refl k k)
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k Γ(X.left, U) Bt)
  let e₃ := AlgebraTensorModule.congr (LinearEquiv.refl k k)
    (KaehlerDifferential.linearEquivOfFormallyUnramified k R' Bt)
  rw [← e₁.finrank_eq, e₂.finrank_eq, e₃.finrank_eq, Module.finrank_baseChange]
  have h := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential n (R := R')
    (S := Bt)
  rw [← Module.finrank_eq_rank] at h
  exact_mod_cast h

end

/-! ### Values of systems in local frames -/

section

open _root_.AlgebraicGeometry.Scheme.Modules CoherentCurveLinearSeries
open ProjectiveLineSystems NumericalCurveCones
open ModuleTensorPullbackSections (app_res)

section Powers

variable {Y : Scheme.{u}}

/- For a line bundle `A`, there are maps from the sections of `A` to the sections of its `m`th
power which send frames to frames, multiply by `a ^ m` when the section is multiplied by `a`, and
commute with restriction. -/
theorem exists_powers (A : LineBundle Y) (m : ℕ) :
    ∃ pw : ∀ U : Y.Opens, Γ(A.val, U) → Γ((powerLine A m).val, U),
      (∀ U s, IsFrameOn s U → IsFrameOn (pw U s) U) ∧
      (∀ U (a : Γ(Y, U)) s, pw U (a • s) = a ^ m • pw U s) ∧
      ∀ {U V : Y.Opens} (h : V ≤ U) s, resM h (pw U s) = pw V (resM h s) := by
  induction m with
  | zero =>
    refine ⟨fun U _ ↦ (1 : Γ(Y, U)), fun U _ _ ↦ isFrameOn_one U, ?_, ?_⟩
    · intro U a s
      rw [pow_zero]
      exact (one_smul Γ(Y, U) (1 : Γ(Y, U))).symm
    · intro U V h s
      exact resR_one h
  | succ m ih =>
    obtain ⟨pw, hf, hs, hr⟩ := ih
    let e := (moduleTensorIso (powerLine A m).val A.val).symm
    refine ⟨fun U s ↦ e.hom.app U (tensorSections (pw U s) s),
      fun U s h ↦ isFrameOn_iso e ((hf U s h).tensorSections h), ?_, ?_⟩
    · intro U a s
      change e.hom.app U (tensorSections (pw U (a • s)) (a • s)) =
        a ^ (m + 1) • e.hom.app U (tensorSections (pw U s) s)
      rw [hs, tensorSections_smul_left, tensorSections_smul_right, smul_smul, pow_succ,
        Hom.app_smul]
    · intro U V h s
      refine (app_res e.hom h (tensorSections (pw U s) s)).symm.trans ?_
      apply congrArg (e.hom.app V)
      exact (map_homOfLE_tensorSections h (pw U s) s).trans
        (congrArg (fun w ↦ tensorSections w (resM h s)) (hr h s))

end Powers

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}

/- Let the scalars `β i` be the values at a point of the coefficients of the sections of a
basepoint-free system in a local frame near the point. The projective coordinates of the point in
the system are a nonzero multiple of `β`. -/
theorem exists_scale {L : LineBundle X.left} {T : System (X := X) L} {x : X.left}
    {y : Fin T.size → k} (hy : Evaluates T x y) {W : X.left.Opens} (hx : x ∈ W) {φ : Γ(L.val, W)}
    (hφ : IsFrameOn φ W) {a : Fin T.size → Γ(X.left, W)}
    (ha : ∀ i, resM (le_top : W ≤ ⊤) (T.s i) = a i • φ) {β : Fin T.size → k}
    (hβ : ∀ i, scalarAt X x (β i) = (X.left.evaluation W x hx).hom (a i)) :
    ∃ s : k, s ≠ 0 ∧ ∀ i, y i = s * β i := by
  obtain ⟨j, hj, hyj⟩ := hy.1
  have hbj : β j ≠ 0 := by
    have h := (frame_iff hφ (ha j) x hx).mp hj
    rw [← X.left.evaluation_ne_zero_iff_mem_basicOpen x hx] at h
    exact fun he ↦ h ((hβ j).symm.trans (by rw [he, map_zero]))
  refine ⟨y j / β j, div_ne_zero hyj hbj, fun i ↦ ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff hbj]
  let g := globalScalarMap X.hom
  have h : resM (le_top : W ≤ ⊤) (g (y i) • T.s j - g (y j) • T.s i) =
      (resR le_top (g (y i)) * a j - resR le_top (g (y j)) * a i) • φ := by
    rw [show resM (le_top : W ≤ ⊤) (g (y i) • T.s j - g (y j) • T.s i) =
      resM le_top (g (y i) • T.s j) - resM le_top (g (y j) • T.s i) from map_sub _ _ _,
      resM_smul, resM_smul, ha j, ha i, smul_smul, smul_smul, sub_smul]
  have he := (X.left.evaluation_eq_zero_iff_notMem_basicOpen x hx _).mpr
    (mt (frame_iff hφ h x hx).mpr (not_not.mpr (hy.2 i j)))
  change (X.left.evaluation W x hx).hom (_ - _) = 0 at he
  rw [map_sub, map_mul, map_mul, eval_res, eval_res, sub_eq_zero] at he
  apply (scalarAt X x).injective
  rw [map_mul, map_mul, hβ, hβ]
  exact he

/- Let `z` be the projective coordinates in `k`, in a system with embedding charts, of a point of
the chart of the `c`th section. Then `z c ≠ 0`, and `z` is `z c` times the values of the ratios
under a homomorphism of `k`-algebras to `k` which computes the values at the point of all functions
on the chart. -/
theorem exists_point_chart {A : LineBundle X.left} {S : System (X := X) A} (hS : EmbeddingCharts S)
    {x : X.left} {z : Fin S.size → k} (hz : Evaluates S x z) {c : Fin S.size}
    (hx : x ∈ chart (S.s c)) : z c ≠ 0 ∧
      ∃ ε : (letI := X.hom.sectionsAlgebra (chart (S.s c)); Γ(X.left, chart (S.s c)) →ₐ[k] k),
        (∀ l, z l = z c * ε (hS.ρ c l)) ∧
        ∀ b, scalarAt X x (ε b) = (X.left.evaluation (chart (S.s c)) x hx).hom b := by
  have hzc := hz.ne_zero c (mem_chart_iff.mp hx)
  let _ := X.hom.sectionsAlgebra (chart (S.s c))
  let _ : Algebra k (X.left.residueField x) := (scalarAt X x).toAlgebra
  let ι := Algebra.ofId k (X.left.residueField x)
  let ev : Γ(X.left, chart (S.s c)) →ₐ[k] X.left.residueField x :=
    { (X.left.evaluation (chart (S.s c)) x hx).hom with
      commutes' := fun a ↦ by
        change (X.left.evaluation _ x hx).hom (resR le_top (globalScalarMap X.hom a)) = _
        rw [eval_res]
        rfl }
  have hv (l : Fin S.size) : ev (hS.ρ c l) = ι (z l / z c) := by
    apply mul_left_cancel₀ ((map_ne_zero_iff _ (scalarAt X x).injective).mpr hzc)
    change _ = scalarAt X x (z c) * scalarAt X x (z l / z c)
    rw [← map_mul, mul_div_cancel₀ _ hzc]
    exact hz.ratio (isFrameOn_chart (S.s c)) hx l (hS.ratio c l)
  have he (b) : ev b ∈ ι.range := by
    obtain ⟨p, rfl⟩ := hS.generated c b
    refine ⟨MvPolynomial.aeval (fun l ↦ z l / z c) p, ?_⟩
    change ι (MvPolynomial.aeval _ p) = ev (MvPolynomial.aeval _ p)
    rw [MvPolynomial.comp_aeval_apply _ ι, MvPolynomial.comp_aeval_apply _ ev, funext hv]
  let e := AlgEquiv.ofInjective ι (scalarAt X x).injective
  let ε := e.symm.toAlgHom.comp (ev.codRestrict ι.range he)
  have hε (b) : scalarAt X x (ε b) = ev b :=
    congrArg Subtype.val (e.apply_symm_apply (ev.codRestrict ι.range he b))
  refine ⟨hzc, ε, fun l ↦ ?_, hε⟩
  apply (scalarAt X x).injective
  rw [map_mul, hε]
  exact (hz.ratio (isFrameOn_chart (S.s c)) hx l (hS.ratio c l)).symm

end

/-! ### Cone equations from embedding charts -/

section

open CoherentCurveLinearSeries ProjectiveLineSystems NumericalCurveCones

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {A : LineBundle X.left}
  {S : System (X := X) A}

/- `E` is a finite set of homogeneous polynomials of one positive degree `w` which vanish at the
ratios on every chart and generate, together with `X c - 1`, the relations between the ratios on the
chart of the `c`th section. -/
structure ChartEquations (hS : EmbeddingCharts S) (E : Set (MvPolynomial (Fin S.size) k))
    (w : ℕ) : Prop where
  /-- There are finitely many equations. -/
  finite : E.Finite
  /-- The degree of the equations is positive. -/
  positive : 0 < w
  /-- The equations are homogeneous of degree `w`. -/
  homogeneous : ∀ e ∈ E, e.IsHomogeneous w
  /-- The equations vanish at the ratios on every chart. -/
  zero : ∀ c, ∀ e ∈ E, letI := X.hom.sectionsAlgebra (chart (S.s c))
    MvPolynomial.aeval (hS.ρ c) e = 0
  /-- A polynomial vanishing at the ratios on the chart of the `c`th section is in the ideal
  generated by the equations and `X c - 1`. -/
  ker : ∀ c f, (letI := X.hom.sectionsAlgebra (chart (S.s c))
    MvPolynomial.aeval (hS.ρ c) f = 0) → f ∈ Ideal.span E ⊔ Ideal.span {MvPolynomial.X c - 1}

/- On an integral scheme, every system with embedding charts has chart equations of some degree. -/
theorem exists_chartEquations [IsIntegral X.left] (hS : EmbeddingCharts S) :
    ∃ E w, ChartEquations hS E w := by
  let _ (c : Fin S.size) : Algebra k Γ(X.left, chart (S.s c)) :=
    X.hom.sectionsAlgebra _
  have hcompat : ∀ (i j : Fin S.size) (f : MvPolynomial (Fin S.size) k) (d : ℕ),
      f.IsHomogeneous d → MvPolynomial.aeval (hS.ρ i) f = 0 →
        MvPolynomial.aeval (hS.ρ j) (MvPolynomial.X i * f) = 0 := by
    intro i j f d hf h0
    rw [map_mul, MvPolynomial.aeval_X]
    let V := chart (S.s i) ⊓ chart (S.s j)
    have hi : V ≤ chart (S.s i) := inf_le_left
    have hj : V ≤ chart (S.s j) := inf_le_right
    by_cases hV : (V : Set X.left).Nonempty
    · have : Nonempty V := ⟨⟨hV.some, hV.some_mem⟩⟩
      suffices h : MvPolynomial.aeval (hS.ρ j) f = 0 by rw [h, mul_zero]
      apply map_injective_of_isIntegral _ (homOfLE hj)
      change resR hj _ = resR hj 0
      rw [resR_zero]
      let _ := X.hom.sectionsAlgebra V
      have e1 : resR hj (MvPolynomial.aeval (hS.ρ j) f) =
          MvPolynomial.aeval (fun l ↦ resR hj (hS.ρ j l)) f :=
        MvPolynomial.comp_aeval_apply (hS.ρ j) (X.hom.sectionsRestrictAlgHom hj) f
      have e2 : resR hi (MvPolynomial.aeval (hS.ρ i) f) =
          MvPolynomial.aeval (fun l ↦ resR hi (hS.ρ i l)) f :=
        MvPolynomial.comp_aeval_apply (hS.ρ i) (X.hom.sectionsRestrictAlgHom hi) f
      have e3 : (fun l ↦ resR hj (hS.ρ j l)) =
          fun l ↦ resR hj (hS.ρ j i) * resR hi (hS.ρ i l) :=
        funext fun l ↦ (hS.ρ_mul hj hi l).symm
      have h0' : MvPolynomial.aeval (hS.ρ i) f = 0 := h0
      rw [e1, e3, MvPolynomial.aeval_def, eval₂_const_mul_of_isHomogeneous hf,
        ← MvPolynomial.aeval_def, ← e2, h0', resR_zero, mul_zero]
    · have hb : X.left.basicOpen (hS.ρ j i) = ⊥ := by
        rw [hS.basicOpen_ρ, inf_comm]
        exact TopologicalSpace.Opens.ext (Set.not_nonempty_iff_eq_empty.mp hV)
      rw [(basicOpen_eq_bot_iff _).mp hb, zero_mul]
  obtain ⟨w, E, hfin, hw, hhom, hzero, hker⟩ := exists_equations (k := k) (M := S.size)
    (B := fun c ↦ Γ(X.left, chart (S.s c))) (fun c ↦ MvPolynomial.aeval (hS.ρ c))
    (fun c ↦ (MvPolynomial.aeval_X _ _).trans (hS.ρ_self c)) hcompat
  exact ⟨E, w, ⟨hfin, hw, hhom, hzero, hker⟩⟩

/- Every multiple of the projective coordinates of a point solves the chart equations. -/
theorem solves_of_charts {hS : EmbeddingCharts S} {E w}
    (hE : ChartEquations hS E w) (x : X.left) (v : Fin S.size → k) (hv : Evaluates S x v) (c : k) :
    Solves E (RingHom.id k) (fun i ↦ c * v i) := by
  intro e he
  obtain ⟨d, hd, -⟩ := hv.1
  let _ := X.hom.sectionsAlgebra (chart (S.s d))
  have hx : x ∈ chart (S.s d) := mem_chart_iff.mpr hd
  have hv' (l : Fin S.size) : scalarAt X x (v d) *
      (X.left.evaluation (chart (S.s d)) x hx).hom (hS.ρ d l) = scalarAt X x (v l) :=
    hv.ratio (isFrameOn_chart (S.s d)) hx l (hS.ratio d l)
  let _ : Algebra k (X.left.residueField x) := (scalarAt X x).toAlgebra
  let ev : Γ(X.left, chart (S.s d)) →ₐ[k] X.left.residueField x :=
    { (X.left.evaluation (chart (S.s d)) x hx).hom with
      commutes' := fun a ↦ by
        change (X.left.evaluation _ x hx).hom (resR le_top (globalScalarMap X.hom a)) = _
        rw [eval_res]
        rfl }
  have h1 : MvPolynomial.eval₂ (RingHom.id k) (fun i ↦ c * v i) e =
      c ^ w * MvPolynomial.eval v e := (hE.homogeneous e he).eval_smul c v
  rw [h1]
  suffices h : MvPolynomial.eval v e = 0 by rw [h, mul_zero]
  apply (scalarAt X x).injective
  rw [map_zero]
  have h2 : scalarAt X x (MvPolynomial.eval v e) =
      MvPolynomial.aeval (fun l ↦ scalarAt X x (v l)) e :=
    (MvPolynomial.map_eval _ _ _).trans (MvPolynomial.eval_map _ _ _)
  have h3 : (fun l ↦ scalarAt X x (v l)) = fun l ↦ scalarAt X x (v d) * ev (hS.ρ d l) :=
    funext fun l ↦ (hv' l).symm
  rw [h2, h3, MvPolynomial.aeval_def, eval₂_const_mul_of_isHomogeneous (hE.homogeneous e he),
    ← MvPolynomial.aeval_def,
    ← MvPolynomial.comp_aeval_apply ev (f := hS.ρ d),
    show MvPolynomial.aeval (hS.ρ d) e = 0 from hE.zero d e he, map_zero, mul_zero]

private theorem solves_rename {a b : ℕ} {E : Set (MvPolynomial (Fin a) k)} (e : Fin a ≃ Fin b)
    {y : Fin a → k} (h : Solves E (RingHom.id k) y) :
    Solves (MvPolynomial.rename e '' E) (RingHom.id k) (y ∘ e.symm) := by
  rintro _ ⟨f, hf, rfl⟩
  rw [MvPolynomial.eval₂_rename]
  convert h f hf
  funext i
  simp

/- Let `X` be integral and proper over an algebraically closed field. When all multiples of the
values of a primitive tuple of polynomials of degree `d` solve the chart equations, some curve of
genus zero on `X` has degree `d` for the line bundle. -/
theorem realizes_of_charts [IsAlgClosed k] [IsIntegral X.left] [IsProper X.hom]
    {hS : EmbeddingCharts S} {E w} (hE : ChartEquations hS E w) (d : ℕ)
    (p : Fin S.size → Polynomial k) (hp : Primitive p d)
    (hs : ∀ t c, Solves E (RingHom.id k) (fun i ↦ c * (p i).eval t)) :
    ∃ C : Curve X, genus C.source.hom = 0 ∧ curveDegrees C A = d := by
  obtain ⟨x₀⟩ : Nonempty X.left := inferInstance
  obtain ⟨i₀, -⟩ := S.free x₀
  obtain ⟨m, hm⟩ : ∃ m, S.size = m + 1 := ⟨S.size - 1, by have := i₀.2; omega⟩
  let e : Fin S.size ≃ Fin (m + 1) := finCongr hm
  let R := hS.ratios e
  have hgen (c : Fin (m + 1)) : letI := X.hom.sectionsAlgebra (R.U c)
      Function.Surjective (MvPolynomial.aeval (R := k) (R.r c)) := by
    let _ := X.hom.sectionsAlgebra (R.U c)
    intro b
    obtain ⟨f, rfl⟩ := hS.generated (e.symm c) b
    refine ⟨MvPolynomial.rename e f, ?_⟩
    rw [MvPolynomial.aeval_rename]
    rfl
  have hE' : ∀ f ∈ MvPolynomial.rename e '' E, ∃ w', 0 < w' ∧ f.IsHomogeneous w' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨w, hE.positive, (hE.homogeneous f hf).rename_isHomogeneous⟩
  have hker (c : Fin (m + 1)) (f : MvPolynomial (Fin (m + 1)) k)
      (hf : letI := X.hom.sectionsAlgebra (R.U c); MvPolynomial.aeval (R.r c) f = 0) :
      f ∈ Ideal.span (MvPolynomial.rename e '' E) ⊔ Ideal.span {MvPolynomial.X c - 1} := by
    let _ := X.hom.sectionsAlgebra (R.U c)
    let _ := X.hom.sectionsAlgebra (chart (S.s (e.symm c)))
    have h1 : MvPolynomial.aeval (hS.ρ (e.symm c)) (MvPolynomial.rename e.symm f) = 0 := by
      rw [MvPolynomial.aeval_rename]
      exact hf
    have h2 := hE.ker (e.symm c) _ h1
    have h3 := Ideal.mem_map_of_mem (MvPolynomial.rename (R := k) e).toRingHom h2
    simp only [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_sub,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X, map_one,
      e.apply_symm_apply] at h3
    convert h3 using 1
    rw [MvPolynomial.rename_rename, e.self_comp_symm, MvPolynomial.rename_id]; rfl
  have : IsClosedImmersion (ratiosMap R) :=
    isClosedImmersion_ratiosMap R (fun c ↦ hS.affine _) hgen
  have hcut := range_ratiosMap R (fun c ↦ hS.affine _) hgen hE' hker
  obtain ⟨C, hC, hdeg⟩ := realize_degree (ratiosMap R)
      (ratiosMap_over R).symm
    (fun f hf ↦ by
      obtain ⟨w', hw', hf'⟩ := hE' f hf
      exact ⟨w', hw', (MvPolynomial.mem_homogeneousSubmodule _ _).mpr hf'⟩)
    hcut (primitive_comp hp e) (fun t c ↦ solves_rename e (hs t c))
  refine ⟨C, hC, ?_⟩
  rw [curveDegrees_eq_of_evaluates (S' := ((Standard.ratios k m).pull (ratiosMap R)).system) e
    (hS.evaluates_iff hm) C hC, hdeg]

/- On an integral proper scheme over an algebraically closed field `k`, every system with embedding
charts has a point whose projective coordinates lie in `k`. -/
theorem exists_evaluates [IsAlgClosed k] [IsIntegral X.left] [IsProper X.hom]
    (hS : EmbeddingCharts S) : ∃ x z, Evaluates S x z := by
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨x, -, hx⟩ := (isClosed_univ (X := X.left)).exists_closed_singleton Set.univ_nonempty
  let p : closedPoints X.left := ⟨x, hx⟩
  obtain ⟨d, hd⟩ := S.free x
  have hxd : x ∈ chart (S.s d) := mem_chart_iff.mpr hd
  let ε := Frames.pointEval X.hom p hxd
  refine ⟨x, fun l ↦ ε (hS.ρ d l), ⟨d, hd, by simp [ε, hS.ρ_self]⟩, fun i j ↦ ?_⟩
  have h : resM (le_top : chart (S.s d) ≤ ⊤) (globalScalarMap X.hom (ε (hS.ρ d i)) • S.s j -
      globalScalarMap X.hom (ε (hS.ρ d j)) • S.s i) =
      (resR le_top (globalScalarMap X.hom (ε (hS.ρ d i))) * hS.ρ d j -
        resR le_top (globalScalarMap X.hom (ε (hS.ρ d j))) * hS.ρ d i) •
        resM (le_top : chart (S.s d) ≤ ⊤) (S.s d) := by
    rw [show resM (le_top : chart (S.s d) ≤ ⊤) (globalScalarMap X.hom (ε (hS.ρ d i)) • S.s j -
      globalScalarMap X.hom (ε (hS.ρ d j)) • S.s i) =
      resM le_top (globalScalarMap X.hom (ε (hS.ρ d i)) • S.s j) -
        resM le_top (globalScalarMap X.hom (ε (hS.ρ d j)) • S.s i) from map_sub _ _ _,
      resM_smul, resM_smul, hS.ratio d j, hS.ratio d i, smul_smul, smul_smul, sub_smul]
  by_contra hn
  have h1 := (frame_iff (isFrameOn_chart (S.s d)) h x hxd).mp hn
  rw [← Frames.pointEval_ne X.hom p hxd, map_sub, map_mul, map_mul, Frames.pointEval_const,
    Frames.pointEval_const] at h1
  exact h1 (by ring)

/- Let `X` be smooth of relative dimension `n` over an algebraically closed field. At the
projective coordinates of every point, the fibre of the normal module of the chart equations has
dimension `S.size - n - 1` and is contained in the span of the columns of the Jacobian. -/
theorem fibre_facts [IsAlgClosed k] (n : ℕ)
    [SmoothOfRelativeDimension n X.hom] {hS : EmbeddingCharts S} {E w}
    (hE : ChartEquations hS E w) [Fintype E] (x : X.left) (z : Fin S.size → k)
    (hz : Evaluates S x z) :
    Module.finrank k (fibre E z) + n + 1 = S.size ∧
      fibre E z ≤ Submodule.span k (Set.range (column E z)) := by
  obtain ⟨d, hd, -⟩ := hz.1
  obtain ⟨hzd, ε, hε, -⟩ := exists_point_chart hS hz (mem_chart_iff.mpr hd)
  let _ := X.hom.sectionsAlgebra (chart (S.s d))
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth n X.hom
  have := formallySmooth_sections (X := X) (hS.affine d)
  let _ : Algebra Γ(X.left, chart (S.s d)) k := ε.toRingHom.toAlgebra
  have : IsScalarTower k Γ(X.left, chart (S.s d)) k :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (ε.commutes c).symm
  have h1 := finrank_fibre (hS.generated d) (hS.ρ_self d) (hE.zero d) (hE.ker d)
    hE.homogeneous ε hzd hε (fun _ ↦ rfl)
  have h2 := finrank_cotangent n (hS.affine d) ε
  refine ⟨by rw [← h2]; omega, ?_⟩
  exact (fibre_eq_span (hS.generated d) (hS.ρ_self d) (hE.zero d) (hE.ker d) hE.homogeneous ε
    hzd hε).le

end

end MathlibExt.AlgebraicGeometry.MoriCone.Internal.Equations
