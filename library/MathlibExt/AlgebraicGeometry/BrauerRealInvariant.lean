/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.BrauerCoefficients
import MathlibExt.RepresentationTheory.Homological.ContCohomology.DiscreteGroupComparison
import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The local invariant over the real numbers

The cohomological Brauer group of the real numbers is isomorphic to the two-torsion
subgroup of $\mathbb{Q}/\mathbb{Z}$.
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.BrauerInteroperabilityWanted

open _root_.AlgebraicGeometry.BrauerCoefficients CategoryTheory Rep.FiniteCyclicGroup
open scoped ComplexConjugate

section Conjugation

variable {G : Type} [Group G] (A : Rep.{0} ℤ G) (σ : G)
  (hne : σ ≠ 1) (hcases : ∀ g : G, g = 1 ∨ g = σ) (e : A ≃+ Additive ℂˣ)
  (he : ∀ x : A, (e (A.ρ σ x)).toMul.val = conj (e x).toMul.val)

include hne hcases he

private theorem mem_norm_range_iff [Fintype G] (x : A) :
    x ∈ LinearMap.range A.norm.asHom.hom.toLinearMap ↔
      ∃ r : ℝ, 0 < r ∧ (e x).toMul.val = r := by
  classical
  have hu : (Finset.univ : Finset G) = {1, σ} := by
    ext g
    simpa using hcases g
  have hn (y : A) : (e (A.ρ.norm y)).toMul.val = Complex.normSq (e y).toMul.val := by
    rw [Representation.norm, hu, Finset.sum_pair hne.symm, LinearMap.add_apply, map_one,
      one_apply_eq_self, map_add, toMul_add, Units.val_mul, he, Complex.mul_conj]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, Complex.normSq_pos.mpr (e y).toMul.ne_zero, hn y⟩
  · rintro ⟨r, hr, hx⟩
    let u : ℂˣ := Units.mk0 (Real.sqrt r : ℂ) (by exact_mod_cast (Real.sqrt_pos.2 hr).ne')
    refine ⟨e.symm (Additive.ofMul u), ?_⟩
    apply e.injective
    apply Additive.toMul.injective
    apply Units.ext
    change (e (A.ρ.norm _)).toMul.val = (e x).toMul.val
    rw [hn, e.apply_symm_apply, hx]
    change (Complex.normSq (Real.sqrt r : ℂ) : ℂ) = r
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt hr.le]

private theorem card_second_cohomology : Nat.card (groupCohomology A 2) = 2 := by
  have hcard : Nat.card G = 2 :=
    (Nat.card_eq_two_iff' 1).mpr ⟨σ, hne, fun g hg => (hcases g).resolve_left hg⟩
  have := Nat.finite_of_card_ne_zero (hcard.trans_ne (by decide))
  have := isCyclic_of_prime_card hcard
  let _ : CommGroup G := IsCyclic.commGroup
  let _ := Fintype.ofFinite G
  have hg : ∀ g : G, g ∈ Subgroup.zpowers σ := fun _ => mem_zpowers_of_prime_card hcard hne
  let π := groupCohomologyπEven A σ hg 2 (by decide)
  have hπ : Function.Surjective π := (ModuleCat.epi_iff_surjective π).mp (by
    unfold π groupCohomologyπEven
    infer_instance)
  obtain ⟨y, hy⟩ := e.surjective (Additive.ofMul (-1))
  let m : LinearMap.ker (A.applyAsHom σ - 𝟙 A).hom.toLinearMap :=
    ⟨y, by
      change A.ρ σ y - y = 0
      apply sub_eq_zero.mpr
      apply e.injective
      apply Additive.toMul.injective
      apply Units.ext
      rw [he, hy]
      change conj (-1 : ℂ) = -1
      simp⟩
  have hm : (e m.val).toMul.val = -1 := by
    dsimp only [m]
    rw [hy]
    rfl
  have norm_iff := mem_norm_range_iff A σ hne hcases e he
  have zero_iff := groupCohomologyπEven_eq_zero_iff A σ hg 2 (by decide)
  apply (Nat.card_eq_two_iff' 0).mpr
  refine ⟨π m, ?_, ?_⟩
  · intro h
    obtain ⟨r, hr, heq⟩ := (norm_iff _).mp ((zero_iff m).mp h)
    rw [hm] at heq
    have : (-1 : ℝ) = r := by exact_mod_cast heq
    linarith
  · intro c hc
    obtain ⟨x, rfl⟩ := hπ c
    have hx : A.ρ σ x.val = x.val := sub_eq_zero.mp x.property
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp ((he x.val).symm.trans (by rw [hx]))
    have hr0 : r ≠ 0 := by
      intro h
      exact (e x.val).toMul.ne_zero (by rw [hr, h, Complex.ofReal_zero])
    rcases hr0.lt_or_gt with h | h
    · apply (groupCohomologyπEven_eq_iff A σ hg 2 (by decide) x m).mpr
      refine (norm_iff _).mpr ⟨-r, neg_pos.mpr h, ?_⟩
      rw [map_sub, toMul_sub, Units.val_div_eq_div_val, hm, hr, div_neg, div_one,
        Complex.ofReal_neg]
    · exact (hc ((zero_iff x).mpr ((norm_iff _).mpr ⟨r, h, hr⟩))).elim

end Conjugation

private theorem card_real_brauer : Nat.card (Br ℝ) = 2 := by
  have : IsAlgClosure ℝ ℂ := ⟨inferInstance, inferInstance⟩
  let a := IsAlgClosure.equiv ℝ (AlgebraicClosure ℝ) ℂ
  let σ : Field.absoluteGaloisGroup ℝ := a.symm.autCongr Complex.conjAe
  have hne : σ ≠ 1 := by
    intro h
    have hc : Complex.conjAe = 1 := a.symm.autCongr.injective (h.trans (map_one _).symm)
    have hi : conj Complex.I = Complex.I := DFunLike.congr_fun hc Complex.I
    simpa using Complex.conj_eq_iff_im.mp hi
  have hcases (g : Field.absoluteGaloisGroup ℝ) : g = 1 ∨ g = σ := by
    obtain h | h := Complex.real_algHom_eq_id_or_conj (a.autCongr g).toAlgHom
    · left
      exact a.autCongr.injective ((AlgEquiv.coe_toAlgHom_injective h : a.autCongr g = 1).trans
        (map_one _).symm)
    · right
      exact a.autCongr.eq_symm_apply.mpr (AlgEquiv.coe_toAlgHom_injective h)
  have : FiniteDimensional ℝ (AlgebraicClosure ℝ) := a.symm.toLinearEquiv.finiteDimensional
  have : DiscreteTopology (Field.absoluteGaloisGroup ℝ) :=
    krullTopology_discreteTopology_of_finiteDimensional ℝ (AlgebraicClosure ℝ)
  let b : SeparableClosure ℝ ≃ₐ[ℝ] ℂ :=
    (IntermediateField.equivOfEq ((separableClosure.eq_top_iff ℝ _).mpr inferInstance)).trans
      (IntermediateField.topEquiv.trans a)
  let d := ContinuousCohomology.discreteIso (unitsRep ℝ) 2
  refine (Nat.card_congr d.toLinearEquiv.toEquiv).trans
    (card_second_cohomology (unitsRep ℝ).toRep σ hne hcases
      (Units.mapEquiv b.toMulEquiv).toAdditive ?_)
  intro x
  change a (a.symm (conj (a ((x.toMul.val : SeparableClosure ℝ) : AlgebraicClosure ℝ)))) = _
  rw [a.apply_symm_apply]
  rfl

private theorem card_invariant_kernel : Nat.card (invariantRestriction 2).ker = 2 := by
  let t : InvariantTarget := ↑(1 / 2 : ℚ)
  have ht : addOrderOf t = 2 := by
    simpa [t] using AddCircle.addOrderOf_period_div (p := (1 : ℚ)) (n := 2) (by decide)
  have h2 : 2 • t = 0 := ht ▸ addOrderOf_nsmul_eq_zero t
  apply (Nat.card_eq_two_iff' 0).mpr
  refine ⟨⟨t, h2⟩, ?_, ?_⟩
  · intro h
    have hz : t = 0 := congrArg Subtype.val h
    simp [hz] at ht
  · intro x hx
    obtain ⟨m, hm, h⟩ := (AddCircle.nsmul_eq_zero_iff (u := x.val) (n := 2) (by decide)).mp
      x.property
    interval_cases m
    · exact (hx (Subtype.ext (by simpa using h.symm))).elim
    · exact Subtype.ext (by simpa [t] using h.symm)

/-- The Brauer group of $\mathbb{R}$ is cyclic of order two: an isomorphism of abelian groups from
$\mathrm{Br}(\mathbb{R})$, the continuous cohomology $H^2$ of the absolute Galois group of
$\mathbb{R}$ with coefficients in the units of the separable closure, to the subgroup
$\{0, 1/2\}$ of $\mathbb{Q}/\mathbb{Z}$, the kernel of multiplication by $2$
(`invariantRestriction 2`). Such an isomorphism sends the nonzero class to $1/2$. -/
@[nolint defsWithUnderscore]
public def real_invariant_comparison :
    Br ℝ ≃+ (invariantRestriction 2).ker :=
  addEquivOfPrimeCardEq card_real_brauer card_invariant_kernel

end WantedExt.AlgebraicGeometry.BrauerInteroperabilityWanted
