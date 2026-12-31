/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.LogPairs

import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Independence of log discrepancy from the birational model

The log discrepancies of prime divisors inducing the same valuation on the base function field
are equal. The proof compares their local rings, canonical coefficients and pulled Cartier
coefficients.

References: Hartshorne, *Algebraic Geometry*, II.6; Kollár--Mori,
*Birational Geometry of Algebraic Varieties*, §2.3.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.LogPairDiscrepancyWanted

open MathlibExt.AlgebraicGeometry.LogPairs
open _root_.AlgebraicGeometry Order IsLocalRing CategoryTheory

universe u

attribute [local instance] localAlgebra fractionAlgebra

private theorem prime_dvr (k : Type u) [Field k] (n : ℕ)
    (V : NormalVariety k n) (p : PrimePoint V) :
    IsDiscreteValuationRing (LocalRing V p.val) := by
  let : IsIntegrallyClosed (LocalRing V p.val) := V.normal p.val
  let : Ring.KrullDimLE 1 (LocalRing V p.val) := krullDimLE_of_coheight_le p.property.le
  let : IsDedekindDomain (LocalRing V p.val) :=
    { maximalOfPrime := Ring.krullDimLE_one_iff_of_isPrime_bot.mp inferInstance _ }
  refine { not_a_field' := fun h => ?_ }
  have hdim := ringKrullDim_stalk_eq_coheight p.val
  rw [ringKrullDim_eq_zero_of_isField (isField_iff_maximalIdeal_eq.mpr h), p.property] at hdim
  exact zero_ne_one hdim

private theorem same_order (k : Type u) [Field k] (n : ℕ) (P : LogPair k n)
    (M N : BirationalModel P) (p : PrimePoint M.variety) (q : PrimePoint N.variety)
    (same : ∀ a, valuationOnBase M p a = valuationOnBase N q a)
    (a : FunctionField P.variety) :
    M.variety.X.left.ord (M.data.fieldIso a) p.val =
      N.variety.X.left.ord (N.data.fieldIso a) q.val := by
  by_cases ha : a = 0
  · simp [ha]
  · exact same (Units.mk0 a ha)

private theorem same_local_range (k : Type u) [Field k] (n : ℕ) (P : LogPair k n)
    (M N : BirationalModel P) (p : PrimePoint M.variety) (q : PrimePoint N.variety)
    (same : ∀ a, valuationOnBase M p a = valuationOnBase N q a)
    (a : FunctionField P.variety) :
    (∃ x : LocalRing M.variety p.val,
      localToField M.variety p.val x = M.data.fieldIso a) ↔
    (∃ x : LocalRing N.variety q.val,
      localToField N.variety q.val x = N.data.fieldIso a) := by
  let := prime_dvr k n M.variety p
  let := prime_dvr k n N.variety q
  change (∃ x, algebraMap (LocalRing M.variety p.val) _ x = M.data.fieldIso a) ↔
    (∃ x, algebraMap (LocalRing N.variety q.val) _ x = N.data.fieldIso a)
  rw [Scheme.exists_algebraMap_eq_iff_ord_nonneg,
    Scheme.exists_algebraMap_eq_iff_ord_nonneg, same_order k n P M N p q same a]

private def localEquiv (k : Type u) [Field k] (n : ℕ) (P : LogPair k n)
    (M N : BirationalModel P) (p : PrimePoint M.variety) (q : PrimePoint N.variety)
    (same : ∀ a, valuationOnBase M p a = valuationOnBase N q a) :
    {e : LocalRing M.variety p.val ≃ₐ[k] LocalRing N.variety q.val //
      ∀ x, N.data.fieldIso.symm (localToField N.variety q.val (e x)) =
        M.data.fieldIso.symm (localToField M.variety p.val x)} := by
  let f := M.data.fieldIso.symm.toAlgHom.comp (localToField M.variety p.val)
  let g := N.data.fieldIso.symm.toAlgHom.comp (localToField N.variety q.val)
  have hf : Function.Injective f := M.data.fieldIso.symm.injective.comp
    (FaithfulSMul.algebraMap_injective (LocalRing M.variety p.val) (FunctionField M.variety))
  have hg : Function.Injective g := N.data.fieldIso.symm.injective.comp
    (FaithfulSMul.algebraMap_injective (LocalRing N.variety q.val) (FunctionField N.variety))
  have hr : f.range = g.range := by
    ext a
    change (∃ x, f x = a) ↔ (∃ x, g x = a)
    simp only [f, g, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      AlgEquiv.symm_apply_eq]
    exact same_local_range k n P M N p q same a
  refine ⟨(AlgEquiv.ofInjective f hf).trans
    ((Subalgebra.equivOfEq _ _ hr).trans (AlgEquiv.ofInjective g hg).symm), ?_⟩
  intro x
  exact congrArg Subtype.val ((AlgEquiv.ofInjective g hg).apply_symm_apply
    ((Subalgebra.equivOfEq _ _ hr) (AlgEquiv.ofInjective f hf x)))

private theorem differential_D (k R S : Type u) [Field k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (f : R →ₐ[k] S) (a : R) :
    differentialMap f (KaehlerDifferential.D k R a) = KaehlerDifferential.D k S (f a) := by
  let : Algebra R S := f.toRingHom.toAlgebra
  let : IsScalarTower k R S :=
    IsScalarTower.of_algebraMap_eq' (by ext a; exact (f.commutes a).symm)
  exact KaehlerDifferential.map_D k k R S a

private theorem differential_comp (k R S T : Type u) [Field k]
    [CommRing R] [CommRing S] [CommRing T] [Algebra k R] [Algebra k S] [Algebra k T]
    (f : R →ₐ[k] S) (g : S →ₐ[k] T) (h : R →ₐ[k] T)
    (hh : ∀ a, h a = g (f a)) (x : KaehlerDifferential k R) :
    differentialMap h x = differentialMap g (differentialMap f x) := by
  let : RingHomCompTriple f.toRingHom g.toRingHom h.toRingHom :=
    ⟨RingHom.ext fun a => (hh a).symm⟩
  refine DFunLike.congr_fun (g := (differentialMap g).comp (differentialMap f))
    (LinearMap.ext_on (KaehlerDifferential.span_range_derivation k R) ?_) x
  rintro _ ⟨a, rfl⟩
  simp only [LinearMap.comp_apply, differential_D, hh]

private theorem top_comp (k R S T : Type u) [Field k]
    [CommRing R] [CommRing S] [CommRing T] [Algebra k R] [Algebra k S] [Algebra k T]
    (f : R →ₐ[k] S) (g : S →ₐ[k] T) (h : R →ₐ[k] T)
    (hh : ∀ a, h a = g (f a)) (n : ℕ) (x : ⋀[R]^n (KaehlerDifferential k R)) :
    ExteriorAlgebra.powMapₛₗ n h.toRingHom (differentialMap h) x =
      ExteriorAlgebra.powMapₛₗ n g.toRingHom (differentialMap g)
        (ExteriorAlgebra.powMapₛₗ n f.toRingHom (differentialMap f) x) :=
  ExteriorAlgebra.powMapₛₗ_eq_comp n (differentialMap f) (differentialMap g)
    (differentialMap h) hh (differential_comp k R S T f g h hh) x

private theorem canonical_le (k : Type u) [Field k] (n : ℕ) (P : LogPair k n)
    (M N : BirationalModel P) (p : PrimePoint M.variety) (q : PrimePoint N.variety)
    (same : ∀ a, valuationOnBase M p a = valuationOnBase N q a) :
    canonicalDivisor M.data.canonical p ≤ canonicalDivisor N.data.canonical q := by
  let E := localEquiv k n P M N p q same
  let e := E.val
  let φ := M.data.fieldIso.symm.trans N.data.fieldIso
  let L := ExteriorAlgebra.powMapₛₗ n e.toRingHom (differentialMap e.toAlgHom)
  have he (x : LocalRing M.variety p.val) :
      localToField N.variety q.val (e x) = φ (localToField M.variety p.val x) := by
    exact N.data.fieldIso.symm_apply_eq.mp (E.property x)
  have hform : N.data.canonical.form = rationalTopMap φ.toAlgHom M.data.canonical.form := by
    rw [M.data.formNormalized, N.data.formNormalized]
    exact top_comp k _ _ _ M.data.fieldIso.toAlgHom φ.toAlgHom
      N.data.fieldIso.toAlgHom (fun a => by simp [φ]) n P.canonical.form
  have hlocal (x : LocalTopForms M.variety p.val) :
      rationalTopMap φ.toAlgHom (localTopMap M.variety p.val x) =
        localTopMap N.variety q.val (L x) := by
    let h := (localToField N.variety q.val).comp e.toAlgHom
    have h₁ := top_comp k _ _ _ (localToField M.variety p.val) φ.toAlgHom h he n x
    have h₂ := top_comp k _ _ _ e.toAlgHom (localToField N.variety q.val) h
      (fun _ => rfl) n x
    exact h₁.symm.trans h₂
  let A := M.data.canonical.frames p
  let B := N.data.canonical.frames q
  let a := A.rationalBasis.repr M.data.canonical.form ()
  let c := B.localBasis.repr (L (A.localBasis ())) ()
  have hA : a • A.rationalBasis () = M.data.canonical.form := by
    simpa using A.rationalBasis.sum_repr M.data.canonical.form
  have hB : c • B.localBasis () = L (A.localBasis ()) := by
    simpa only [Finset.univ_unique, Finset.sum_singleton] using
      B.localBasis.sum_repr (L (A.localBasis ()))
  have hcoeff : B.rationalBasis.repr N.data.canonical.form () =
      φ a * localToField N.variety q.val c := by
    rw [hform, ← hA, (rationalTopMap φ.toAlgHom).map_smulₛₗ, A.normalized, hlocal,
      ← hB, (localTopMap N.variety q.val).map_smulₛₗ,
      ← B.normalized, smul_smul]
    simp
  have hb : B.rationalBasis.repr N.data.canonical.form () ≠ 0 := fun hz =>
    N.data.canonical.nonzero (B.rationalBasis.repr.map_eq_zero_iff.mp (Finsupp.ext fun _ => hz))
  have hc : localToField N.variety q.val c ≠ 0 := by
    exact (mul_ne_zero_iff.mp (hcoeff ▸ hb)).2
  have ha : φ a ≠ 0 := (mul_ne_zero_iff.mp (hcoeff ▸ hb)).1
  have hn : 0 ≤ N.variety.X.left.ord (localToField N.variety q.val c) q.val :=
    Scheme.ord_algebraMap_nonneg (fun hz => hc (by simp [hz]))
  have hs := same_order k n P M N p q same (M.data.fieldIso.symm a)
  simp only [AlgEquiv.apply_symm_apply] at hs
  change M.variety.X.left.ord a p.val ≤
    N.variety.X.left.ord (B.rationalBasis.repr N.data.canonical.form ()) q.val
  change M.variety.X.left.ord a p.val = N.variety.X.left.ord (φ a) q.val at hs
  rw [hcoeff, Scheme.ord_mul ha hc, ← hs]
  exact le_add_of_nonneg_right hn

private theorem spec_stalk_congr (X : Scheme.{u}) (x y : X) (h : x = y) :
    Spec.map (eqToHom (congrArg (fun z => X.presheaf.stalk z) h)) ≫
      X.fromSpecStalk x = X.fromSpecStalk y := by
  subst y
  simp

private theorem generic_comparison (k : Type u) [Field k] (n : ℕ) (P : LogPair k n)
    (M : BirationalModel P) :
    M.variety.X.left.fromSpecStalk (genericPoint M.variety.X.left) ≫ M.map.left =
      Spec.map (CommRingCat.ofHom M.data.fieldIso.toRingHom) ≫
        P.variety.X.left.fromSpecStalk (genericPoint P.variety.X.left) := by
  rw [M.data.fieldNormalized]
  unfold genericMap
  simp only [CommRingCat.ofHom_hom]
  rw [Spec.map_comp, Category.assoc,
    spec_stalk_congr P.variety.X.left _ _ M.data.generic.symm]
  exact (Scheme.SpecMap_stalkMap_fromSpecStalk M.map.left).symm

private theorem local_generic (k : Type u) [Field k] (n : ℕ)
    (V : NormalVariety k n) (p : PrimePoint V) :
    Spec.map (CommRingCat.ofHom (algebraMap (LocalRing V p.val) (FunctionField V))) ≫
      V.X.left.fromSpecStalk p.val = V.X.left.fromSpecStalk (genericPoint V.X.left) :=
  Scheme.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec V.X.left).specializes trivial)

private theorem same_center (k : Type u) [Field k] (n : ℕ) (P : LogPair k n)
    (M N : BirationalModel P) (p : PrimePoint M.variety) (q : PrimePoint N.variety)
    (same : ∀ a, valuationOnBase M p a = valuationOnBase N q a) :
    M.map.left p.val = N.map.left q.val := by
  let E := localEquiv k n P N M q p (fun a => (same a).symm)
  let e := CommRingCat.ofHom E.val.toRingHom
  let jM := CommRingCat.ofHom (algebraMap (LocalRing M.variety p.val) (FunctionField M.variety))
  let jN := CommRingCat.ofHom (algebraMap (LocalRing N.variety q.val) (FunctionField N.variety))
  let φ := CommRingCat.ofHom (N.data.fieldIso.symm.trans M.data.fieldIso).toRingHom
  have he : e ≫ jM = jN ≫ φ := by
    ext x
    exact M.data.fieldIso.symm_apply_eq.mp (E.property x)
  have hφ : CommRingCat.ofHom N.data.fieldIso.toRingHom ≫ φ =
      CommRingCat.ofHom M.data.fieldIso.toRingHom := by
    ext a
    simp [φ]
  have hU : Spec.map jM ≫ M.variety.X.left.fromSpecStalk p.val ≫ M.map.left =
      Spec.map jM ≫ Spec.map e ≫ N.variety.X.left.fromSpecStalk q.val ≫ N.map.left := by
    rw [← Spec.map_comp_assoc, he, Spec.map_comp_assoc, reassoc_of% local_generic k n M.variety p,
      reassoc_of% local_generic k n N.variety q, generic_comparison, generic_comparison,
      ← Spec.map_comp_assoc, hφ]
  have hj : Function.Injective jM.hom :=
    FaithfulSMul.algebraMap_injective (LocalRing M.variety p.val) (FunctionField M.variety)
  let : IsDominant (Spec.map jM) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
      (((RingHom.injective_iff_ker_eq_bot _).mp hj).trans_le bot_le)⟩
  let : P.variety.X.left.IsSeparated := ⟨by
    rw [← Limits.terminal.comp_from P.variety.X.hom]
    infer_instance⟩
  have hpt := congrArg (fun f => f (closedPoint (LocalRing M.variety p.val)))
    (ext_of_isDominant (Spec.map jM) hU)
  change M.map.left (M.variety.X.left.fromSpecStalk p.val (closedPoint _)) =
    N.map.left (N.variety.X.left.fromSpecStalk q.val (Spec.map e (closedPoint _))) at hpt
  let : IsLocalHom e.hom := ⟨(isLocalHom_equiv E.val).map_nonunit⟩
  simpa only [Spec_closedPoint, Scheme.fromSpecStalk_closedPoint] using hpt

private theorem pulled_eq (k : Type u) [Field k] (n : ℕ) (P : LogPair k n)
    (M N : BirationalModel P) (p : PrimePoint M.variety) (q : PrimePoint N.variety)
    (same : ∀ a, valuationOnBase M p a = valuationOnBase N q a)
    (D : CartierLine P.variety) :
    pulledCartierCoefficient M D p = pulledCartierCoefficient N D q := by
  have hc := congrArg (fun x => Classical.choose (D.covers x))
    (same_center k n P M N p q same)
  unfold pulledCartierCoefficient
  rw [hc]
  exact same _

/-- The log discrepancy depends only on the divisorial valuation: for a field $k$ of characteristic
zero and a log pair $P$ over $k$, if prime divisors $p$ and $q$ on two proper birational models of
$P$ induce the same valuation on the function field of the variety of $P$, their log discrepancies
are equal. -/
public theorem discrepancy_model_independence (k : Type u) [Field k] [CharZero k]
    (n : ℕ) (P : LogPair k n) (M N : BirationalModel P)
    (p : PrimePoint M.variety) (q : PrimePoint N.variety)
    (same : ∀ a, valuationOnBase M p a = valuationOnBase N q a) :
    logDiscrepancy M p = logDiscrepancy N q
    := by
  have hc := le_antisymm (canonical_le k n P M N p q same)
    (canonical_le k n P N M q p (fun a => (same a).symm))
  unfold logDiscrepancy
  rw [hc]
  congr 1
  unfold pulledCombinationCoefficient
  apply Finset.sum_congr rfl
  intro i _
  rw [pulled_eq k n P M N p q same]

end WantedExt.AlgebraicGeometry.LogPairDiscrepancyWanted
