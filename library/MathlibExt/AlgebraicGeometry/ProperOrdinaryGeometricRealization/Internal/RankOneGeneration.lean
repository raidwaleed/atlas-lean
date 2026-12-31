/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGWeightedClosure
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGInjectiveDetection
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.FiniteSupportAdjunction
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle

/-!
# Generating unbounded module complexes by the rank-one module

Evaluation at the basis vector identifies cochains out of the ring in degree zero with
ordinary elements. It detects acyclicity and gives finite support in sums directly, so a
cellular approximation is a quasi-isomorphism without any boundedness condition.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.RankOneGeneration

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
  MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGCellularAdjoints
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleAdjoint
  MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleDetection
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation
  MathlibExt.CategoryTheory.OrdinaryRealization.Internal.FiniteSupport
open CochainComplex CochainComplex.HomComplex

universe u
attribute [local instance] HasDerivedCategory.standard

variable (k : Type u) [CommRing k]

/- The ring `k`, as a complex in degree `0`. -/
abbrev ring : Cochains k := (CochainComplex.singleFunctor (ModuleCat.{u} k) 0).obj
    (ModuleCat.of k k)

private def atOne (M : ModuleCat.{u} k) : (ModuleCat.of k k ⟶ M) ≃+ M where
  toEquiv := ModuleCat.homEquiv.trans (LinearMap.ringLmapEquivSelf k k M).toEquiv
  map_add' _ _ := rfl

private def read (K : Cochains k) (n : ℤ) : DGHom k n (ring k) K ≃+ K.X n :=
  (Cochain.fromSingleEquiv (zero_add n)).trans (atOne k (K.X n))

variable {k} {K L : Cochains k} {n : ℤ}

private theorem read_d (a : DGHom k n (ring k) K) : read k K (n + 1) (dgDifferential k n a) =
    (K.d n (n + 1)).hom (read k K n a) := by
  rw [dgDifferential_linearHomComplex]
  obtain ⟨f, rfl⟩ := Cochain.fromSingleMk_surjective (X := ModuleCat.of k k) (K := K) a n
    (zero_add n)
  erw [Cochain.δ_fromSingleMk f _ _ _ (zero_add (n + 1)), read, read,
    AddEquiv.trans_apply, AddEquiv.trans_apply, Cochain.fromSingleEquiv_fromSingleMk,
    Cochain.fromSingleEquiv_fromSingleMk]
  rfl

private theorem read_post (a : DGHom k n (ring k) K) (f : K ⟶ L) :
    read k L n (dgComp k a (Cochain.ofHom f) (add_zero n)) = (f.f n).hom (read k K n a) := by
  rw [dgComp_linearHomComplex, mul_zero, Int.negOnePow_zero, one_smul]
  obtain ⟨g, rfl⟩ := Cochain.fromSingleMk_surjective (X := ModuleCat.of k k) (K := K) a n
    (zero_add n)
  erw [← Cochain.fromSingleMk_postcomp, read, read, AddEquiv.trans_apply, AddEquiv.trans_apply,
    Cochain.fromSingleEquiv_fromSingleMk, Cochain.fromSingleEquiv_fromSingleMk]
  rfl

private theorem invisible (h : ∀ (n : ℤ) (a : DGExt k n (ring k) K), a = 0) : K.Acyclic := by
  intro i
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, i = n + 1 := ⟨i - 1, by omega⟩
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  obtain ⟨a, rfl⟩ := (read k K (n + 1)).surjective x
  have ha : dgDifferential k _ a = 0 := by
    apply (read k K _).injective
    rw [read_d, map_zero]
    exact hx
  obtain ⟨b, hb⟩ := (DGExt.mk_eq_zero_iff_exists rfl).mp (h _ (DGExt.mk a ha))
  exact ⟨read k K n b, (read_d b).symm.trans (congrArg (read k K (n + 1)) hb)⟩

variable (k) {I : Type u} (V : I → Cochains k)

private theorem finite (n : ℤ) (x : DGExt k n (ring k) (∐ V : Cochains k)) :
    ∃ (s : Finset I) (y : ∀ i, DGExt k n (ring k) (V i)),
      x = ∑ i ∈ s, (y i).comp (homClass k (Sigma.ι V i)) (add_zero n) := by
  obtain ⟨a, ha, rfl⟩ := x.exists_rep
  obtain ⟨s, hs⟩ := exists_finite_sum V n (read k _ n a)
  let b (i : I) := dgComp k a (Cochain.ofHom (sigmaProj V i)) (add_zero n)
  let hb (i : I) : dgDifferential k n (b i) = 0 :=
    DGExt.dgComp_closed ha (by rw [dgDifferential_linearHomComplex, δ_ofHom]) _
  let c (i : I) := dgComp k (b i) (Cochain.ofHom (Sigma.ι V i)) (add_zero n)
  have hc (i : I) : dgDifferential k n (c i) = 0 :=
    DGExt.dgComp_closed (hb i) (by rw [dgDifferential_linearHomComplex, δ_ofHom]) _
  have h : a = ∑ i ∈ s, c i := by
    apply (read k _ n).injective
    rw [map_sum, hs]
    exact Finset.sum_congr rfl fun i _ => by unfold c b; rw [read_post, read_post]
  refine ⟨s, fun i => DGExt.mk (b i) (hb i), ?_⟩
  let q := (Submodule.mkQ ((boundaries k n (ring k) (∐ V : Cochains k)).comap
    (cycles k n (ring k) (∐ V : Cochains k)).subtype))
  let t (i : I) : cycles k n (ring k) (∐ V : Cochains k) := ⟨c i, hc i⟩
  have e : (⟨a, ha⟩ : cycles k n (ring k) (∐ V : Cochains k)) = ∑ i ∈ s, t i := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact h
  change q ⟨a, ha⟩ = _
  rw [e, map_sum]
  exact Finset.sum_congr rfl fun i _ => (DGExt.mk_comp_mk (hb i) _ _).symm

private def copies (_ : PUnit.{u + 1}) := ring k

private def compactSum : CompactSum (R := k) (copies k) V (∐ V : Cochains k) where
  inj i := homClass k (Sigma.ι V i)
  bijective := (cochainCoproduct k V).bijective_dgExt
  finite _ := finite k V

variable (P : ObjectProperty (DerivedCategory (ModuleCat.{u} k))) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts]
    [∀ J : Type u, P.IsClosedUnderColimitsOfShape (Discrete J)]

private theorem cellular (hP : P (DerivedCategory.Q.obj (ring k))) :
    CellularClosed (R := k) (copies k) (fun X => P (DerivedCategory.Q.obj X)) where
  shift _ n := ⟨(ring k)⟦-n⟧, P.prop_of_iso ((DerivedCategory.Q.commShiftIso (-n)).symm.app _)
    (P.le_shift (-n) _ hP), ⟨(cochainShift k (ring k) (-n) n (by omega)).toDGShift⟩⟩
  sum {ι} X hX := ⟨∐ X, P.prop_of_isColimit (DerivedSum.isColimit DerivedSum.of_exact X)
    (fun i => hX i.as), ⟨compactSum k X⟩⟩
  cone f hf hX hY := by
    obtain ⟨a, c⟩ := closedCochainCone f hf
    exact ⟨_, prop_cone P c hX hY, ⟨c⟩⟩
  small _ _ _ _ := by infer_instance

/- Every complex of `k`-modules is built from `k` in degree `0`. -/
theorem generated (K : Cochains k) : Generated.{_, _, u} (DerivedCategory.Q.obj (ring k))
    (DerivedCategory.Q.obj K) := by
  intro Q _ _ _ _ hQ
  obtain ⟨M, hM, q, hq⟩ := (cellular k Q (hQ PUnit.unit)).exists_approximation K
    (fun _ _ => by infer_instance)
  obtain ⟨f, rfl⟩ := class_rep q
  have hf : QuasiIso f := (MathlibExt.RightDerivedKInjective.quasiIso_iff_acyclic_mappingCone f).mpr
    (invisible (eq_zero_of_bijective (DGConeShift.cochainCone (R := k) f) (ring k) (hq PUnit.unit)))
  exact Q.prop_of_iso (asIso (DerivedCategory.Q.map f)) hM

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.RankOneGeneration
