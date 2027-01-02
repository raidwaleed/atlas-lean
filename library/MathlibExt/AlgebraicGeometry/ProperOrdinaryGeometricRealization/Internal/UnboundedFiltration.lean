/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.StabilizingSequence
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.BoundedFiltration
public import Mathlib.Algebra.Homology.Embedding.StupidTrunc

/-!
# Building unbounded complexes from bounded complexes

First take the lower brutal truncations of a bounded above complex. Then take the upper
canonical truncations of an arbitrary complex. In both cases the telescope stabilizes
term by term and the transition maps are monic.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.BoundedFiltration

open _root_.CategoryTheory _root_.CategoryTheory.Limits HomologicalComplex ComplexShape
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DerivedSum

universe v u t
attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [Category.{v} A] [Abelian A]

private theorem factor {X Y Z : CochainComplex A ℤ} (a : X ⟶ Z) (b : Y ⟶ Z)
    (hm : ∀ i, Mono (b.f i)) (h : ∀ i, IsZero (X.X i) ∨ IsIso (b.f i)) :
    ∃ f : X ⟶ Y, f ≫ b = a := by
  have hv (i : ℤ) : ∃ t : X.X i ⟶ Y.X i, t ≫ b.f i = a.f i := by
    rcases h i with hz | hi
    · exact ⟨0, hz.eq_of_src _ _⟩
    · exact ⟨a.f i ≫ inv (b.f i), by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
  choose t ht using hv
  refine ⟨{ f := t, comm' := ?_ }, by apply HomologicalComplex.hom_ext; exact ht⟩
  intro i j _
  rw [← cancel_mono (b.f j), Category.assoc, ← b.comm, ← Category.assoc, ht,
    Category.assoc, ht, a.comm]

private theorem upper_iso (K : CochainComplex A ℤ) (n i : ℤ) (hi : i < n) :
    IsIso ((K.ιTruncLE n).f i) := by
  let e := embeddingUpIntLE n
  let j := (n - i).natAbs
  have hj : e.f j = i := by
    change n - ((n - i).natAbs : ℤ) = i
    omega
  have hb : ¬ e.BoundaryLE j := by
    rw [show e = embeddingUpIntLE n by rfl, boundaryLE_embeddingUpIntLE_iff]
    dsimp [j]
    omega
  change IsIso ((K.op.πTruncGE e.op).f i).unop
  have : IsIso ((K.op.πTruncGE e.op).f i) := by
    dsimp [πTruncGE]
    rw [e.op.isIso_liftExtend_f_iff _ _ (show e.op.f j = i from hj)]
    exact K.op.isIso_restrictionToTruncGE' e.op j (by simpa using hb)
  infer_instance

private theorem lower_iso (K : CochainComplex A ℤ) (n i : ℤ) (hi : n ≤ i) :
    IsIso ((K.ιStupidTrunc (embeddingUpIntGE n)).f i) := by
  apply K.isIso_ιStupidTrunc_f (embeddingUpIntGE n) (i := (i - n).natAbs)
  change n + ((i - n).natAbs : ℤ) = i
  omega

variable (P : ObjectProperty (DerivedCategory A)) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts]

/- The complexes whose derived object lies in `P` form a closed class. -/
theorem derived_closed : Closed (C := A) (fun X => P (DerivedCategory.Q.obj X)) where
  zero _ h := P.prop_of_isZero (DerivedCategory.Q.map_isZero h)
  retract r h := P.prop_of_retract (r.map DerivedCategory.Q) h
  extension S σ h₁ h₃ := P.ext_of_isTriangulatedClosed₂ _
    (DerivedCategory.triangleOfSES_distinguished
    (shortExact_of_degreewise_shortExact S fun i => (σ i).shortExact)) h₁ h₃

omit [P.IsStableUnderRetracts] in
/- If `P` contains `M` in degree `0`, it contains `M` in every degree. -/
theorem contains_term {M : A} (hm : P (DerivedCategory.Q.obj ((single A (.up ℤ) 0).obj M)))
    (i : ℤ) : P (DerivedCategory.Q.obj ((single A (.up ℤ) i).obj M)) := by
  let e := ((DerivedCategory.singleFunctors A).shiftIso (-i) i 0 (by omega)).app M
  exact P.prop_of_iso e (P.le_shift (-i) _ hm)

variable [HasColimitsOfShape (Discrete (ULift.{t} ℕ)) A]
    [P.IsClosedUnderColimitsOfShape (Discrete (ULift.{t} ℕ))]
    (sums : ExactSums A (ULift.{t} ℕ))

include sums in
/- If countable sums are exact, `P` contains a `K` bounded above once it contains its terms. -/
theorem bounded_above (K : CochainComplex A ℤ) (b : ℤ) [K.IsStrictlyLE b]
    (h : ∀ i, P (DerivedCategory.Q.obj ((single A (.up ℤ) i).obj (K.X i)))) :
    P (DerivedCategory.Q.obj K) := by
  let V (i : ℕ) : CochainComplex A ℤ := K.stupidTrunc (embeddingUpIntGE (-i))
  let g (i : ℕ) : V i ⟶ K := K.ιStupidTrunc _
  have hv (i : ℕ) : (V i).IsStrictlyGE (-i) := by unfold V; infer_instance
  have hs (i : ℕ) : ∃ f : V i ⟶ V (i + 1), f ≫ g (i + 1) = g i := by
    refine factor _ _ (fun j => by unfold g; infer_instance) fun j => ?_
    by_cases hj : j < -(i : ℤ)
    · exact Or.inl ((V i).isZero_of_isStrictlyGE _ _ hj)
    · exact Or.inr (lower_iso K _ _ (by omega))
  choose f hf using hs
  refine StabilizingSequence.closed V K f g hf sums ?_ P ?_
  · exact fun a => ⟨(-a).toNat, fun i hi => lower_iso K _ _ (by omega)⟩
  · intro i
    have : (V i).IsStrictlyLE b := by unfold V; infer_instance
    refine bounded (derived_closed P) (V i) (-i) b ?_
    intro j hj _
    have he : IsIso ((g i).f j) := lower_iso K _ _ hj
    exact P.prop_of_iso (DerivedCategory.Q.mapIso ((single A (.up ℤ) j).mapIso
      (asIso ((g i).f j)).symm)) (h j)

include sums in
omit [P.IsStableUnderRetracts] in
/- If countable sums are exact and `P` contains the complexes bounded above, it contains all. -/
theorem of_bounded_above (K : CochainComplex A ℤ)
    (h : ∀ (V : CochainComplex A ℤ) (b : ℤ), V.IsStrictlyLE b → P (DerivedCategory.Q.obj V)) :
    P (DerivedCategory.Q.obj K) := by
  let V (i : ℕ) := K.truncLE i
  let g (i : ℕ) : V i ⟶ K := K.ιTruncLE i
  have hv (i : ℕ) : (V i).IsStrictlyLE i := by unfold V; infer_instance
  have hs (i : ℕ) : ∃ f : V i ⟶ V (i + 1), f ≫ g (i + 1) = g i := by
    refine factor _ _ (fun j => by unfold g CochainComplex.ιTruncLE; infer_instance) fun j => ?_
    by_cases hj : (i : ℤ) < j
    · exact Or.inl ((V i).isZero_of_isStrictlyLE _ _ hj)
    · exact Or.inr (upper_iso K _ _ (by omega))
  choose f hf using hs
  refine StabilizingSequence.closed V K f g hf sums ?_ P (fun i => h _ _ (hv i))
  exact fun a => ⟨a.toNat + 1, fun i hi => upper_iso K _ _ (by omega)⟩

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.BoundedFiltration
