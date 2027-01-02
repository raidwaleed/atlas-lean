/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.BoundedProjectiveDisks
import Mathlib.Algebra.Exact.Basic

/-!
# Strict comparison after adjoining contractible summands

Let `A` and `B` be bounded complexes of finite projectives over a commutative ring. Given
a derived isomorphism from `A` to `B`, there exist a bounded complex `K` of finite projectives
representing zero and a strict isomorphism from `A × K` to `B × A.terms.disk` inducing
the given arrow along the first inclusions. Factoring the difference between the identity
and a composite of homotopy inverses through the disk of the terms of `A` gives a split
inclusion with complement `K`.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants.Complex

open CategoryTheory CategoryTheory.Limits DerivedCategory

attribute [local instance] HasDerivedCategory.standard

variable {R : Type} [CommRing R] {A B : Complex R}

section Kernel

variable (u : A.cochain ⟶ B.cochain) (q : B.cochain ⟶ A.cochain) (hu : u ≫ q = 𝟙 _)

private def kerCochain : CochainComplex (ModuleCat.{0} R) ℤ where
  X i := ModuleCat.of R (LinearMap.ker (q.f i).hom)
  d i j := ModuleCat.ofHom ((((B.cochain.d i j).hom).comp (q.f i).hom.ker.subtype).codRestrict
    (q.f j).hom.ker (by
      intro x
      change (q.f j).hom ((B.cochain.d i j).hom x.val) = 0
      have eq := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (q.comm i j)) x.val
      refine eq.symm.trans ?_
      change (A.cochain.d i j).hom ((q.f i).hom x.val) = 0
      rw [show (q.f i).hom x.val = 0 from x.property, map_zero]))
  shape i j h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (B.cochain.d i j).hom x.val = 0
    rw [B.cochain.shape i j h]
    rfl
  d_comp_d' i j k _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (B.cochain.d_comp_d i j k)) x.val)

include hu in
private lemma ker_split (i : ℤ) :
    ∃ e : (A.cochain.X i × (kerCochain q).X i) ≃ₗ[R] B.cochain.X i,
      ∀ x y, e (x, y) = (u.f i).hom x + y.val := by
  have h : (q.f i).hom ∘ₗ (u.f i).hom = LinearMap.id :=
    congrArg (fun f : A.cochain ⟶ A.cochain => (f.f i).hom) hu
  let f := ((LinearMap.exact_subtype_ker_map (q.f i).hom).splitSurjectiveEquiv
    (q.f i).hom.ker.subtype_injective ⟨(u.f i).hom, h⟩).val
  refine ⟨(LinearEquiv.prodComm R _ _).trans f.symm, ?_⟩
  intro x y
  exact add_comm _ _

include hu in
private lemma split_complement (iso : IsIso (Q.map u)) :
    ∃ (K : Complex R) (_ : IsZero K.obj) (e : (A.prod K).cochain ≅ B.cochain),
      A.incl K ≫ e.hom = u := by
  choose t ht using ker_split u q hu
  have hp (i : ℤ) : Module.Projective R (A.cochain.X i × (kerCochain q).X i) :=
    Module.Projective.of_equiv (t i).symm
  have hf (i : ℤ) : Module.Finite R (A.cochain.X i × (kerCochain q).X i) :=
    Module.Finite.of_surjective _ (t i).symm.surjective
  let K : Complex R := {
    cochain := kerCochain q
    bounded := by
      obtain ⟨a, b, hz⟩ := B.bounded
      refine ⟨a, b, fun i hi => ?_⟩
      have := ModuleCat.isZero_iff_subsingleton.mp (hz i hi)
      exact ModuleCat.isZero_iff_subsingleton.mpr
        (inferInstanceAs (Subsingleton (LinearMap.ker (q.f i).hom)))
    finite := fun i => Module.Finite.of_surjective (LinearMap.snd R (A.cochain.X i)
      ((kerCochain q).X i)) LinearMap.snd_surjective
    projective := fun i => Module.Projective.of_split
      (LinearMap.inr R (A.cochain.X i) ((kerCochain q).X i)) (LinearMap.snd R _ _) (by ext; simp) }
  let e : (A.prod K).cochain ≅ B.cochain := HomologicalComplex.Hom.isoOfComponents
    (fun i => (t i).toModuleIso) (by
      intro i j _
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      rintro ⟨x, y⟩
      change (B.cochain.d i j).hom (t i (x, y)) =
        t j ((A.cochain.d i j).hom x, ((kerCochain q).d i j).hom y)
      rw [ht, ht, map_add]
      exact congrArg (· + (B.cochain.d i j).hom y.val)
        (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (u.comm i j)) x))
  have he : A.incl K ≫ e.hom = u := by
    apply HomologicalComplex.Hom.ext
    funext i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (ht i x 0).trans (add_zero _)
  refine ⟨K, ?_, e, he⟩
  have hi : IsIso (Q.map (A.incl K)) := by
    have hh : Q.map (A.incl K) = Q.map u ≫ Q.map e.inv := by
      rw [← he, Functor.map_comp, Category.assoc, ← Functor.map_comp, e.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.comp_id]
    rw [hh]
    infer_instance
  have hz : Q.map (A.proj₂ K) = 0 := by
    apply (cancel_epi (Q.map (A.incl K))).mp
    rw [← Functor.map_comp, comp_zero, show A.incl K ≫ A.proj₂ K = 0 from rfl, Functor.map_zero]
  rw [IsZero.iff_id_eq_zero]
  change 𝟙 (Q.obj K.cochain) = 0
  rw [← CategoryTheory.Functor.map_id, ← A.incl₂_proj₂ K, Functor.map_comp, hz, comp_zero]

end Kernel

section Factorization

variable (f : A.cochain ⟶ B.cochain) (g : B.cochain ⟶ A.cochain)
  (h : Homotopy (𝟙 A.cochain) (f ≫ g))

private def graphMap : A.cochain ⟶ (B.prod A.terms.disk).cochain :=
  CochainComplex.ofHom (fun i => ModuleCat.ofHom ((f.f i).hom.prod
    (LinearMap.id.prod (A.cochain.d i (i + 1)).hom))) (by
      intro i
      symm
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      refine Prod.ext (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (f.comm i (i + 1))) x) ?_
      refine (A.terms.d_apply i (x, A.cochain.d i (i + 1) x)).trans ?_
      exact Prod.ext rfl (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
        (A.cochain.d_comp_d i (i + 1) (i + 1 + 1))) x).symm)

private def diskMap : A.terms.disk.cochain ⟶ A.cochain :=
  CochainComplex.ofHom (fun i => ModuleCat.ofHom
    ((h.hom i (i - 1) ≫ A.cochain.d (i - 1) i).hom.coprod (h.hom (i + 1) i).hom)) (by
    intro i
    symm
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hd := A.terms.d_apply i x
    change (A.cochain.d i (i + 1)).hom
        ((A.cochain.d (i - 1) i).hom ((h.hom i (i - 1)).hom x.1) + (h.hom (i + 1) i).hom x.2) =
      ((h.hom (i + 1) (i + 1 - 1) ≫ A.cochain.d (i + 1 - 1) (i + 1)).hom.coprod
        (h.hom (i + 1 + 1) (i + 1)).hom) (A.terms.disk.cochain.d i (i + 1) x)
    rw [hd, map_add]
    change _ = (h.hom (i + 1) (i + 1 - 1) ≫ A.cochain.d (i + 1 - 1) (i + 1)).hom x.2 +
      (h.hom (i + 1 + 1) (i + 1)).hom 0
    rw [map_zero, add_zero]
    have hz : (A.cochain.d i (i + 1)).hom
        ((A.cochain.d (i - 1) i).hom ((h.hom i (i - 1)).hom x.1)) = 0 :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (A.cochain.d_comp_d (i - 1) i (i + 1))) _
    rw [hz, zero_add, add_sub_cancel_right]
    rfl)

private lemma retraction :
    graphMap f ≫ ((B.proj A.terms.disk ≫ g) + B.proj₂ A.terms.disk ≫ diskMap f g h) = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext i
  have hh := h.comm i
  rw [dNext_eq h.hom (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
    prevD_eq h.hom (show (ComplexShape.up ℤ).Rel (i - 1) i from sub_add_cancel _ _)] at hh
  rw [hh, add_comm, add_comm (A.cochain.d i (i + 1) ≫ _)]
  rfl

end Factorization

variable (A B)

/-- Let `A` and `B` be bounded complexes of finite projectives over a commutative ring.
For a derived isomorphism `e` from `A` to `B`, there exist a bounded complex `K` of
finite projectives representing zero and a cochain isomorphism from `A × K` to
`B × A.terms.disk`. Here `A.terms.disk` is the disk on the terms of `A`. In the derived category,
restricting this isomorphism along the first inclusion gives `e` followed by the first
inclusion of `B`. -/
theorem stableComparison (e : A.obj ≅ B.obj) :
    ∃ (K : Complex R) (_ : IsZero K.obj) (a : (A.prod K).cochain ≅ (B.prod A.terms.disk).cochain),
      Q.map (A.incl K) ≫ Q.map a.hom = e.hom ≫ Q.map (B.incl A.terms.disk) := by
  obtain ⟨f, hf⟩ := A.exists_map B e.hom
  obtain ⟨g, hg⟩ := B.exists_map A e.inv
  let h := A.homotopyOfMapEq A (𝟙 _) (f ≫ g) (by
    rw [CategoryTheory.Functor.map_id, Functor.map_comp, hf, hg, e.hom_inv_id])
  have hu : Q.map (graphMap f) = e.hom ≫ Q.map (B.incl A.terms.disk) := by
    let i := B.stabilize A.terms.disk A.terms.disk_zero
    apply (cancel_mono i.inv).mp
    change _ ≫ Q.map (B.proj A.terms.disk) = (e.hom ≫ i.hom) ≫ i.inv
    rw [← Functor.map_comp, show graphMap f ≫ B.proj A.terms.disk = f from rfl, hf,
      Category.assoc, i.hom_inv_id, Category.comp_id]
  have iso : IsIso (Q.map (graphMap f)) := by
    rw [hu]
    exact inferInstanceAs (IsIso (e.hom ≫ (B.stabilize _ A.terms.disk_zero).hom))
  obtain ⟨K, hK, a, ha⟩ := split_complement _ _ (retraction f g h) iso
  exact ⟨K, hK, a, by rw [← Functor.map_comp, ha, hu]⟩

end MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants.Complex
