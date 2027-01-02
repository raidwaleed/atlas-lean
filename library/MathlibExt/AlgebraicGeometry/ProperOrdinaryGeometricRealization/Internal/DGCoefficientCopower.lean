/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGWeightedPresentation

/-!
# Copowers by a complex of coefficients

A copower of `X` by the complex `P` is specified by linear homogeneous legs compatible with
the differential of `P`. The generators-and-relations construction uses small coproducts of
disks and one cokernel. It works without any pointwise projectivity assumption on `X`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
open CochainComplex CochainComplex.HomComplex

universe u v t

variable {k : Type v} [CommRing k] {C : Type u} [DGCategory k C]
    (P : Cochains k) (X Z : C)

/- `Z` is the copower of `X` by the complex `P`. -/
structure Copower where
  /- The structure maps, one for each term of `P`. -/
  leg : ∀ p : ℤ, P.X p →ₗ[k] DGHom k p X Z
  /- The universal map commutes with the differentials. -/
  comm : ∀ p x, dgDifferential k p (leg p x) = leg (p + 1) ((P.d p (p + 1)).hom x)
  /- A family of linear maps on `P` is induced by a map out of `Z`. -/
  desc : ∀ {Y : C} {n : ℤ} (g : ∀ p, P.X p →ₗ[k] DGHom k (p + n) X Y),
    ∃ f : DGHom k n Z Y, ∀ p x, dgComp k (leg p x) f rfl = g p x
  /- Maps out of `Z` are equal if they agree on the universal map. -/
  ext : ∀ {Y : C} {n : ℤ} {f g : DGHom k n Z Y},
    (∀ p x, dgComp k (leg p x) f rfl = dgComp k (leg p x) g rfl) → f = g

namespace Copower

/- The generators: the elements of the terms of `P`. -/
abbrev Generators := Σ p : ℤ, (P.X p : Type v)
/- The indices of the relations: sums, scalar multiples and differentials. -/
abbrev Relations := (Σ p : ℤ, Prod (P.X p) (P.X p)) ⊕
  (k × Generators P) ⊕ Generators P

/- The degree of a relation. -/
abbrev degree : Relations P → ℤ
  | .inl ⟨p, _, _⟩ => p
  | .inr (.inl (_, ⟨p, _⟩)) => p
  | .inr (.inr ⟨p, _⟩) => p + 1

variable {P X Z} {V : C} (F : Free (k := k) (fun _ : Generators P => X) Sigma.fst V)

/- The basis element given by `x`. -/
abbrev basis (p : ℤ) (x : P.X p) := F.e ⟨p, x⟩

/- The relations: additivity, linearity and compatibility with the differential. -/
def relations : (s : Relations P) → DGHom k (degree P s) X V
  | .inl ⟨p, x, y⟩ => basis F p (x + y) + -(basis F p x + basis F p y)
  | .inr (.inl (r, ⟨p, x⟩)) => basis F p (r • x) + -(r • basis F p x)
  | .inr (.inr ⟨p, x⟩) => dgDifferential k p (basis F p x) +
      -basis F (p + 1) ((P.d p (p + 1)).hom x)

private theorem desc_zero {Y : C} {n : ℤ} (g : ∀ p, P.X p →ₗ[k] DGHom k (p + n) X Y)
    (f : DGHom k n V Y) (h : ∀ p x, dgComp k (basis F p x) f rfl = g p x)
    (h' : ∀ p x, dgComp k (dgDifferential k p (basis F p x)) f rfl =
      g (p + 1) ((P.d p (p + 1)).hom x)) (s : Relations P) :
    dgComp k (relations F s) f rfl = 0 ∧
      dgComp k (dgDifferential k (degree P s) (relations F s)) f rfl = 0 := by
  rcases s with (⟨p, x, y⟩ | ⟨r, p, x⟩ | ⟨p, x⟩)
  · simp only [degree, relations, map_add, map_neg, add_dgComp, neg_dgComp, h, h', add_neg_cancel,
      and_self]
  · simp only [degree, relations, map_add, map_neg, map_smul, add_dgComp, neg_dgComp,
      smul_dgComp, h, h', add_neg_cancel, and_self]
  · have e : (P.d (p + 1) (p + 1 + 1)).hom ((P.d p (p + 1)).hom x) = 0 :=
      congrArg (fun a => a.hom x) (P.d_comp_d p (p + 1) (p + 1 + 1))
    simp only [degree, relations, map_add, map_neg, add_dgComp, neg_dgComp, h, h',
      add_neg_cancel, dgDifferential_dgDifferential, e, map_zero, neg_zero,
      zero_add, and_self]

variable (B : QuotientBy (I := Relations P) (X := fun _ => X) (p := degree P) (relations F) Z)

include B in
private theorem of_relations : Nonempty (Copower P X Z) := by
  let l (p : ℤ) (x : P.X p) := dgComp k (basis F p x) B.π (add_zero p)
  have hd (p : ℤ) (x : P.X p) : dgComp k (dgDifferential k p (basis F p x)) B.π (add_zero _) =
      l (p + 1) ((P.d p (p + 1)).hom x) := by
    have e := B.zero (.inr (.inr ⟨p, x⟩))
    simp only [degree, relations, add_dgComp, neg_dgComp] at e
    rw [← sub_eq_add_neg, sub_eq_zero] at e
    exact e
  let leg (p : ℤ) : P.X p →ₗ[k] DGHom k p X Z :=
    { toFun := l p
      map_add' := fun x y => by
        have e := B.zero (.inl ⟨p, x, y⟩)
        simp only [degree, relations, add_dgComp, neg_dgComp] at e
        rw [← sub_eq_add_neg, sub_eq_zero] at e
        exact e
      map_smul' := fun r x => by
        have e := B.zero (.inr (.inl (r, ⟨p, x⟩)))
        simp only [degree, relations, add_dgComp, neg_dgComp, smul_dgComp] at e
        rw [← sub_eq_add_neg, sub_eq_zero] at e
        exact e }
  refine ⟨⟨leg, ?_, ?_, ?_⟩⟩
  · intro p x
    change dgDifferential k p (dgComp k (basis F p x) B.π (add_zero _)) = _
    rw [dgDifferential_dgComp, B.closed, dgComp_zero, smul_zero, add_zero, hd]
    rfl
  · intro Y n g
    obtain ⟨f, h, h'⟩ := F.desc (Z := Y) (n := n) (fun s => g s.1 s.2)
      (fun s => g (s.1 + 1) ((P.d _ _).hom s.2))
    have hz := desc_zero F g f (fun p x => h ⟨p, x⟩) (fun p x => h' ⟨p, x⟩)
    obtain ⟨u, hu⟩ := B.desc f (fun s => (hz s).1) (fun s => (hz s).2)
    refine ⟨u, fun p x => ?_⟩
    change dgComp k (dgComp k (basis F p x) B.π (add_zero _)) u rfl = _
    rw [dgComp_assoc k _ _ _ _ (zero_add n) (by omega), hu]
    exact h ⟨p, x⟩
  · intro Y n f g h
    apply B.ext
    apply F.ext
    · rintro ⟨p, x⟩
      rw [← dgComp_assoc k _ B.π f (add_zero _) _ (by omega),
        ← dgComp_assoc k _ B.π g (add_zero _) _ (by omega)]
      exact h p x
    · rintro ⟨p, x⟩
      change dgComp k (dgDifferential k p (basis F p x)) (dgComp k B.π f (zero_add n)) rfl =
        dgComp k (dgDifferential k p (basis F p x)) (dgComp k B.π g (zero_add n)) rfl
      rw [← dgComp_assoc k _ B.π f (add_zero _) _ (by omega),
        ← dgComp_assoc k _ B.π g (add_zero _) _ (by omega), hd]
      exact h _ _

/- Copowers of complexes by a complex with small terms exist. -/
theorem exists_of_small {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
    [HasColimitsOfSize.{t, t} A] [Small.{t} k] (P : Cochains k) (h : ∀ p, Small.{t} (P.X p))
    (X : CochainComplex A ℤ) : ∃ Z, Nonempty (Copower P X Z) := by
  have hgen : Small.{t} (Generators P) := by unfold Generators; infer_instance
  have hrel : Small.{t} (Relations P) := by unfold Relations; infer_instance
  have : HasColimitsOfShape (Discrete (Generators P)) A :=
    hasColimitsOfShape_of_equivalence (Discrete.equivalence (equivShrink.{t} (Generators P)).symm)
  have : HasColimitsOfShape (Discrete (Relations P)) A :=
    hasColimitsOfShape_of_equivalence (Discrete.equivalence (equivShrink.{t} (Relations P)).symm)
  obtain ⟨V, ⟨L⟩⟩ := exists_free k (fun _ : Generators P => X) Sigma.fst
  obtain ⟨Z, ⟨R⟩⟩ := exists_quotient k (I := Relations P) (X := fun _ => X) (p := degree P)
    (relations L)
  exact ⟨Z, of_relations L R⟩

end Copower

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation
