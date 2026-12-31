/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.StrictSupport

/-!
# A criterion for self-compactness in terms of sections of kernels

It suffices to have a class of terms closed under sums, with sections on those terms and
their kernels acyclic on the basis. The two short exact sequences of cycles then give the
same vanishing for the boundaries and homology, without assumptions on cokernels in the class.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DescendingHomotopy

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Abelian
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.StrictModels
  MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DerivedSum
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DescendingResolution
  MathlibExt.CategoryTheory.OrdinaryRealization.Internal.FiniteSupport
open HomologicalComplex

universe u v w t
attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] {X : A}
    {Y : CochainComplex A ℤ}

/- Orthogonality is invariant under isomorphism of the second object. -/
theorem Orthogonal.iso_right {M N : A} (e : M ≅ N) (h : Orthogonal.{u, v, w} X M) :
    Orthogonal.{u, v, w} X N := by
  intro d hd x
  have he := congrArg (fun y : Ext.{w} X M d => y.comp (Ext.mk₀ e.hom) (add_zero d))
    (h _ hd (x.comp (Ext.mk₀ e.inv) (add_zero d)))
  rw [Ext.comp_assoc _ _ _ (add_zero d) (zero_add 0) (by omega), Ext.mk₀_comp_mk₀,
    Iso.inv_hom_id, Ext.comp_mk₀_id, Ext.zero_comp] at he
  exact he

/- If `X` is orthogonal to `S.X₁` and `S.X₂`, it is orthogonal to `S.X₃`. -/
theorem Orthogonal.cokernel {S : ShortComplex A} (hs : S.ShortExact)
    (h₁ : Orthogonal.{u, v, w} X S.X₁) (h₂ : Orthogonal.{u, v, w} X S.X₂) :
    Orthogonal.{u, v, w} X S.X₃ := by
  intro d hd x
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ X hs x rfl (h₁ _ (by omega) _)
  rw [← hy, h₂ d hd y, Ext.zero_comp]

/- If `X` is orthogonal to the terms and cycles of `Y`, then `Regular X Y` holds. -/
theorem regular_of_cycles (ht : ∀ i, Orthogonal.{u, v, w} X (Y.X i))
    (hc : ∀ i, Orthogonal.{u, v, w} X (Y.cycles i)) : Regular.{u, v, w} X Y := by
  have hb (i : ℤ) : Orthogonal.{u, v, w} X (Boundary Y i) := by
    let j := i - 1
    have e : j + 1 = i := by unfold j; omega
    let S := ShortComplex.mk _ _ (cycles_targetMap (Y := Y) j i)
    have hs : S.ShortExact := {
      exact := ShortComplex.exact_of_f_is_kernel S (targetMapKernel j i e)
      mono_f := inferInstanceAs (Mono (Y.iCycles j))
      epi_g := targetMap_epi j i e }
    exact Orthogonal.cokernel hs (hc j) (ht j)
  refine ⟨hc, hb, fun i => ?_⟩
  let S := ShortComplex.mk _ _ (kernel.condition (Y.homologyπ i))
  have hs : S.ShortExact := {
    exact := ShortComplex.exact_of_f_is_kernel S (kernelIsKernel _)
    mono_f := inferInstanceAs (Mono (kernel.ι (Y.homologyπ i)))
    epi_g := inferInstanceAs (Epi (Y.homologyπ i)) }
  exact Orthogonal.cokernel hs (hb i) (hc i)

variable (P : ObjectProperty A) [P.IsClosedUnderIsomorphisms]

/- `X` has no higher extensions by objects of `P` or by kernels of maps between them. -/
def AcyclicKernels (X : A) : Prop :=
  (∀ M, P M → Orthogonal.{u, v, w} X M) ∧
    ∀ ⦃M N⦄, P M → P N → ∀ f : M ⟶ N, Orthogonal.{u, v, w} X (kernel f)

omit [P.IsClosedUnderIsomorphisms] in
/- Under `AcyclicKernels P X`, complexes `Y` with terms in `P` satisfy `Regular X Y`. -/
theorem regular (h : AcyclicKernels.{u, v, w} P X) (hy : Terms P Y) : Regular.{u, v, w} X Y := by
  refine regular_of_cycles (fun i => h.1 _ (hy i)) (fun i => ?_)
  let e := (Y.sc i).cyclesIsoKernel
  have hk := h.2 (hy i) (hy _) (Y.sc i).g
  exact Orthogonal.iso_right e.symm hk

variable {P} [P.ContainsZero]

omit [HasExt A] in
/- The single complex on an object of `P` has terms in `P`. -/
theorem single_terms (h : P X) : Terms P (one X 0) := by
  intro i
  by_cases hi : i = 0
  · subst i
    exact P.prop_of_iso (singleObjXSelf _ _ _).symm h
  exact P.prop_of_isZero (isZero_single_obj_X _ _ _ _ hi)

variable [HasColimitsOfSize.{t, t} A] [∀ J : Type t, P.IsClosedUnderColimitsOfShape (Discrete J)]
    [P.IsClosedUnderBinaryCoproducts]
    (sums : ∀ J : Type t, ExactSums A J) (small : SectionFinite.{u, v, t} P X)

include sums small in
/- Under `AcyclicKernels`, detection and finite support, `X` is compact relative to `E`. -/
theorem compact_of_kernels {E : A} (he : P E) (h : AcyclicKernels.{u, v, w} P X)
    (hE : AcyclicKernels.{u, v, w} P E)
    (hd : ∀ (M : A) Y, Terms P Y → Regular.{u, v, w} M Y → ∀ n, DetectsAt n M Y) :
    CompactRelative.{_, _, t} (DerivedCategory.Q.obj (one E 0)) (DerivedCategory.Q.obj
      (one X 0)) := by
  intro J
  refine StrictModels.relative sums small (fun Y hy n => ?_)
    ⟨single_terms he, fun Y hy => ?_⟩
  · have hr := regular P h hy
    exact represent n hr (hd X Y hy hr n)
  · have hr := regular P hE hy
    exact single_out hr (hd E Y hy hr)

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DescendingHomotopy
