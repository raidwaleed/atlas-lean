/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.SingleHomology
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DerivedSumTransport
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DescendingResolution
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.FixedComparison
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.SheafCells

/-!
# Descending homotopies and detection on homology

Homotopies built by descending corrections, and the resulting detection of maps on homology.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
## Descending homotopies with corrections by cycles

For a bounded-above source one can construct a null-homotopy downwards, allowing a correction
by a cycle in the component just constructed. The correction does not affect the preceding
homotopy equation. There is no boundedness condition on the target.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DescendingHomotopy

open _root_.CategoryTheory _root_.CategoryTheory.Limits HomologicalComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
    {K Y : CochainComplex C ℤ} (f : K ⟶ Y)

/- A closed map in degree `i` that agrees with `f` on cycles. -/
structure Residual (i : ℤ) where
  /- The map. -/
  map : K.X i ⟶ Y.X i
  /- The map takes values in the cycles. -/
  closed : map ≫ Y.d i (i + 1) = 0
  /- The map agrees with `f` on cycles. -/
  agrees : K.iCycles i ≫ map = K.iCycles i ≫ f.f i

/- A decomposition of `r.map` into a map after the differential and a boundary. -/
structure Correction (i : ℤ) (r : Residual f i) where
  /- The map applied after the differential of `K`. -/
  adjust : K.X (i + 1) ⟶ Y.X i
  /- The map `adjust` takes values in the cycles. -/
  zero : adjust ≫ Y.d i (i + 1) = 0
  /- The map followed by the differential of `Y`. -/
  lift : ∀ (j : ℤ), j + 1 = i → (K.X i ⟶ Y.X j)
  /- The residual is `adjust` after the differential plus a lifted boundary. -/
  eq : ∀ (j : ℤ) (e : j + 1 = i), r.map = K.d i (i + 1) ≫ adjust + lift j e ≫ Y.d j i

variable (solve : ∀ i (r : Residual f i), Correction f i r) (n : ℤ) [K.IsStrictlyLE n]

private def step (i : ℤ) (r : Residual f (i + 1)) : Residual f i where
  map := f.f i - K.d i (i + 1) ≫ (solve _ r).lift i rfl
  closed := by
    have a := congrArg (fun z => K.d i (i + 1) ≫ z) ((solve _ r).eq i rfl)
    rw [Preadditive.comp_add, d_comp_d_assoc, zero_comp, zero_add] at a
    rw [Preadditive.sub_comp, Category.assoc, f.comm, ← a]
    have e := congrArg (fun z => K.toCycles i (i + 1) ≫ z) r.agrees
    simp only [← Category.assoc, HomologicalComplex.toCycles_i] at e
    exact sub_eq_zero.mpr e.symm
  agrees := by rw [Preadditive.comp_sub, iCycles_d_assoc, zero_comp, sub_zero]

private def residual (i : ℤ) : Residual f i :=
  if h : i ≤ n then step f solve i (residual (i + 1))
  else ⟨f.f i, (K.isZero_of_isStrictlyLE n i (by omega)).eq_of_src _ _, rfl⟩
termination_by (n + 1 - i).toNat
decreasing_by omega

private abbrev correction (i : ℤ) := solve i (residual f solve n i)

private theorem residual_eq (i : ℤ) :
    (residual f solve n i).map = f.f i - K.d i (i + 1) ≫ (correction f solve n
      (i + 1)).lift i rfl := by
  by_cases hi : i ≤ n
  · rw [residual, dite_eq_left hi]
    rfl
  exact (K.isZero_of_isStrictlyLE n i (by omega)).eq_of_src _ _

private def value (i : ℤ) : K.X (i + 1) ⟶ Y.X i :=
  (correction f solve n (i + 1)).lift i rfl + (correction f solve n i).adjust

private theorem equation (i : ℤ) : f.f (i + 1) =
    K.d (i + 1) (i + 1 + 1) ≫ value f solve n (i + 1) + value f solve n i ≫ Y.d i (i + 1) := by
  have e := (correction f solve n (i + 1)).eq i rfl
  rw [residual_eq] at e
  rw [value, value, Preadditive.comp_add, Preadditive.add_comp, Correction.zero, add_zero,
    add_assoc, ← e, add_sub_cancel]

private def homotopy : Homotopy f 0 where
  hom i j := if e : j + 1 = i then e ▸ value f solve n j else 0
  zero i j h := dite_eq_right h
  comm i := by
    obtain ⟨j, rfl⟩ : ∃ j : ℤ, i = j + 1 := ⟨i - 1, by omega⟩
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (j + 1) (j + 1 + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel j (j + 1) from rfl), zero_f_apply, add_zero,
      dite_eq_left rfl, dite_eq_left rfl]
    exact equation f solve n j

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DescendingHomotopy

end

/-!
## Ext vanishing for the successive quotients of a resolution

The opcycles of a bounded-above resolution inherit vanishing of positive Ext from the terms
and the resolved object. A map out of a term that kills cycles then extends across the next
differential. This is the horizontal part of the descent of a homotopy.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DescendingHomotopy

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Abelian
open HomologicalComplex

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    {A B D X Y : C}

/- The positive extension groups of `X` by `Y` vanish. -/
def Orthogonal (X Y : C) : Prop := ∀ d : ℕ, 0 < d → ∀ a : Ext.{w} X Y d, a = 0

private theorem Orthogonal.iso (e : X ≅ A) (h : Orthogonal.{u, v, w} X Y) :
    Orthogonal.{u, v, w} A Y := by
  intro d hd a
  have ha := h d hd ((Ext.mk₀ e.hom).comp a (zero_add d))
  have hb := congrArg (fun b : Ext.{w} X Y d => (Ext.mk₀ e.inv).comp b (zero_add d)) ha
  simpa only [Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id, Ext.mk₀_id_comp, Ext.comp_zero] using hb

private theorem Orthogonal.kernel {S : ShortComplex C} (hS : S.ShortExact)
    (hm : Orthogonal.{u, v, w} S.X₂ Y) (hr : Orthogonal.{u, v, w} S.X₃ Y) : Orthogonal.{u, v,
      w} S.X₁ Y := by
  intro d hd x
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS Y x (show 1 + d = d + 1 by omega)
    (hr _ (by omega) _)
  rw [← hy, hm d hd y, Ext.comp_zero]

private theorem extend {S : ShortComplex C} (hS : S.ShortExact) (h : Orthogonal.{u, v, w} S.X₃ Y)
    (a : S.X₁ ⟶ Y) : ∃ b : S.X₂ ⟶ Y, S.f ≫ b = a := by
  obtain ⟨b, hb⟩ := Ext.contravariant_sequence_exact₁ hS Y (Ext.mk₀ a) (add_zero 1)
    (h 1 (by decide) _)
  obtain ⟨b, rfl⟩ := (Ext.mk₀_bijective _ _).2 b
  rw [Ext.mk₀_comp_mk₀] at hb
  exact ⟨b, (Ext.mk₀_bijective _ _).1 hb⟩

/- Maps from `X` to `S.X₃` lift to `S.X₂` if `X` is orthogonal to `S.X₁`. -/
theorem lift {S : ShortComplex C} (hS : S.ShortExact) (h : Orthogonal.{u, v, w} X S.X₁)
    (a : X ⟶ S.X₃) : ∃ b : X ⟶ S.X₂, b ≫ S.g = a := by
  obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₃ X hS (Ext.mk₀ a) rfl (h 1 (by decide) _)
  obtain ⟨b, rfl⟩ := (Ext.mk₀_bijective _ _).2 b
  rw [Ext.mk₀_comp_mk₀] at hb
  exact ⟨b, (Ext.mk₀_bijective _ _).1 hb⟩

variable (K : CochainComplex C ℤ)

private def sequence (i : ℤ) : ShortComplex C :=
  ShortComplex.mk (K.fromOpcycles i (i + 1)) (K.pOpcycles (i + 1)) (by
    rw [← cancel_epi (K.pOpcycles i), ← Category.assoc, p_fromOpcycles, d_pOpcycles, comp_zero])

omit [HasExt C] in
private theorem sequence_exact (i : ℤ) (h : K.ExactAt i) : (sequence K i).ShortExact := by
  have hm : Mono (K.fromOpcycles i (i + 1)) := by
    let T := ShortComplex.mk _ _ (K.homologyι_comp_fromOpcycles i (i + 1))
    have hT : T.Exact := ShortComplex.exact_of_f_is_kernel _
      (K.homologyIsKernel i (i + 1) (ComplexShape.next_eq' _ rfl))
    have : Mono T.f := inferInstanceAs (Mono (K.homologyι i))
    rw [Preadditive.mono_iff_cancel_zero]
    intro Z z hz
    have ht := hT.lift_f z hz
    exact ht.symm.trans (by rw [h.isZero_homology.eq_of_tgt (hT.lift z hz) 0, zero_comp])
  let S := ShortComplex.mk _ _ (K.d_pOpcycles i (i + 1))
  have hs : S.Exact := ShortComplex.exact_of_g_is_cokernel S
    (K.opcyclesIsCokernel i (i + 1) (ComplexShape.prev_eq' _ rfl))
  let a : S ⟶ sequence K i := ShortComplex.homMk (K.pOpcycles i) (𝟙 _) (𝟙 _)
    (by simp [S, sequence]) (by simp [S, sequence])
  have : Epi a.τ₁ := inferInstanceAs (Epi (K.pOpcycles i))
  have : IsIso a.τ₂ := inferInstanceAs (IsIso (𝟙 (K.X (i + 1))))
  have : Mono a.τ₃ := inferInstanceAs (Mono (𝟙 (K.opcycles (i + 1))))
  exact { exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono a).1 hs,
          mono_f := hm, epi_g := inferInstanceAs (Epi (K.pOpcycles (i + 1))) }

variable (n : ℤ) [K.IsStrictlyLE n] (hex : ∀ i, i < n → K.ExactAt i)
    (ht : ∀ i, Orthogonal.{u, v, w} (K.X i) Y) (hh : Orthogonal.{u, v, w} (K.homology n) Y)

include hex ht hh in
private theorem quotient (i : ℤ) (hi : i ≤ n) : Orthogonal.{u, v, w} (K.opcycles i) Y := by
  by_cases e : i = n
  · subst i
    exact hh.iso (K.isoHomologyι n (n + 1) (ComplexShape.next_eq' _ rfl)
      ((K.isZero_of_isStrictlyLE n (n + 1) (by omega)).eq_of_tgt _ _))
  exact Orthogonal.kernel (sequence_exact K i (hex i (by omega))) (ht (i + 1))
    (quotient (i + 1) (by omega))
termination_by (n - i).toNat
decreasing_by omega

include hex ht hh in
private theorem through_d (i : ℤ) (a : K.X i ⟶ Y) (ha : K.iCycles i ≫ a = 0) :
    ∃ b : K.X (i + 1) ⟶ Y, K.d i (i + 1) ≫ b = a := by
  by_cases hi : i < n
  · let j := (ComplexShape.up ℤ).prev i
    have h : K.d j i ≫ a = 0 := by rw [← K.toCycles_i j i, Category.assoc, ha, comp_zero]
    obtain ⟨b, hb⟩ := extend (sequence_exact K i (hex _ hi))
      (quotient K n hex ht hh (i + 1) (by omega)) (K.descOpcycles a j rfl h)
    change K.fromOpcycles i (i + 1) ≫ b = _ at hb
    exact ⟨b, by rw [← K.p_fromOpcycles i (i + 1), Category.assoc, hb, p_descOpcycles]⟩
  have h := K.isIso_iCycles i (i + 1) (ComplexShape.next_eq' _ rfl)
    ((K.isZero_of_isStrictlyLE n (i + 1) (by omega)).eq_of_tgt _ _)
  exact ⟨0, by rw [comp_zero, ← cancel_epi (K.iCycles i), comp_zero, ha]⟩

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DescendingHomotopy

end

/-!
## Null-homotopies from vanishing on homology

Let the source be bounded above with homology in a single degree. If the source terms have
no higher Ext into the cycles, boundaries and homology of the target, and the resolved object
has no higher Ext into its homology, any map zero on homology is null-homotopic. The target
need not be bounded in either direction.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DescendingHomotopy

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Abelian
open HomologicalComplex

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {X : C}
    {K Y : CochainComplex C ℤ}

/- The kernel of the map from cycles to homology in degree `i`. -/
def Boundary (Y : CochainComplex C ℤ) (i : ℤ) := kernel (Y.homologyπ i)

/- Positive extensions of `X` by the cycles, boundaries and homology of `Y` vanish. -/
structure Regular (X : C) (Y : CochainComplex C ℤ) : Prop where
  /- Positive extensions of `X` by the cycles vanish. -/
  cycles : ∀ i, Orthogonal.{u, v, w} X (Y.cycles i)
  /- Positive extensions of `X` by the boundaries vanish. -/
  boundaries : ∀ i, Orthogonal.{u, v, w} X (Boundary Y i)
  /- Positive extensions of `X` by the homology vanish. -/
  homology : ∀ i, Orthogonal.{u, v, w} X (Y.homology i)

private theorem Regular.represent (h : Regular.{u, v, w} X Y) (i : ℤ) (x : X ⟶ Y.homology i) :
    ∃ a : X ⟶ Y.cycles i, a ≫ Y.homologyπ i = x := by
  let S := ShortComplex.mk _ _ (kernel.condition (Y.homologyπ i))
  have hs : S.ShortExact := {
    exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
    mono_f := inferInstanceAs (Mono (kernel.ι (Y.homologyπ i)))
    epi_g := inferInstanceAs (Epi (Y.homologyπ i)) }
  exact lift hs (h.boundaries i) x

/- The differential of `Y`, as a map to the boundaries. -/
abbrev targetMap (Y : CochainComplex C ℤ) (j i : ℤ) : Y.X j ⟶ kernel (Y.homologyπ i) :=
  kernel.lift (Y.homologyπ i) (Y.toCycles j i) (Y.toCycles_comp_homologyπ j i)

omit [HasExt C] in
/- The differential of `Y` maps onto the boundaries. -/
theorem targetMap_epi (j i : ℤ) (e : j + 1 = i) : Epi (targetMap Y j i) := by
  let S := ShortComplex.mk _ _ (Y.toCycles_comp_homologyπ j i)
  have h : S.Exact := ShortComplex.exact_of_g_is_cokernel S
    (Y.homologyIsCokernel j i (ComplexShape.prev_eq' _ e))
  exact h.epi_kernelLift

omit [HasExt C] in
/- The map to the boundaries is zero on cycles. -/
theorem cycles_targetMap (j i : ℤ) : Y.iCycles j ≫ targetMap Y j i = 0 := by
  rw [← cancel_mono (kernel.ι (Y.homologyπ i) ≫ Y.iCycles i), Category.assoc,
    ← Category.assoc (targetMap Y j i), kernel.lift_ι, toCycles_i, iCycles_d, zero_comp]

/- The cycles of `Y` are the kernel of `targetMap Y j i`. -/
def targetMapKernel (j i : ℤ) (e : j + 1 = i) :
    IsLimit (KernelFork.ofι (Y.iCycles j) (cycles_targetMap j i)) := by
  refine KernelFork.IsLimit.ofι _ _ (fun a h => Y.liftCycles a i (ComplexShape.next_eq' _ e) ?_)
    (fun _ _ => Y.liftCycles_i ..) (fun _ _ _ _ => ?_)
  · rw [← Y.toCycles_i j i, ← kernel.lift_ι (Y.homologyπ i) (Y.toCycles j i)
      (Y.toCycles_comp_homologyπ j i), Category.assoc, ← Category.assoc, h, zero_comp]
  · rwa [← cancel_mono (Y.iCycles j), liftCycles_i]

private theorem Regular.boundary (h : Regular.{u, v, w} X Y) (j i : ℤ) (e : j + 1 = i)
    (x : X ⟶ Y.cycles i) (hx : x ≫ Y.homologyπ i = 0) :
    ∃ b : X ⟶ Y.X j, b ≫ Y.d j i = x ≫ Y.iCycles i := by
  let S := ShortComplex.mk _ _ (cycles_targetMap (Y := Y) j i)
  have hs : S.ShortExact := {
    exact := ShortComplex.exact_of_f_is_kernel S (targetMapKernel j i e)
    mono_f := inferInstanceAs (Mono (Y.iCycles j))
    epi_g := targetMap_epi j i e }
  obtain ⟨b, hb⟩ := lift hs (h.cycles j) (kernel.lift _ x hx)
  change b ≫ targetMap Y j i = kernel.lift _ x hx at hb
  refine ⟨b, ?_⟩
  have ht := congrArg (fun a => a ≫ kernel.ι (Y.homologyπ i) ≫ Y.iCycles i) hb
  simpa only [Category.assoc, targetMap, kernel.lift_ι_assoc, toCycles_i] using ht

variable (f : K ⟶ Y) (n : ℤ) [K.IsStrictlyLE n] (hex : ∀ i, i < n → K.ExactAt i)
    (ht : ∀ i, Regular.{u, v, w} (K.X i) Y)
    (hh : ∀ i, Orthogonal.{u, v, w} (K.homology n) (Y.homology i))
    (hf : ∀ i, homologyMap f i = 0)

include hex ht hh hf in
private theorem correction_exists (i : ℤ) (r : Residual f i) : Nonempty (Correction f i r) := by
  let z := Y.liftCycles r.map (i + 1) (ComplexShape.next_eq' _ rfl) r.closed
  have hz : z ≫ Y.iCycles i = r.map := Y.liftCycles_i ..
  have he : K.iCycles i ≫ z = cyclesMap f i := by
    rw [← cancel_mono (Y.iCycles i), Category.assoc, hz, r.agrees, cyclesMap_i]
  have hc : K.iCycles i ≫ z ≫ Y.homologyπ i = 0 := by
    rw [← Category.assoc, he, ← homologyπ_naturality, hf, comp_zero]
  obtain ⟨b, hb⟩ := through_d K n hex (fun j => (ht j).homology i) (hh i) i _ hc
  obtain ⟨a, ha⟩ := (ht (i + 1)).represent i b
  have h₀ : (z - K.d i (i + 1) ≫ a) ≫ Y.homologyπ i = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, ha, hb, sub_self]
  choose l hl using fun j e => (ht i).boundary j i e _ h₀
  refine ⟨⟨a ≫ Y.iCycles i, by rw [Category.assoc, iCycles_d, comp_zero], l, fun j e => ?_⟩⟩
  rw [hl, Preadditive.sub_comp, hz, Category.assoc, add_sub_cancel]

include hex ht hh hf in
private theorem null : Nonempty (Homotopy f 0) :=
  ⟨homotopy f (fun i r => (correction_exists f n hex ht hh hf i r).some) n⟩

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DescendingHomotopy

end

/-!
## Detection on homology for maps from a single object

Resolve a right-fraction denominator using the given class of covers. The descending homotopy
criterion applies to the resulting numerator when the target has acyclic sections on cycles,
boundaries and homology. This works for unbounded target complexes.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DescendingHomotopy

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Abelian
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DescendingResolution
open HomologicalComplex

universe u v w
attribute [local instance] HasDerivedCategory.standard

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {X : C}
    {K Y : CochainComplex C ℤ} {P : ObjectProperty C} (E : Covers P)

/- The object `X`, as a complex in degree `n`. -/
abbrev one (X : C) (n : ℤ) : CochainComplex C ℤ := (single C (.up ℤ) n).obj X

private theorem numerator (n : ℤ) [K.IsStrictlyLE n] (s : K ⟶ one X n) [QuasiIso s] (f : K ⟶ Y)
    (ht : ∀ i, Regular.{u, v, w} (K.X i) Y)
    (hx : ∀ i, Orthogonal.{u, v, w} X (Y.homology i)) (hf : homologyMap f n = 0) :
    DerivedCategory.Q.map f = 0 := by
  have he (j : ℤ) (hj : j ≠ n) : K.ExactAt j :=
    (exactAt_iff_of_quasiIsoAt s j).mpr (exactAt_single_obj _ _ _ _ hj)
  let e : K.homology n ≅ X := asIso (homologyMap s n) ≪≫ singleObjHomologySelfIso _ _ _
  have h (i : ℤ) : homologyMap f i = 0 := by
    by_cases hi : i = n
    · exact hi.symm ▸ hf
    exact (he i hi).isZero_homology.eq_of_src _ _
  obtain ⟨a⟩ := null f n (fun j hj => he j hj.ne) ht (fun i => (hx i).iso e.symm) h
  rw [DerivedCategory.Q_map_eq_of_homotopy _ a, Functor.map_zero]

omit [HasExt C] in
private theorem homology_zero {n : ℤ} (f : K ⟶ Y)
    (hf : (DerivedCategory.homologyFunctor C n).map (DerivedCategory.Q.map f) = 0) :
    homologyMap f n = 0 := by
  rw [← cancel_epi ((DerivedCategory.homologyFunctorFactors C n).hom.app K), comp_zero,
    ← DerivedCategory.homologyFunctorFactors_hom_naturality, hf, zero_comp]

include E in
private theorem detected (n : ℤ) (ht : ∀ M, P M → Regular.{u, v, w} M Y)
    (hx : ∀ i, Orthogonal.{u, v, w} X (Y.homology i))
    (x : DerivedCategory.Q.obj (one X n) ⟶ DerivedCategory.Q.obj Y)
    (h : (DerivedCategory.homologyFunctor C n).map x = 0) : x = 0 := by
  have hle : (one X n).IsStrictlyLE n := (CochainComplex.isStrictlyLE_iff _ _).2
    fun i hi => isZero_single_obj_X _ _ _ _ hi.ne'
  obtain ⟨K, hK, s, hs, f, e⟩ := DerivedCategory.right_fac_of_isStrictlyLE x n
  have hq := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).1 hs
  obtain ⟨W, t, hq', hw, hp⟩ := exists_resolution E K n
  have hn : DerivedCategory.Q.map (t ≫ f) = DerivedCategory.Q.map (t ≫ s) ≫ x := by
    rw [e, Functor.map_comp, Functor.map_comp, Category.assoc, IsIso.hom_inv_id_assoc]
  have hz : homologyMap (t ≫ f) n = 0 :=
    homology_zero _ (by rw [hn, Functor.map_comp, h, comp_zero])
  rw [← cancel_epi (DerivedCategory.Q.map (t ≫ s)), comp_zero, ← hn]
  exact numerator n (t ≫ s) (t ≫ f) (fun i => ht _ (hp i)) hx hz

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DescendingHomotopy

end

/-!
## Detection for targets with acyclic sections on a basis

A direct sum of basis cells has the same positive Ext vanishing as the cells. Thus the
resolution by sums of cells can be used to detect derived maps on homology in a single degree.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DescendingHomotopy

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Abelian
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SheafCells
  MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DerivedSum
open HomologicalComplex

universe u v w t
attribute [local instance] HasDerivedCategory.standard

section Sums

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    {X D : C} {Y : CochainComplex C ℤ}

private theorem Orthogonal.zero (h : IsZero X) : Orthogonal.{u, v, w} X D := by
  intro n _ x
  rw [← Ext.mk₀_id_comp x, h.eq_of_src (𝟙 X) 0, Ext.mk₀_zero, Ext.zero_comp]

variable {I : Type t} [HasColimitsOfShape (Discrete I) C] (sums : ExactSums C I) (V : I → C)

include sums in
private theorem Orthogonal.sum (h : ∀ i, Orthogonal.{u, v, w} (V i) D) :
    Orthogonal.{u, v, w} (∐ V) D := by
  intro n hn x
  have hq := preserves_Q sums
  let S := single C (.up ℤ) 0 ⋙ DerivedCategory.Q
  have hc := isColimitCofanMkObjOfIsColimit S V (Sigma.ι V) (coproductIsCoproduct V)
  apply Ext.homEquiv.injective
  change x.hom = (0 : Ext.{w} (∐ V) D n).hom
  rw [Ext.zero_hom]
  refine Cofan.IsColimit.hom_ext hc _ _ fun i => ?_
  change DerivedCategory.Q.map ((single C (.up ℤ) 0).map (Sigma.ι V i)) ≫ x.hom = _
  rw [DerivedCategory.Q_map_single_map, Ext.singleFunctor_map_comp_hom,
    h i n hn ((Ext.mk₀ (Sigma.ι V i)).comp x (zero_add _)), Ext.zero_hom, comp_zero]

include sums in
private theorem Regular.sum (h : ∀ i, Regular.{u, v, w} (V i) Y) : Regular.{u, v, w} (∐ V) Y where
  cycles n := Orthogonal.sum sums V fun i => (h i).cycles n
  boundaries n := Orthogonal.sum sums V fun i => (h i).boundaries n
  homology n := Orthogonal.sum sums V fun i => (h i).homology n

private theorem Regular.iso (e : X ≅ D) (h : Regular.{u, v, w} X Y) : Regular.{u, v, w} D Y where
  cycles i := (h.cycles i).iso e
  boundaries i := (h.boundaries i).iso e
  homology i := (h.homology i).iso e

private theorem Regular.zero (h : IsZero X) : Regular.{u, v, w} X Y :=
  ⟨fun _ => Orthogonal.zero h, fun _ => Orthogonal.zero h, fun _ => Orthogonal.zero h⟩

end Sums

section Cells

variable {C : Type v} [Category.{u} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {I : Type u} (W : I → C) (h : Detects R W)
    [HasExt.{w} (SheafOfModules.{u} R)]
    [∀ A : Type u, HasColimitsOfShape (Discrete A) (SheafOfModules.{u} R)]
    (sums : ∀ A : Type u, ExactSums (SheafOfModules.{u} R) A)
    {Y : CochainComplex (SheafOfModules.{u} R) ℤ} {X : SheafOfModules.{u} R}

include h sums in
/- Under orthogonality, a derived map from `X` to `Y` that vanishes on homology is zero. -/
theorem on_cells (n : ℤ) (ht : ∀ i, Regular.{_, _, w} (cell R (W i)) Y)
    (hx : ∀ i, Orthogonal.{_, _, w} X (Y.homology i))
    (x : DerivedCategory.Q.obj (one X n) ⟶ DerivedCategory.Q.obj Y)
    (hz : (DerivedCategory.homologyFunctor _ n).map x = 0) : x = 0 := by
  refine detected (covers R W h) n ?_ hx x hz
  rintro M (hM | ⟨A, a, ⟨e⟩⟩)
  · exact Regular.zero hM
  exact (Regular.sum (sums A) (fun i => cell R (W (a i))) (fun i => ht (a i))).iso e.symm

end Cells

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DescendingHomotopy

end

/-!
## Comparison on maps from a single in any degree

When homology detects derived maps from a single object, and sections on the target lift
through cycles and boundaries, every such derived map has a representative unique up to
homotopy.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DescendingHomotopy

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Abelian
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.FixedComparison
open HomologicalComplex

universe u v w
attribute [local instance] HasDerivedCategory.standard

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {X : C}
    {Y : CochainComplex C ℤ} (n : ℤ)

omit [HasExt C] in
/- A map from `X` to the cycles of `Y` gives a chain map inducing it on homology. -/
theorem from_single (a : X ⟶ Y.cycles n) :
    ∃ f : one X n ⟶ Y, (singleObjHomologySelfIso _ _ _).inv ≫ homologyMap f n = a ≫
      Y.homologyπ n := by
  let f : one X n ⟶ Y := mkHomFromSingle (a ≫ Y.iCycles n)
    (by intro i _; rw [Category.assoc, iCycles_d, comp_zero])
  have e : (singleObjCyclesSelfIso _ _ _).inv ≫ cyclesMap f n = a := by
    rw [← cancel_mono (Y.iCycles n), Category.assoc, cyclesMap_i,
      ← Category.assoc, singleObjCyclesSelfIso_inv_iCycles, show f = _ from rfl,
      mkHomFromSingle_f, Iso.inv_hom_id_assoc]
  exact ⟨f, by rw [← singleObjCyclesSelfIso_inv_homologyπ, Category.assoc,
    homologyπ_naturality, ← Category.assoc, e]⟩

/- Maps from `X` in degree `n` to `Y` that vanish on homology are zero. -/
def DetectsAt (X : C) (Y : CochainComplex C ℤ) : Prop :=
  ∀ f : DerivedCategory.Q.obj (one X n) ⟶ DerivedCategory.Q.obj Y,
    (DerivedCategory.homologyFunctor C n).map f = 0 → f = 0

/- Under `Regular` and `DetectsAt`, every derived map from `X` to `Y` comes from a chain map. -/
theorem represent (h : Regular.{u, v, w} X Y) (hd : DetectsAt n X Y)
    (g : DerivedCategory.Q.obj (one X n) ⟶ DerivedCategory.Q.obj Y) :
    ∃ f : one X n ⟶ Y, DerivedCategory.Q.map f = g := by
  let e := DerivedCategory.homologyFunctorFactors C n
  let F := DerivedCategory.homologyFunctor C n
  let a : X ⟶ Y.homology n := (singleObjHomologySelfIso (.up ℤ) n X).inv ≫
    e.inv.app (one X n) ≫ F.map g ≫ e.hom.app Y
  obtain ⟨b, hb⟩ := h.represent n a
  obtain ⟨f, hf⟩ := from_single n b
  refine ⟨f, sub_eq_zero.mp (hd _ ?_)⟩
  rw [Functor.map_sub, sub_eq_zero, ← cancel_mono (e.hom.app Y)]
  change F.map (DerivedCategory.Q.map f) ≫ e.hom.app Y = F.map g ≫ e.hom.app Y
  rw [← cancel_epi (e.inv.app (one X n)), DerivedCategory.homologyFunctorFactors_hom_naturality,
    Iso.inv_hom_id_app_assoc, ← cancel_epi (singleObjHomologySelfIso (.up ℤ) n X).inv, hf, hb]

private theorem single_null (h : Regular.{u, v, w} X Y) (f : one X n ⟶ Y)
    (hf : DerivedCategory.Q.map f =
    0) :
    Nonempty (Homotopy f 0) := by
  have hle : (one X n).IsStrictlyLE n := (CochainComplex.isStrictlyLE_iff _ _).2
    fun i hi => isZero_single_obj_X _ _ _ _ hi.ne'
  have hr (i : ℤ) : Regular.{u, v, w} ((one X n).X i) Y := by
    by_cases hi : i = n
    · subst i
      exact h.iso (singleObjXSelf _ _ _).symm
    exact Regular.zero (isZero_single_obj_X (.up ℤ) n X i hi)
  refine null f n (fun i hi => exactAt_single_obj _ _ _ _ hi.ne) hr
    (fun i => (h.homology i).iso (singleObjHomologySelfIso _ _ _).symm) ?_
  intro i
  exact homology_zero f (by rw [hf, Functor.map_zero])

/- Under `Regular` and `DetectsAt`, derived maps from `X` to `Y` are homotopy classes. -/
theorem comparison (h : Regular.{u, v, w} X Y) (hd : DetectsAt n X Y) :
    At DerivedCategory.Qh ((HomotopyCategory.quotient _ _).obj (one X n))
      ((HomotopyCategory.quotient _ _).obj Y) := by
  let H := HomotopyCategory.quotient C (.up ℤ)
  let e := DerivedCategory.quotientCompQhIso C
  constructor
  · suffices ∀ f : H.obj (one X n) ⟶ H.obj Y, DerivedCategory.Qh.map f = 0 → f = 0 from
      fun a b he => sub_eq_zero.mp (this _ (by rw [Functor.map_sub, he, sub_self]))
    intro f hf
    obtain ⟨f, rfl⟩ := H.map_surjective f
    have hq : DerivedCategory.Q.map f = 0 := by
      rw [← cancel_epi (e.hom.app (one X n)), ← DerivedCategory.quotientCompQhIso_hom_naturality,
        hf, zero_comp, comp_zero]
    obtain ⟨a⟩ := single_null n h f hq
    rw [HomotopyCategory.eq_of_homotopy _ _ a, Functor.map_zero]
  · intro f
    obtain ⟨a, ha⟩ := represent n h hd (e.inv.app _ ≫ f ≫ e.hom.app _)
    exact ⟨H.map a, by rw [← cancel_mono (e.hom.app Y),
      DerivedCategory.quotientCompQhIso_hom_naturality, ha, Iso.hom_inv_id_app_assoc]⟩

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DescendingHomotopy

end
