/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

/-!
# Weak Hausdorff spaces

A topological space is weak Hausdorff when every continuous image of a
compact Hausdorff space is closed.  We use an explicit universe parameter
for the compact Hausdorff probes, parallel to `UCompactlyGeneratedSpace`.

For compactly generated spaces, weak Hausdorffness is equivalently detected
by closed equalizers of pairs of maps from compact Hausdorff probes.  This
formulation does not use the ordinary product diagonal, which would impose
the strictly stronger Hausdorff condition.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u v

open Set TopologicalSpace Filter
open scoped Topology

/-- A space is `u`-weak Hausdorff when every continuous image of a compact
Hausdorff space in universe `u` is closed. -/
@[univ_out_params]
class UWeakHausdorffSpace (X : Type v) [TopologicalSpace X] : Prop where
  /-- Continuous images of compact Hausdorff probes are closed. -/
  isClosed_range :
    ∀ (K : CompHaus.{u}) (f : C(K, X)), IsClosed (Set.range f)

/-- The same-universe weak-Hausdorff predicate. -/
abbrev WeakHausdorffSpace (X : Type u) [TopologicalSpace X] : Prop :=
  UWeakHausdorffSpace.{u} X

/-- Every Hausdorff space is weak Hausdorff. -/
theorem uWeakHausdorffSpaceOfT2
    (X : Type v) [TopologicalSpace X] [T2Space X] :
    UWeakHausdorffSpace.{u} X where
  isClosed_range _ f := (isCompact_range f.continuous).isClosed

variable {X : Type v}

instance (priority := 100) [TopologicalSpace X] [T2Space X] :
    UWeakHausdorffSpace.{u} X :=
  uWeakHausdorffSpaceOfT2 X

namespace UWeakHausdorffSpace

/-- Every weak-Hausdorff space is T1.  This is a named value, rather than a
global instance, because the compact-probe universe is not determined by a
bare `T1Space X` goal. -/
theorem toT1Space (X : Type v) [TopologicalSpace X]
    [UWeakHausdorffSpace.{u} X] : T1Space X where
  t1 x := by
    let K : CompHaus.{u} := CompHaus.of (ULift.{u} (Fin 1))
    rw [← Set.range_const (ι := K)]
    exact isClosed_range K (ContinuousMap.const K x)

end UWeakHausdorffSpace

private theorem isClosed_equalizer_of_uWeakHausdorffSpace
    {X : Type v} [TopologicalSpace X]
    [UWeakHausdorffSpace.{u} X]
    (K : CompHaus.{u}) (f g : C(K, X)) :
    IsClosed {k | f k = g k} := by
  let _ : T1Space X := UWeakHausdorffSpace.toT1Space X
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro a ha
  have hU : f ⁻¹' {g a}ᶜ ∈ 𝓝 a :=
    (isOpen_compl_singleton.preimage f.continuous).mem_nhds ha
  obtain ⟨V, hV, hClosed, hsub⟩ := exists_mem_nhds_isClosed_subset hU
  let _ : CompactSpace V := hClosed.isClosedEmbedding_subtypeVal.compactSpace
  have hImage : IsClosed (f '' V) := by
    rw [Set.image_eq_range]
    exact UWeakHausdorffSpace.isClosed_range (CompHaus.of V) (f.restrict V)
  have hga : g a ∉ f '' V := by
    rintro ⟨b, hb, he⟩
    exact hsub hb he
  have hg : g ⁻¹' (f '' V)ᶜ ∈ 𝓝 a :=
    (hImage.isOpen_compl.preimage g.continuous).mem_nhds hga
  exact mem_of_superset (inter_mem hV hg) fun b ⟨hb, hgb⟩ he ↦ hgb ⟨b, hb, he⟩

private theorem uWeakHausdorffSpace_of_isClosed_equalizer
    {X : Type v} [TopologicalSpace X]
    [UCompactlyGeneratedSpace.{u} X]
    (h : ∀ (K : CompHaus.{u}) (f g : C(K, X)),
      IsClosed {k | f k = g k}) :
    UWeakHausdorffSpace.{u} X where
  isClosed_range K f := by
    apply UCompactlyGeneratedSpace.isClosed
    intro L g
    let A : Set (K × L) := {p | f p.1 = g p.2}
    have hA : IsClosed A :=
      h (CompHaus.of (K × L)) (f.comp ContinuousMap.fst) (g.comp ContinuousMap.snd)
    have hImage : Prod.snd '' A = g ⁻¹' Set.range f := by
      ext l
      simp [A]
    rw [← hImage]
    exact isClosedMap_snd_of_compactSpace A hA

/-- In a compactly generated space, weak Hausdorffness is equivalent to
closedness of every equalizer of two maps from a compact Hausdorff probe. -/
theorem uWeakHausdorffSpace_iff_isClosed_equalizer
    {X : Type v} [TopologicalSpace X]
    [UCompactlyGeneratedSpace.{u} X] :
    UWeakHausdorffSpace.{u} X ↔
      ∀ (K : CompHaus.{u}) (f g : C(K, X)),
        IsClosed {k | f k = g k} :=
  ⟨fun _ ↦ isClosed_equalizer_of_uWeakHausdorffSpace,
    uWeakHausdorffSpace_of_isClosed_equalizer⟩
