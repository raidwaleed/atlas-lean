/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Topology.Category.CompactlyGenerated.GeneratedBy
public import MathlibExt.Topology.Convenient.QuotientProduct

/-!
# Products of compactly generated spaces with a locally compact factor

A product of two `u`-compactly generated spaces is again `u`-compactly
generated when either factor is locally compact Hausdorff.  The proof tests
continuity on compact probes in one factor at a time, by currying, and keeps
the compact-probe and carrier universes independent.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u v w

open Topology

/-- A product of `u`-compactly generated spaces is `u`-compactly generated
when the left factor is locally compact Hausdorff. -/
theorem uCompactlyGeneratedSpace_prod_of_locallyCompact_left
    {A : Type w} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    [LocallyCompactSpace A] [T2Space A]
    [UCompactlyGeneratedSpace.{u} A]
    [UCompactlyGeneratedSpace.{u} B] :
    UCompactlyGeneratedSpace.{u} (A × B) := by
  refine uCompactlyGeneratedSpace_of_continuous_maps fun {Z} _ f hf ↦ ?_
  have hProbe (T : CompHaus.{u}) (b : C(T, B)) :
      Continuous fun p : A × T ↦ f (p.1, b p.2) :=
    ContinuousMap.continuous_uncurry_of_continuous
      ⟨fun x ↦ (⟨fun t ↦ f (x, b t), hf T (.prodMk (.const T x) b)⟩ : C(T, Z)),
        continuous_from_uCompactlyGeneratedSpace _ fun S a ↦
          ContinuousMap.continuous_of_continuous_uncurry _
            (hf (CompHaus.of (S × T)) (a.prodMap b))⟩
  have hCurry : Continuous fun q : B × A ↦ f (q.2, q.1) :=
    ContinuousMap.continuous_uncurry_of_continuous
      ⟨fun y ↦ (⟨fun x ↦ f (x, y), continuous_from_uCompactlyGeneratedSpace _ fun S a ↦
          hf S (a.prodMk (.const S y))⟩ : C(A, Z)),
        continuous_from_uCompactlyGeneratedSpace _ fun T b ↦
          ContinuousMap.continuous_of_continuous_uncurry _
            ((hProbe T b).comp continuous_swap)⟩
  exact hCurry.comp continuous_swap

/-- A product of `u`-compactly generated spaces is `u`-compactly generated
when the right factor is locally compact Hausdorff. -/
theorem uCompactlyGeneratedSpace_prod_of_locallyCompact_right
    {A : Type w} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    [LocallyCompactSpace B] [T2Space B]
    [UCompactlyGeneratedSpace.{u} A]
    [UCompactlyGeneratedSpace.{u} B] :
    UCompactlyGeneratedSpace.{u} (A × B) := by
  let P := CompactlyGenerated.compactHausProbes.{u}
  have hBA : UCompactlyGeneratedSpace.{u} (B × A) :=
    uCompactlyGeneratedSpace_prod_of_locallyCompact_left
      (A := B) (B := A)
  have hGeneratedBA : IsGeneratedBy P (B × A) :=
    isGeneratedBy_compactHausProbes_iff.2 hBA
  let _ : IsGeneratedBy P (B × A) := hGeneratedBA
  have hGeneratedAB : IsGeneratedBy P (A × B) :=
    (Homeomorph.prodComm B A).isQuotientMap.isGeneratedBy
  exact isGeneratedBy_compactHausProbes_iff.1 hGeneratedAB
