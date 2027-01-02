/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.RegularPiece
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Slopes of finite-dimensional analytic critical values

A selection from a finite-dimensional real analytic stationary locus has the prescribed slope
on a countable cover. The locus need not consist of isolated or nondegenerate critical points.
-/

@[expose] public section

open Filter Set Topology Module
open scoped ContDiff

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

universe u

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f d : ℝ → ℝ} {S : Set X} {t g e : X → ℝ}

namespace AnalyticLocus

private theorem reduce_subspace (h : AnalyticLocus f d S t g e) (W : Submodule ℝ X) {F G : X → X}
    {x : X} (hc : ContinuousAt F x) (ha : AnalyticAt ℝ G (F x))
    (hl : ∀ᶠ y in 𝓝 x, G (F y) = y) (hw : ∀ y ∈ S, F y ∈ W)
    (ih : ∀ (U : Set W) (t' g' e' : W → ℝ), AnalyticLocus f d U t' g' e' →
      Sloped f d (t' '' U)) [CompleteSpace X] :
    ∃ U ∈ 𝓝 x, Sloped f d (t '' (S ∩ U)) := by
  let U := {y | G (F y) = y ∧ AnalyticAt ℝ G (F y)}
  have hu : U ∈ 𝓝 x := hl.and (hc.eventually ha.eventually_analyticAt)
  let p := G ∘ W.subtypeL
  let V := {z : W | p z ∈ S ∧ AnalyticAt ℝ G z.val}
  have hp : MapsTo p V S := fun _ hz ↦ hz.1
  have hpa : ∀ z ∈ V, AnalyticAt ℝ p z := fun z hz ↦ hz.2.comp (W.subtypeL.analyticAt z)
  refine ⟨U, hu, (ih V _ _ _ (h.pullback hp hpa)).mono ?_⟩
  rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
  let z : W := ⟨F y, hw y hy⟩
  have he : p z = y := hy'.1
  exact ⟨z, ⟨he.symm ▸ hy, hy'.2⟩, congrArg t he⟩

private def Smaller (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] (f d : ℝ → ℝ) : Prop :=
  ∀ (W : Submodule ℝ X), W ≠ ⊤ → ∀ (U : Set W) (t' g' e' : W → ℝ),
    AnalyticLocus f d U t' g' e' → Sloped f d (t' '' U)

variable [FiniteDimensional ℝ X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {P : X → Y}

omit [CompleteSpace Y] in
private theorem submersion (h : AnalyticLocus f d S t g e) (ih : Smaller X f d)
    (ha : ∀ x ∈ S, AnalyticAt ℝ P x) (hz : ∀ x ∈ S, P x = 0) (hd : ∀ x ∈ S, fderiv ℝ P x ≠ 0) :
    Sloped f d (t '' S) := by
  apply Sloped.of_local
  intro x hx
  obtain ⟨B, hB⟩ := exists_scalar_projection (hd x hx)
  let q := B ∘ P
  have hq : AnalyticAt ℝ q x := (B.analyticAt _).comp (ha x hx)
  have hq' : fderiv ℝ q x ≠ 0 := by
    rw [show fderiv ℝ q x = B.comp (fderiv ℝ P x) from
      (B.hasFDerivAt.comp x (ha x hx).differentiableAt.hasFDerivAt).fderiv]
    exact hB
  obtain ⟨F, G, v, hv, hF, -, hc, hg, hl, -⟩ := analytic_straighten hq hq'
  let W := LinearMap.ker (fderiv ℝ q x).toLinearMap
  have hw : ∀ y ∈ S, F y ∈ W := by
    intro y hy
    change fderiv ℝ q x (F y) = 0
    rw [hF, show q y = B (P y) from rfl, hz y hy, map_zero]
  have hW : W ≠ ⊤ := by
    intro heq
    have hmem : v ∈ W := heq.symm ▸ Submodule.mem_top
    exact one_ne_zero (hv.symm.trans hmem)
  exact h.reduce_subspace W hc hg hl hw (ih W hW)

private theorem zero_boundary (h : AnalyticLocus f d S t g e) (ih : Smaller X f d)
    (ha : ∀ x ∈ S, AnalyticAt ℝ P x) (hz : ∀ x ∈ S, P x = 0)
    (hne : ∀ x ∈ S, ¬ ∀ᶠ y in 𝓝 x, P y = 0) : Sloped f d (t '' S) := by
  let U := fun n : ℕ ↦ {x ∈ S | iteratedFDeriv ℝ n P x = 0 ∧
    fderiv ℝ (iteratedFDeriv ℝ n P) x ≠ 0}
  have hU : ∀ n, Sloped f d (t '' U n) := fun n ↦
    (h.mono (show U n ⊆ S from fun _ hx ↦ hx.1)).submersion (P := iteratedFDeriv ℝ n P) ih
      (fun x hx ↦ analytic_iterated (ha x hx.1) n) (fun _ hx ↦ hx.2.1) (fun _ hx ↦ hx.2.2)
  apply (Sloped.iUnion hU).mono
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨n, hn⟩ := analytic_jet (ha x hx) (hz x hx) (hne x hx)
  exact mem_iUnion.mpr ⟨n, x, ⟨hx, hn⟩, rfl⟩

private theorem split_zeros (h : AnalyticLocus f d S t g e) (ih : Smaller X f d)
    (ha : ∀ x ∈ S, AnalyticAt ℝ P x) (hz : ∀ x ∈ S, P x = 0)
    (hreg : ∀ x ∈ S, (∀ᶠ y in 𝓝 x, P y = 0) → ∃ U ∈ 𝓝 x, Sloped f d (t '' (S ∩ U))) :
    Sloped f d (t '' S) := by
  let U := {x ∈ S | ¬ ∀ᶠ y in 𝓝 x, P y = 0}
  let V := {x ∈ S | ∀ᶠ y in 𝓝 x, P y = 0}
  have hu : Sloped f d (t '' U) := (h.mono (show U ⊆ S from fun _ hx ↦ hx.1)).zero_boundary
    (P := P) ih (fun x hx ↦ ha x hx.1) (fun x hx ↦ hz x hx.1) fun _ hx ↦ hx.2
  have hv : Sloped f d (t '' V) := by
    apply Sloped.of_local
    intro x hx
    obtain ⟨W, hw, hh⟩ := hreg x hx.1 hx.2
    exact ⟨W, hw, hh.mono (image_mono fun y hy ↦ ⟨hy.1.1, hy.2⟩)⟩
  apply (hu.union hv).mono
  rw [← image_union]
  exact image_mono fun x hx ↦ by
    by_cases h₁ : ∀ᶠ y in 𝓝 x, P y = 0
    · exact Or.inr ⟨hx, h₁⟩
    · exact Or.inl ⟨hx, h₁⟩

private theorem dimension_step (h : AnalyticLocus f d S t g e) (ih : Smaller X f d) :
    Sloped f d (t '' S) := by
  let P := fderiv ℝ g - e • fderiv ℝ t
  let U := {x ∈ S | fderiv ℝ t x = 0}
  let V := {x ∈ S | fderiv ℝ t x ≠ 0}
  have hU := h.mono (show U ⊆ S from fun _ hx ↦ hx.1)
  have hV := h.mono (show V ⊆ S from fun _ hx ↦ hx.1)
  have hu : Sloped f d (t '' U) := hU.split_zeros (P := fderiv ℝ t) ih
    (fun x hx ↦ (hU.parameter x hx).fderiv) (fun _ hx ↦ hx.2) (fun _ hx ↦ hU.constant hx)
  have hv : Sloped f d (t '' V) := by
    apply hV.split_zeros (P := P) ih
    · intro x hx
      exact (hV.action x hx).fderiv.sub ((hV.slope x hx).smul (hV.parameter x hx).fderiv)
    · intro x hx
      exact sub_eq_zero.mpr (hV.stationary x hx)
    · intro x hx hh
      exact hV.regular hx hx.2 (hh.mono fun _ hy ↦ sub_eq_zero.mp hy)
  apply (hu.union hv).mono
  rw [← image_union]
  exact image_mono fun x hx ↦ by
    by_cases h₁ : fderiv ℝ t x = 0
    · exact Or.inl ⟨hx, h₁⟩
    · exact Or.inr ⟨hx, h₁⟩

/- The parameter image of a finite-dimensional analytic locus has a countable cover on whose
pieces the selected value has the prescribed derivative. -/
theorem sloped (h : AnalyticLocus f d S t g e) : Sloped f d (t '' S) := by
  generalize hdim : finrank ℝ X = n
  induction n using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    apply h.dimension_step
    intro W hw T t' g' e' h'
    exact ih _ ((Submodule.finrank_lt hw).trans_eq hdim) h' rfl

end AnalyticLocus

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
