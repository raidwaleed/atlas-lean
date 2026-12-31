/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Order.Compact

/-!
# Berge's maximum theorem

For a jointly continuous objective `f : X → Y → ℝ` and a correspondence `φ : X → Set Y` with
nonempty compact values that is both upper and lower hemicontinuous, the value function
`x ↦ sSup (f x '' φ x)` is continuous and the argmax correspondence
`x ↦ {y ∈ φ x | ∀ y' ∈ φ x, f x y' ≤ f x y}` is upper hemicontinuous. `X` and `Y` are arbitrary
topological spaces. Mathlib's `IsCompact.continuous_sSup` is the special case of a constant
feasible set.

## Main statements

* `MathlibExt.Topology.BergeMaximum.berge_maximum_continuous_value`
* `MathlibExt.Topology.BergeMaximum.berge_maximum_upperHemicontinuous_argmax`

## References

* C. Berge, *Topological Spaces* (1963), Chapter VI, §3, Maximum Theorem.
* C. D. Aliprantis and K. C. Border, *Infinite Dimensional Analysis*, 3rd ed. (2006),
  Theorem 17.31.
-/

@[expose] public section

open Topology Filter Set

namespace MathlibExt.Topology.BergeMaximum

private theorem m07t02_lowerSemicontinuousAt_value {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y → ℝ} {φ : X → Set Y} {x₀ : X}
    (hf : Continuous ↿f) (hφc : ∀ x, IsCompact (φ x)) (hφne : ∀ x, (φ x).Nonempty)
    (hφl : LowerHemicontinuous φ) :
    LowerSemicontinuousAt (fun x => sSup (f x '' φ x)) x₀ := by
  rw [lowerSemicontinuousAt_iff]
  intro z hz
  obtain ⟨_, ⟨y₀, hy₀φ, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup ((hφne x₀).image (f x₀)) hz
  have hopen : IsOpen (↿f ⁻¹' Ioi z) := isOpen_Ioi.preimage hf
  obtain ⟨U, W, hU, hW, hx₀U, hy₀W, hUW⟩ := (isOpen_prod_iff.mp hopen) x₀ y₀ hlt
  have hev := (lowerHemicontinuousAt_iff.mp (hφl x₀)) W hW ⟨y₀, hy₀φ, hy₀W⟩
  filter_upwards [hev, hU.mem_nhds hx₀U] with x' hx'W hx'U
  obtain ⟨y', hy'φ, hy'W⟩ := hx'W
  exact lt_csSup_of_lt ((hφc x').bddAbove_image (hf.uncurry_left x').continuousOn)
    (mem_image_of_mem _ hy'φ) (hUW (mk_mem_prod hx'U hy'W))

private theorem m07t02_upperSemicontinuousAt_value {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y → ℝ} {φ : X → Set Y} {x₀ : X}
    (hf : Continuous ↿f) (hφc : ∀ x, IsCompact (φ x)) (hφne : ∀ x, (φ x).Nonempty)
    (hφu : UpperHemicontinuous φ) :
    UpperSemicontinuousAt (fun x => sSup (f x '' φ x)) x₀ := by
  rw [upperSemicontinuousAt_iff]
  intro z hz
  have hlt (x : X) :=
    (hφc x).sSup_lt_iff_of_continuous (hφne x) (hf.uncurry_left x).continuousOn z
  have hsub : ({x₀} : Set X) ×ˢ φ x₀ ⊆ ↿f ⁻¹' Iio z := by
    rintro ⟨x', y'⟩ ⟨(rfl : x' = x₀), hy'⟩
    exact (hlt x').mp hz y' hy'
  obtain ⟨N, W, hN, hW, hx₀N, hφW, hNW⟩ :=
    generalized_tube_lemma isCompact_singleton (hφc x₀) (isOpen_Iio.preimage hf) hsub
  have hev := hφu.forall_isOpen x₀ W hW hφW
  filter_upwards [hev, hN.mem_nhds (singleton_subset_iff.mp hx₀N)] with x' hx'φ hx'N
  exact (hlt x').mpr fun _ hy' => hNW (mk_mem_prod hx'N (hx'φ hy'))

/--
Berge's maximum theorem, value part. Let `φ : X → Set Y` be a correspondence with nonempty
compact values that is both upper and lower hemicontinuous, and let the objective
`f : X → Y → ℝ` be jointly continuous. Then the value function
`x ↦ sSup (f x '' φ x)` is continuous. (With `φ` constant this is Mathlib's
`IsCompact.continuous_sSup`.)
-/
theorem berge_maximum_continuous_value {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y → ℝ} {φ : X → Set Y}
    (hf : Continuous ↿f) (hφc : ∀ x, IsCompact (φ x)) (hφne : ∀ x, (φ x).Nonempty)
    (hφu : UpperHemicontinuous φ) (hφl : LowerHemicontinuous φ) :
    Continuous fun x => sSup (f x '' φ x) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [continuousAt_iff_lower_upperSemicontinuousAt]
  exact ⟨m07t02_lowerSemicontinuousAt_value hf hφc hφne hφl,
    m07t02_upperSemicontinuousAt_value hf hφc hφne hφu⟩

/--
Berge's maximum theorem, maximizer part. Under the same hypotheses, the argmax
correspondence `x ↦ {y ∈ φ x | ∀ y' ∈ φ x, f x y' ≤ f x y}` is upper hemicontinuous.
-/
theorem berge_maximum_upperHemicontinuous_argmax {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y → ℝ} {φ : X → Set Y}
    (hf : Continuous ↿f) (hφc : ∀ x, IsCompact (φ x)) (hφne : ∀ x, (φ x).Nonempty)
    (hφu : UpperHemicontinuous φ) (hφl : LowerHemicontinuous φ) :
    UpperHemicontinuous fun x => {y ∈ φ x | ∀ y' ∈ φ x, f x y' ≤ f x y} := by
  refine UpperHemicontinuous.of_forall_isOpen fun x₀ W hW hAW => ?_
  show ∀ᶠ x' in 𝓝 x₀, {y ∈ φ x' | ∀ y' ∈ φ x', f x' y' ≤ f x' y} ⊆ W
  have hK : IsCompact (φ x₀ ∩ Wᶜ) := (hφc x₀).inter_right hW.isClosed_compl
  let v (x : X) := sSup (f x '' φ x)
  have hv : LowerSemicontinuous v := fun _ => m07t02_lowerSemicontinuousAt_value hf hφc hφne hφl
  let M := {p : X × Y | v p.1 ≤ f p.1 p.2}
  have hM : IsClosed M := hv.isClosed_epigraph.preimage (continuous_fst.prodMk hf)
  -- At x₀ every feasible point outside W lies strictly below the value, hence in Mᶜ.
  have hsub : ({x₀} : Set X) ×ˢ (φ x₀ ∩ Wᶜ) ⊆ Mᶜ := by
    rintro ⟨x, y⟩ ⟨(rfl : x = x₀), hy, hyW⟩ hmax
    have hb := (hφc x).bddAbove_image (hf.uncurry_left x).continuousOn
    exact hyW (hAW ⟨hy, fun z hz => (le_csSup hb (mem_image_of_mem _ hz)).trans hmax⟩)
  obtain ⟨N, V, hN, hV, hx₀N, hKV, hNV⟩ :=
    generalized_tube_lemma isCompact_singleton hK hM.isOpen_compl hsub
  have hev := (hφu.inter hW.isClosed_compl).forall_isOpen x₀ V hV hKV
  filter_upwards [hev, hN.mem_nhds (singleton_subset_iff.mp hx₀N)] with x' hx' hx'N
  intro y hy
  have hmax : (x', y) ∈ M :=
    csSup_le ((hφne x').image (f x')) (forall_mem_image.mpr fun z hz => hy.2 z hz)
  by_contra hyW
  exact hNV (mk_mem_prod hx'N (hx' ⟨hy.1, hyW⟩)) hmax

end MathlibExt.Topology.BergeMaximum
