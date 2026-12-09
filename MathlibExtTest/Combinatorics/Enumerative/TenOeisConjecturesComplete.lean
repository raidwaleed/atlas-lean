/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Topology.Connected.Basic
import MathlibExt.Combinatorics.Enumerative.TenOeisConjecturesComplete

/-!
# Tests for `MathlibExt.Combinatorics.Enumerative.TenOeisConjecturesComplete`

Positive nonzero tests for `cevian_max_regions`, `cevian_max_regions_intersection_count`, and
`two_fan_region_count_diag` (both odd and even cases), plus genuine negative boundary tests
dropping `AffineIndependent` (collinear triangle) and `3 ≤ n` (`n = 2` two-fan).
-/

namespace MetaMathlibExtTest

open Set MetaMathlibExt

private lemma stdTri_affineIndependent :
    AffineIndependent ℝ ![(0 : ℝ × ℝ), ((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3)]
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h1 := congrArg Prod.fst hg
  have h2 := congrArg Prod.snd hg
  have hsum : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  rw [hsum, Finset.sum_pair (by decide)] at h1 h2
  simp at h1 h2
  fin_cases i
  · exact h1
  · exact h2

/-- Positive nonzero test for `cevian_max_regions` at `n = 2` (`⌈3 * 4 / 3⌉₊ = 4` regions). -/
example :
    let A : ℝ × ℝ := (0, 0)
    let B : ℝ × ℝ := (1, 0)
    let C : ℝ × ℝ := (0, 1)
    let T := convexHull ℝ {A, B, C}
    let IsCevian : Set (ℝ × ℝ) → Prop := fun c =>
      (∃ P ∈ openSegment ℝ B C, c = segment ℝ A P) ∨
      (∃ P ∈ openSegment ℝ C A, c = segment ℝ B P) ∨
        ∃ P ∈ openSegment ℝ A B, c = segment ℝ C P
    IsGreatest {r : ℕ | ∃ c : Fin 2 → Set (ℝ × ℝ), (∀ i, IsCevian (c i)) ∧
        Nat.card (ConnectedComponents ↥(interior T \ ⋃ i, c i)) = r} 4 := by
  have h := cevian_max_regions (0, 0) (1, 0) (0, 1) stdTri_affineIndependent 2
  have hval : ⌈(((2 : ℕ) + 1) * ((2 : ℕ) + 2) : ℚ) / 3⌉₊ = 4 := by
    rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  rwa [hval] at h

/-- Positive nonzero test for `cevian_max_regions_intersection_count` at `n = 2`
(`2 ^ 2 / 3 = 1` interior intersection point). -/
example :
    let A : ℝ × ℝ := (0, 0)
    let B : ℝ × ℝ := (1, 0)
    let C : ℝ × ℝ := (0, 1)
    let T := convexHull ℝ {A, B, C}
    let IsCevian : Set (ℝ × ℝ) → Prop := fun c =>
      (∃ P ∈ openSegment ℝ B C, c = segment ℝ A P) ∨
      (∃ P ∈ openSegment ℝ C A, c = segment ℝ B P) ∨
        ∃ P ∈ openSegment ℝ A B, c = segment ℝ C P
    ∃ c : Fin 2 → Set (ℝ × ℝ), (∀ i, IsCevian (c i)) ∧
      {X | X ∈ interior T ∧ ∃ i j, i ≠ j ∧ X ∈ c i ∧ X ∈ c j}.ncard = 1 := by
  have hmax := cevian_max_regions (0, 0) (1, 0) (0, 1) stdTri_affineIndependent 2
  obtain ⟨c, hc, hcard⟩ := hmax.1
  have hinter := cevian_max_regions_intersection_count (0, 0) (1, 0) (0, 1)
    stdTri_affineIndependent 2 c hc hcard
  exact ⟨c, hc, by simpa using hinter⟩

/-- Positive nonzero test for `two_fan_region_count_diag` at odd `n = 3` (`7` regions). -/
example :
    let rayP : ℕ → Set (ℝ × ℝ) := fun s => {X | ∃ r : ℝ, 0 ≤ r ∧
      X = (-1 + r * Real.cos (Real.pi - 2 * Real.pi * s / (3 : ℕ)),
        r * Real.sin (Real.pi - 2 * Real.pi * s / (3 : ℕ)))}
    let rayQ : ℕ → Set (ℝ × ℝ) := fun t => {X | ∃ r : ℝ, 0 ≤ r ∧
      X = (1 + r * Real.cos (2 * Real.pi * t / (3 : ℕ)),
        r * Real.sin (2 * Real.pi * t / (3 : ℕ)))}
    let rays : Set (ℝ × ℝ) := (⋃ s ∈ Finset.range 3, rayP s) ∪ ⋃ t ∈ Finset.range 3, rayQ t
    ∃ R₀ : ℝ, ∀ R ≥ R₀,
      (Nat.card (ConnectedComponents
          ↥(interior (convexHull ℝ {X | X.1 ^ 2 + X.2 ^ 2 = R ^ 2 ∧ X ∈ rays}) \ rays)) : ℚ) =
        7 := by
  have h := two_fan_region_count_diag 3 (by norm_num)
  have hodd : Odd (3 : ℕ) := ⟨1, by norm_num⟩
  have hval : (if Odd (3 : ℕ) then (((3 : ℕ) : ℚ) ^ 2 + 8 * (3 : ℕ) - 5) / 4
      else (((3 : ℕ) : ℚ) ^ 2 + 2 * (3 : ℕ)) / 4) = 7 := by
    rw [ite_eq_left hodd]; norm_num
  rwa [hval] at h

/-- Positive nonzero test for `two_fan_region_count_diag` at even `n = 4` (`6` regions). -/
example :
    let rayP : ℕ → Set (ℝ × ℝ) := fun s => {X | ∃ r : ℝ, 0 ≤ r ∧
      X = (-1 + r * Real.cos (Real.pi - 2 * Real.pi * s / (4 : ℕ)),
        r * Real.sin (Real.pi - 2 * Real.pi * s / (4 : ℕ)))}
    let rayQ : ℕ → Set (ℝ × ℝ) := fun t => {X | ∃ r : ℝ, 0 ≤ r ∧
      X = (1 + r * Real.cos (2 * Real.pi * t / (4 : ℕ)),
        r * Real.sin (2 * Real.pi * t / (4 : ℕ)))}
    let rays : Set (ℝ × ℝ) := (⋃ s ∈ Finset.range 4, rayP s) ∪ ⋃ t ∈ Finset.range 4, rayQ t
    ∃ R₀ : ℝ, ∀ R ≥ R₀,
      (Nat.card (ConnectedComponents
          ↥(interior (convexHull ℝ {X | X.1 ^ 2 + X.2 ^ 2 = R ^ 2 ∧ X ∈ rays}) \ rays)) : ℚ) =
        6 := by
  have h := two_fan_region_count_diag 4 (by norm_num)
  have heven : ¬Odd (4 : ℕ) := by decide
  have hval : (if Odd (4 : ℕ) then (((4 : ℕ) : ℚ) ^ 2 + 8 * (4 : ℕ) - 5) / 4
      else (((4 : ℕ) : ℚ) ^ 2 + 2 * (4 : ℕ)) / 4) = 6 := by
    rw [ite_eq_right heven]; norm_num
  rwa [hval] at h

private lemma interior_subset_xaxis_empty {S : Set (ℝ × ℝ)} (hS : S ⊆ {p : ℝ × ℝ | p.2 = 0}) :
    interior S = ∅ := by
  ext p
  simp only [mem_empty_iff_false, iff_false]
  intro hp
  have hopen : IsOpen (interior S) := isOpen_interior
  obtain ⟨u, v, hu, hv, hpu, hpv, huv⟩ := isOpen_prod_iff.mp hopen p.1 p.2 hp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hv p.2 hpv
  have hy0 : p.2 = 0 := hS (interior_subset hp)
  have hmem : (p.1, p.2 + ε / 2) ∈ interior S :=
    huv ⟨hpu, hball (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      exact half_lt_self hε))⟩
  have h0 : p.2 + ε / 2 = 0 := hS (interior_subset hmem)
  linarith

/-- Genuine negative boundary test for `cevian_max_regions`: dropping `AffineIndependent` with
collinear `A = (0, 0), B = (1, 0), C = (2, 0)` at `n = 0` yields `interior T = ∅` and `0 ≠ 1`
connected components. -/
example :
    let A : ℝ × ℝ := (0, 0)
    let B : ℝ × ℝ := (1, 0)
    let C : ℝ × ℝ := (2, 0)
    let T := convexHull ℝ {A, B, C}
    let IsCevian : Set (ℝ × ℝ) → Prop := fun c =>
      (∃ P ∈ openSegment ℝ B C, c = segment ℝ A P) ∨
      (∃ P ∈ openSegment ℝ C A, c = segment ℝ B P) ∨
        ∃ P ∈ openSegment ℝ A B, c = segment ℝ C P
    ¬IsGreatest {r : ℕ | ∃ c : Fin 0 → Set (ℝ × ℝ), (∀ i, IsCevian (c i)) ∧
        Nat.card (ConnectedComponents ↥(interior T \ ⋃ i, c i)) = r}
      ⌈((0 + 1) * (0 + 2) : ℚ) / 3⌉₊ := by
  intro A B C T IsCevian hmax
  obtain ⟨c, _, hcard⟩ := hmax.1
  have hconv_axis : Convex ℝ {p : ℝ × ℝ | p.2 = 0} := by
    intro x hx y hy a b _ _ _
    simp only [mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hx hy ⊢
    rw [hx, hy]; ring
  have hT_sub : T ⊆ {p : ℝ × ℝ | p.2 = 0} :=
    convexHull_min (by rintro p (rfl | rfl | rfl) <;> rfl) hconv_axis
  have hint_empty : interior T = ∅ := interior_subset_xaxis_empty hT_sub
  have hempty : interior T \ ⋃ i, c i = ∅ := by rw [hint_empty, empty_sdiff]
  have : IsEmpty ↥(interior T \ ⋃ i, c i) := by rw [hempty]; infer_instance
  have : IsEmpty (ConnectedComponents ↥(interior T \ ⋃ i, c i)) :=
    ⟨fun x => Quotient.inductionOn x fun y => IsEmpty.false y⟩
  have hzero : Nat.card (ConnectedComponents ↥(interior T \ ⋃ i, c i)) = 0 :=
    Nat.card_eq_zero.mpr (Or.inl inferInstance)
  have hval : ⌈((0 + 1) * (0 + 2) : ℚ) / 3⌉₊ = 1 := by
    rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  omega

/-- Genuine negative boundary test for `two_fan_region_count_diag`: dropping `3 ≤ n` at `n = 2`
makes every ray lie on the `x`-axis, so `interior K_R = ∅` and the component count is `0 ≠ 2`
for every `R`. -/
example :
    let rayP : ℕ → Set (ℝ × ℝ) := fun s => {X | ∃ r : ℝ, 0 ≤ r ∧
      X = (-1 + r * Real.cos (Real.pi - 2 * Real.pi * s / (2 : ℕ)),
        r * Real.sin (Real.pi - 2 * Real.pi * s / (2 : ℕ)))}
    let rayQ : ℕ → Set (ℝ × ℝ) := fun t => {X | ∃ r : ℝ, 0 ≤ r ∧
      X = (1 + r * Real.cos (2 * Real.pi * t / (2 : ℕ)),
        r * Real.sin (2 * Real.pi * t / (2 : ℕ)))}
    let rays : Set (ℝ × ℝ) := (⋃ s ∈ Finset.range 2, rayP s) ∪ ⋃ t ∈ Finset.range 2, rayQ t
    ¬∃ R₀ : ℝ, ∀ R ≥ R₀,
      (Nat.card (ConnectedComponents
          ↥(interior (convexHull ℝ {X | X.1 ^ 2 + X.2 ^ 2 = R ^ 2 ∧ X ∈ rays}) \ rays)) : ℚ) =
        if Odd (2 : ℕ) then ((2 : ℚ) ^ 2 + 8 * 2 - 5) / 4 else ((2 : ℚ) ^ 2 + 2 * 2) / 4 := by
  intro rayP rayQ rays ⟨R₀, hR₀⟩
  have h := hR₀ R₀ le_rfl
  have hrays_sub : rays ⊆ {p : ℝ × ℝ | p.2 = 0} := by
    intro X hX
    simp only [rays, mem_union, mem_iUnion, Finset.mem_range] at hX
    rcases hX with ⟨s, hs, r, _, rfl⟩ | ⟨t, ht, r, _, rfl⟩
    · rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp [Real.sin_pi]
    · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> simp [Real.sin_pi]
  have hconv_axis : Convex ℝ {p : ℝ × ℝ | p.2 = 0} := by
    intro x hx y hy a b _ _ _
    simp only [mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hx hy ⊢
    rw [hx, hy]; ring
  have hK_sub : convexHull ℝ {X | X.1 ^ 2 + X.2 ^ 2 = R₀ ^ 2 ∧ X ∈ rays} ⊆
      {p : ℝ × ℝ | p.2 = 0} :=
    convexHull_min (fun X hX => hrays_sub hX.2) hconv_axis
  have hint_empty : interior (convexHull ℝ {X | X.1 ^ 2 + X.2 ^ 2 = R₀ ^ 2 ∧ X ∈ rays}) = ∅ :=
    interior_subset_xaxis_empty hK_sub
  have hempty : interior (convexHull ℝ {X | X.1 ^ 2 + X.2 ^ 2 = R₀ ^ 2 ∧ X ∈ rays}) \ rays = ∅ := by
    rw [hint_empty, empty_sdiff]
  have : IsEmpty ↥(interior (convexHull ℝ {X | X.1 ^ 2 + X.2 ^ 2 = R₀ ^ 2 ∧ X ∈ rays}) \ rays) := by
    rw [hempty]; infer_instance
  have : IsEmpty (ConnectedComponents
      ↥(interior (convexHull ℝ {X | X.1 ^ 2 + X.2 ^ 2 = R₀ ^ 2 ∧ X ∈ rays}) \ rays)) :=
    ⟨fun x => Quotient.inductionOn x fun y => IsEmpty.false y⟩
  have hzero : Nat.card (ConnectedComponents
      ↥(interior (convexHull ℝ {X | X.1 ^ 2 + X.2 ^ 2 = R₀ ^ 2 ∧ X ∈ rays}) \ rays)) = 0 :=
    Nat.card_eq_zero.mpr (Or.inl inferInstance)
  rw [hzero] at h
  have heven : ¬Odd (2 : ℕ) := by decide
  rw [ite_eq_right heven] at h
  norm_num at h

end MetaMathlibExtTest
