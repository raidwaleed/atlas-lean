/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Minkowski-Caratheodory theorem

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.ConvexGeometry.MinkowskiCaratheodory` —
mem_convexHull_finset_extremePoints_of_mem_compact_convex (manifest
`manifests/problems/mem_convexHull_finset_extremePoints_of_mem_compact_convex.toml`, rev 1,
submitter Kim Morrison, status archived) — distributed under the Apache License, Version 2.0.
Source: Classical theorem in convex geometry.
-/
module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

namespace MathlibExt.Geometry.MinkowskiCaratheodoryWanted
namespace ConvexGeometry

open Set

/-!
Minkowski-Carathéodory theorem in finite-dimensional real normed spaces.

This formulation packages the theorem as a finite extreme-point representation for each point of a
compact convex set, with the expected `finrank + 1` bound on the number of points used.
-/

/-- Minkowski's theorem by induction on the dimension of `vectorSpan ℝ s`: every point of a
compact convex set in a finite-dimensional real normed space lies in the convex hull of its
extreme points. -/
private theorem mem_convexHull_extremePoints_of_finrank_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∀ (n : ℕ) {s : Set E} {x : E},
      IsCompact s → Convex ℝ s → x ∈ s →
      Module.finrank ℝ (vectorSpan ℝ s) ≤ n →
      x ∈ convexHull ℝ (s.extremePoints ℝ)
  | 0, s, x, _, _, hx, hdim => by
    have hbot : vectorSpan ℝ s = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hdim)
    have hxext : x ∈ s.extremePoints ℝ := by
      refine ⟨hx, fun y hy z hz _ => ?_⟩
      have hyx : y -ᵥ x ∈ (⊥ : Submodule ℝ E) := hbot ▸ vsub_mem_vectorSpan ℝ hy hx
      rw [Submodule.mem_bot, vsub_eq_zero_iff_eq] at hyx
      exact hyx
    exact subset_convexHull ℝ _ hxext
  | n + 1, s, x, hscomp, hsconv, hx, hdim => by
    obtain ⟨e, he⟩ := hscomp.extremePoints_nonempty ⟨x, hx⟩
    have hes : e ∈ s := extremePoints_subset he
    by_cases hxe : x = e
    · subst hxe
      exact subset_convexHull ℝ _ he
    · let v : E := x - e
      have hv0 : v ≠ 0 := sub_ne_zero.mpr hxe
      let γ : ℝ → E := fun t => e + t • v
      have hγ_cont : Continuous γ := by fun_prop
      let T : Set ℝ := γ ⁻¹' s
      have h1T : (1 : ℝ) ∈ T := by simpa [T, γ, v] using hx
      have hT_closed : IsClosed T := hscomp.isClosed.preimage hγ_cont
      have hT_bdd : Bornology.IsBounded T := by
        obtain ⟨C, hC⟩ := hscomp.isBounded.subset_closedBall (0 : E)
        rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
        refine ⟨(C + ‖e‖) / ‖v‖, fun t ht => ?_⟩
        have hγt : ‖γ t‖ ≤ C := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hC ht
        have htv : ‖t • v‖ ≤ C + ‖e‖ := by
          have : t • v = γ t - e := by simp [γ]
          rw [this]
          exact (norm_sub_le _ _).trans (add_le_add hγt le_rfl)
        rw [norm_smul] at htv
        have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        simpa [Metric.mem_closedBall, dist_zero_right] using (le_div_iff₀ hvpos).mpr htv
      have hT_comp : IsCompact T := Metric.isCompact_of_isClosed_isBounded hT_closed hT_bdd
      obtain ⟨t₀, ht₀T, ht₀max⟩ := hT_comp.exists_isMaxOn ⟨1, h1T⟩ continuousOn_id
      have ht₀_ge : 1 ≤ t₀ := ht₀max h1T
      have ht₀_pos : 0 < t₀ := lt_of_lt_of_le zero_lt_one ht₀_ge
      let y : E := γ t₀
      have hys : y ∈ s := ht₀T
      have hray_out : ∀ ε : ℝ, 0 < ε → y + ε • v ∉ s := by
        intro ε hε hmem
        have hmemT : t₀ + ε ∈ T := by
          change e + (t₀ + ε) • v ∈ s
          rwa [add_smul, ← add_assoc]
        have hle : t₀ + ε ≤ t₀ := ht₀max hmemT
        linarith
      -- Now show `y ∈ convexHull ℝ (s.extremePoints ℝ)` via a supporting hyperplane in `V`.
      let V : Submodule ℝ E := vectorSpan ℝ s
      let φ : V →ᵃ[ℝ] E :=
        { toFun := fun u => y + (u : E)
          linear := V.subtype
          map_vadd' := fun p w => by simp [add_assoc, add_comm, add_left_comm] }
      let s' : Set V := φ ⁻¹' s
      have h0s' : (0 : V) ∈ s' := by simpa [s', φ] using hys
      have hs'_conv : Convex ℝ s' := hsconv.affine_preimage φ
      have hsubV : ∀ z ∈ s, z - y ∈ V := fun z hz => vsub_mem_vectorSpan ℝ hz hys
      have hs'_span : affineSpan ℝ s' = ⊤ := by
        rw [eq_top_iff]
        intro u _
        have hvec : (u : E) ∈ (vectorSpan ℝ s').map V.subtype := by
          have huV : (u : E) ∈ vectorSpan ℝ s := u.2
          have hle : vectorSpan ℝ s ≤ (vectorSpan ℝ s').map V.subtype := by
            rw [vectorSpan_def, Submodule.span_le]
            rintro w ⟨z₁, hz₁, z₂, hz₂, rfl⟩
            refine ⟨⟨z₁ - y, hsubV z₁ hz₁⟩ - ⟨z₂ - y, hsubV z₂ hz₂⟩, ?_, ?_⟩
            · exact vsub_mem_vectorSpan ℝ
                (show φ ⟨z₁ - y, hsubV z₁ hz₁⟩ ∈ s by simpa [φ] using hz₁)
                (show φ ⟨z₂ - y, hsubV z₂ hz₂⟩ ∈ s by simpa [φ] using hz₂)
            · simp [sub_sub_sub_cancel_right]
          exact hle huV
        obtain ⟨w, hw, hwu⟩ := hvec
        have hw_eq : w = u := Subtype.ext hwu
        rw [← hw_eq]
        have h0mem : (0 : V) ∈ affineSpan ℝ s' := subset_affineSpan ℝ s' h0s'
        have hwdir : w ∈ (affineSpan ℝ s').direction := by
          rwa [direction_affineSpan]
        simpa using AffineSubspace.vadd_mem_of_mem_direction hwdir h0mem
      have hint_ne : (interior s').Nonempty :=
        (hs'_conv.interior_nonempty_iff_affineSpan_eq_top).mpr hs'_span
      have h0_not_int : (0 : V) ∉ interior s' := by
        intro h0int
        have hvV : v ∈ V := vsub_mem_vectorSpan ℝ hx hes
        let v' : V := ⟨v, hvV⟩
        have htend : Filter.Tendsto (fun k : ℕ => ((k + 1 : ℝ)⁻¹) • v')
            Filter.atTop (nhds (0 : V)) := by
          have h0 : Filter.Tendsto (fun k : ℕ => ((k + 1 : ℝ)⁻¹)) Filter.atTop (nhds (0 : ℝ)) := by
            simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
              Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0))
          simpa using h0.smul_const v'
        have hev : ∀ᶠ k : ℕ in Filter.atTop, ((k + 1 : ℝ)⁻¹) • v' ∈ interior s' :=
          htend.eventually (isOpen_interior.mem_nhds h0int)
        obtain ⟨k, hk⟩ := hev.exists
        have hpos : (0 : ℝ) < ((k + 1 : ℝ)⁻¹) := by positivity
        have hmem : y + (k + 1 : ℝ)⁻¹ • v ∈ s := by
          simpa [s', φ, v'] using interior_subset hk
        exact hray_out ((k + 1 : ℝ)⁻¹) hpos hmem
      obtain ⟨f, hf⟩ :=
        geometric_hahn_banach_open_point hs'_conv.interior isOpen_interior h0_not_int
      have hf_le : ∀ u ∈ s', f u ≤ 0 := by
        intro u hu
        have hcl : u ∈ closure (interior s') := by
          rw [hs'_conv.closure_interior_eq_closure_of_nonempty_interior hint_ne]
          exact subset_closure hu
        have hsub : interior s' ⊆ {w : V | f w ≤ 0} := fun w hw => by
          have := hf w hw
          simp only [map_zero] at this
          exact this.le
        have hclosed : IsClosed {w : V | f w ≤ 0} :=
          isClosed_le f.continuous continuous_const
        exact closure_minimal hsub hclosed hcl
      -- Define the exposed face `F` of `s` at `y`.
      let F' : Set V := {u ∈ s' | f u = 0}
      let F : Set E := φ '' F'
      have hyF : y ∈ F := ⟨0, ⟨h0s', map_zero f⟩, by simp [φ]⟩
      have hFs : F ⊆ s := by
        rintro z ⟨u, ⟨hu, _⟩, rfl⟩
        exact hu
      have hF_comp : IsCompact F := by
        have hF_eq : F = s ∩ (φ '' {u : V | f u = 0}) := by
          ext z
          constructor
          · rintro ⟨u, ⟨hu, hfu⟩, rfl⟩
            exact ⟨hu, u, hfu, rfl⟩
          · rintro ⟨hzs, u, hfu, rfl⟩
            exact ⟨u, ⟨hzs, hfu⟩, rfl⟩
        have hker_closed : IsClosed (φ '' {u : V | f u = 0}) := by
          have hsub : φ '' {u : V | f u = 0} =
              (fun z : E => z - y) ⁻¹'
                (Submodule.map V.subtype (LinearMap.ker f.toLinearMap) : Set E) := by
            ext z
            simp only [mem_image, mem_ofPred_eq, mem_preimage, SetLike.mem_coe,
              Submodule.mem_map, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
              Submodule.coe_subtype]
            constructor
            · rintro ⟨u, hfu, rfl⟩
              exact ⟨u, hfu, by simp [φ]⟩
            · rintro ⟨u, hfu, hu⟩
              exact ⟨u, hfu, by simp [φ, hu]⟩
          rw [hsub]
          exact (Submodule.isClosed_of_finiteDimensional _).preimage (continuous_sub_right y)
        rw [hF_eq]
        exact hscomp.inter_right hker_closed
      have hF_conv : Convex ℝ F := by
        have hF'_conv : Convex ℝ F' := by
          intro u₁ hu₁ u₂ hu₂ a b ha hb hab
          refine ⟨hs'_conv hu₁.1 hu₂.1 ha hb hab, ?_⟩
          simp [map_add, map_smul, hu₁.2, hu₂.2]
        exact hF'_conv.affine_image φ
      have hF_ext : IsExtreme ℝ s F := by
        refine ⟨hFs, fun z₁ hz₁ z₂ hz₂ z hzF hzseg => ?_⟩
        obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hzseg
        obtain ⟨u, ⟨_, hfu⟩, rfl⟩ := hzF
        let u₁ : V := ⟨z₁ - y, hsubV z₁ hz₁⟩
        let u₂ : V := ⟨z₂ - y, hsubV z₂ hz₂⟩
        have hu₁s' : u₁ ∈ s' := by simpa [s', φ, u₁] using hz₁
        have hu₂s' : u₂ ∈ s' := by simpa [s', φ, u₂] using hz₂
        have hu_eq : u = a • u₁ + b • u₂ := by
          apply Subtype.ext
          change (u : E) = a • (z₁ - y) + b • (z₂ - y)
          have hy_eq : y = a • y + b • y := by rw [← add_smul, hab, one_smul]
          have hφu : y + (u : E) = a • z₁ + b • z₂ := hcomb.symm
          calc
            (u : E) = (y + (u : E)) - y := by abel
            _ = (a • z₁ + b • z₂) - (a • y + b • y) := by rw [hφu, ← hy_eq]
            _ = a • (z₁ - y) + b • (z₂ - y) := by rw [smul_sub, smul_sub]; abel
        have hlin : a * f u₁ + b * f u₂ = 0 := by
          have := congrArg f hu_eq
          simp only [hfu, map_add, map_smul, smul_eq_mul] at this
          exact this.symm
        have h1le : f u₁ ≤ 0 := hf_le u₁ hu₁s'
        have h2le : f u₂ ≤ 0 := hf_le u₂ hu₂s'
        have hfu₁ : f u₁ = 0 := by nlinarith
        exact ⟨u₁, ⟨hu₁s', hfu₁⟩, by simp [φ, u₁]⟩
      have hF_dim : Module.finrank ℝ (vectorSpan ℝ F) ≤ n := by
        have hle : vectorSpan ℝ F ≤ V := vectorSpan_mono ℝ hFs
        have hker : vectorSpan ℝ F ≤ (LinearMap.ker f.toLinearMap).map V.subtype := by
          rw [vectorSpan_def, Submodule.span_le]
          rintro w ⟨z₁, hz₁, z₂, hz₂, rfl⟩
          obtain ⟨u₁, ⟨_, hfu₁⟩, rfl⟩ := hz₁
          obtain ⟨u₂, ⟨_, hfu₂⟩, rfl⟩ := hz₂
          refine ⟨u₁ - u₂, ?_, by simp [φ]⟩
          simp [LinearMap.mem_ker, map_sub, hfu₁, hfu₂]
        obtain ⟨u₀, hu₀⟩ := hint_ne
        have hu₀_neg : f u₀ < 0 := by
          simpa [map_zero] using hf u₀ hu₀
        have hu₀_not : (u₀ : E) ∉ vectorSpan ℝ F := by
          intro hmem
          obtain ⟨w, hw, hwu⟩ := hker hmem
          have hweq : w = u₀ := Subtype.ext hwu
          rw [hweq] at hw
          exact hu₀_neg.ne hw
        have hlt : vectorSpan ℝ F < vectorSpan ℝ s := by
          refine lt_of_le_of_ne hle fun heq => hu₀_not ?_
          rw [heq]
          exact u₀.2
        have hfinlt : Module.finrank ℝ (vectorSpan ℝ F) < Module.finrank ℝ (vectorSpan ℝ s) :=
          Submodule.finrank_lt_finrank_of_lt hlt
        omega
      have hy_hull : y ∈ convexHull ℝ (s.extremePoints ℝ) :=
        convexHull_mono hF_ext.extremePoints_subset_extremePoints
          (mem_convexHull_extremePoints_of_finrank_le n hF_comp hF_conv hyF hF_dim)
      have hx_seg : x ∈ segment ℝ e y := by
        refine ⟨1 - t₀⁻¹, t₀⁻¹, ?_, ?_, by ring, ?_⟩
        · have : t₀⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht₀_ge
          linarith
        · exact inv_nonneg.mpr ht₀_pos.le
        · simp only [y, γ, smul_add, smul_smul, sub_smul, one_smul]
          have hmul : t₀⁻¹ * t₀ = 1 := inv_mul_cancel₀ ht₀_pos.ne'
          rw [hmul, one_smul]
          simp only [v]
          abel
      exact (convex_convexHull ℝ (s.extremePoints ℝ)).segment_subset
        (subset_convexHull ℝ _ he) hy_hull hx_seg

public theorem mem_convexHull_finset_extremePoints_of_mem_compact_convex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} {x : E}
    (hscomp : IsCompact s)
    (hsconv : Convex ℝ s)
    (hx : x ∈ s) :
    ∃ t : Finset E,
      (↑t : Set E) ⊆ s.extremePoints ℝ ∧
      t.card ≤ Module.finrank ℝ E + 1 ∧
      x ∈ convexHull ℝ (↑t : Set E) := by
  have hx_hull : x ∈ convexHull ℝ (s.extremePoints ℝ) :=
    mem_convexHull_extremePoints_of_finrank_le (Module.finrank ℝ (vectorSpan ℝ s))
      hscomp hsconv hx le_rfl
  rw [convexHull_eq_union] at hx_hull
  simp only [mem_iUnion, exists_prop] at hx_hull
  obtain ⟨t, hts, hind, hxt⟩ := hx_hull
  refine ⟨t, hts, ?_, hxt⟩
  have hcard : t.card ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → E))) + 1 := by
    simpa using hind.card_le_finrank_succ
  exact hcard.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)

end ConvexGeometry

end MathlibExt.Geometry.MinkowskiCaratheodoryWanted
