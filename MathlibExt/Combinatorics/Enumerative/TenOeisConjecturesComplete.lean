/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Cevian maximum regions and two-fan diagonal region count

We prove the three remaining planar region-counting theorems from Sela Fried,
"Proofs of Ten Conjectures From the OEIS", *Journal of Integer Sequences* 29 (2026),
Article 26.1.8:
- Theorem 14 (`cevian_max_regions`): maximum number of regions cut by `n` cevians in a triangle
  is `⌈(n + 1)(n + 2) / 3⌉₊`.
- Corollary 15 (`cevian_max_regions_intersection_count`): any `n` cevians achieving the maximum
  region count have exactly `⌊n^2 / 3⌋` interior intersection points.
- Corollary 21 (`two_fan_region_count_diag`): for `n ≥ 3` and sufficiently large `R`, the two
  equal `n`-fans from `(-1, 0)` and `(1, 0)` cut `interior K_R` into `(n^2 + 8n - 5)/4` regions
  for odd `n` and `(n^2 + 2n)/4` regions for even `n`.
-/

module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.Topology.Connected.Clopen
public import MathlibExt.Combinatorics.Enumerative.TwoFanIntersectionsDiag
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.Real

namespace MetaMathlibExt

open Set

section Helpers

/-! ### 1. Connected components of a 1D open interval minus a finite set -/

/-- Continuous map induces a map on `ConnectedComponents`. -/
private def ccMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) : ConnectedComponents X → ConnectedComponents Y :=
  Quotient.lift (fun x => ConnectedComponents.mk (f x)) fun x y h => by
    have hxy : x ∈ connectedComponent y := h ▸ mem_connectedComponent
    rw [ConnectedComponents.coe_eq_coe']
    exact hf.mapsTo_connectedComponent y hxy

private lemma ccMap_coe {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) (x : X) :
    ccMap hf (ConnectedComponents.mk x) = ConnectedComponents.mk (f x) := rfl

/-- A topological space partitioned into `k` pairwise disjoint nonempty clopen connected sets has
`Nat.card (ConnectedComponents X) = k`. -/
private lemma natCard_connectedComponents_of_partition {X : Type*} [TopologicalSpace X] {k : ℕ}
    (U : Fin k → Set X) (hopen : ∀ i, IsOpen (U i)) (hne : ∀ i, (U i).Nonempty)
    (hconn : ∀ i, IsPreconnected (U i)) (hdisj : Pairwise fun i j => Disjoint (U i) (U j))
    (hcov : ⋃ i, U i = univ) :
    Nat.card (ConnectedComponents X) = k := by
  let f : Fin k → ConnectedComponents X := fun i => ConnectedComponents.mk (hne i).some
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hsub : connectedComponent (hne i).some ⊆ U i := by
        have hcl : IsClosed (U i) := by
          rw [← isOpen_compl_iff]
          have hcompl : (U i)ᶜ = ⋃ l ∈ ({l : Fin k | l ≠ i} : Set (Fin k)), U l := by
            ext x
            simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq]
            constructor
            · intro hxi
              have hx : x ∈ ⋃ l, U l := by rw [hcov]; trivial
              obtain ⟨l, hl⟩ := mem_iUnion.mp hx
              exact ⟨l, fun hli => hxi (hli ▸ hl), hl⟩
            · rintro ⟨l, hli, hl⟩ hxi
              exact (hdisj hli).le_bot ⟨hl, hxi⟩
          rw [hcompl]
          exact isOpen_biUnion fun l _ => hopen l
        exact IsClopen.connectedComponent_subset ⟨hcl, hopen i⟩ (hne i).some_mem
      have hj_in : (hne j).some ∈ connectedComponent (hne i).some :=
        ConnectedComponents.coe_eq_coe'.mp hij.symm
      have hboth : (hne j).some ∈ U i ∩ U j := ⟨hsub hj_in, (hne j).some_mem⟩
      by_contra hne_ij
      exact (hdisj hne_ij).le_bot hboth
    · intro c
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      have hx : x ∈ ⋃ i, U i := by rw [hcov]; trivial
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      refine ⟨i, ?_⟩
      change ConnectedComponents.mk (hne i).some = ConnectedComponents.mk x
      rw [ConnectedComponents.coe_eq_coe']
      exact (hconn i).subset_connectedComponent hi (hne i).some_mem
  have := (Nat.card_congr (Equiv.ofBijective f hf_bij)).symm
  simpa using this

/-- Removing a single point `p` from a nonempty open convex set `I ⊆ ℝ` splits it into 2
nonempty open convex sets `I ∩ Iio p` and `I ∩ Ioi p`, provided `p ∈ I`. -/
private lemma isPreconnected_inter_Iio {I : Set ℝ} (hI : Convex ℝ I) (p : ℝ) :
    IsPreconnected (I ∩ Iio p) :=
  (hI.inter (convex_Iio p)).isPreconnected

private lemma isPreconnected_inter_Ioi {I : Set ℝ} (hI : Convex ℝ I) (p : ℝ) :
    IsPreconnected (I ∩ Ioi p) :=
  (hI.inter (convex_Ioi p)).isPreconnected

/-- Removing a finite set `P` of points inside a nonempty open convex subset `I ⊆ ℝ` yields
`P.card + 1` connected components. -/
private lemma natCard_connectedComponents_openConvex_real_sdiff (I : Set ℝ)
    (hIo : IsOpen I) (hIc : Convex ℝ I) (hIne : I.Nonempty)
    (P : Finset ℝ) (hPI : (P : Set ℝ) ⊆ I) :
    Nat.card (ConnectedComponents ↥(I \ (P : Set ℝ))) = P.card + 1 := by
  induction hn : P.card using Nat.strong_induction_on generalizing I P with
  | ind n ih =>
    rcases P.eq_empty_or_nonempty with rfl | ⟨p, hpP⟩
    · subst hn
      have hIeq : I \ ((∅ : Finset ℝ) : Set ℝ) = I := by ext x; simp
      rw [hIeq, Finset.card_empty, zero_add]
      refine natCard_connectedComponents_of_partition (k := 1) (fun _ => univ)
        (fun _ => isOpen_univ) (fun _ => ⟨⟨hIne.some, hIne.some_mem⟩, mem_univ _⟩)
        (fun _ =>
          @isPreconnected_univ _ _ (isPreconnected_iff_preconnectedSpace.mp hIc.isPreconnected))
        (fun i j hij => absurd (Subsingleton.elim i j) hij) (by simp [iUnion_const])
    · let s := P.erase p
      have hps : p ∉ s := Finset.notMem_erase p P
      have hPeq : insert p s = P := Finset.insert_erase hpP
      have hscard : s.card < n := by rw [← hn]; exact Finset.card_erase_lt_of_mem hpP
      have hpI : p ∈ I := hPI hpP
      have hsI : (s : Set ℝ) ⊆ I := fun x hx => hPI (Finset.mem_of_mem_erase hx)
      let I₁ := I ∩ Iio p
      let I₂ := I ∩ Ioi p
      have hI₁o : IsOpen I₁ := hIo.inter isOpen_Iio
      have hI₂o : IsOpen I₂ := hIo.inter isOpen_Ioi
      have hI₁c : Convex ℝ I₁ := hIc.inter (convex_Iio p)
      have hI₂c : Convex ℝ I₂ := hIc.inter (convex_Ioi p)
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hIo p hpI
      have hI₁ne : I₁.Nonempty := ⟨p - ε / 2,
        hball (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hε),
          half_lt_self hε]), by change p - ε / 2 < p; linarith⟩
      have hI₂ne : I₂.Nonempty := ⟨p + ε / 2,
        hball (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hε),
          half_lt_self hε]), by change p < p + ε / 2; linarith⟩
      let s₁ := s.filter (· < p)
      let s₂ := s.filter (p < ·)
      have hs₁_sub : (s₁ : Set ℝ) ⊆ I₁ := by
        intro x hx
        simp only [s₁, Finset.coe_filter, mem_ofPred_eq] at hx
        exact ⟨hsI hx.1, hx.2⟩
      have hs₂_sub : (s₂ : Set ℝ) ⊆ I₂ := by
        intro x hx
        simp only [s₂, Finset.coe_filter, mem_ofPred_eq] at hx
        exact ⟨hsI hx.1, hx.2⟩
      have hs_card : s₁.card + s₂.card = s.card := by
        have hdisj : Disjoint s₁ s₂ := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [s₁, s₂, Finset.mem_filter] at hx1 hx2
          linarith
        have hunion : s₁ ∪ s₂ = s := by
          ext x
          simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
          · intro hx
            have hne : x ≠ p := fun h => hps (h ▸ hx)
            rcases lt_or_gt_of_ne hne with h | h
            · exact Or.inl ⟨hx, h⟩
            · exact Or.inr ⟨hx, h⟩
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have h1 := ih s₁.card (by omega) I₁ hI₁o hI₁c hI₁ne s₁ hs₁_sub rfl
      have h2 := ih s₂.card (by omega) I₂ hI₂o hI₂c hI₂ne s₂ hs₂_sub rfl
      let A := I \ (P : Set ℝ)
      let A₁ := I₁ \ (s₁ : Set ℝ)
      let A₂ := I₂ \ (s₂ : Set ℝ)
      have hA_eq : A = A₁ ∪ A₂ := by
        ext x
        rw [show A = I \ ((insert p s : Finset ℝ) : Set ℝ) by simp [A, hPeq]]
        simp only [A₁, A₂, I₁, I₂, s₁, s₂, Finset.coe_insert, Finset.coe_filter,
          mem_sdiff, mem_insert_iff, mem_union, mem_inter_iff, mem_Iio, mem_Ioi, mem_ofPred_eq]
        constructor
        · rintro ⟨hxI, hxn⟩
          push Not at hxn
          rcases lt_or_gt_of_ne hxn.1 with h | h
          · exact Or.inl ⟨⟨hxI, h⟩, fun h' => hxn.2 h'.1⟩
          · exact Or.inr ⟨⟨hxI, h⟩, fun h' => hxn.2 h'.1⟩
        · rintro (⟨⟨hxI, hlt⟩, hns⟩ | ⟨⟨hxI, hgt⟩, hns⟩)
          · exact ⟨hxI, fun h => h.elim (fun heq => by linarith) (fun hs' => hns ⟨hs', hlt⟩)⟩
          · exact ⟨hxI, fun h => h.elim (fun heq => by linarith) (fun hs' => hns ⟨hs', hgt⟩)⟩
      have hdisjA : Disjoint A₁ A₂ := by
        rw [Set.disjoint_left]
        intro x hx1 hx2
        have hlt : x < p := hx1.1.2
        have hgt : p < x := hx2.1.2
        linarith
      have hA₁o : IsOpen A₁ := hI₁o.sdiff (Finset.finite_toSet s₁).isClosed
      have hA₂o : IsOpen A₂ := hI₂o.sdiff (Finset.finite_toSet s₂).isClosed
      let inv : ↥A → ↥A₁ ⊕ ↥A₂ := fun x =>
        if h : x.1 < p then Sum.inl ⟨x.1, by
          have hx : x.1 ∈ A₁ ∪ A₂ := hA_eq ▸ x.2
          rcases hx with h1 | h2
          · exact h1
          · exact absurd h2.1.2 (not_lt.mpr h.le)⟩
        else Sum.inr ⟨x.1, by
          have hx : x.1 ∈ A₁ ∪ A₂ := hA_eq ▸ x.2
          rcases hx with h1 | h2
          · exact absurd h1.1.2 h
          · exact h2⟩
      let e : ↥A₁ ⊕ ↥A₂ ≃ₜ ↥A :=
        { toFun := Sum.elim (fun x => ⟨x.1, hA_eq ▸ Or.inl x.2⟩)
              (fun x => ⟨x.1, hA_eq ▸ Or.inr x.2⟩)
          invFun := inv
          left_inv := by
            rintro (⟨x, hx⟩ | ⟨x, hx⟩)
            · simp only [Sum.elim_inl, inv]
              have hlt : x < p := hx.1.2
              simp [hlt]
            · simp only [Sum.elim_inr, inv]
              have hgt : p < x := hx.1.2
              simp [not_lt.mpr hgt.le]
          right_inv := by
            rintro ⟨x, hx⟩
            dsimp only [inv]
            by_cases h : x < p
            · simp [h]
            · simp [h]
          continuous_toFun := by
            refine continuous_sum_dom.mpr ⟨?_, ?_⟩
            · exact continuous_subtype_val.subtype_mk _
            · exact continuous_subtype_val.subtype_mk _
          continuous_invFun := by
            rw [continuous_def]
            intro U hU
            have hU1 : IsOpen (Sum.inl ⁻¹' U) := hU.preimage continuous_inl
            have hU2 : IsOpen (Sum.inr ⁻¹' U) := hU.preimage continuous_inr
            rw [isOpen_induced_iff] at hU1 hU2
            obtain ⟨V₁, hV₁o, hV₁eq⟩ := hU1
            obtain ⟨V₂, hV₂o, hV₂eq⟩ := hU2
            have hEq : inv ⁻¹' U = (Subtype.val : ↥A → ℝ) ⁻¹' ((A₁ ∩ V₁) ∪ (A₂ ∩ V₂)) := by
              ext ⟨x, hx⟩
              simp only [inv, mem_preimage, mem_union, mem_inter_iff]
              by_cases h : x < p
              · have hx1 : x ∈ A₁ := by
                  have hx' : x ∈ A₁ ∪ A₂ := hA_eq ▸ hx
                  rcases hx' with h1 | h2
                  · exact h1
                  · exact absurd h2.1.2 (not_lt.mpr h.le)
                have hx2 : x ∉ A₂ := fun h2 => hdisjA.le_bot ⟨hx1, h2⟩
                simp only [dite_eq_left h, hx1, hx2, true_and, false_and, or_false]
                have : (⟨x, hx1⟩ : ↥A₁) ∈ (Subtype.val : ↥A₁ → ℝ) ⁻¹' V₁ ↔
                    (⟨x, hx1⟩ : ↥A₁) ∈ Sum.inl ⁻¹' U := by rw [hV₁eq]
                simpa using this.symm
              · have hx2 : x ∈ A₂ := by
                  have hx' : x ∈ A₁ ∪ A₂ := hA_eq ▸ hx
                  rcases hx' with h1 | h2
                  · exact absurd h1.1.2 h
                  · exact h2
                have hx1 : x ∉ A₁ := fun h1 => hdisjA.le_bot ⟨h1, hx2⟩
                simp only [dite_eq_right h, hx1, hx2, true_and, false_and, false_or]
                have : (⟨x, hx2⟩ : ↥A₂) ∈ (Subtype.val : ↥A₂ → ℝ) ⁻¹' V₂ ↔
                    (⟨x, hx2⟩ : ↥A₂) ∈ Sum.inr ⁻¹' U := by rw [hV₂eq]
                simpa using this.symm
            rw [hEq]
            exact ((hA₁o.inter hV₁o).union (hA₂o.inter hV₂o)).preimage continuous_subtype_val }
      have hcc_sum : Nat.card (ConnectedComponents (↥A₁ ⊕ ↥A₂)) =
          Nat.card (ConnectedComponents ↥A₁) + Nat.card (ConnectedComponents ↥A₂) := by
        let g : ConnectedComponents ↥A₁ ⊕ ConnectedComponents ↥A₂ →
            ConnectedComponents (↥A₁ ⊕ ↥A₂) :=
          Sum.elim (ccMap continuous_inl) (ccMap continuous_inr)
        have hg_bij : Function.Bijective g := by
          refine ⟨?_, ?_⟩
          · rintro (c1 | c2) (d1 | d2) h
            · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c1
              obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe d1
              simp only [g, Sum.elim_inl, ccMap_coe] at h
              rw [ConnectedComponents.coe_eq_coe'] at h
              congr 1
              rw [ConnectedComponents.coe_eq_coe']
              let proj : ↥A₁ ⊕ ↥A₂ → ↥A₁ := Sum.elim id (fun _ => x)
              have hproj : Continuous proj :=
                continuous_sum_dom.mpr ⟨continuous_id, continuous_const⟩
              have himg : IsPreconnected (proj '' connectedComponent (Sum.inl y : ↥A₁ ⊕ ↥A₂)) :=
                isPreconnected_connectedComponent.image proj hproj.continuousOn
              exact himg.subset_connectedComponent
                ⟨Sum.inl y, mem_connectedComponent, rfl⟩ ⟨Sum.inl x, h, rfl⟩
            · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c1
              obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe d2
              simp only [g, Sum.elim_inl, Sum.elim_inr, ccMap_coe] at h
              rw [ConnectedComponents.coe_eq_coe'] at h
              have hsub : connectedComponent (Sum.inr y : ↥A₁ ⊕ ↥A₂) ⊆ range Sum.inr :=
                IsClopen.connectedComponent_subset ⟨isClosed_range_inr, isOpen_range_inr⟩ ⟨y, rfl⟩
              obtain ⟨z, hz⟩ := hsub h
              exact absurd hz Sum.inr_ne_inl
            · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c2
              obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe d1
              simp only [g, Sum.elim_inl, Sum.elim_inr, ccMap_coe] at h
              rw [ConnectedComponents.coe_eq_coe'] at h
              have hsub : connectedComponent (Sum.inl y : ↥A₁ ⊕ ↥A₂) ⊆ range Sum.inl :=
                IsClopen.connectedComponent_subset ⟨isClosed_range_inl, isOpen_range_inl⟩ ⟨y, rfl⟩
              obtain ⟨z, hz⟩ := hsub h
              exact absurd hz Sum.inl_ne_inr
            · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c2
              obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe d2
              simp only [g, Sum.elim_inr, ccMap_coe] at h
              rw [ConnectedComponents.coe_eq_coe'] at h
              congr 1
              rw [ConnectedComponents.coe_eq_coe']
              let proj : ↥A₁ ⊕ ↥A₂ → ↥A₂ := Sum.elim (fun _ => x) id
              have hproj : Continuous proj :=
                continuous_sum_dom.mpr ⟨continuous_const, continuous_id⟩
              have himg : IsPreconnected (proj '' connectedComponent (Sum.inr y : ↥A₁ ⊕ ↥A₂)) :=
                isPreconnected_connectedComponent.image proj hproj.continuousOn
              exact himg.subset_connectedComponent
                ⟨Sum.inr y, mem_connectedComponent, rfl⟩ ⟨Sum.inr x, h, rfl⟩
          · intro c
            obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
            rcases z with x | y
            · exact ⟨Sum.inl (ConnectedComponents.mk x), rfl⟩
            · exact ⟨Sum.inr (ConnectedComponents.mk y), rfl⟩
        have : Finite (ConnectedComponents ↥A₁) :=
          Nat.finite_of_card_ne_zero (by rw [h1]; omega)
        have : Finite (ConnectedComponents ↥A₂) :=
          Nat.finite_of_card_ne_zero (by rw [h2]; omega)
        rw [← Nat.card_congr (Equiv.ofBijective g hg_bij), Nat.card_sum]
      have hcc_eq : Nat.card (ConnectedComponents ↥A) =
          Nat.card (ConnectedComponents (↥A₁ ⊕ ↥A₂)) := by
        let f : ConnectedComponents (↥A₁ ⊕ ↥A₂) ≃ ConnectedComponents ↥A :=
          { toFun := ccMap e.continuous
            invFun := ccMap e.symm.continuous
            left_inv := fun c => by
              obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
              simp [ccMap_coe]
            right_inv := fun c => by
              obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
              simp [ccMap_coe] }
        exact (Nat.card_congr f).symm
      rw [← hn]
      change Nat.card (ConnectedComponents ↥A) = P.card + 1
      rw [hcc_eq, hcc_sum, h1, h2, ← hPeq, Finset.card_insert_of_notMem hps]
      omega

/-! ### 2. Master 2D convex-set line-cutting theorem -/

/-- A nonzero affine line in `ℝ²`, represented by its affine functional `a * x + b * y + c`
with `(a, b) ≠ (0, 0)`. -/
private structure AffineLine2 where
  a : ℝ
  b : ℝ
  c : ℝ
  hab : a ≠ 0 ∨ b ≠ 0

private def AffineLine2.eval (L : AffineLine2) (p : ℝ × ℝ) : ℝ :=
  L.a * p.1 + L.b * p.2 + L.c

private def AffineLine2.carrier (L : AffineLine2) : Set (ℝ × ℝ) :=
  {p | L.eval p = 0}

private lemma AffineLine2.continuous_eval (L : AffineLine2) : Continuous L.eval := by
  unfold AffineLine2.eval; fun_prop

private lemma AffineLine2.isClosed_carrier (L : AffineLine2) : IsClosed L.carrier :=
  isClosed_eq L.continuous_eval continuous_const

private lemma AffineLine2.convex_pos (L : AffineLine2) : Convex ℝ {p | 0 < L.eval p} := by
  intro x hx y hy u v hu hv huv
  simp only [mem_ofPred_eq, AffineLine2.eval, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, smul_eq_mul] at hx hy ⊢
  have : L.a * (u * x.1 + v * y.1) + L.b * (u * x.2 + v * y.2) + L.c =
      u * (L.a * x.1 + L.b * x.2 + L.c) + v * (L.a * y.1 + L.b * y.2 + L.c) := by
    linear_combination -L.c * huv
  rw [this]
  rcases eq_or_lt_of_le hu with rfl | hu'
  · have : v = 1 := by linarith
    subst this; simpa using hy
  · nlinarith

private lemma AffineLine2.convex_neg (L : AffineLine2) : Convex ℝ {p | L.eval p < 0} := by
  intro x hx y hy u v hu hv huv
  simp only [mem_ofPred_eq, AffineLine2.eval, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, smul_eq_mul] at hx hy ⊢
  have : L.a * (u * x.1 + v * y.1) + L.b * (u * x.2 + v * y.2) + L.c =
      u * (L.a * x.1 + L.b * x.2 + L.c) + v * (L.a * y.1 + L.b * y.2 + L.c) := by
    linear_combination -L.c * huv
  rw [this]
  rcases eq_or_lt_of_le hu with rfl | hu'
  · have : v = 1 := by linarith
    subst this; simpa using hy
  · nlinarith

/-- Parametrization of `L.carrier` by `ℝ`: `t ↦ p₀ + t • (-b, a)`. -/
private def AffineLine2.param (L : AffineLine2) (p₀ : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (p₀.1 - t * L.b, p₀.2 + t * L.a)

private lemma AffineLine2.param_mem (L : AffineLine2) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ L.carrier)
    (t : ℝ) : L.param p₀ t ∈ L.carrier := by
  simp only [AffineLine2.carrier, AffineLine2.eval, AffineLine2.param, mem_ofPred_eq] at hp₀ ⊢
  linarith

private lemma AffineLine2.param_inj (L : AffineLine2) (p₀ : ℝ × ℝ) :
    Function.Injective (L.param p₀) := by
  intro t₁ t₂ h
  simp only [AffineLine2.param, Prod.mk.injEq] at h
  rcases L.hab with ha | hb
  · have : t₁ * L.a = t₂ * L.a := by linarith [h.2]
    exact mul_right_cancel₀ ha this
  · have : t₁ * L.b = t₂ * L.b := by linarith [h.1]
    exact mul_right_cancel₀ hb this

private lemma AffineLine2.param_surj (L : AffineLine2) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ L.carrier)
    {p : ℝ × ℝ} (hp : p ∈ L.carrier) : ∃ t : ℝ, L.param p₀ t = p := by
  simp only [AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq] at hp₀ hp
  rcases L.hab with ha | hb
  · refine ⟨(p.2 - p₀.2) / L.a, ?_⟩
    ext
    · simp only [AffineLine2.param]
      have : L.a * (p₀.1 - (p.2 - p₀.2) / L.a * L.b - p.1) = 0 := by
        field_simp [ha]; linarith
      have h0 := (mul_eq_zero.mp this).resolve_left ha
      linarith
    · simp only [AffineLine2.param]; field_simp [ha]; ring
  · refine ⟨(p₀.1 - p.1) / L.b, ?_⟩
    ext
    · simp only [AffineLine2.param]; field_simp [hb]; ring
    · simp only [AffineLine2.param]
      have : L.b * (p₀.2 + (p₀.1 - p.1) / L.b * L.a - p.2) = 0 := by
        field_simp [hb]; linarith
      have h0 := (mul_eq_zero.mp this).resolve_left hb
      linarith

private noncomputable def AffineLine2.param_homeomorph (L : AffineLine2) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ L.carrier) : ℝ ≃ₜ ↥L.carrier := by
  let inv : ↥L.carrier → ℝ := fun q =>
    (L.a * (q.1.2 - p₀.2) - L.b * (q.1.1 - p₀.1)) / (L.a ^ 2 + L.b ^ 2)
  have hden : L.a ^ 2 + L.b ^ 2 ≠ 0 := by
    rcases L.hab with ha | hb
    · positivity
    · positivity
  refine
    { toFun := fun t => ⟨L.param p₀ t, L.param_mem hp₀ t⟩
      invFun := inv
      left_inv := fun t => by
        simp only [inv, AffineLine2.param]
        field_simp [hden]; ring
      right_inv := fun q => by
        obtain ⟨t, ht⟩ := L.param_surj hp₀ q.2
        apply Subtype.ext
        have hinv : inv q = t := by
          simp only [inv, ← ht, AffineLine2.param]
          field_simp [hden]; ring
        dsimp only
        rw [hinv, ht]
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        unfold AffineLine2.param; fun_prop
      continuous_invFun := by
        unfold inv; fun_prop }

/-- Two distinct `AffineLine2`s intersect in at most one point. -/
private lemma AffineLine2.inter_subsingleton {L₁ L₂ : AffineLine2}
    (hne : L₁.carrier ≠ L₂.carrier) : (L₁.carrier ∩ L₂.carrier).Subsingleton := by
  intro p hp q hq
  by_contra hpq
  apply hne
  -- Both `L₁` and `L₂` contain the distinct points `p` and `q`, hence are equal.
  obtain ⟨t, ht⟩ := L₁.param_surj hp.1 hq.1
  have ht0 : t ≠ 0 := by
    intro h0
    apply hpq
    rw [← ht, h0]
    simp [AffineLine2.param]
  -- `L₂.eval (L₁.param p s) = 0` for `s = 0` and `s = t ≠ 0`, so it is identically `0`.
  have hdir : -L₂.a * L₁.b + L₂.b * L₁.a = 0 := by
    have hp2 : L₂.eval p = 0 := hp.2
    have hq2 : L₂.eval (L₁.param p t) = 0 := ht ▸ hq.2
    simp only [AffineLine2.eval, AffineLine2.param] at hp2 hq2
    have : t * (-L₂.a * L₁.b + L₂.b * L₁.a) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left ht0
  ext r
  constructor
  · intro hr
    obtain ⟨s, hs⟩ := L₁.param_surj hp.1 hr
    rw [← hs]
    change L₂.eval (L₁.param p s) = 0
    have hp2 : L₂.eval p = 0 := hp.2
    simp only [AffineLine2.eval, AffineLine2.param] at hp2 ⊢
    linear_combination hp2 + s * hdir
  · intro hr
    obtain ⟨s, hs⟩ := L₂.param_surj hp.2 hr
    rw [← hs]
    change L₁.eval (L₂.param p s) = 0
    have hp1 : L₁.eval p = 0 := hp.1
    simp only [AffineLine2.eval, AffineLine2.param] at hp1 ⊢
    linear_combination hp1 - s * hdir

/-- A nonempty open convex set `C ⊆ ℝ²` cut by a line `L`: if `C ∩ L ≠ ∅`, then both
`C ∩ {L.eval > 0}` and `C ∩ {L.eval < 0}` are nonempty; if `C ∩ L = ∅`, exactly one is. -/
private lemma openConvex_split_by_line {C : Set (ℝ × ℝ)} (hCo : IsOpen C) (hCc : Convex ℝ C)
    (_hCne : C.Nonempty) (L : AffineLine2) :
    (C ∩ L.carrier).Nonempty ↔
      (C ∩ {p | 0 < L.eval p}).Nonempty ∧ (C ∩ {p | L.eval p < 0}).Nonempty := by
  constructor
  · rintro ⟨p, hpC, hpL⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hCo p hpC
    have hnorm : 0 < L.a ^ 2 + L.b ^ 2 := by
      rcases L.hab with ha | hb <;> positivity
    let δ := ε / (2 * (|L.a| + |L.b| + 1))
    have hδ : 0 < δ := by positivity
    have hstep_pos : (p.1 + δ * L.a, p.2 + δ * L.b) ∈ C := by
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq]
      have ha : dist (p.1 + δ * L.a) p.1 < ε := by
        rw [Real.dist_eq, show p.1 + δ * L.a - p.1 = δ * L.a by ring, abs_mul, abs_of_pos hδ]
        have h1 : |L.a| < 2 * (|L.a| + |L.b| + 1) := by linarith [abs_nonneg L.a, abs_nonneg L.b]
        calc δ * |L.a| = ε * (|L.a| / (2 * (|L.a| + |L.b| + 1))) := by unfold δ; ring
          _ < ε * 1 := by
            apply mul_lt_mul_of_pos_left _ hε
            exact (div_lt_one (by positivity)).mpr h1
          _ = ε := mul_one ε
      have hb : dist (p.2 + δ * L.b) p.2 < ε := by
        rw [Real.dist_eq, show p.2 + δ * L.b - p.2 = δ * L.b by ring, abs_mul, abs_of_pos hδ]
        have h1 : |L.b| < 2 * (|L.a| + |L.b| + 1) := by linarith [abs_nonneg L.a, abs_nonneg L.b]
        calc δ * |L.b| = ε * (|L.b| / (2 * (|L.a| + |L.b| + 1))) := by unfold δ; ring
          _ < ε * 1 := by
            apply mul_lt_mul_of_pos_left _ hε
            exact (div_lt_one (by positivity)).mpr h1
          _ = ε := mul_one ε
      exact max_lt ha hb
    have hstep_neg : (p.1 - δ * L.a, p.2 - δ * L.b) ∈ C := by
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq]
      have ha : dist (p.1 - δ * L.a) p.1 < ε := by
        rw [Real.dist_eq, show p.1 - δ * L.a - p.1 = -(δ * L.a) by ring, abs_neg, abs_mul,
          abs_of_pos hδ]
        have h1 : |L.a| < 2 * (|L.a| + |L.b| + 1) := by linarith [abs_nonneg L.a, abs_nonneg L.b]
        calc δ * |L.a| = ε * (|L.a| / (2 * (|L.a| + |L.b| + 1))) := by unfold δ; ring
          _ < ε * 1 := by
            apply mul_lt_mul_of_pos_left _ hε
            exact (div_lt_one (by positivity)).mpr h1
          _ = ε := mul_one ε
      have hb : dist (p.2 - δ * L.b) p.2 < ε := by
        rw [Real.dist_eq, show p.2 - δ * L.b - p.2 = -(δ * L.b) by ring, abs_neg, abs_mul,
          abs_of_pos hδ]
        have h1 : |L.b| < 2 * (|L.a| + |L.b| + 1) := by linarith [abs_nonneg L.a, abs_nonneg L.b]
        calc δ * |L.b| = ε * (|L.b| / (2 * (|L.a| + |L.b| + 1))) := by unfold δ; ring
          _ < ε * 1 := by
            apply mul_lt_mul_of_pos_left _ hε
            exact (div_lt_one (by positivity)).mpr h1
          _ = ε := mul_one ε
      exact max_lt ha hb
    refine ⟨⟨_, hstep_pos, ?_⟩, ⟨_, hstep_neg, ?_⟩⟩
    · simp only [mem_ofPred_eq, AffineLine2.carrier, AffineLine2.eval] at hpL ⊢
      have : L.a * (p.1 + δ * L.a) + L.b * (p.2 + δ * L.b) + L.c =
          (L.a * p.1 + L.b * p.2 + L.c) + δ * (L.a ^ 2 + L.b ^ 2) := by ring
      rw [this, hpL]; positivity
    · simp only [mem_ofPred_eq, AffineLine2.carrier, AffineLine2.eval] at hpL ⊢
      have : L.a * (p.1 - δ * L.a) + L.b * (p.2 - δ * L.b) + L.c =
          (L.a * p.1 + L.b * p.2 + L.c) - δ * (L.a ^ 2 + L.b ^ 2) := by ring
      rw [this, hpL]; nlinarith
  · rintro ⟨⟨p, hpC, hppos⟩, ⟨q, hqC, hqneg⟩⟩
    have h0mem : (0 : ℝ) ∈ Icc (L.eval q) (L.eval p) := ⟨hqneg.le, hppos.le⟩
    have hconn : IsPreconnected (L.eval '' C) :=
      hCc.isPreconnected.image L.eval L.continuous_eval.continuousOn
    have hmem := hconn.Icc_subset (mem_image_of_mem _ hqC) (mem_image_of_mem _ hpC) h0mem
    obtain ⟨r, hrC, hr0⟩ := hmem
    exact ⟨r, hrC, hr0⟩

/-- **Master 2D line-cutting theorem (inductive form).**
Let `U ⊆ ℝ²` be a nonempty open convex set and `ls` a list of `AffineLine2`s with pairwise
distinct carriers, each intersecting `U`. Then:
1. `U \ ⋃ L ∈ ls, L.carrier` is partitioned into a finite family of nonempty open convex sets
   (specifically, the nonempty sign-regions);
2. Its number of connected components equals
   `1 + ls.length + ∑ k : Fin ls.length, (ls[k].carrier ∩ U ∩ ⋃ j < k, ls[j].carrier).ncard`. -/
private lemma convex_sdiff_lines_partition (U : Set (ℝ × ℝ))
    (hUo : IsOpen U) (hUc : Convex ℝ U) (hUne : U.Nonempty) :
    ∀ (ls : List AffineLine2),
      ls.Pairwise (fun L₁ L₂ => L₁.carrier ≠ L₂.carrier) →
      (∀ L ∈ ls, (L.carrier ∩ U).Nonempty) →
      ∃ (k : ℕ) (C : Fin k → Set (ℝ × ℝ)),
        (∀ i, IsOpen (C i)) ∧ (∀ i, Convex ℝ (C i)) ∧ (∀ i, (C i).Nonempty) ∧
        (Pairwise fun i j => Disjoint (C i) (C j)) ∧
        (⋃ i, C i = U \ ⋃ L ∈ ls, L.carrier) ∧
        k = 1 + ls.length +
          ∑ idx : Fin ls.length,
            ((ls[idx]).carrier ∩ U ∩
              ⋃ (j : Fin ls.length) (_ : j < idx), (ls[j]).carrier).ncard := by
  intro ls
  induction ls using List.reverseRecOn with
  | nil =>
    intro _ _
    refine ⟨1, fun _ => U, fun _ => hUo, fun _ => hUc, fun _ => hUne, ?_, ?_, ?_⟩
    · intro i j hij; exact absurd (Subsingleton.elim i j) hij
    · simp [iUnion_const]
    · simp
  | append_singleton ls L ih =>
    intro hpair hmeet
    have hpair_ls : ls.Pairwise (fun L₁ L₂ => L₁.carrier ≠ L₂.carrier) :=
      (List.pairwise_append.mp hpair).1
    have hdistinct : ∀ L' ∈ ls, L'.carrier ≠ L.carrier := by
      intro L' hL'
      exact (List.pairwise_append.mp hpair).2.2 L' hL' L (List.mem_singleton_self L)
    have hmeet_ls : ∀ L' ∈ ls, (L'.carrier ∩ U).Nonempty :=
      fun L' hL' => hmeet L' (List.mem_append_left _ hL')
    have hmeet_L : (L.carrier ∩ U).Nonempty :=
      hmeet L (List.mem_append_right _ (List.mem_singleton_self L))
    obtain ⟨k, C, hCo, hCc, hCne, hCdisj, hCcov, hk⟩ := ih hpair_ls hmeet_ls
    -- Partition each `C i` into `C i ∩ {L.eval > 0}` and `C i ∩ {L.eval < 0}`.
    let V := U \ ⋃ L' ∈ ls, L'.carrier
    classical
    let hit : Finset (Fin k) := Finset.univ.filter (fun i => (C i ∩ L.carrier).Nonempty)
    -- Step A: count `hit.card` by showing `C i ∩ L.carrier` (`i ∈ hit`) partition `V ∩ L.carrier`.
    obtain ⟨p₀, hp₀L, hp₀U⟩ := hmeet_L
    let hL := L.param_homeomorph hp₀L
    let I : Set ℝ := hL ⁻¹' ((Subtype.val : ↥L.carrier → ℝ × ℝ) ⁻¹' U)
    have hIo : IsOpen I := (hUo.preimage continuous_subtype_val).preimage hL.continuous
    have hIc : Convex ℝ I := by
      intro t₁ ht₁ t₂ ht₂ a b ha hb hab
      change L.param p₀ (a * t₁ + b * t₂) ∈ U
      have heq : L.param p₀ (a * t₁ + b * t₂) = a • L.param p₀ t₁ + b • L.param p₀ t₂ := by
        ext
        · simp only [AffineLine2.param, Prod.smul_fst, Prod.fst_add, smul_eq_mul]
          linear_combination -p₀.1 * hab
        · simp only [AffineLine2.param, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
          linear_combination -p₀.2 * hab
      rw [heq]; exact hUc ht₁ ht₂ ha hb hab
    have hIne : I.Nonempty := ⟨0, by change L.param p₀ 0 ∈ U; simpa [AffineLine2.param] using hp₀U⟩
    -- The finite set of intersection points of `L` with `ls` inside `U`.
    let S_pts : Set (ℝ × ℝ) := L.carrier ∩ U ∩ ⋃ L' ∈ ls, L'.carrier
    have hS_fin : S_pts.Finite := by
      have hsub : S_pts ⊆ ⋃ L' ∈ ls, (L.carrier ∩ L'.carrier) := by
        intro x hx
        simp only [mem_iUnion]
        obtain ⟨⟨hxL, _⟩, hxU⟩ := hx
        simp only [mem_iUnion] at hxU
        obtain ⟨L', hL', hxL'⟩ := hxU
        exact ⟨L', hL', hxL, hxL'⟩
      refine Set.Finite.subset ?_ hsub
      exact (ls.finite_toSet).biUnion fun L' hL' =>
        (AffineLine2.inter_subsingleton (hdistinct L' hL').symm).finite
    let P_set : Set ℝ := hL ⁻¹' ((Subtype.val : ↥L.carrier → ℝ × ℝ) ⁻¹' S_pts)
    have hP_fin : P_set.Finite :=
      (hS_fin.preimage Subtype.val_injective.injOn).preimage hL.injective.injOn
    let P : Finset ℝ := hP_fin.toFinset
    have hPI : (P : Set ℝ) ⊆ I := by
      intro t ht
      simp only [P, Set.Finite.coe_toFinset] at ht
      exact ht.1.2
    have hP_card : P.card = S_pts.ncard := by
      have hbij : (Subtype.val ∘ ⇑hL) '' P_set = S_pts := by
        ext x
        simp only [mem_image, P_set, mem_preimage, Function.comp_apply]
        constructor
        · rintro ⟨t, ht, rfl⟩; exact ht
        · intro hx
          refine ⟨hL.symm ⟨x, hx.1.1⟩, ?_, ?_⟩
          · simp [hx]
          · simp
      rw [← Set.ncard_coe_finset, show (P : Set ℝ) = P_set from hP_fin.coe_toFinset,
        ← hbij, Set.ncard_image_of_injective _ (Subtype.val_injective.comp hL.injective)]
    have hI_sdiff :
        I \ (P : Set ℝ) = hL ⁻¹' ((Subtype.val : ↥L.carrier → ℝ × ℝ) ⁻¹' (V ∩ L.carrier)) := by
      ext t
      simp only [I, P, P_set, S_pts, V, Set.Finite.coe_toFinset, mem_sdiff, mem_preimage,
        mem_inter_iff]
      have htL : (hL t).1 ∈ L.carrier := (hL t).2
      constructor
      · rintro ⟨htU, htn⟩
        exact ⟨⟨htU, fun h => htn ⟨⟨htL, htU⟩, h⟩⟩, htL⟩
      · rintro ⟨⟨htU, htn⟩, _⟩
        exact ⟨htU, fun h => htn h.2⟩
    -- The `hit.card` nonempty sets `C i ∩ L.carrier` correspond to a partition of `I \ P`.
    let eHit : Fin hit.card ≃ hit := (Fintype.equivFinOfCardEq (by simp)).symm
    let W : Fin hit.card → Set ↥(I \ (P : Set ℝ)) := fun m =>
      {t | (hL t.1).1 ∈ C (eHit m).1}
    have hW_open : ∀ m, IsOpen (W m) := fun m =>
      ((hCo (eHit m).1).preimage (continuous_subtype_val.comp hL.continuous)).preimage
        continuous_subtype_val
    have hW_ne : ∀ m, (W m).Nonempty := by
      intro m
      have hm : (eHit m).1 ∈ hit := (eHit m).2
      simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      obtain ⟨x, hxC, hxL⟩ := hm
      have hxV : x ∈ V := by
        change x ∈ U \ ⋃ L' ∈ ls, L'.carrier
        rw [← hCcov]; exact mem_iUnion.mpr ⟨(eHit m).1, hxC⟩
      refine ⟨⟨hL.symm ⟨x, hxL⟩, ?_⟩, ?_⟩
      · rw [hI_sdiff]; simp [hxV]
      · simp [W, hxC]
    have hW_conn : ∀ m, IsPreconnected (W m) := by
      intro m
      have hconv : Convex ℝ {t : ℝ | (hL t).1 ∈ C (eHit m).1} := by
        intro t₁ ht₁ t₂ ht₂ a b ha hb hab
        change L.param p₀ (a * t₁ + b * t₂) ∈ C (eHit m).1
        have heq : L.param p₀ (a * t₁ + b * t₂) = a • L.param p₀ t₁ + b • L.param p₀ t₂ := by
          ext
          · simp only [AffineLine2.param, Prod.smul_fst, Prod.fst_add, smul_eq_mul]
            linear_combination -p₀.1 * hab
          · simp only [AffineLine2.param, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
            linear_combination -p₀.2 * hab
        rw [heq]; exact hCc (eHit m).1 ht₁ ht₂ ha hb hab
      have hsub : {t : ℝ | (hL t).1 ∈ C (eHit m).1} ⊆ I \ (P : Set ℝ) := by
        intro t ht
        rw [hI_sdiff]
        refine ⟨?_, (hL t).2⟩
        change (hL t).1 ∈ U \ ⋃ L' ∈ ls, L'.carrier
        rw [← hCcov]; exact mem_iUnion.mpr ⟨(eHit m).1, ht⟩
      have himg : Subtype.val '' W m = {t : ℝ | (hL t).1 ∈ C (eHit m).1} := by
        ext t
        simp only [mem_image, Subtype.exists, W, mem_ofPred_eq]
        exact ⟨fun ⟨_, _, h, heq⟩ => heq ▸ h, fun h => ⟨t, hsub h, h, rfl⟩⟩
      exact (Topology.IsInducing.subtypeVal.isPreconnected_image (s := W m)).mp
        (himg.symm ▸ hconv.isPreconnected)
    have hW_disj : Pairwise fun m₁ m₂ => Disjoint (W m₁) (W m₂) := by
      intro m₁ m₂ hm
      rw [Set.disjoint_left]
      intro t ht1 ht2
      have hne : (eHit m₁).1 ≠ (eHit m₂).1 := fun h =>
        hm (eHit.injective (Subtype.ext h))
      exact (hCdisj hne).le_bot ⟨ht1, ht2⟩
    have hW_cov : ⋃ m, W m = univ := by
      ext ⟨t, ht⟩
      simp only [mem_iUnion, W, mem_ofPred_eq, mem_univ, iff_true]
      rw [hI_sdiff] at ht
      have htV : (hL t).1 ∈ U \ ⋃ L' ∈ ls, L'.carrier := ht.1
      rw [← hCcov] at htV
      obtain ⟨i, hi⟩ := mem_iUnion.mp htV
      have hihit : i ∈ hit := by
        simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(hL t).1, hi, (hL t).2⟩
      exact ⟨eHit.symm ⟨i, hihit⟩, by simpa using hi⟩
    have hhit_card : hit.card = S_pts.ncard + 1 := by
      have h1 := natCard_connectedComponents_of_partition W hW_open hW_ne hW_conn hW_disj hW_cov
      have h2 := natCard_connectedComponents_openConvex_real_sdiff I hIo hIc hIne P hPI
      rw [hP_card] at h2
      omega
    -- Step B: Build the new family of `k + hit.card` nonempty open convex sets.
    let posSet : Fin k → Set (ℝ × ℝ) := fun i => C i ∩ {p | 0 < L.eval p}
    let negSet : Fin k → Set (ℝ × ℝ) := fun i => C i ∩ {p | L.eval p < 0}
    -- For each `i ∈ Fin k`, at least one of `posSet i`, `negSet i` is nonempty;
    -- if `i ∈ hit`, BOTH are nonempty; if `i ∉ hit`, `C i \ L.carrier = C i` is one of them.
    let pieceA : Fin k → Set (ℝ × ℝ) := fun i =>
      if (C i ∩ L.carrier).Nonempty then posSet i else C i
    let pieceB : Fin hit.card → Set (ℝ × ℝ) := fun m => negSet (eHit m).1
    let eSum : Fin (k + hit.card) ≃ Fin k ⊕ Fin hit.card := finSumFinEquiv.symm
    let C' : Fin (k + hit.card) → Set (ℝ × ℝ) := fun idx =>
      Sum.elim pieceA pieceB (eSum idx)
    refine ⟨k + hit.card, C', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro idx
      rcases hidx : eSum idx with i | m <;> simp only [C', hidx, Sum.elim_inl, Sum.elim_inr]
      · dsimp only [pieceA]
        split_ifs
        · exact (hCo i).inter (isOpen_lt continuous_const L.continuous_eval)
        · exact hCo i
      · exact (hCo _).inter (isOpen_lt L.continuous_eval continuous_const)
    · intro idx
      rcases hidx : eSum idx with i | m <;> simp only [C', hidx, Sum.elim_inl, Sum.elim_inr]
      · dsimp only [pieceA]
        split_ifs
        · exact (hCc i).inter L.convex_pos
        · exact hCc i
      · exact (hCc _).inter L.convex_neg
    · intro idx
      rcases hidx : eSum idx with i | m <;> simp only [C', hidx, Sum.elim_inl, Sum.elim_inr]
      · dsimp only [pieceA]
        split_ifs with h
        · exact ((openConvex_split_by_line (hCo i) (hCc i) (hCne i) L).mp h).1
        · exact hCne i
      · have hm : (C (eHit m).1 ∩ L.carrier).Nonempty := (Finset.mem_filter.mp (eHit m).2).2
        exact ((openConvex_split_by_line (hCo _) (hCc _) (hCne _) L).mp hm).2
    · intro idx₁ idx₂ hne
      have hne' : eSum idx₁ ≠ eSum idx₂ := fun h => hne (eSum.injective h)
      rcases h1 : eSum idx₁ with i₁ | m₁ <;> rcases h2 : eSum idx₂ with i₂ | m₂ <;>
        simp only [C', h1, h2, Sum.elim_inl, Sum.elim_inr]
      · have hij : i₁ ≠ i₂ := fun h => hne' (by rw [h1, h2, h])
        refine (hCdisj hij).mono ?_ ?_
        · dsimp only [pieceA]; split_ifs <;> [exact inter_subset_left; exact Subset.rfl]
        · dsimp only [pieceA]; split_ifs <;> [exact inter_subset_left; exact Subset.rfl]
      · by_cases heq : i₁ = (eHit m₂).1
        · subst heq
          have hm : (C (eHit m₂).1 ∩ L.carrier).Nonempty := (Finset.mem_filter.mp (eHit m₂).2).2
          simp only [pieceA, ite_eq_left hm, pieceB, posSet, negSet]
          rw [Set.disjoint_left]
          intro p hp1 hp2
          have hpos : 0 < L.eval p := hp1.2
          have hneg : L.eval p < 0 := hp2.2
          linarith
        · refine (hCdisj heq).mono ?_ inter_subset_left
          dsimp only [pieceA]; split_ifs <;> [exact inter_subset_left; exact Subset.rfl]
      · by_cases heq : (eHit m₁).1 = i₂
        · subst heq
          have hm : (C (eHit m₁).1 ∩ L.carrier).Nonempty := (Finset.mem_filter.mp (eHit m₁).2).2
          simp only [pieceA, ite_eq_left hm, pieceB, posSet, negSet]
          rw [Set.disjoint_left]
          intro p hp1 hp2
          have hneg : L.eval p < 0 := hp1.2
          have hpos : 0 < L.eval p := hp2.2
          linarith
        · refine (hCdisj heq).mono inter_subset_left ?_
          dsimp only [pieceA]; split_ifs <;> [exact inter_subset_left; exact Subset.rfl]
      · have hm : (eHit m₁).1 ≠ (eHit m₂).1 := fun h =>
          hne' (by rw [h1, h2, congrArg Sum.inr (eHit.injective (Subtype.ext h))])
        exact (hCdisj hm).mono inter_subset_left inter_subset_left
    · ext p
      simp only [mem_iUnion, mem_sdiff]
      constructor
      · rintro ⟨idx, hp⟩
        have hpV : p ∈ U \ ⋃ L' ∈ ls, L'.carrier ∧ p ∉ L.carrier := by
          rcases hidx : eSum idx with i | m <;>
            simp only [C', hidx, Sum.elim_inl, Sum.elim_inr] at hp
          · dsimp only [pieceA] at hp
            split_ifs at hp with h
            · exact ⟨hCcov ▸ mem_iUnion.mpr ⟨i, hp.1⟩, ne_of_gt hp.2⟩
            · exact ⟨hCcov ▸ mem_iUnion.mpr ⟨i, hp⟩, fun hpL => h ⟨p, hp, hpL⟩⟩
          · exact ⟨hCcov ▸ mem_iUnion.mpr ⟨(eHit m).1, hp.1⟩, ne_of_lt hp.2⟩
        refine ⟨hpV.1.1, ?_⟩
        intro hmem
        simp only [List.mem_append, List.mem_singleton] at hmem
        obtain ⟨L', hL' | rfl, hpL'⟩ := hmem
        · exact hpV.1.2 (mem_iUnion.mpr ⟨L', mem_iUnion.mpr ⟨hL', hpL'⟩⟩)
        · exact hpV.2 hpL'
      · rintro ⟨hpU, hpn⟩
        have hpV : p ∈ U \ ⋃ L' ∈ ls, L'.carrier := ⟨hpU, fun h => by
          simp only [mem_iUnion] at h
          obtain ⟨L', hL', hpL'⟩ := h
          exact hpn ⟨L', List.mem_append_left _ hL', hpL'⟩⟩
        have hpL : p ∉ L.carrier := fun hpL =>
          hpn ⟨L, List.mem_append_right _ (List.mem_singleton_self L), hpL⟩
        rw [← hCcov] at hpV
        obtain ⟨i, hi⟩ := mem_iUnion.mp hpV
        by_cases hhit : (C i ∩ L.carrier).Nonempty
        · rcases lt_or_gt_of_ne (show L.eval p ≠ 0 from hpL) with hneg | hpos
          · have hihit : i ∈ hit := by simpa [hit] using hhit
            refine ⟨eSum.symm (Sum.inr (eHit.symm ⟨i, hihit⟩)), ?_⟩
            simp [C', pieceB, negSet, hi, hneg]
          · refine ⟨eSum.symm (Sum.inl i), ?_⟩
            simp [C', pieceA, ite_eq_left hhit, posSet, hi, hpos]
        · refine ⟨eSum.symm (Sum.inl i), ?_⟩
          simp [C', pieceA, ite_eq_right hhit, hi]
    · -- Arithmetic: `k + hit.card = 1 + (ls.length + 1) + new_sum`.
      have hlen : (ls ++ [L]).length = ls.length + 1 := by simp
      -- Split the `Fin (ls ++ [L]).length` sum into `Fin ls.length` + last element.
      have hsum_split :
          (∑ idx : Fin (ls ++ [L]).length,
            (((ls ++ [L])[idx]).carrier ∩ U ∩
              ⋃ (j : Fin (ls ++ [L]).length) (_ : j < idx), ((ls ++ [L])[j]).carrier).ncard) =
          (∑ idx : Fin ls.length,
            ((ls[idx]).carrier ∩ U ∩
              ⋃ (j : Fin ls.length) (_ : j < idx), (ls[j]).carrier).ncard) + S_pts.ncard := by
        let eFin : Fin (ls.length + 1) ≃ Fin (ls ++ [L]).length := finCongr hlen.symm
        rw [← Equiv.sum_comp eFin, Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun idx _ => ?_
          congr 1
          have h1 : (ls ++ [L])[eFin idx.castSucc] = ls[idx] := by
            simp [eFin, List.getElem_append_left idx.isLt]
          rw [h1]
          congr 1
          ext x
          simp only [mem_iUnion]
          constructor
          · rintro ⟨j, hj, hx⟩
            have hj_lt : j.1 < ls.length := lt_trans hj idx.isLt
            refine ⟨⟨j.1, hj_lt⟩, hj, ?_⟩
            have h2 : (ls ++ [L])[j] = ls[j.1] := List.getElem_append_left hj_lt
            exact h2 ▸ hx
          · rintro ⟨j, hj, hx⟩
            refine ⟨eFin j.castSucc, hj, ?_⟩
            have h2 : (ls ++ [L])[eFin j.castSucc] = ls[j] := by
              simp [eFin, List.getElem_append_left j.isLt]
            rwa [h2]
        · congr 1
          have hlast : (ls ++ [L])[eFin (Fin.last ls.length)] = L := by
            simp [eFin]
          rw [hlast]
          dsimp only [S_pts]
          congr 1
          ext x
          simp only [mem_iUnion]
          constructor
          · rintro ⟨j, hj, hx⟩
            have hj_lt : j.1 < ls.length := hj
            refine ⟨ls[j.1], List.getElem_mem hj_lt, ?_⟩
            have h2 : (ls ++ [L])[j] = ls[j.1] := List.getElem_append_left hj_lt
            rwa [← h2]
          · rintro ⟨L', hL', hx⟩
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hL'
            refine ⟨eFin ⟨i, Nat.lt_succ_of_lt hi⟩, hi, ?_⟩
            have h2 : (ls ++ [L])[eFin ⟨i, Nat.lt_succ_of_lt hi⟩] = ls[i] := by
              simp [eFin, List.getElem_append_left hi]
            rwa [h2]
      rw [hsum_split, hlen]
      omega

/-- Corollary of `convex_sdiff_lines_partition`: exact `Nat.card (ConnectedComponents ...)`. -/
private lemma natCard_connectedComponents_convex_sdiff_lines (U : Set (ℝ × ℝ))
    (hUo : IsOpen U) (hUc : Convex ℝ U) (hUne : U.Nonempty)
    (ls : List AffineLine2)
    (hpair : ls.Pairwise (fun L₁ L₂ => L₁.carrier ≠ L₂.carrier))
    (hmeet : ∀ L ∈ ls, (L.carrier ∩ U).Nonempty) :
    Nat.card (ConnectedComponents ↥(U \ ⋃ L ∈ ls, L.carrier)) =
      1 + ls.length +
        ∑ idx : Fin ls.length,
          ((ls[idx]).carrier ∩ U ∩
            ⋃ (j : Fin ls.length) (_ : j < idx), (ls[j]).carrier).ncard := by
  obtain ⟨k, C, hCo, hCc, hCne, hCdisj, hCcov, hk⟩ :=
    convex_sdiff_lines_partition U hUo hUc hUne ls hpair hmeet
  let V := U \ ⋃ L ∈ ls, L.carrier
  let Csub : Fin k → Set ↥V := fun i => Subtype.val ⁻¹' C i
  have h1 : ∀ i, IsOpen (Csub i) := fun i => (hCo i).preimage continuous_subtype_val
  have h2 : ∀ i, (Csub i).Nonempty := fun i => by
    obtain ⟨x, hx⟩ := hCne i
    exact ⟨⟨x, by
      change x ∈ U \ ⋃ L ∈ ls, L.carrier
      rw [← hCcov]; exact mem_iUnion.mpr ⟨i, hx⟩⟩, hx⟩
  have h3 : ∀ i, IsPreconnected (Csub i) := fun i => by
    have himg : Subtype.val '' Csub i = C i := by
      ext x
      simp only [mem_image, Subtype.exists, Csub, mem_preimage]
      exact ⟨fun ⟨_, _, h, heq⟩ => heq ▸ h,
        fun h => ⟨x, by
          change x ∈ U \ ⋃ L ∈ ls, L.carrier
          rw [← hCcov]; exact mem_iUnion.mpr ⟨i, h⟩,
          h, rfl⟩⟩
    exact (Topology.IsInducing.subtypeVal.isPreconnected_image (s := Csub i)).mp
      (himg.symm ▸ (hCc i).isPreconnected)
  have h4 : Pairwise fun i j => Disjoint (Csub i) (Csub j) := fun i j hij =>
    (hCdisj hij).preimage Subtype.val
  have h5 : ⋃ i, Csub i = univ := by
    ext ⟨x, hx⟩
    simp only [mem_iUnion, Csub, mem_preimage, mem_univ, iff_true]
    change x ∈ U \ ⋃ L ∈ ls, L.carrier at hx
    rw [← hCcov] at hx
    exact mem_iUnion.mp hx
  rw [natCard_connectedComponents_of_partition Csub h1 h2 h3 h4 h5, hk]

/-- Rewriting the sequential intersection sum `∑ idx, (L_idx ∩ U ∩ ⋃_{j < idx} L_j).ncard`
as `∑ X ∈ F, ({i | X ∈ L_i}.ncard - 1)` for any `Finset F` equal to the interior intersections. -/
private lemma sum_seq_inter_eq_sum_deg_sub_one (U : Set (ℝ × ℝ))
    (ls : List AffineLine2)
    (hpair : ls.Pairwise (fun L₁ L₂ => L₁.carrier ≠ L₂.carrier)) :
    let I : Set (ℝ × ℝ) :=
      {X | X ∈ U ∧ ∃ i j : Fin ls.length, i ≠ j ∧ X ∈ (ls[i]).carrier ∧ X ∈ (ls[j]).carrier}
    I.Finite ∧ ∀ (F : Finset (ℝ × ℝ)), (F : Set (ℝ × ℝ)) = I →
      (∑ idx : Fin ls.length,
        ((ls[idx]).carrier ∩ U ∩
          ⋃ (j : Fin ls.length) (_ : j < idx), (ls[j]).carrier).ncard) =
        ∑ X ∈ F, ({i : Fin ls.length | X ∈ (ls[i]).carrier}.ncard - 1) := by
  intro I
  have hpair_get : ∀ i j : Fin ls.length, i < j → (ls[i]).carrier ≠ (ls[j]).carrier :=
    fun i j hij => List.pairwise_iff_getElem.mp hpair i.1 j.1 i.isLt j.isLt hij
  have hI_fin : I.Finite := by
    have hsub : I ⊆ ⋃ p : Fin ls.length × Fin ls.length,
        ⋃ (_ : p.1 < p.2), ((ls[p.1]).carrier ∩ (ls[p.2]).carrier) := by
      intro X ⟨_, i, j, hij, hi, hj⟩
      simp only [mem_iUnion]
      rcases lt_or_gt_of_ne hij with h | h
      · exact ⟨(i, j), h, hi, hj⟩
      · exact ⟨(j, i), h, hj, hi⟩
    refine Set.Finite.subset ?_ hsub
    refine Set.finite_iUnion fun p : Fin ls.length × Fin ls.length =>
      Set.finite_iUnion fun hlt : p.1 < p.2 =>
        (AffineLine2.inter_subsingleton (hpair_get p.1 p.2 hlt)).finite
  refine ⟨hI_fin, fun F hF_eq => ?_⟩
  classical
  have hS_eq : ∀ idx : Fin ls.length,
      ((ls[idx]).carrier ∩ U ∩ ⋃ (j : Fin ls.length) (_ : j < idx), (ls[j]).carrier).ncard =
      (F.filter fun X => X ∈ (ls[idx]).carrier ∧ ∃ j < idx, X ∈ (ls[j]).carrier).card := by
    intro idx
    have hset : ((ls[idx]).carrier ∩ U ∩
        ⋃ (j : Fin ls.length) (_ : j < idx), (ls[j]).carrier) =
        ((F.filter fun X => X ∈ (ls[idx]).carrier ∧ ∃ j < idx, X ∈ (ls[j]).carrier) :
          Set (ℝ × ℝ)) := by
      ext X
      simp only [Finset.coe_filter, mem_ofPred_eq, mem_inter_iff, mem_iUnion]
      rw [show (X ∈ F) ↔ X ∈ I by rw [← Finset.mem_coe, hF_eq]]
      simp only [I, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hidx, hU⟩, j, hlt, hj⟩
        exact ⟨⟨hU, j, idx, ne_of_lt hlt, hj, hidx⟩, hidx, j, hlt, hj⟩
      · rintro ⟨⟨hU, _⟩, hidx, j, hlt, hj⟩
        exact ⟨⟨hidx, hU⟩, j, hlt, hj⟩
    rw [hset, Set.ncard_coe_finset]
  simp_rw [hS_eq]
  trans ∑ idx : Fin ls.length, ∑ X ∈ F,
      if (X ∈ (ls[idx]).carrier ∧ ∃ j < idx, X ∈ (ls[j]).carrier) then 1 else 0
  · refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X hXF => ?_
  let A : Finset (Fin ls.length) := Finset.univ.filter fun i => X ∈ (ls[i]).carrier
  have hAne : A.Nonempty := by
    have hXI : X ∈ I := hF_eq ▸ Finset.mem_coe.mpr hXF
    obtain ⟨_, i, _, _, hi, _⟩ := hXI
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let m := A.min' hAne
  have hm_mem : m ∈ A := Finset.min'_mem A hAne
  have hfilter_eq : (Finset.univ.filter fun idx : Fin ls.length =>
      X ∈ (ls[idx]).carrier ∧ ∃ j < idx, X ∈ (ls[j]).carrier) = A.erase m := by
    ext idx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, A]
    constructor
    · rintro ⟨hidx, j, hlt, hj⟩
      refine ⟨?_, hidx⟩
      intro heq
      have hmj : m ≤ j := Finset.min'_le A j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
      exact not_lt.mpr hmj (heq ▸ hlt)
    · rintro ⟨hne, hidx⟩
      refine ⟨hidx, m, ?_, (Finset.mem_filter.mp hm_mem).2⟩
      exact lt_of_le_of_ne
        (Finset.min'_le A idx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx⟩)) hne.symm
  have hA_ncard :
      ({i : Fin ls.length | X ∈ (ls[i]).carrier} : Set (Fin ls.length)).ncard = A.card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext i; simp [A]
  rw [← Finset.card_filter, hfilter_eq, Finset.card_erase_of_mem hm_mem, hA_ncard]

/-! ### 3. Cevian theorems on the standard triangle and general triangles -/

/-- Standard triangle vertices: `A₀ = (0, 0)`, `B₀ = (1, 0)`, `C₀ = (0, 1)`. -/
private def stdA : ℝ × ℝ := (0, 0)
private def stdB : ℝ × ℝ := (1, 0)
private def stdC : ℝ × ℝ := (0, 1)

private def stdTri : Set (ℝ × ℝ) := convexHull ℝ {stdA, stdB, stdC}

private def stdOpenTri : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}

private lemma mem_stdTri_iff (p : ℝ × ℝ) :
    p ∈ stdTri ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1 := by
  constructor
  · intro hp
    have hsub : stdTri ⊆ {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1} := by
      refine convexHull_min ?_ ?_
      · intro q hq
        simp only [mem_insert_iff, mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl <;> simp [stdA, stdB, stdC]
      · intro x hx y hy a b ha hb hab
        simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          smul_eq_mul] at hx hy ⊢
        refine ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2.1, hy.2.1],
          by nlinarith [hx.2.2, hy.2.2]⟩
    exact hsub hp
  · rintro ⟨hx, hy, hxy⟩
    have hA : stdA ∈ stdTri := subset_convexHull ℝ _ (by simp)
    have hB : stdB ∈ stdTri := subset_convexHull ℝ _ (by simp)
    have hC : stdC ∈ stdTri := subset_convexHull ℝ _ (by simp)
    have hcomb : p = (1 - p.1 - p.2) • stdA + p.1 • stdB + p.2 • stdC := by
      ext <;> simp [stdA, stdB, stdC]
    rw [hcomb]
    have hconv := convex_convexHull ℝ ({stdA, stdB, stdC} : Set (ℝ × ℝ))
    by_cases h1 : p.1 + p.2 = 0
    · have hp1 : p.1 = 0 := by linarith
      have hp2 : p.2 = 0 := by linarith
      simpa [hp1, hp2] using hA
    · have hpos : 0 < p.1 + p.2 := lt_of_le_of_ne (by linarith) (Ne.symm h1)
      let q : ℝ × ℝ := (p.1 / (p.1 + p.2)) • stdB + (p.2 / (p.1 + p.2)) • stdC
      have hq : q ∈ stdTri := hconv hB hC (div_nonneg hx hpos.le) (div_nonneg hy hpos.le)
        (by field_simp [hpos.ne'])
      have hcomb2 : (1 - p.1 - p.2) • stdA + p.1 • stdB + p.2 • stdC =
          (1 - (p.1 + p.2)) • stdA + (p.1 + p.2) • q := by
        ext <;> simp [q, stdA, stdB, stdC] <;> field_simp [hpos.ne']
      rw [hcomb2]
      exact hconv hA hq (by linarith) hpos.le (by ring)

private lemma interior_stdTri : interior stdTri = stdOpenTri := by
  ext p
  constructor
  · intro hp
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    have h1 : (p.1 - ε / 2, p.2) ∈ stdTri := interior_subset <| hball <| by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by rw [Real.dist_eq, show p.1 - ε / 2 - p.1 = -(ε / 2) by ring, abs_neg,
        abs_of_pos (half_pos hε)]; exact half_lt_self hε, by simpa using hε⟩
    have h2 : (p.1, p.2 - ε / 2) ∈ stdTri := interior_subset <| hball <| by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa using hε, by rw [Real.dist_eq, show p.2 - ε / 2 - p.2 = -(ε / 2) by ring,
        abs_neg, abs_of_pos (half_pos hε)]; exact half_lt_self hε⟩
    have h3 : (p.1 + ε / 2, p.2 + ε / 2) ∈ stdTri := interior_subset <| hball <| by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      constructor <;>
        (rw [Real.dist_eq, show _ + ε / 2 - _ = ε / 2 by ring, abs_of_pos (half_pos hε)]
         exact half_lt_self hε)
    rw [mem_stdTri_iff] at h1 h2 h3
    simp only [stdOpenTri, mem_ofPred_eq]
    refine ⟨by linarith [h1.1], by linarith [h2.2.1], by linarith [h3.2.2]⟩
  · rintro ⟨hx, hy, hxy⟩
    have hopen : IsOpen stdOpenTri :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
    have hsub : stdOpenTri ⊆ stdTri := fun q ⟨h1, h2, h3⟩ =>
      (mem_stdTri_iff q).mpr ⟨h1.le, h2.le, h3.le⟩
    exact interior_maximal hsub hopen ⟨hx, hy, hxy⟩

private lemma isOpen_stdOpenTri : IsOpen stdOpenTri :=
  interior_stdTri ▸ isOpen_interior

private lemma convex_stdOpenTri : Convex ℝ stdOpenTri := by
  intro x hx y hy a b ha hb hab
  simp only [stdOpenTri, mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, smul_eq_mul] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have : b = 1 := by linarith
    subst this; simpa using hy
  · exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

private lemma nonempty_stdOpenTri : stdOpenTri.Nonempty :=
  ⟨(1 / 3, 1 / 3), by norm_num [stdOpenTri]⟩

/-- Affine homeomorphism mapping `stdA, stdB, stdC` to any affinely independent `A, B, C`. -/
private noncomputable def stdTriToTri (A B C : ℝ × ℝ) (hT : AffineIndependent ℝ ![A, B, C]) :
    (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) := by
  let u := B - A
  let v := C - A
  have hdet : u.1 * v.2 - u.2 * v.1 ≠ 0 := by
    intro h0
    have hli : LinearIndependent ℝ ![u, v] := by
      have h1 := affineIndependent_iff_linearIndependent_vsub ℝ ![A, B, C] (0 : Fin 3)
      have h2 := h1.mp hT
      rw [Fintype.linearIndependent_iff] at h2 ⊢
      intro g hg i
      let g' : {j : Fin 3 // j ≠ 0} → ℝ := fun j => if j.1 = 1 then g 0 else g 1
      have hg' : ∑ j : {j : Fin 3 // j ≠ 0}, g' j • (![A, B, C] j.1 -ᵥ ![A, B, C] 0) = 0 := by
        have hsum : (∑ j : {j : Fin 3 // j ≠ 0}, g' j • (![A, B, C] j.1 -ᵥ ![A, B, C] 0)) =
            g 0 • u + g 1 • v := by
          have huniv : (Finset.univ : Finset {j : Fin 3 // j ≠ 0}) =
              {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
          rw [huniv, Finset.sum_pair (by decide)]
          simp [g', u, v, vsub_eq_sub]
        rw [hsum]
        simpa [Fin.sum_univ_two] using hg
      have h0' := h2 g' hg'
      fin_cases i
      · simpa [g'] using h0' ⟨1, by decide⟩
      · simpa [g'] using h0' ⟨2, by decide⟩
    rw [Fintype.linearIndependent_iff] at hli
    by_cases hu : u = 0
    · have := hli ![1, 0] (by simp [Fin.sum_univ_two, hu]) 0
      simp at this
    · have hcomb : (-v.1) • u + u.1 • v = 0 ∧ (-v.2) • u + u.2 • v = 0 := by
        constructor <;> ext <;> simp <;> linarith
      by_cases hu1 : u.1 ≠ 0
      · have := hli ![-v.1, u.1] (by simpa [Fin.sum_univ_two] using hcomb.1) 1
        exact hu1 (by simpa using this)
      · push Not at hu1
        have hu2 : u.2 ≠ 0 := fun h => hu (Prod.ext hu1 h)
        have := hli ![-v.2, u.2] (by simpa [Fin.sum_univ_two] using hcomb.2) 1
        exact hu2 (by simpa using this)
  let L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (p.1 * u.1 + p.2 * v.1, p.1 * u.2 + p.2 * v.2)
      invFun := fun q =>
        ((q.1 * v.2 - q.2 * v.1) / (u.1 * v.2 - u.2 * v.1),
         (u.1 * q.2 - u.2 * q.1) / (u.1 * v.2 - u.2 * v.1))
      map_add' := fun p q => by ext <;> simp <;> ring
      map_smul' := fun r p => by ext <;> simp <;> ring
      left_inv := fun p => by
        ext
        · simp only [div_eq_mul_inv]
          linear_combination p.1 * mul_inv_cancel₀ hdet
        · simp only [div_eq_mul_inv]
          linear_combination p.2 * mul_inv_cancel₀ hdet
      right_inv := fun q => by
        ext
        · simp only [div_eq_mul_inv]
          linear_combination q.1 * mul_inv_cancel₀ hdet
        · simp only [div_eq_mul_inv]
          linear_combination q.2 * mul_inv_cancel₀ hdet }
  exact L.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (ℝ × ℝ) A)

private lemma stdTriToTri_apply (A B C : ℝ × ℝ) (hT : AffineIndependent ℝ ![A, B, C])
    (p : ℝ × ℝ) :
    stdTriToTri A B C hT p =
      (A.1 + p.1 * (B.1 - A.1) + p.2 * (C.1 - A.1),
       A.2 + p.1 * (B.2 - A.2) + p.2 * (C.2 - A.2)) := by
  ext <;>
    simp only [stdTriToTri, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv,
      AffineEquiv.constVAdd_apply, vadd_eq_add, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;>
    ring

private lemma stdTriToTri_stdA (A B C : ℝ × ℝ) (hT : AffineIndependent ℝ ![A, B, C]) :
    stdTriToTri A B C hT stdA = A := by
  rw [stdTriToTri_apply]; ext <;> simp [stdA]

private lemma stdTriToTri_stdB (A B C : ℝ × ℝ) (hT : AffineIndependent ℝ ![A, B, C]) :
    stdTriToTri A B C hT stdB = B := by
  rw [stdTriToTri_apply]; ext <;> simp [stdB]

private lemma stdTriToTri_stdC (A B C : ℝ × ℝ) (hT : AffineIndependent ℝ ![A, B, C]) :
    stdTriToTri A B C hT stdC = C := by
  rw [stdTriToTri_apply]; ext <;> simp [stdC]

private noncomputable def stdTriHomeo (A B C : ℝ × ℝ) (hT : AffineIndependent ℝ ![A, B, C]) :
    (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := by
  let f := stdTriToTri A B C hT
  have hcont : Continuous f := by
    have heq : (f : ℝ × ℝ → ℝ × ℝ) = fun p =>
        (A.1 + p.1 * (B.1 - A.1) + p.2 * (C.1 - A.1),
         A.2 + p.1 * (B.2 - A.2) + p.2 * (C.2 - A.2)) := funext (stdTriToTri_apply A B C hT)
    rw [heq]; fun_prop
  have hcont_symm : Continuous f.symm := by
    let p0 := f.symm (0, 0)
    let e1 := f.symm.linear (1, 0)
    let e2 := f.symm.linear (0, 1)
    have haff : ∀ q : ℝ × ℝ, f.symm q =
        (p0.1 + q.1 * e1.1 + q.2 * e2.1, p0.2 + q.1 * e1.2 + q.2 * e2.2) := by
      intro q
      have hq :
          q = (q.1 • ((1 : ℝ), (0 : ℝ)) + q.2 • ((0 : ℝ), (1 : ℝ))) +ᵥ ((0 : ℝ), (0 : ℝ)) := by
        ext <;> simp
      conv_lhs => rw [hq, AffineEquiv.map_vadd]
      rw [map_add, map_smul, map_smul, vadd_eq_add]
      ext <;> simp [p0, e1, e2] <;> ring
    have heq : (f.symm : ℝ × ℝ → ℝ × ℝ) = fun q =>
        (p0.1 + q.1 * e1.1 + q.2 * e2.1, p0.2 + q.1 * e1.2 + q.2 * e2.2) := funext haff
    rw [heq]; fun_prop
  exact
    { toEquiv := f.toEquiv
      continuous_toFun := hcont
      continuous_invFun := hcont_symm }

/-- On `stdTri`, every cevian is classified by its vertex (0 = A, 1 = B, 2 = C) and a
positive real ratio, and agrees with an `AffineLine2` on `stdOpenTri`. -/
private inductive CevianKind
  | fromA (α : ℝ) (hα : 0 < α)
  | fromB (β : ℝ) (hβ : 0 < β)
  | fromC (γ : ℝ) (hγ : 0 < γ)

private def CevianKind.toLine : CevianKind → AffineLine2
  | .fromA α _ => ⟨α, -1, 0, Or.inr (by norm_num)⟩
  | .fromB β _ => ⟨1, 1 + β, -1, Or.inl (by norm_num)⟩
  | .fromC γ hγ => ⟨1 + γ, γ, -γ, Or.inl (by positivity)⟩

private noncomputable def CevianKind.toSegment : CevianKind → Set (ℝ × ℝ)
  | .fromA α _ => segment ℝ stdA (1 / (1 + α), α / (1 + α))
  | .fromB β _ => segment ℝ stdB (0, 1 / (1 + β))
  | .fromC γ _ => segment ℝ stdC (γ / (1 + γ), 0)

private lemma CevianKind.isCevian_std (ck : CevianKind) :
    (∃ P ∈ openSegment ℝ stdB stdC, ck.toSegment = segment ℝ stdA P) ∨
    (∃ P ∈ openSegment ℝ stdC stdA, ck.toSegment = segment ℝ stdB P) ∨
    (∃ P ∈ openSegment ℝ stdA stdB, ck.toSegment = segment ℝ stdC P) := by
  cases ck with
  | fromA α hα =>
    left
    refine ⟨(1 / (1 + α), α / (1 + α)), ?_, rfl⟩
    refine ⟨1 / (1 + α), α / (1 + α), by positivity, by positivity, ?_, ?_⟩
    · field_simp [(by positivity : 1 + α ≠ 0)]
    · ext <;> simp [stdB, stdC]
  | fromB β hβ =>
    right; left
    refine ⟨(0, 1 / (1 + β)), ?_, rfl⟩
    refine ⟨1 / (1 + β), β / (1 + β), by positivity, by positivity, ?_, ?_⟩
    · field_simp [(by positivity : 1 + β ≠ 0)]
    · ext <;> simp [stdC, stdA]
  | fromC γ hγ =>
    right; right
    refine ⟨(γ / (1 + γ), 0), ?_, rfl⟩
    refine ⟨1 / (1 + γ), γ / (1 + γ), by positivity, by positivity, ?_, ?_⟩
    · field_simp [(by positivity : 1 + γ ≠ 0)]
    · ext <;> simp [stdA, stdB]

private lemma CevianKind.inter_stdOpenTri (ck : CevianKind) :
    ck.toSegment ∩ stdOpenTri = ck.toLine.carrier ∩ stdOpenTri := by
  cases ck with
  | fromA α hα =>
    ext ⟨x, y⟩
    simp only [toSegment, toLine, AffineLine2.carrier, AffineLine2.eval, stdOpenTri,
      mem_inter_iff, mem_ofPred_eq, segment_eq_image, mem_image, mem_Icc, stdA]
    constructor
    · rintro ⟨⟨t, _, ht⟩, hx, hy, hxy⟩
      refine ⟨?_, hx, hy, hxy⟩
      have hxt : t * (1 / (1 + α)) = x := by simpa using congrArg Prod.fst ht
      have hyt : t * (α / (1 + α)) = y := by simpa using congrArg Prod.snd ht
      rw [← hxt, ← hyt]
      field_simp [(by positivity : 1 + α ≠ 0)]; ring
    · rintro ⟨heq, hx, hy, hxy⟩
      refine ⟨⟨x + y, ⟨by linarith, by linarith⟩, ?_⟩, hx, hy, hxy⟩
      have hyx : y = α * x := by linarith
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
        mul_zero, zero_add] <;> rw [hyx] <;> field_simp [(by positivity : 1 + α ≠ 0)]
  | fromB β hβ =>
    ext ⟨x, y⟩
    simp only [toSegment, toLine, AffineLine2.carrier, AffineLine2.eval, stdOpenTri,
      mem_inter_iff, mem_ofPred_eq, segment_eq_image, mem_image, mem_Icc, stdB]
    constructor
    · rintro ⟨⟨t, _, ht⟩, hx, hy, hxy⟩
      refine ⟨?_, hx, hy, hxy⟩
      have hxt : 1 - t = x := by simpa using congrArg Prod.fst ht
      have hyt : t * (1 / (1 + β)) = y := by simpa using congrArg Prod.snd ht
      rw [← hxt, ← hyt]
      field_simp [(by positivity : 1 + β ≠ 0)]; ring
    · rintro ⟨heq, hx, hy, hxy⟩
      refine ⟨⟨1 - x, ⟨by linarith, by linarith⟩, ?_⟩, hx, hy, hxy⟩
      have h1 : (1 + β) * y = 1 - x := by linarith
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
        mul_one, mul_zero, add_zero, zero_add]
      · ring
      · rw [← h1]; field_simp [(by positivity : 1 + β ≠ 0)]
  | fromC γ hγ =>
    ext ⟨x, y⟩
    simp only [toSegment, toLine, AffineLine2.carrier, AffineLine2.eval, stdOpenTri,
      mem_inter_iff, mem_ofPred_eq, segment_eq_image, mem_image, mem_Icc, stdC]
    constructor
    · rintro ⟨⟨t, _, ht⟩, hx, hy, hxy⟩
      refine ⟨?_, hx, hy, hxy⟩
      have hxt : t * (γ / (1 + γ)) = x := by simpa using congrArg Prod.fst ht
      have hyt : 1 - t = y := by simpa using congrArg Prod.snd ht
      rw [← hxt, ← hyt]
      field_simp [(by positivity : 1 + γ ≠ 0)]; ring
    · rintro ⟨heq, hx, hy, hxy⟩
      refine ⟨⟨1 - y, ⟨by linarith, by linarith⟩, ?_⟩, hx, hy, hxy⟩
      have h1 : (1 + γ) * x = γ * (1 - y) := by linarith
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
        mul_one, mul_zero, add_zero, zero_add]
      · field_simp [(by positivity : 1 + γ ≠ 0)]; linarith
      · ring

private lemma CevianKind.mem_toSegment_iff_mem_toLine (ck : CevianKind) {p : ℝ × ℝ}
    (hp : p ∈ stdOpenTri) : p ∈ ck.toSegment ↔ p ∈ ck.toLine.carrier := by
  have := Set.ext_iff.mp ck.inter_stdOpenTri p
  simpa [hp] using this

private lemma CevianKind.meet_stdOpenTri (ck : CevianKind) :
    (ck.toLine.carrier ∩ stdOpenTri).Nonempty := by
  cases ck with
  | fromA α hα =>
    refine ⟨(1 / (2 * (1 + α)), α / (2 * (1 + α))), ?_, ?_⟩
    · simp only [toLine, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq]
      field_simp [(by positivity : 1 + α ≠ 0)]; ring
    · simp only [stdOpenTri, mem_ofPred_eq]
      refine ⟨by positivity, by positivity, ?_⟩
      have : 1 / (2 * (1 + α)) + α / (2 * (1 + α)) = 1 / 2 := by
        field_simp [(by positivity : 1 + α ≠ 0)]
      linarith
  | fromB β hβ =>
    refine ⟨(1 / 2, 1 / (2 * (1 + β))), ?_, ?_⟩
    · simp only [toLine, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq]
      field_simp [(by positivity : 1 + β ≠ 0)]; ring
    · simp only [stdOpenTri, mem_ofPred_eq]
      refine ⟨by norm_num, by positivity, ?_⟩
      have h1 : 1 / (2 * (1 + β)) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
  | fromC γ hγ =>
    refine ⟨(γ / (2 * (1 + γ)), 1 / 2), ?_, ?_⟩
    · simp only [toLine, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq]
      field_simp [(by positivity : 1 + γ ≠ 0)]; ring
    · simp only [stdOpenTri, mem_ofPred_eq]
      refine ⟨by positivity, by norm_num, ?_⟩
      have h1 : γ / (2 * (1 + γ)) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith

private lemma exists_cevianKind_of_isCevian_std {c : Set (ℝ × ℝ)}
    (hc : (∃ P ∈ openSegment ℝ stdB stdC, c = segment ℝ stdA P) ∨
          (∃ P ∈ openSegment ℝ stdC stdA, c = segment ℝ stdB P) ∨
          (∃ P ∈ openSegment ℝ stdA stdB, c = segment ℝ stdC P)) :
    ∃ ck : CevianKind, c = ck.toSegment := by
  rcases hc with ⟨P, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩ |
    ⟨P, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩ | ⟨P, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
  · refine ⟨.fromA (b / a) (div_pos hb ha), ?_⟩
    have h1 : 1 + b / a = 1 / a := by field_simp [ha.ne']; linarith
    congr 1
    ext
    · simp [stdB, stdC, h1]
    · simp [stdB, stdC, h1]
      field_simp [ha.ne']
  · refine ⟨.fromB (b / a) (div_pos hb ha), ?_⟩
    have h1 : 1 + b / a = 1 / a := by field_simp [ha.ne']; linarith
    congr 1
    ext <;> simp [stdC, stdA, h1]
  · refine ⟨.fromC (b / a) (div_pos hb ha), ?_⟩
    have h1 : 1 + b / a = 1 / a := by field_simp [ha.ne']; linarith
    congr 1
    ext <;> simp [stdA, stdB, h1]
    field_simp [ha.ne']

private def CevianKind.vertex : CevianKind → Fin 3
  | .fromA _ _ => 0
  | .fromB _ _ => 1
  | .fromC _ _ => 2

private lemma CevianKind.eq_of_carrier_eq {ck₁ ck₂ : CevianKind}
    (h : ck₁.toLine.carrier = ck₂.toLine.carrier) : ck₁ = ck₂ := by
  cases ck₁ with
  | fromA α₁ hα₁ =>
    cases ck₂ with
    | fromA α₂ hα₂ =>
      have h1 : (1, α₁) ∈ (CevianKind.fromA α₁ hα₁).toLine.carrier := by
        simp [toLine, AffineLine2.carrier, AffineLine2.eval]
      rw [h] at h1
      simp only [toLine, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq] at h1
      congr 1; linarith
    | fromB β hβ =>
      have h0 : (0, 0) ∈ (CevianKind.fromA α₁ hα₁).toLine.carrier := by
        simp [toLine, AffineLine2.carrier, AffineLine2.eval]
      rw [h] at h0
      simp [toLine, AffineLine2.carrier, AffineLine2.eval] at h0
    | fromC γ hγ =>
      have h0 : (0, 0) ∈ (CevianKind.fromA α₁ hα₁).toLine.carrier := by
        simp [toLine, AffineLine2.carrier, AffineLine2.eval]
      rw [h] at h0
      simp only [toLine, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq] at h0
      linarith
  | fromB β₁ hβ₁ =>
    cases ck₂ with
    | fromA α hα =>
      have h0 : (0, 0) ∈ (CevianKind.fromA α hα).toLine.carrier := by
        simp [toLine, AffineLine2.carrier, AffineLine2.eval]
      rw [← h] at h0
      simp [toLine, AffineLine2.carrier, AffineLine2.eval] at h0
    | fromB β₂ hβ₂ =>
      have h1 : (0, 1 / (1 + β₁)) ∈ (CevianKind.fromB β₁ hβ₁).toLine.carrier := by
        simp only [toLine, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq]
        field_simp [(by positivity : 1 + β₁ ≠ 0)]; ring
      rw [h] at h1
      simp only [toLine, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq] at h1
      have : (1 + β₂) / (1 + β₁) = 1 := by
        have h1' : (1 + β₂) * (1 / (1 + β₁)) = 1 := by linarith
        rwa [mul_one_div] at h1'
      rw [div_eq_one_iff_eq (by positivity)] at this
      congr 1; linarith
    | fromC γ hγ =>
      have h1 : (1, 0) ∈ (CevianKind.fromB β₁ hβ₁).toLine.carrier := by
        simp [toLine, AffineLine2.carrier, AffineLine2.eval]
      rw [h] at h1
      simp [toLine, AffineLine2.carrier, AffineLine2.eval] at h1
  | fromC γ₁ hγ₁ =>
    cases ck₂ with
    | fromA α hα =>
      have h0 : (0, 0) ∈ (CevianKind.fromA α hα).toLine.carrier := by
        simp [toLine, AffineLine2.carrier, AffineLine2.eval]
      rw [← h] at h0
      simp only [toLine, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq] at h0
      linarith
    | fromB β hβ =>
      have h1 : (1, 0) ∈ (CevianKind.fromB β hβ).toLine.carrier := by
        simp [toLine, AffineLine2.carrier, AffineLine2.eval]
      rw [← h] at h1
      simp [toLine, AffineLine2.carrier, AffineLine2.eval] at h1
    | fromC γ₂ hγ₂ =>
      have h1 : (γ₁ / (1 + γ₁), 0) ∈ (CevianKind.fromC γ₁ hγ₁).toLine.carrier := by
        simp only [toLine, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq]
        field_simp [(by positivity : 1 + γ₁ ≠ 0)]; ring
      rw [h] at h1
      simp only [toLine, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq] at h1
      have h2 : (1 + γ₂) * γ₁ = γ₂ * (1 + γ₁) := by
        have hpos : 1 + γ₁ ≠ 0 := by positivity
        field_simp [hpos] at h1
        linarith
      congr 1; linarith

/-- Two distinct cevians from the same vertex do not intersect in `stdOpenTri`. -/
private lemma CevianKind.disjoint_same_vertex {ck₁ ck₂ : CevianKind}
    (hne : ck₁ ≠ ck₂) (hv : ck₁.vertex = ck₂.vertex) :
    ∀ p ∈ stdOpenTri, ¬ (p ∈ ck₁.toLine.carrier ∧ p ∈ ck₂.toLine.carrier) := by
  rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩ ⟨h1, h2⟩
  cases ck₁ with
  | fromA α₁ hα₁ =>
    cases ck₂ with
    | fromA α₂ hα₂ =>
      simp only [toLine, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq] at h1 h2
      have hα : α₁ = α₂ := mul_right_cancel₀ (show x ≠ 0 from hx.ne') (by linarith)
      subst hα; exact hne rfl
    | fromB _ _ => simp [vertex] at hv
    | fromC _ _ => simp [vertex] at hv
  | fromB β₁ hβ₁ =>
    cases ck₂ with
    | fromA _ _ => simp [vertex] at hv
    | fromB β₂ hβ₂ =>
      simp only [toLine, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq] at h1 h2
      have hβ : 1 + β₁ = 1 + β₂ := mul_right_cancel₀ (show y ≠ 0 from hy.ne') (by linarith)
      have hβ' : β₁ = β₂ := by linarith
      subst hβ'; exact hne rfl
    | fromC _ _ => simp [vertex] at hv
  | fromC γ₁ hγ₁ =>
    cases ck₂ with
    | fromA _ _ => simp [vertex] at hv
    | fromB _ _ => simp [vertex] at hv
    | fromC γ₂ hγ₂ =>
      simp only [toLine, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq] at h1 h2
      have hpos : 1 - x - y ≠ 0 := by linarith
      have hγ : γ₁ = γ₂ := mul_right_cancel₀ hpos (by linarith)
      subst hγ; exact hne rfl

/-- Two cevians from different vertices intersect at a unique point in `stdOpenTri`. -/
private lemma CevianKind.exists_unique_inter_diff_vertex {ck₁ ck₂ : CevianKind}
    (hv : ck₁.vertex ≠ ck₂.vertex) :
    ∃! p, p ∈ stdOpenTri ∧ p ∈ ck₁.toLine.carrier ∧ p ∈ ck₂.toLine.carrier := by
  have huniq : ∀ p q, p ∈ ck₁.toLine.carrier ∧ p ∈ ck₂.toLine.carrier →
      q ∈ ck₁.toLine.carrier ∧ q ∈ ck₂.toLine.carrier → p = q := by
    intro p q hp hq
    have hne : ck₁.toLine.carrier ≠ ck₂.toLine.carrier := fun h =>
      hv (congrArg CevianKind.vertex (CevianKind.eq_of_carrier_eq h))
    exact AffineLine2.inter_subsingleton hne hp hq
  suffices ∃ p, p ∈ stdOpenTri ∧ p ∈ ck₁.toLine.carrier ∧ p ∈ ck₂.toLine.carrier by
    obtain ⟨p, hp⟩ := this
    exact ⟨p, hp, fun q hq => huniq q p hq.2 hp.2⟩
  cases ck₁ with
  | fromA α hα =>
    cases ck₂ with
    | fromA _ _ => exact absurd rfl hv
    | fromB β hβ =>
      let D := 1 + α * (1 + β)
      have hD : 0 < D := by positivity
      refine ⟨(1 / D, α / D), ?_, ?_, ?_⟩
      · simp only [stdOpenTri, mem_ofPred_eq]
        refine ⟨by positivity, by positivity, ?_⟩
        rw [← add_div, div_lt_one hD]; dsimp [D]; nlinarith
      · simp only [toLine, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq]
        field_simp [hD.ne']; ring
      · simp only [toLine, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq]
        field_simp [hD.ne']; dsimp [D]; ring
    | fromC γ hγ =>
      let D := 1 + γ + α * γ
      have hD : 0 < D := by positivity
      refine ⟨(γ / D, α * γ / D), ?_, ?_, ?_⟩
      · simp only [stdOpenTri, mem_ofPred_eq]
        refine ⟨by positivity, by positivity, ?_⟩
        rw [← add_div, div_lt_one hD]; dsimp [D]; linarith
      · simp only [toLine, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq]
        field_simp [hD.ne']; ring
      · simp only [toLine, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq]
        field_simp [hD.ne']; dsimp [D]; ring
  | fromB β hβ =>
    cases ck₂ with
    | fromA α hα =>
      let D := 1 + α * (1 + β)
      have hD : 0 < D := by positivity
      refine ⟨(1 / D, α / D), ?_, ?_, ?_⟩
      · simp only [stdOpenTri, mem_ofPred_eq]
        refine ⟨by positivity, by positivity, ?_⟩
        rw [← add_div, div_lt_one hD]; dsimp [D]; nlinarith
      · simp only [toLine, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq]
        field_simp [hD.ne']; dsimp [D]; ring
      · simp only [toLine, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq]
        field_simp [hD.ne']; ring
    | fromB _ _ => exact absurd rfl hv
    | fromC γ hγ =>
      let D := 1 + β + β * γ
      have hD : 0 < D := by positivity
      refine ⟨(γ * β / D, 1 / D), ?_, ?_, ?_⟩
      · simp only [stdOpenTri, mem_ofPred_eq]
        refine ⟨by positivity, by positivity, ?_⟩
        rw [← add_div, div_lt_one hD]; dsimp [D]; linarith
      · simp only [toLine, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq]
        field_simp [hD.ne']; dsimp [D]; ring
      · simp only [toLine, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq]
        field_simp [hD.ne']; dsimp [D]; ring
  | fromC γ hγ =>
    cases ck₂ with
    | fromA α hα =>
      let D := 1 + γ + α * γ
      have hD : 0 < D := by positivity
      refine ⟨(γ / D, α * γ / D), ?_, ?_, ?_⟩
      · simp only [stdOpenTri, mem_ofPred_eq]
        refine ⟨by positivity, by positivity, ?_⟩
        rw [← add_div, div_lt_one hD]; dsimp [D]; linarith
      · simp only [toLine, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq]
        field_simp [hD.ne']; dsimp [D]; ring
      · simp only [toLine, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq]
        field_simp [hD.ne']; ring
    | fromB β hβ =>
      let D := 1 + β + β * γ
      have hD : 0 < D := by positivity
      refine ⟨(γ * β / D, 1 / D), ?_, ?_, ?_⟩
      · simp only [stdOpenTri, mem_ofPred_eq]
        refine ⟨by positivity, by positivity, ?_⟩
        rw [← add_div, div_lt_one hD]; dsimp [D]; linarith
      · simp only [toLine, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq]
        field_simp [hD.ne']; dsimp [D]; ring
      · simp only [toLine, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq]
        field_simp [hD.ne']; dsimp [D]; ring
    | fromC _ _ => exact absurd rfl hv

/-- Arithmetic identity: `⌈((n + 1) * (n + 2) : ℚ) / 3⌉₊ = 1 + n + n ^ 2 / 3`. -/
private lemma natCeil_cevian_formula (n : ℕ) :
    ⌈((n + 1) * (n + 2) : ℚ) / 3⌉₊ = 1 + n + n ^ 2 / 3 := by
  rw [Nat.ceil_eq_iff (by omega)]
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h | h | h
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
    have hdiv : (3 * k) ^ 2 / 3 = 3 * k ^ 2 := by
      rw [show (3 * k) ^ 2 = 3 * (3 * k ^ 2) by ring, Nat.mul_div_right _ (by norm_num)]
    rw [hdiv]
    have hsub : ((1 + 3 * k + 3 * k ^ 2 - 1 : ℕ) : ℚ) = 3 * (k : ℚ) + 3 * (k : ℚ) ^ 2 := by
      rw [show 1 + 3 * k + 3 * k ^ 2 - 1 = 3 * k + 3 * k ^ 2 by omega]; push_cast; ring
    rw [hsub]; push_cast; constructor <;> linarith
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
    have hdiv : (3 * k + 1) ^ 2 / 3 = 3 * k ^ 2 + 2 * k := by
      have : (3 * k + 1) ^ 2 = 1 + 3 * (3 * k ^ 2 + 2 * k) := by ring
      rw [this, Nat.add_mul_div_left _ _ (by norm_num)]; omega
    rw [hdiv]
    have hsub : ((1 + (3 * k + 1) + (3 * k ^ 2 + 2 * k) - 1 : ℕ) : ℚ) =
        1 + 5 * (k : ℚ) + 3 * (k : ℚ) ^ 2 := by
      rw [show 1 + (3 * k + 1) + (3 * k ^ 2 + 2 * k) - 1 = 1 + 5 * k + 3 * k ^ 2 by omega]
      push_cast; ring
    rw [hsub]; push_cast; constructor <;> linarith
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
    have hdiv : (3 * k + 2) ^ 2 / 3 = 3 * k ^ 2 + 4 * k + 1 := by
      have : (3 * k + 2) ^ 2 = 1 + 3 * (3 * k ^ 2 + 4 * k + 1) := by ring
      rw [this, Nat.add_mul_div_left _ _ (by norm_num)]; omega
    rw [hdiv]
    have hsub : ((1 + (3 * k + 2) + (3 * k ^ 2 + 4 * k + 1) - 1 : ℕ) : ℚ) =
        3 + 7 * (k : ℚ) + 3 * (k : ℚ) ^ 2 := by
      rw [show 1 + (3 * k + 2) + (3 * k ^ 2 + 4 * k + 1) - 1 = 3 + 7 * k + 3 * k ^ 2 by omega]
      push_cast; ring
    rw [hsub]; push_cast; constructor <;> linarith

/-- For `a + b + c = m`, `a * b + b * c + c * a ≤ m ^ 2 / 3`. -/
private lemma pair_sum_le_sq_div_three (a b c : ℕ) :
    a * b + b * c + c * a ≤ (a + b + c) ^ 2 / 3 := by
  have hZ : 3 * ((a : ℤ) * b + b * c + c * a) ≤ ((a : ℤ) + b + c) ^ 2 := by
    have : 2 * (((a : ℤ) + b + c) ^ 2 - 3 * (a * b + b * c + c * a)) =
        (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 := by ring
    nlinarith [sq_nonneg ((a : ℤ) - b), sq_nonneg ((b : ℤ) - c), sq_nonneg ((c : ℤ) - a)]
  have hN : 3 * (a * b + b * c + c * a) ≤ (a + b + c) ^ 2 := by exact_mod_cast hZ
  omega

private lemma list_filter_length_eq_fin_card (cks : List CevianKind) (v : Fin 3) :
    (cks.filter fun ck => ck.vertex == v).length =
      (Finset.univ.filter fun i : Fin cks.length => (cks[i]).vertex = v).card := by
  induction cks with
  | nil => simp
  | cons x xs ih =>
    rw [List.filter_cons]
    have hsum : (Finset.univ.filter fun i : Fin (x :: xs).length =>
        ((x :: xs)[i]).vertex = v).card =
        (if x.vertex = v then 1 else 0) +
        (Finset.univ.filter fun i : Fin xs.length => (xs[i]).vertex = v).card := by
      simp only [Finset.card_filter, List.length_cons, Fin.sum_univ_succ]; rfl
    rw [hsum, ← ih]
    by_cases hv : x.vertex = v <;> simp [hv, Nat.add_comm]

/-- Exact region count and intersection count for a deduplicated list of cevians on `stdTri`. -/
private lemma cevian_std_region_and_inter_formula (cks : List CevianKind) (hnd : cks.Nodup) :
    let _ls := cks.map CevianKind.toLine
    let I : Set (ℝ × ℝ) :=
      {X | X ∈ stdOpenTri ∧ ∃ i j : Fin cks.length, i ≠ j ∧
        X ∈ (cks[i]).toSegment ∧ X ∈ (cks[j]).toSegment}
    let a := (cks.filter (fun ck => ck.vertex == 0)).length
    let b := (cks.filter (fun ck => ck.vertex == 1)).length
    let c := (cks.filter (fun ck => ck.vertex == 2)).length
    ∃ q₃ : ℕ,
      a + b + c = cks.length ∧
      Nat.card (ConnectedComponents ↥(stdOpenTri \ ⋃ ck ∈ cks, ck.toSegment)) + q₃ =
        1 + cks.length + (a * b + b * c + c * a) ∧
      I.ncard + 2 * q₃ = a * b + b * c + c * a := by
  intro ls I a b c
  have hlen : ls.length = cks.length := List.length_map _
  have hpair : ls.Pairwise (fun L₁ L₂ => L₁.carrier ≠ L₂.carrier) := by
    rw [List.pairwise_map]
    exact hnd.imp fun h => fun heq => h (CevianKind.eq_of_carrier_eq heq)
  have hmeet : ∀ L ∈ ls, (L.carrier ∩ stdOpenTri).Nonempty := by
    intro L hL
    obtain ⟨ck, _, rfl⟩ := List.mem_map.mp hL
    exact ck.meet_stdOpenTri
  have hdiff_eq : stdOpenTri \ ⋃ ck ∈ cks, ck.toSegment =
      stdOpenTri \ ⋃ L ∈ ls, L.carrier := by
    ext p
    simp only [mem_sdiff, mem_iUnion, ls, List.mem_map]
    refine and_congr_right fun hp => not_congr ?_
    constructor
    · rintro ⟨ck, hck, hpck⟩
      have h1 : p ∈ ck.toLine.carrier :=
        ((ck.inter_stdOpenTri ▸ ⟨hpck, hp⟩) : p ∈ ck.toLine.carrier ∩ stdOpenTri).1
      exact ⟨ck.toLine, ⟨ck, hck, rfl⟩, h1⟩
    · rintro ⟨_, ⟨ck, hck, rfl⟩, hpL⟩
      have h1 : p ∈ ck.toSegment :=
        ((ck.inter_stdOpenTri.symm ▸ ⟨hpL, hp⟩) : p ∈ ck.toSegment ∩ stdOpenTri).1
      exact ⟨ck, hck, h1⟩
  rw [hdiff_eq, natCard_connectedComponents_convex_sdiff_lines stdOpenTri
    isOpen_stdOpenTri convex_stdOpenTri nonempty_stdOpenTri ls hpair hmeet]
  obtain ⟨hI_fin, hsum_eq⟩ := sum_seq_inter_eq_sum_deg_sub_one stdOpenTri ls hpair
  classical
  let F : Finset (ℝ × ℝ) := hI_fin.toFinset
  have hF_raw : (F : Set (ℝ × ℝ)) =
      {X | X ∈ stdOpenTri ∧ ∃ i j : Fin ls.length, i ≠ j ∧
        X ∈ (ls[i]).carrier ∧ X ∈ (ls[j]).carrier} := hI_fin.coe_toFinset
  have hsum_F := hsum_eq F hF_raw
  have hls_get : ∀ i : Fin ls.length, ls[i] = (cks[i.1]'(hlen ▸ i.isLt)).toLine := fun i =>
    List.getElem_map (f := CevianKind.toLine) (l := cks) (i := i.1) (h := i.isLt)
  have hF_eq : (F : Set (ℝ × ℝ)) = I := by
    rw [hF_raw]
    ext X
    simp only [I, mem_ofPred_eq]
    constructor
    · rintro ⟨hU, i, j, hij, hi, hj⟩
      refine ⟨hU, ⟨i.1, hlen ▸ i.isLt⟩, ⟨j.1, hlen ▸ j.isLt⟩,
        fun h => hij (Fin.ext (congrArg (fun x : Fin cks.length => x.1) h)), ?_, ?_⟩
      · exact (CevianKind.mem_toSegment_iff_mem_toLine _ hU).mpr (hls_get i ▸ hi)
      · exact (CevianKind.mem_toSegment_iff_mem_toLine _ hU).mpr (hls_get j ▸ hj)
    · rintro ⟨hU, i, j, hij, hi, hj⟩
      let i' : Fin ls.length := ⟨i.1, hlen.symm ▸ i.isLt⟩
      let j' : Fin ls.length := ⟨j.1, hlen.symm ▸ j.isLt⟩
      refine ⟨hU, i', j',
        fun h => hij (Fin.ext (congrArg (fun x : Fin ls.length => x.1) h)), ?_, ?_⟩
      · rw [hls_get i']; exact (CevianKind.mem_toSegment_iff_mem_toLine _ hU).mp hi
      · rw [hls_get j']; exact (CevianKind.mem_toSegment_iff_mem_toLine _ hU).mp hj
  let deg : (ℝ × ℝ) → ℕ := fun X =>
    (Finset.univ.filter fun i : Fin ls.length => X ∈ (ls[i]).carrier).card
  have hdeg_ncard : ∀ X : ℝ × ℝ,
      ({i : Fin ls.length | X ∈ (ls[i]).carrier} : Set (Fin ls.length)).ncard = deg X := by
    intro X
    rw [show ({i : Fin ls.length | X ∈ (ls[i]).carrier} : Set (Fin ls.length)) =
        ((Finset.univ.filter fun i : Fin ls.length => X ∈ (ls[i]).carrier) : Set (Fin ls.length)) by
      ext i; simp, Set.ncard_coe_finset]
  simp_rw [hdeg_ncard] at hsum_F
  -- Every `X ∈ F` has `deg X = 2` or `deg X = 3`.
  have hdeg_bounds : ∀ X ∈ F, deg X = 2 ∨ deg X = 3 := by
    intro X hXF
    have hXI : X ∈ I := hF_eq ▸ Finset.mem_coe.mpr hXF
    obtain ⟨hXU, i, j, hij, hi, hj⟩ := hXI
    let A := Finset.univ.filter fun m : Fin ls.length => X ∈ (ls[m]).carrier
    have hge2 : 2 ≤ A.card := by
      let i' : Fin ls.length := ⟨i.1, hlen.symm ▸ i.isLt⟩
      let j' : Fin ls.length := ⟨j.1, hlen.symm ▸ j.isLt⟩
      have hiA : i' ∈ A := by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hls_get i']; exact (CevianKind.mem_toSegment_iff_mem_toLine _ hXU).mp hi
      have hjA : j' ∈ A := by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hls_get j']; exact (CevianKind.mem_toSegment_iff_mem_toLine _ hXU).mp hj
      have hne : i' ≠ j' := fun h => hij (Fin.ext (congrArg (fun x : Fin ls.length => x.1) h))
      exact Finset.one_lt_card.mpr ⟨i', hiA, j', hjA, hne⟩
    have hle3 : A.card ≤ 3 := by
      -- Map `m ∈ A` injectively into `Fin 3` via `vertex`.
      let v : Fin ls.length → Fin 3 := fun m => (cks[m.1]'(hlen ▸ m.isLt)).vertex
      have hv_inj : Set.InjOn v (A : Set (Fin ls.length)) := by
        intro m₁ hm₁ m₂ hm₂ hveq
        by_contra hne
        have hck_ne : cks[m₁.1]'(hlen ▸ m₁.isLt) ≠ cks[m₂.1]'(hlen ▸ m₂.isLt) := by
          intro heq
          have hidx := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨m₁.1, hlen ▸ m₁.isLt⟩)
            (a₂ := ⟨m₂.1, hlen ▸ m₂.isLt⟩) heq
          exact hne (Fin.ext (congrArg (fun x : Fin cks.length => x.1) hidx))
        simp only [Finset.mem_coe, A, Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
        exact CevianKind.disjoint_same_vertex hck_ne hveq X hXU
          ⟨hls_get m₁ ▸ hm₁, hls_get m₂ ▸ hm₂⟩
      calc A.card = (A.image v).card := (Finset.card_image_of_injOn hv_inj).symm
        _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = 3 := by simp
    change A.card = 2 ∨ A.card = 3
    omega
  -- Count pairs `{i, j}` with `i < j` and `cks[i].vertex ≠ cks[j].vertex`.
  let pairs := Finset.univ.filter fun p : Fin ls.length × Fin ls.length =>
    p.1 < p.2 ∧ (cks[p.1.1]'(hlen ▸ p.1.isLt)).vertex ≠ (cks[p.2.1]'(hlen ▸ p.2.isLt)).vertex
  have hpairs_eq_sum : pairs.card = ∑ X ∈ F, (deg X).choose 2 := by
    -- Partition `pairs` by their unique intersection point `X ∈ F`.
    have hmap : ∀ p ∈ pairs,
        ∃! X, X ∈ stdOpenTri ∧ X ∈ (ls[p.1]).carrier ∧ X ∈ (ls[p.2]).carrier := by
      intro p hp
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [hls_get p.1, hls_get p.2]
      exact CevianKind.exists_unique_inter_diff_vertex hp.2
    classical
    let toPt : Fin ls.length × Fin ls.length → ℝ × ℝ := fun p =>
      if h : p ∈ pairs then (hmap p h).choose else (0, 0)
    have hmaps : ∀ p ∈ pairs, toPt p ∈ F := by
      intro p hp
      have hspec := (hmap p hp).choose_spec.1
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2.1
      have hX_in_I : toPt p ∈ I := by
        simp only [toPt, dite_eq_left hp, I, mem_ofPred_eq]
        refine ⟨hspec.1, ⟨p.1.1, hlen ▸ p.1.isLt⟩, ⟨p.2.1, hlen ▸ p.2.isLt⟩,
          fun h => ne_of_lt hlt (Fin.ext (congrArg (fun x : Fin cks.length => x.1) h)), ?_, ?_⟩
        · exact (CevianKind.mem_toSegment_iff_mem_toLine _ hspec.1).mpr (hls_get p.1 ▸ hspec.2.1)
        · exact (CevianKind.mem_toSegment_iff_mem_toLine _ hspec.1).mpr (hls_get p.2 ▸ hspec.2.2)
      exact Finset.mem_coe.mp (hF_eq.symm ▸ hX_in_I)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun X hXF => ?_
    let A := Finset.univ.filter fun i : Fin ls.length => X ∈ (ls[i]).carrier
    have hXU : X ∈ stdOpenTri := (hF_eq ▸ Finset.mem_coe.mpr hXF).1
    have hfiber : pairs.filter (fun p => toPt p = X) =
        (A.offDiag.filter fun p => p.1 < p.2) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, A, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hp, hto⟩
        have hspec := (hmap (i, j) hp).choose_spec.1
        have hpt : (hmap (i, j) hp).choose = X := by simpa [toPt, dite_eq_left hp] using hto
        rw [hpt] at hspec
        have hlt : i < j := (Finset.mem_filter.mp hp).2.1
        exact ⟨⟨hspec.2.1, hspec.2.2, ne_of_lt hlt⟩, hlt⟩
      · rintro ⟨⟨hi, hj, hij⟩, hlt⟩
        have hvne : (cks[i.1]'(hlen ▸ i.isLt)).vertex ≠ (cks[j.1]'(hlen ▸ j.isLt)).vertex := by
          intro hveq
          have hck_ne : cks[i.1]'(hlen ▸ i.isLt) ≠ cks[j.1]'(hlen ▸ j.isLt) := by
            intro heq
            have hidx := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i.1, hlen ▸ i.isLt⟩)
              (a₂ := ⟨j.1, hlen ▸ j.isLt⟩) heq
            exact hij (Fin.ext (congrArg (fun x : Fin cks.length => x.1) hidx))
          exact CevianKind.disjoint_same_vertex hck_ne hveq X hXU
            ⟨hls_get i ▸ hi, hls_get j ▸ hj⟩
        have hp : (i, j) ∈ pairs := by simp [pairs, hlt, hvne]
        refine ⟨hp, ?_⟩
        simp only [toPt, dite_eq_left hp]
        exact ((hmap (i, j) hp).choose_spec.2 X ⟨hXU, hi, hj⟩).symm
    rw [hfiber]
    -- `(A.offDiag.filter (fun p => p.1 < p.2)).card = A.card.choose 2`.
    have hchoose : (A.offDiag.filter fun p => p.1 < p.2).card = A.card.choose 2 := by
      have h1 : (A.offDiag.filter fun p => p.1 < p.2).card +
          (A.offDiag.filter fun p => p.2 < p.1).card = A.offDiag.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext ⟨i, j⟩
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h
            rcases lt_or_gt_of_ne h.2.2 with hlt | hgt
            · exact Or.inl ⟨h, hlt⟩
            · exact Or.inr ⟨h, hgt⟩
        · rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_filter] at hp1 hp2
          exact lt_asymm hp1.2 hp2.2
      have h2 : (A.offDiag.filter fun p => p.2 < p.1).card =
          (A.offDiag.filter fun p => p.1 < p.2).card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro ⟨i, j⟩ hp
          simp only [Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
          exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
        · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.2 h.1
        · intro ⟨i, j⟩ hp
          refine ⟨(j, i), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
          exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
      rw [h2, Finset.offDiag_card] at h1
      have hch : 2 * A.card.choose 2 = A.card * A.card - A.card := by
        rw [Nat.choose_two_right]
        have : A.card * (A.card - 1) = A.card * A.card - A.card := by
          cases A.card with
          | zero => simp
          | succ m =>
            change (m + 1) * m = (m + 1) * (m + 1) - (m + 1)
            rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
        rw [← this, Nat.mul_div_cancel' (Nat.even_mul_pred_self A.card).two_dvd]
      omega
    exact hchoose
  -- Also `pairs.card = a * b + b * c + c * a` and `a + b + c = cks.length`.
  let s0 := Finset.univ.filter fun i : Fin ls.length => (cks[i.1]'(hlen ▸ i.isLt)).vertex = 0
  let s1 := Finset.univ.filter fun i : Fin ls.length => (cks[i.1]'(hlen ▸ i.isLt)).vertex = 1
  let s2 := Finset.univ.filter fun i : Fin ls.length => (cks[i.1]'(hlen ▸ i.isLt)).vertex = 2
  have hs_card : ∀ (v : Fin 3),
      (Finset.univ.filter fun i : Fin ls.length => (cks[i.1]'(hlen ▸ i.isLt)).vertex = v).card =
      (cks.filter fun ck => ck.vertex == v).length := by
    intro v
    rw [list_filter_length_eq_fin_card cks v]
    refine Finset.card_bij (fun i _ => (⟨i.1, hlen ▸ i.isLt⟩ : Fin cks.length)) ?_ ?_ ?_
    · intro i hi; simpa using hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext (congrArg (fun x : Fin cks.length => x.1) h)
    · intro i hi; exact ⟨⟨i.1, hlen.symm ▸ i.isLt⟩, by simpa using hi, rfl⟩
  have ha_eq : s0.card = a := hs_card 0
  have hb_eq : s1.card = b := hs_card 1
  have hc_eq : s2.card = c := hs_card 2
  have habc_sum : a + b + c = cks.length := by
    rw [← ha_eq, ← hb_eq, ← hc_eq]
    have hdisj01 : Disjoint s0 s1 := by
      rw [Finset.disjoint_left]; intro i h0 h1
      simp only [s0, s1, Finset.mem_filter] at h0 h1
      exact absurd (h0.2.symm.trans h1.2) (by decide)
    have hdisj012 : Disjoint (s0 ∪ s1) s2 := by
      rw [Finset.disjoint_left]; intro i h01 h2
      simp only [s0, s1, s2, Finset.mem_union, Finset.mem_filter] at h01 h2
      rcases h01 with h0 | h1
      · exact absurd (h0.2.symm.trans h2.2) (by decide)
      · exact absurd (h1.2.symm.trans h2.2) (by decide)
    have hunion : s0 ∪ s1 ∪ s2 = Finset.univ := by
      ext i
      simp only [s0, s1, s2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      generalize (cks[i.1]'(hlen ▸ i.isLt)).vertex = v
      fin_cases v <;> simp
    rw [← Finset.card_union_of_disjoint hdisj01, ← Finset.card_union_of_disjoint hdisj012,
      hunion, Finset.card_univ, Fintype.card_fin, hlen]
  have hpairs_abc : pairs.card = a * b + b * c + c * a := by
    -- `2 * pairs.card = #{(i, j) | v(i) ≠ v(j)} = 2 * (ab + bc + ca)`.
    let allDiff := Finset.univ.filter fun p : Fin ls.length × Fin ls.length =>
      (cks[p.1.1]'(hlen ▸ p.1.isLt)).vertex ≠ (cks[p.2.1]'(hlen ▸ p.2.isLt)).vertex
    have h2 : 2 * pairs.card = allDiff.card := by
      have h1 : pairs.card + (Finset.univ.filter fun p : Fin ls.length × Fin ls.length =>
          p.2 < p.1 ∧ (cks[p.1.1]'(hlen ▸ p.1.isLt)).vertex ≠
            (cks[p.2.1]'(hlen ▸ p.2.isLt)).vertex).card = allDiff.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext ⟨i, j⟩
          simp only [pairs, allDiff, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
          · intro h
            have hne : i ≠ j := fun heq => h (by subst heq; rfl)
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact Or.inl ⟨hlt, h⟩
            · exact Or.inr ⟨hgt, h⟩
        · rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [pairs, Finset.mem_filter] at hp1 hp2
          exact lt_asymm hp1.2.1 hp2.2.1
      have hsym : (Finset.univ.filter fun p : Fin ls.length × Fin ls.length =>
          p.2 < p.1 ∧ (cks[p.1.1]'(hlen ▸ p.1.isLt)).vertex ≠
            (cks[p.2.1]'(hlen ▸ p.2.isLt)).vertex).card = pairs.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro ⟨i, j⟩ hp; simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact ⟨hp.1, hp.2.symm⟩
        · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
        · intro ⟨i, j⟩ hp; refine ⟨(j, i), ?_, rfl⟩
          simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact ⟨hp.1, hp.2.symm⟩
      omega
    have hall : allDiff.card =
        ls.length * ls.length - (s0.card * s0.card + s1.card * s1.card + s2.card * s2.card) := by
      let same := Finset.univ.filter fun p : Fin ls.length × Fin ls.length =>
        (cks[p.1.1]'(hlen ▸ p.1.isLt)).vertex = (cks[p.2.1]'(hlen ▸ p.2.isLt)).vertex
      have htot : allDiff.card + same.card = ls.length * ls.length := by
        rw [← Finset.card_union_of_disjoint]
        · have : allDiff ∪ same = Finset.univ := by
            ext p; simp [allDiff, same, ne_eq, em']
          rw [this, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        · rw [Finset.disjoint_left]; intro p h1 h2
          simp only [allDiff, same, Finset.mem_filter] at h1 h2; exact h1.2 h2.2
      have hsame : same = (s0 ×ˢ s0) ∪ (s1 ×ˢ s1) ∪ (s2 ×ˢ s2) := by
        ext ⟨i, j⟩
        simp only [same, s0, s1, s2, Finset.mem_union, Finset.mem_product, Finset.mem_filter,
          Finset.mem_univ, true_and]
        generalize (cks[i.1]'(hlen ▸ i.isLt)).vertex = vi
        generalize (cks[j.1]'(hlen ▸ j.isLt)).vertex = vj
        fin_cases vi <;> fin_cases vj <;> decide
      have hd1 : Disjoint (s0 ×ˢ s0) (s1 ×ˢ s1) := by
        rw [Finset.disjoint_left]; intro ⟨i, _⟩ h0 h1
        simp only [s0, s1, Finset.mem_product, Finset.mem_filter] at h0 h1
        exact absurd (h0.1.2.symm.trans h1.1.2) (by decide)
      have hd2 : Disjoint ((s0 ×ˢ s0) ∪ (s1 ×ˢ s1)) (s2 ×ˢ s2) := by
        rw [Finset.disjoint_left]; intro ⟨i, _⟩ h01 h2
        simp only [s0, s1, s2, Finset.mem_union, Finset.mem_product, Finset.mem_filter] at h01 h2
        rcases h01 with h0 | h1
        · exact absurd (h0.1.2.symm.trans h2.1.2) (by decide)
        · exact absurd (h1.1.2.symm.trans h2.1.2) (by decide)
      rw [hsame, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        Finset.card_product, Finset.card_product, Finset.card_product] at htot
      omega
    have hall' : allDiff.card =
        (a + b + c) * (a + b + c) - (a * a + b * b + c * c) := by
      rw [hall, ha_eq, hb_eq, hc_eq, hlen, ← habc_sum]
    have hsq : (a + b + c) * (a + b + c) - (a * a + b * b + c * c) =
        2 * (a * b + b * c + c * a) := by
      zify [show a * a + b * b + c * c ≤ (a + b + c) * (a + b + c) by nlinarith]; ring
    omega
  let q₃ := (F.filter fun X => deg X = 3).card
  refine ⟨q₃, habc_sum, ?_, ?_⟩
  · -- `1 + ls.length + ∑ (deg X - 1) + q₃ = 1 + cks.length + (ab + bc + ca)`.
    rw [hsum_F, hlen, ← hpairs_abc, hpairs_eq_sum]
    have hsum_rel : (∑ X ∈ F, (deg X - 1)) + q₃ = ∑ X ∈ F, (deg X).choose 2 := by
      have hq : q₃ = ∑ X ∈ F, if deg X = 3 then 1 else 0 := Finset.card_filter _ _
      rw [hq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun X hXF => ?_
      rcases hdeg_bounds X hXF with h2 | h3
      · simp [h2]
      · simp [h3]
    omega
  · -- `I.ncard + 2 * q₃ = a * b + b * c + c * a`.
    rw [← hF_eq, Set.ncard_coe_finset, ← hpairs_abc, hpairs_eq_sum]
    have hq : 2 * q₃ = ∑ X ∈ F, if deg X = 3 then 2 else 0 := by
      rw [show q₃ = ∑ X ∈ F, if deg X = 3 then 1 else 0 from Finset.card_filter _ _,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun X _ => by split_ifs <;> omega
    rw [hq, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun X hXF => ?_
    rcases hdeg_bounds X hXF with h2 | h3
    · simp [h2]
    · simp [h3]

/-- Transporting `IsCevian`, `ConnectedComponents`, and interior intersection `ncard` from
any affinely independent triangle `A, B, C` to `stdTri` via `stdTriHomeo`. -/
private lemma stdTriHomeo_image_stdTri (A B C : ℝ × ℝ) (hT : AffineIndependent ℝ ![A, B, C]) :
    stdTriHomeo A B C hT '' stdTri = convexHull ℝ {A, B, C} := by
  change (stdTriToTri A B C hT).toAffineMap '' convexHull ℝ {stdA, stdB, stdC} =
    convexHull ℝ {A, B, C}
  rw [AffineMap.image_convexHull]
  congr 1
  ext p
  simp only [mem_image, mem_insert_iff, mem_singleton_iff, AffineEquiv.coe_toAffineMap]
  constructor
  · rintro ⟨q, rfl | rfl | rfl, rfl⟩
    · exact Or.inl (stdTriToTri_stdA A B C hT)
    · exact Or.inr (Or.inl (stdTriToTri_stdB A B C hT))
    · exact Or.inr (Or.inr (stdTriToTri_stdC A B C hT))
  · rintro (hp | hp | hp)
    · rw [hp]; exact ⟨stdA, Or.inl rfl, stdTriToTri_stdA A B C hT⟩
    · rw [hp]; exact ⟨stdB, Or.inr (Or.inl rfl), stdTriToTri_stdB A B C hT⟩
    · rw [hp]; exact ⟨stdC, Or.inr (Or.inr rfl), stdTriToTri_stdC A B C hT⟩

private lemma stdTriHomeo_image_stdOpenTri (A B C : ℝ × ℝ) (hT : AffineIndependent ℝ ![A, B, C]) :
    stdTriHomeo A B C hT '' stdOpenTri = interior (convexHull ℝ {A, B, C}) := by
  rw [← interior_stdTri, (stdTriHomeo A B C hT).image_interior, stdTriHomeo_image_stdTri]

private lemma stdTriHomeo_isCevian_iff (A B C : ℝ × ℝ) (hT : AffineIndependent ℝ ![A, B, C])
    (c : Set (ℝ × ℝ)) :
    ((∃ P ∈ openSegment ℝ stdB stdC, c = segment ℝ stdA P) ∨
     (∃ P ∈ openSegment ℝ stdC stdA, c = segment ℝ stdB P) ∨
     (∃ P ∈ openSegment ℝ stdA stdB, c = segment ℝ stdC P)) ↔
    ((∃ P ∈ openSegment ℝ B C, stdTriHomeo A B C hT '' c = segment ℝ A P) ∨
     (∃ P ∈ openSegment ℝ C A, stdTriHomeo A B C hT '' c = segment ℝ B P) ∨
     (∃ P ∈ openSegment ℝ A B, stdTriHomeo A B C hT '' c = segment ℝ C P)) := by
  let f := stdTriToTri A B C hT
  have hseg : ∀ X Y : ℝ × ℝ, f '' segment ℝ X Y = segment ℝ (f X) (f Y) := fun X Y => by
    rw [segment_eq_image_lineMap, segment_eq_image_lineMap, ← Set.image_comp]
    congr 1; funext t; exact f.toAffineMap.apply_lineMap X Y t
  have hoseg : ∀ X Y : ℝ × ℝ, f '' openSegment ℝ X Y = openSegment ℝ (f X) (f Y) := fun X Y => by
    rw [openSegment_eq_image_lineMap, openSegment_eq_image_lineMap, ← Set.image_comp]
    congr 1; funext t; exact f.toAffineMap.apply_lineMap X Y t
  have hA : f stdA = A := stdTriToTri_stdA A B C hT
  have hB : f stdB = B := stdTriToTri_stdB A B C hT
  have hC : f stdC = C := stdTriToTri_stdC A B C hT
  have hside : ∀ X Y Z : ℝ × ℝ,
      (∃ P ∈ openSegment ℝ Y Z, c = segment ℝ X P) ↔
      (∃ P ∈ openSegment ℝ (f Y) (f Z), f '' c = segment ℝ (f X) P) := by
    intro X Y Z
    constructor
    · rintro ⟨P, hP, rfl⟩
      exact ⟨f P, hoseg Y Z ▸ mem_image_of_mem f hP, hseg X P⟩
    · rintro ⟨Q, hQ, hceq⟩
      rw [← hoseg Y Z] at hQ
      obtain ⟨P, hP, rfl⟩ := hQ
      refine ⟨P, hP, ?_⟩
      rw [← hseg X P] at hceq
      exact f.injective.image_injective hceq
  change _ ↔ ((∃ P ∈ openSegment ℝ B C, f '' c = segment ℝ A P) ∨
    (∃ P ∈ openSegment ℝ C A, f '' c = segment ℝ B P) ∨
    (∃ P ∈ openSegment ℝ A B, f '' c = segment ℝ C P))
  rw [← hA, ← hB, ← hC]
  exact or_congr (hside stdA stdB stdC) (or_congr (hside stdB stdC stdA) (hside stdC stdA stdB))

private lemma natCard_connectedComponents_homeo_image {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (S : Set X) :
    Nat.card (ConnectedComponents ↥(e '' S)) = Nat.card (ConnectedComponents ↥S) := by
  let eS : ↥S ≃ₜ ↥(e '' S) :=
    { toFun := fun x => ⟨e x.1, mem_image_of_mem e x.2⟩
      invFun := fun y => ⟨e.symm y.1, by
        obtain ⟨x, hx, heq⟩ := y.2
        rwa [← heq, e.symm_apply_apply]⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk
        (fun x => mem_image_of_mem e x.2)
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk
        (fun y => by
          dsimp only [Function.comp_apply]
          obtain ⟨x, hx, heq⟩ := y.2
          rwa [← heq, e.symm_apply_apply]) }
  let g : ConnectedComponents ↥S ≃ ConnectedComponents ↥(e '' S) :=
    { toFun := ccMap eS.continuous
      invFun := ccMap eS.symm.continuous
      left_inv := fun c => by
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
        rw [ccMap_coe, ccMap_coe, eS.symm_apply_apply]
      right_inv := fun c => by
        obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
        rw [ccMap_coe, ccMap_coe, eS.apply_symm_apply] }
  exact (Nat.card_congr g).symm

/-! ### 4. Two-fan diagonal region count helpers -/

private def twoFanRayP (n s : ℕ) : Set (ℝ × ℝ) :=
  {X | ∃ r : ℝ, 0 ≤ r ∧
    X = (-1 + r * Real.cos (Real.pi - 2 * Real.pi * s / n),
      r * Real.sin (Real.pi - 2 * Real.pi * s / n))}

private def twoFanRayQ (n t : ℕ) : Set (ℝ × ℝ) :=
  {X | ∃ r : ℝ, 0 ≤ r ∧
    X = (1 + r * Real.cos (2 * Real.pi * t / n),
      r * Real.sin (2 * Real.pi * t / n))}

private def twoFanRays (n : ℕ) : Set (ℝ × ℝ) :=
  (⋃ s ∈ Finset.range n, twoFanRayP n s) ∪ ⋃ t ∈ Finset.range n, twoFanRayQ n t

private def twoFanPts (n : ℕ) : Set (ℝ × ℝ) :=
  {(-1, 0), (1, 0)} ∪
    {X | X.2 ≠ 0 ∧ ∃ s < n, ∃ t < n, X ∈ twoFanRayP n s ∧ X ∈ twoFanRayQ n t}

/-- Affine line containing `twoFanRayP n s`. -/
private noncomputable def twoFanLineP (n s : ℕ) : AffineLine2 :=
  ⟨Real.sin (Real.pi - 2 * Real.pi * s / n),
   -Real.cos (Real.pi - 2 * Real.pi * s / n),
   Real.sin (Real.pi - 2 * Real.pi * s / n),
   by
     by_contra h
     push Not at h
     have := Real.sin_sq_add_cos_sq (Real.pi - 2 * Real.pi * s / n)
     rw [h.1, show Real.cos (Real.pi - 2 * Real.pi * s / n) = 0 by linarith [h.2]] at this
     norm_num at this⟩

/-- Affine line containing `twoFanRayQ n t`. -/
private noncomputable def twoFanLineQ (n t : ℕ) : AffineLine2 :=
  ⟨Real.sin (2 * Real.pi * t / n),
   -Real.cos (2 * Real.pi * t / n),
   -Real.sin (2 * Real.pi * t / n),
   by
     by_contra h
     push Not at h
     have := Real.sin_sq_add_cos_sq (2 * Real.pi * t / n)
     rw [h.1, show Real.cos (2 * Real.pi * t / n) = 0 by linarith [h.2]] at this
     norm_num at this⟩

private lemma twoFanRayP_subset_line (n s : ℕ) :
    twoFanRayP n s ⊆ (twoFanLineP n s).carrier := by
  rintro X ⟨r, _, rfl⟩
  simp only [twoFanLineP, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq]
  ring

private lemma twoFanRayQ_subset_line (n t : ℕ) :
    twoFanRayQ n t ⊆ (twoFanLineQ n t).carrier := by
  rintro X ⟨r, _, rfl⟩
  simp only [twoFanLineQ, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq]
  ring

private lemma sin_pi_sub_angle_pos {n s : ℕ} (hs0 : 0 < s) (hs : 2 * s < n) :
    0 < Real.sin (Real.pi - 2 * Real.pi * s / n) := by
  rw [Real.sin_pi_sub]
  apply Real.sin_pos_of_pos_of_lt_pi
  · have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs0
    positivity
  · have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [div_lt_iff₀ hn]
    have h2s : (2 * s : ℝ) < n := by exact_mod_cast hs
    nlinarith [Real.pi_pos]

private lemma sin_angle_pos {n t : ℕ} (ht0 : 0 < t) (ht : 2 * t < n) :
    0 < Real.sin (2 * Real.pi * t / n) := by
  have := sin_pi_sub_angle_pos ht0 ht
  rwa [Real.sin_pi_sub] at this

private lemma sin_pi_sub_angle_neg {n s : ℕ} (hs1 : n < 2 * s) (hs2 : s < n) :
    Real.sin (Real.pi - 2 * Real.pi * s / n) < 0 := by
  rw [Real.sin_pi_sub]
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlt : Real.pi < 2 * Real.pi * s / n := by
    rw [lt_div_iff₀ hn]
    have : (n : ℝ) < 2 * s := by exact_mod_cast hs1
    nlinarith [Real.pi_pos]
  have hgt : 2 * Real.pi * s / n < 2 * Real.pi := by
    rw [div_lt_iff₀ hn]
    have : (s : ℝ) < n := by exact_mod_cast hs2
    nlinarith [Real.pi_pos]
  have hper : Real.sin (2 * Real.pi * s / n) = Real.sin (2 * Real.pi * s / n - 2 * Real.pi) := by
    rw [Real.sin_sub_two_pi]
  rw [hper]
  exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)

private lemma sin_angle_neg {n t : ℕ} (ht1 : n < 2 * t) (ht2 : t < n) :
    Real.sin (2 * Real.pi * t / n) < 0 := by
  have := sin_pi_sub_angle_neg ht1 ht2
  rwa [Real.sin_pi_sub] at this

/-- For `0 < s` and `2 * s < n`, `twoFanRayP n s` agrees with `twoFanLineP n s` on `{y > 0}`. -/
private lemma twoFanRayP_inter_upper {n s : ℕ} (hs0 : 0 < s) (hs : 2 * s < n) :
    twoFanRayP n s ∩ {X : ℝ × ℝ | 0 < X.2} =
      (twoFanLineP n s).carrier ∩ {X : ℝ × ℝ | 0 < X.2} := by
  have hsin := sin_pi_sub_angle_pos hs0 hs
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hx, hy⟩; exact ⟨twoFanRayP_subset_line n s hx, hy⟩
  · rintro ⟨hx, hy⟩
    refine ⟨⟨y / Real.sin (Real.pi - 2 * Real.pi * s / n), div_nonneg hy.le hsin.le, ?_⟩, hy⟩
    simp only [twoFanLineP, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq] at hx
    ext
    · rw [← sub_eq_zero]
      have hmul : (x - (-1 + y / Real.sin (Real.pi - 2 * Real.pi * s / n) *
          Real.cos (Real.pi - 2 * Real.pi * s / n))) *
          Real.sin (Real.pi - 2 * Real.pi * s / n) = 0 := by
        rw [sub_mul, add_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hsin.ne']
        linear_combination hx
      exact (mul_eq_zero.mp hmul).resolve_right hsin.ne'
    · exact (div_mul_cancel₀ y hsin.ne').symm

private lemma twoFanRayQ_inter_upper {n t : ℕ} (ht0 : 0 < t) (ht : 2 * t < n) :
    twoFanRayQ n t ∩ {X : ℝ × ℝ | 0 < X.2} =
      (twoFanLineQ n t).carrier ∩ {X : ℝ × ℝ | 0 < X.2} := by
  have hsin := sin_angle_pos ht0 ht
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hx, hy⟩; exact ⟨twoFanRayQ_subset_line n t hx, hy⟩
  · rintro ⟨hx, hy⟩
    refine ⟨⟨y / Real.sin (2 * Real.pi * t / n), div_nonneg hy.le hsin.le, ?_⟩, hy⟩
    simp only [twoFanLineQ, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq] at hx
    ext
    · rw [← sub_eq_zero]
      have hmul : (x - (1 + y / Real.sin (2 * Real.pi * t / n) *
          Real.cos (2 * Real.pi * t / n))) * Real.sin (2 * Real.pi * t / n) = 0 := by
        rw [sub_mul, add_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hsin.ne']
        linear_combination hx
      exact (mul_eq_zero.mp hmul).resolve_right hsin.ne'
    · exact (div_mul_cancel₀ y hsin.ne').symm

private lemma twoFanRayP_inter_lower {n s : ℕ} (hs1 : n < 2 * s) (hs2 : s < n) :
    twoFanRayP n s ∩ {X : ℝ × ℝ | X.2 < 0} =
      (twoFanLineP n s).carrier ∩ {X : ℝ × ℝ | X.2 < 0} := by
  have hsin := sin_pi_sub_angle_neg hs1 hs2
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hx, hy⟩; exact ⟨twoFanRayP_subset_line n s hx, hy⟩
  · rintro ⟨hx, hy⟩
    refine ⟨⟨y / Real.sin (Real.pi - 2 * Real.pi * s / n),
      div_nonneg_of_nonpos hy.le hsin.le, ?_⟩, hy⟩
    simp only [twoFanLineP, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq] at hx
    ext
    · rw [← sub_eq_zero]
      have hmul : (x - (-1 + y / Real.sin (Real.pi - 2 * Real.pi * s / n) *
          Real.cos (Real.pi - 2 * Real.pi * s / n))) *
          Real.sin (Real.pi - 2 * Real.pi * s / n) = 0 := by
        rw [sub_mul, add_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hsin.ne]
        linear_combination hx
      exact (mul_eq_zero.mp hmul).resolve_right hsin.ne
    · exact (div_mul_cancel₀ y hsin.ne).symm

private lemma twoFanRayQ_inter_lower {n t : ℕ} (ht1 : n < 2 * t) (ht2 : t < n) :
    twoFanRayQ n t ∩ {X : ℝ × ℝ | X.2 < 0} =
      (twoFanLineQ n t).carrier ∩ {X : ℝ × ℝ | X.2 < 0} := by
  have hsin := sin_angle_neg ht1 ht2
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hx, hy⟩; exact ⟨twoFanRayQ_subset_line n t hx, hy⟩
  · rintro ⟨hx, hy⟩
    refine ⟨⟨y / Real.sin (2 * Real.pi * t / n),
      div_nonneg_of_nonpos hy.le hsin.le, ?_⟩, hy⟩
    simp only [twoFanLineQ, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq] at hx
    ext
    · rw [← sub_eq_zero]
      have hmul : (x - (1 + y / Real.sin (2 * Real.pi * t / n) *
          Real.cos (2 * Real.pi * t / n))) * Real.sin (2 * Real.pi * t / n) = 0 := by
        rw [sub_mul, add_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hsin.ne]
        linear_combination hx
      exact (mul_eq_zero.mp hmul).resolve_right hsin.ne
    · exact (div_mul_cancel₀ y hsin.ne).symm

/-- Distinctness of two-fan lines in the upper (or lower) half-plane. -/
private lemma twoFanLineP_ne_twoFanLineQ {n s t : ℕ}
    (hs : Real.sin (Real.pi - 2 * Real.pi * s / n) ≠ 0) :
    (twoFanLineP n s).carrier ≠ (twoFanLineQ n t).carrier := by
  intro heq
  have hP : (-1, 0) ∈ (twoFanLineP n s).carrier := by
    simp [twoFanLineP, AffineLine2.carrier, AffineLine2.eval]
  have hQ : (1, 0) ∈ (twoFanLineQ n t).carrier := by
    simp [twoFanLineQ, AffineLine2.carrier, AffineLine2.eval]
  rw [heq] at hP
  simp only [twoFanLineQ, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq] at hP
  have hsinQ : Real.sin (2 * Real.pi * t / n) = 0 := by linarith
  -- Then `twoFanLineQ n t` is `y = 0`, contradicting `twoFanLineP n s` having `sin ≠ 0`.
  have h1 : (0, 0) ∈ (twoFanLineQ n t).carrier := by
    simp [twoFanLineQ, AffineLine2.carrier, AffineLine2.eval, hsinQ]
  rw [← heq] at h1
  simp only [twoFanLineP, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq] at h1
  exact hs (by linarith)

private lemma twoFanLineP_inj_upper {n s₁ s₂ : ℕ}
    (hs₁0 : 0 < s₁) (hs₁ : 2 * s₁ < n) (hs₂0 : 0 < s₂) (hs₂ : 2 * s₂ < n)
    (heq : (twoFanLineP n s₁).carrier = (twoFanLineP n s₂).carrier) : s₁ = s₂ := by
  have hpt : (-1 + Real.cos (Real.pi - 2 * Real.pi * s₁ / n),
      Real.sin (Real.pi - 2 * Real.pi * s₁ / n)) ∈ (twoFanLineP n s₁).carrier :=
    twoFanRayP_subset_line n s₁ ⟨1, by norm_num, by simp⟩
  rw [heq] at hpt
  simp only [twoFanLineP, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq] at hpt
  have hsin_sub : Real.sin ((Real.pi - 2 * Real.pi * s₂ / n) -
      (Real.pi - 2 * Real.pi * s₁ / n)) = 0 := by
    rw [Real.sin_sub]; linarith
  have hdiff : (Real.pi - 2 * Real.pi * s₂ / n) - (Real.pi - 2 * Real.pi * s₁ / n) =
      2 * Real.pi * ((s₁ : ℝ) - s₂) / n := by ring
  rw [hdiff] at hsin_sub
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hbound1 : -Real.pi < 2 * Real.pi * ((s₁ : ℝ) - s₂) / n := by
    rw [lt_div_iff₀ hn]
    have : -(n : ℝ) < 2 * ((s₁ : ℝ) - s₂) := by
      have h1 : (2 * s₂ : ℝ) < n := by exact_mod_cast hs₂
      have h2 : (0 : ℝ) < s₁ := by exact_mod_cast hs₁0
      linarith
    nlinarith [Real.pi_pos]
  have hbound2 : 2 * Real.pi * ((s₁ : ℝ) - s₂) / n < Real.pi := by
    rw [div_lt_iff₀ hn]
    have : 2 * ((s₁ : ℝ) - s₂) < n := by
      have h1 : (2 * s₁ : ℝ) < n := by exact_mod_cast hs₁
      have h2 : (0 : ℝ) < s₂ := by exact_mod_cast hs₂0
      linarith
    nlinarith [Real.pi_pos]
  have hzero : 2 * Real.pi * ((s₁ : ℝ) - s₂) / n = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hsin_sub (ne_of_lt (Real.sin_neg_of_neg_of_neg_pi_lt hlt hbound1))
    · exact absurd hsin_sub (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hgt hbound2))
  have hsub0 : (s₁ : ℝ) - s₂ = 0 := by
    have : 2 * Real.pi * ((s₁ : ℝ) - s₂) = 0 := (div_eq_zero_iff.mp hzero).resolve_right hn.ne'
    exact (mul_eq_zero.mp this).resolve_left (by positivity)
  exact Nat.cast_injective (sub_eq_zero.mp hsub0)

private lemma twoFanLineQ_inj_upper {n t₁ t₂ : ℕ}
    (ht₁0 : 0 < t₁) (ht₁ : 2 * t₁ < n) (ht₂0 : 0 < t₂) (ht₂ : 2 * t₂ < n)
    (heq : (twoFanLineQ n t₁).carrier = (twoFanLineQ n t₂).carrier) : t₁ = t₂ := by
  have hpt : (1 + Real.cos (2 * Real.pi * t₁ / n),
      Real.sin (2 * Real.pi * t₁ / n)) ∈ (twoFanLineQ n t₁).carrier :=
    twoFanRayQ_subset_line n t₁ ⟨1, by norm_num, by simp⟩
  rw [heq] at hpt
  simp only [twoFanLineQ, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq] at hpt
  have hsin_sub : Real.sin (2 * Real.pi * t₂ / n - 2 * Real.pi * t₁ / n) = 0 := by
    rw [Real.sin_sub]; linarith
  have hdiff : 2 * Real.pi * t₂ / n - 2 * Real.pi * t₁ / n =
      2 * Real.pi * ((t₂ : ℝ) - t₁) / n := by ring
  rw [hdiff] at hsin_sub
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hbound1 : -Real.pi < 2 * Real.pi * ((t₂ : ℝ) - t₁) / n := by
    rw [lt_div_iff₀ hn]
    have : -(n : ℝ) < 2 * ((t₂ : ℝ) - t₁) := by
      have h1 : (2 * t₁ : ℝ) < n := by exact_mod_cast ht₁
      have h2 : (0 : ℝ) < t₂ := by exact_mod_cast ht₂0
      linarith
    nlinarith [Real.pi_pos]
  have hbound2 : 2 * Real.pi * ((t₂ : ℝ) - t₁) / n < Real.pi := by
    rw [div_lt_iff₀ hn]
    have : 2 * ((t₂ : ℝ) - t₁) < n := by
      have h1 : (2 * t₂ : ℝ) < n := by exact_mod_cast ht₂
      have h2 : (0 : ℝ) < t₁ := by exact_mod_cast ht₁0
      linarith
    nlinarith [Real.pi_pos]
  have hzero : 2 * Real.pi * ((t₂ : ℝ) - t₁) / n = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hsin_sub (ne_of_lt (Real.sin_neg_of_neg_of_neg_pi_lt hlt hbound1))
    · exact absurd hsin_sub (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hgt hbound2))
  have hsub0 : (t₂ : ℝ) - t₁ = 0 := by
    have : 2 * Real.pi * ((t₂ : ℝ) - t₁) = 0 := (div_eq_zero_iff.mp hzero).resolve_right hn.ne'
    exact (mul_eq_zero.mp this).resolve_left (by positivity)
  exact (Nat.cast_injective (sub_eq_zero.mp hsub0)).symm

private lemma twoFanLineP_inj_lower {n s₁ s₂ : ℕ}
    (hs₁1 : n < 2 * s₁) (hs₁2 : s₁ < n) (hs₂1 : n < 2 * s₂) (hs₂2 : s₂ < n)
    (heq : (twoFanLineP n s₁).carrier = (twoFanLineP n s₂).carrier) : s₁ = s₂ := by
  have hpt : (-1 + Real.cos (Real.pi - 2 * Real.pi * s₁ / n),
      Real.sin (Real.pi - 2 * Real.pi * s₁ / n)) ∈ (twoFanLineP n s₁).carrier :=
    twoFanRayP_subset_line n s₁ ⟨1, by norm_num, by simp⟩
  rw [heq] at hpt
  simp only [twoFanLineP, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq] at hpt
  have hsin_sub : Real.sin ((Real.pi - 2 * Real.pi * s₂ / n) -
      (Real.pi - 2 * Real.pi * s₁ / n)) = 0 := by
    rw [Real.sin_sub]; linarith
  have hdiff : (Real.pi - 2 * Real.pi * s₂ / n) - (Real.pi - 2 * Real.pi * s₁ / n) =
      2 * Real.pi * ((s₁ : ℝ) - s₂) / n := by ring
  rw [hdiff] at hsin_sub
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hbound1 : -Real.pi < 2 * Real.pi * ((s₁ : ℝ) - s₂) / n := by
    rw [lt_div_iff₀ hn]
    have : -(n : ℝ) < 2 * ((s₁ : ℝ) - s₂) := by
      have h1 : (n : ℝ) < 2 * s₁ := by exact_mod_cast hs₁1
      have h2 : (s₂ : ℝ) < n := by exact_mod_cast hs₂2
      linarith
    nlinarith [Real.pi_pos]
  have hbound2 : 2 * Real.pi * ((s₁ : ℝ) - s₂) / n < Real.pi := by
    rw [div_lt_iff₀ hn]
    have : 2 * ((s₁ : ℝ) - s₂) < n := by
      have h1 : (s₁ : ℝ) < n := by exact_mod_cast hs₁2
      have h2 : (n : ℝ) < 2 * s₂ := by exact_mod_cast hs₂1
      linarith
    nlinarith [Real.pi_pos]
  have hzero : 2 * Real.pi * ((s₁ : ℝ) - s₂) / n = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hsin_sub (ne_of_lt (Real.sin_neg_of_neg_of_neg_pi_lt hlt hbound1))
    · exact absurd hsin_sub (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hgt hbound2))
  have hsub0 : (s₁ : ℝ) - s₂ = 0 := by
    have : 2 * Real.pi * ((s₁ : ℝ) - s₂) = 0 := (div_eq_zero_iff.mp hzero).resolve_right hn.ne'
    exact (mul_eq_zero.mp this).resolve_left (by positivity)
  exact Nat.cast_injective (sub_eq_zero.mp hsub0)

private lemma twoFanLineQ_inj_lower {n t₁ t₂ : ℕ}
    (ht₁1 : n < 2 * t₁) (ht₁2 : t₁ < n) (ht₂1 : n < 2 * t₂) (ht₂2 : t₂ < n)
    (heq : (twoFanLineQ n t₁).carrier = (twoFanLineQ n t₂).carrier) : t₁ = t₂ := by
  have hpt : (1 + Real.cos (2 * Real.pi * t₁ / n),
      Real.sin (2 * Real.pi * t₁ / n)) ∈ (twoFanLineQ n t₁).carrier :=
    twoFanRayQ_subset_line n t₁ ⟨1, by norm_num, by simp⟩
  rw [heq] at hpt
  simp only [twoFanLineQ, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq] at hpt
  have hsin_sub : Real.sin (2 * Real.pi * t₂ / n - 2 * Real.pi * t₁ / n) = 0 := by
    rw [Real.sin_sub]; linarith
  have hdiff : 2 * Real.pi * t₂ / n - 2 * Real.pi * t₁ / n =
      2 * Real.pi * ((t₂ : ℝ) - t₁) / n := by ring
  rw [hdiff] at hsin_sub
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hbound1 : -Real.pi < 2 * Real.pi * ((t₂ : ℝ) - t₁) / n := by
    rw [lt_div_iff₀ hn]
    have : -(n : ℝ) < 2 * ((t₂ : ℝ) - t₁) := by
      have h1 : (t₁ : ℝ) < n := by exact_mod_cast ht₁2
      have h2 : (n : ℝ) < 2 * t₂ := by exact_mod_cast ht₂1
      linarith
    nlinarith [Real.pi_pos]
  have hbound2 : 2 * Real.pi * ((t₂ : ℝ) - t₁) / n < Real.pi := by
    rw [div_lt_iff₀ hn]
    have : 2 * ((t₂ : ℝ) - t₁) < n := by
      have h1 : (t₂ : ℝ) < n := by exact_mod_cast ht₂2
      have h2 : (n : ℝ) < 2 * t₁ := by exact_mod_cast ht₁1
      linarith
    nlinarith [Real.pi_pos]
  have hzero : 2 * Real.pi * ((t₂ : ℝ) - t₁) / n = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hsin_sub (ne_of_lt (Real.sin_neg_of_neg_of_neg_pi_lt hlt hbound1))
    · exact absurd hsin_sub (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hgt hbound2))
  have hsub0 : (t₂ : ℝ) - t₁ = 0 := by
    have : 2 * Real.pi * ((t₂ : ℝ) - t₁) = 0 := (div_eq_zero_iff.mp hzero).resolve_right hn.ne'
    exact (mul_eq_zero.mp this).resolve_left (by positivity)
  exact (Nat.cast_injective (sub_eq_zero.mp hsub0)).symm

/-- For `n ≥ 3` and `R > 2`, the interior of `K_R` (the convex hull of circle intersections)
contains the open rectangle `(-R/2, R/2) × (-(R - 1)*sin(2π/n)/4, (R - 1)*sin(2π/n)/4)`. -/
private lemma box_subset_interior_twoFanHull (n : ℕ) (hn : 3 ≤ n) (R : ℝ) (hR : 2 < R) :
    let K := convexHull ℝ {X : ℝ × ℝ | X.1 ^ 2 + X.2 ^ 2 = R ^ 2 ∧ X ∈ twoFanRays n}
    {X : ℝ × ℝ | |X.1| < R / 2 ∧ |X.2| < (R - 1) * Real.sin (2 * Real.pi / n) / 4} ⊆
      interior K := by
  intro K
  have hsin : 0 < Real.sin (2 * Real.pi / n) := by
    have := sin_angle_pos (n := n) (t := 1) (by norm_num) (by omega)
    simpa using this
  let S := {X : ℝ × ℝ | X.1 ^ 2 + X.2 ^ 2 = R ^ 2 ∧ X ∈ twoFanRays n}
  have hA1 : (-R, 0) ∈ S := by
    refine ⟨by ring, Or.inl (mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩)⟩
    refine ⟨R - 1, by linarith, ?_⟩
    ext
    · simp [Real.cos_pi]; ring
    · simp [Real.sin_pi]
  have hA2 : (R, 0) ∈ S := by
    refine ⟨by ring, Or.inr (mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩)⟩
    refine ⟨R - 1, by linarith, ?_⟩
    ext <;> simp [Real.cos_zero, Real.sin_zero]
  -- Point on `rayP 1` at distance `R` from the origin: `r₁ = cos θ₁ + √(R² - sin² θ₁)`.
  let θ₁ := Real.pi - 2 * Real.pi * (1 : ℕ) / n
  have hdisc : 0 ≤ R ^ 2 - Real.sin θ₁ ^ 2 := by
    have := Real.sin_sq_le_one θ₁
    nlinarith
  let r₁ := Real.cos θ₁ + Real.sqrt (R ^ 2 - Real.sin θ₁ ^ 2)
  have hcirc1 : (-1 + r₁ * Real.cos θ₁) ^ 2 + (r₁ * Real.sin θ₁) ^ 2 = R ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq θ₁
    have hsq2 : Real.sqrt (R ^ 2 - Real.sin θ₁ ^ 2) ^ 2 = R ^ 2 - Real.sin θ₁ ^ 2 :=
      Real.sq_sqrt hdisc
    have h1 : (-1 + r₁ * Real.cos θ₁) ^ 2 + (r₁ * Real.sin θ₁) ^ 2 =
        r₁ ^ 2 - 2 * r₁ * Real.cos θ₁ + 1 := by linear_combination r₁ ^ 2 * hsc
    rw [h1]
    dsimp only [r₁]
    linear_combination hsq2 - hsc
  have hr₁_pos : 0 < r₁ := by
    have : 1 < Real.sqrt (R ^ 2 - Real.sin θ₁ ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]
      have := Real.sin_sq_le_one θ₁
      nlinarith
    linarith [Real.neg_one_le_cos θ₁]
  have hr₁_ge : R - 1 ≤ r₁ := by
    have htri : R ^ 2 ≤ (r₁ + 1) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ₁
      have hcos_le : -Real.cos θ₁ ≤ 1 := by linarith [Real.neg_one_le_cos θ₁]
      have hexp : (-1 + r₁ * Real.cos θ₁) ^ 2 + (r₁ * Real.sin θ₁) ^ 2 =
          r₁ ^ 2 - 2 * r₁ * Real.cos θ₁ + 1 := by linear_combination r₁ ^ 2 * hsc
      nlinarith
    nlinarith
  have hr₁_nonneg : 0 ≤ r₁ := hr₁_pos.le
  let A3 : ℝ × ℝ := (-1 + r₁ * Real.cos θ₁, r₁ * Real.sin θ₁)
  let A4 : ℝ × ℝ := (-1 + r₁ * Real.cos θ₁, -(r₁ * Real.sin θ₁))
  have hA3 : A3 ∈ S := ⟨hcirc1, Or.inl (mem_iUnion₂.mpr
    ⟨1, Finset.mem_range.mpr (by omega), ⟨r₁, hr₁_nonneg, rfl⟩⟩)⟩
  have hA4 : A4 ∈ S := by
    refine ⟨by simpa [A4] using hcirc1, Or.inl (mem_iUnion₂.mpr
      ⟨n - 1, Finset.mem_range.mpr (by omega), ⟨r₁, hr₁_nonneg, ?_⟩⟩)⟩
    have hangle : Real.pi - 2 * Real.pi * ((n - 1 : ℕ) : ℝ) / n = -θ₁ := by
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hcast]; dsimp [θ₁]; field_simp [hn0]; ring
    rw [hangle, Real.cos_neg, Real.sin_neg]
    ext <;> simp [A4]
  have hy3_eq : A3.2 = r₁ * Real.sin (2 * Real.pi / n) := by
    simp [A3, θ₁, Real.sin_pi_sub]
  have hy3_ge : (R - 1) * Real.sin (2 * Real.pi / n) ≤ A3.2 := by
    rw [hy3_eq]; exact mul_le_mul_of_nonneg_right hr₁_ge hsin.le
  have hR1 : 0 < R - 1 := by linarith
  have hy3_pos : 0 < A3.2 := lt_of_lt_of_le (mul_pos hR1 hsin) hy3_ge
  have hx3_le : |A3.1| ≤ R := by
    have : A3.1 ^ 2 ≤ R ^ 2 := by nlinarith [hcirc1, sq_nonneg A3.2]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hbox_sub : {X : ℝ × ℝ | |X.1| < R / 2 ∧
      |X.2| < (R - 1) * Real.sin (2 * Real.pi / n) / 4} ⊆ K := by
    intro ⟨x, y⟩ ⟨hx, hy⟩
    have hconv := convex_convexHull ℝ S
    have hA1K : (-R, 0) ∈ K := subset_convexHull ℝ S hA1
    have hA2K : (R, 0) ∈ K := subset_convexHull ℝ S hA2
    have hA3K : A3 ∈ K := subset_convexHull ℝ S hA3
    have hA4K : A4 ∈ K := subset_convexHull ℝ S hA4
    have hRpos : 0 < R := by linarith
    by_cases hy0 : 0 ≤ y
    · let w3 := y / A3.2
      have hw3_nn : 0 ≤ w3 := div_nonneg hy0 hy3_pos.le
      have hw3_lt : w3 < 1 / 4 := by
        rw [div_lt_iff₀ hy3_pos]
        have hy' : y < (R - 1) * Real.sin (2 * Real.pi / n) / 4 := by
          rwa [abs_of_nonneg hy0] at hy
        linarith
      let μ := x - w3 * A3.1
      have hμ_le : |μ| ≤ (1 - w3) * R := by
        have h1 : |w3 * A3.1| ≤ w3 * R := by
          rw [abs_mul, abs_of_nonneg hw3_nn]; exact mul_le_mul_of_nonneg_left hx3_le hw3_nn
        have h2 : |x - w3 * A3.1| ≤ |x| + |w3 * A3.1| := abs_sub x (w3 * A3.1)
        change |x - w3 * A3.1| ≤ (1 - w3) * R
        nlinarith
      let w1 := ((1 - w3) * R - μ) / (2 * R)
      let w2 := ((1 - w3) * R + μ) / (2 * R)
      have hw1_nn : 0 ≤ w1 := div_nonneg (by linarith [abs_le.mp hμ_le]) (by positivity)
      have hw2_nn : 0 ≤ w2 := div_nonneg (by linarith [abs_le.mp hμ_le]) (by positivity)
      have hsum12 : w1 + w2 = 1 - w3 := by dsimp [w1, w2]; field_simp [hRpos.ne']; ring
      have hpos12 : 0 < 1 - w3 := by linarith
      let M : ℝ × ℝ := (w1 / (1 - w3)) • (-R, 0) + (w2 / (1 - w3)) • (R, 0)
      have hMK : M ∈ K := hconv hA1K hA2K (div_nonneg hw1_nn hpos12.le)
        (div_nonneg hw2_nn hpos12.le) (by rw [← add_div, hsum12, div_self hpos12.ne'])
      have hcomb : (x, y) = (1 - w3) • M + w3 • A3 := by
        ext
        · simp only [M, Prod.smul_fst, Prod.fst_add, smul_eq_mul]
          have : (1 - w3) * (w1 / (1 - w3) * -R + w2 / (1 - w3) * R) = (w2 - w1) * R := by
            field_simp [hpos12.ne']; ring
          rw [this]
          dsimp [w1, w2, μ]
          field_simp [hRpos.ne']; ring
        · simp only [M, Prod.smul_snd, Prod.snd_add, smul_eq_mul, mul_zero, add_zero, zero_add]
          dsimp [w3]; field_simp [hy3_pos.ne']
      rw [hcomb]
      exact hconv hMK hA3K hpos12.le hw3_nn (by ring)
    · push Not at hy0
      let w4 := (-y) / A3.2
      have hw4_nn : 0 ≤ w4 := div_nonneg (by linarith) hy3_pos.le
      have hw4_lt : w4 < 1 / 4 := by
        rw [div_lt_iff₀ hy3_pos]
        have hy' : -y < (R - 1) * Real.sin (2 * Real.pi / n) / 4 := by
          rwa [abs_of_neg hy0] at hy
        linarith
      let μ := x - w4 * A3.1
      have hμ_le : |μ| ≤ (1 - w4) * R := by
        have h1 : |w4 * A3.1| ≤ w4 * R := by
          rw [abs_mul, abs_of_nonneg hw4_nn]; exact mul_le_mul_of_nonneg_left hx3_le hw4_nn
        have h2 : |x - w4 * A3.1| ≤ |x| + |w4 * A3.1| := abs_sub x (w4 * A3.1)
        change |x - w4 * A3.1| ≤ (1 - w4) * R
        nlinarith
      let w1 := ((1 - w4) * R - μ) / (2 * R)
      let w2 := ((1 - w4) * R + μ) / (2 * R)
      have hw1_nn : 0 ≤ w1 := div_nonneg (by linarith [abs_le.mp hμ_le]) (by positivity)
      have hw2_nn : 0 ≤ w2 := div_nonneg (by linarith [abs_le.mp hμ_le]) (by positivity)
      have hsum12 : w1 + w2 = 1 - w4 := by dsimp [w1, w2]; field_simp [hRpos.ne']; ring
      have hpos12 : 0 < 1 - w4 := by linarith
      let M : ℝ × ℝ := (w1 / (1 - w4)) • (-R, 0) + (w2 / (1 - w4)) • (R, 0)
      have hMK : M ∈ K := hconv hA1K hA2K (div_nonneg hw1_nn hpos12.le)
        (div_nonneg hw2_nn hpos12.le) (by rw [← add_div, hsum12, div_self hpos12.ne'])
      have hcomb : (x, y) = (1 - w4) • M + w4 • A4 := by
        ext
        · simp only [M, Prod.smul_fst, Prod.fst_add, smul_eq_mul, A4]
          have : (1 - w4) * (w1 / (1 - w4) * -R + w2 / (1 - w4) * R) = (w2 - w1) * R := by
            field_simp [hpos12.ne']; ring
          rw [this]
          dsimp [w1, w2, μ, A3]
          field_simp [hRpos.ne']; ring
        · simp only [M, Prod.smul_snd, Prod.snd_add, smul_eq_mul, mul_zero, add_zero, zero_add]
          have hA4_2 : A4.2 = -A3.2 := rfl
          rw [hA4_2]; dsimp [w4]; field_simp [hy3_pos.ne']
      rw [hcomb]
      exact hconv hMK hA4K hpos12.le hw4_nn (by ring)
  have hbox_open : IsOpen {X : ℝ × ℝ | |X.1| < R / 2 ∧
      |X.2| < (R - 1) * Real.sin (2 * Real.pi / n) / 4} :=
    (isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  exact interior_maximal hbox_sub hbox_open

/-- `twoFanPts n` is finite for every `n ≥ 1`. -/
private lemma twoFanPts_finite (n : ℕ) : (twoFanPts n).Finite := by
  have hsub : twoFanPts n ⊆ {(-1, 0), (1, 0)} ∪
      ⋃ s ∈ Finset.range n, ⋃ t ∈ Finset.range n,
        {X | X.2 ≠ 0 ∧ X ∈ twoFanRayP n s ∧ X ∈ twoFanRayQ n t} := by
    rintro X (h | ⟨hy, s, hs, t, ht, hP, hQ⟩)
    · exact Or.inl h
    · exact Or.inr (mem_iUnion₂.mpr ⟨s, Finset.mem_range.mpr hs,
        mem_iUnion₂.mpr ⟨t, Finset.mem_range.mpr ht, hy, hP, hQ⟩⟩)
  refine Set.Finite.subset ?_ hsub
  refine (Set.toFinite _).union ?_
  refine (Finset.finite_toSet _).biUnion fun s _ => (Finset.finite_toSet _).biUnion fun t _ => ?_
  by_cases hsin : Real.sin (Real.pi - 2 * Real.pi * s / n) = 0
  · -- Then `twoFanRayP n s ⊆ {y = 0}`, so the set is empty!
    have hempty : {X : ℝ × ℝ | X.2 ≠ 0 ∧ X ∈ twoFanRayP n s ∧ X ∈ twoFanRayQ n t} = ∅ := by
      ext X; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      rintro hy ⟨r, _, rfl⟩
      simp [hsin] at hy
    rw [hempty]; exact Set.finite_empty
  · refine Set.Finite.subset (AffineLine2.inter_subsingleton
      (twoFanLineP_ne_twoFanLineQ (n := n) (s := s) (t := t) hsin)).finite ?_
    rintro X ⟨_, hP, hQ⟩
    exact ⟨twoFanRayP_subset_line n s hP, twoFanRayQ_subset_line n t hQ⟩

/-- Helper: merging two components of `V₁ ⊔ V₂` across a connected bridge `S` reduces the
number of connected components by 1. -/
private lemma natCard_connectedComponents_bridge {X : Type*} [TopologicalSpace X]
    {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (U₁ : Fin k₁ → Set X) (U₂ : Fin k₂ → Set X) (S : Set X)
    (h1open : ∀ i, IsOpen (U₁ i)) (h2open : ∀ j, IsOpen (U₂ j))
    (h1ne : ∀ i, (U₁ i).Nonempty) (h2ne : ∀ j, (U₂ j).Nonempty)
    (h1conn : ∀ i, IsPreconnected (U₁ i)) (h2conn : ∀ j, IsPreconnected (U₂ j))
    (h1disj : Pairwise fun i₁ i₂ => Disjoint (U₁ i₁) (U₁ i₂))
    (h2disj : Pairwise fun j₁ j₂ => Disjoint (U₂ j₁) (U₂ j₂))
    (h12disj : ∀ i j, Disjoint (U₁ i) (U₂ j))
    (h1Sdisj : ∀ i, Disjoint (U₁ i) S) (h2Sdisj : ∀ j, Disjoint (U₂ j) S)
    (hcov : (⋃ i, U₁ i) ∪ (⋃ j, U₂ j) ∪ S = univ)
    (i₀ : Fin k₁) (j₀ : Fin k₂)
    (hbridge_open : IsOpen (U₁ i₀ ∪ U₂ j₀ ∪ S))
    (hbridge_conn : IsPreconnected (U₁ i₀ ∪ U₂ j₀ ∪ S)) :
    Nat.card (ConnectedComponents X) = k₁ + k₂ - 1 := by
  -- Build a partition of `X` into `(k₁ - 1) + (k₂ - 1) + 1 = k₁ + k₂ - 1` sets.
  let I₁ := (Finset.univ : Finset (Fin k₁)).erase i₀
  let I₂ := (Finset.univ : Finset (Fin k₂)).erase j₀
  have hI₁ : I₁.card = k₁ - 1 := by simp [I₁]
  have hI₂ : I₂.card = k₂ - 1 := by simp [I₂]
  let e₁ : Fin (k₁ - 1) ≃ I₁ := (Fintype.equivFinOfCardEq (by simp [hI₁])).symm
  let e₂ : Fin (k₂ - 1) ≃ I₂ := (Fintype.equivFinOfCardEq (by simp [hI₂])).symm
  let B := U₁ i₀ ∪ U₂ j₀ ∪ S
  have htot : (k₁ - 1) + (k₂ - 1) + 1 = k₁ + k₂ - 1 := by omega
  let eUnit : Fin 1 ≃ Unit :=
    { toFun := fun _ => (), invFun := fun _ => 0,
      left_inv := fun i => Subsingleton.elim _ _, right_inv := fun _ => rfl }
  let eTot : Fin (k₁ + k₂ - 1) ≃ (Fin (k₁ - 1) ⊕ Fin (k₂ - 1)) ⊕ Unit :=
    (finCongr htot.symm).trans
      ((finSumFinEquiv.symm).trans (Equiv.sumCongr finSumFinEquiv.symm eUnit))
  let W : Fin (k₁ + k₂ - 1) → Set X := fun idx =>
    match eTot idx with
    | Sum.inl (Sum.inl a) => U₁ (e₁ a).1
    | Sum.inl (Sum.inr b) => U₂ (e₂ b).1
    | Sum.inr () => B
  have hW_open : ∀ idx, IsOpen (W idx) := fun idx => by
    dsimp only [W]
    rcases eTot idx with (a | b) | ⟨⟩
    · exact h1open _
    · exact h2open _
    · exact hbridge_open
  have hW_ne : ∀ idx, (W idx).Nonempty := fun idx => by
    dsimp only [W]
    rcases eTot idx with (a | b) | ⟨⟩
    · exact h1ne _
    · exact h2ne _
    · exact (h1ne i₀).mono (subset_union_left.trans subset_union_left)
  have hW_conn : ∀ idx, IsPreconnected (W idx) := fun idx => by
    dsimp only [W]
    rcases eTot idx with (a | b) | ⟨⟩
    · exact h1conn _
    · exact h2conn _
    · exact hbridge_conn
  have hW_disj : Pairwise fun idx₁ idx₂ => Disjoint (W idx₁) (W idx₂) := by
    intro idx₁ idx₂ hne
    have hne' : eTot idx₁ ≠ eTot idx₂ := fun h => hne (eTot.injective h)
    dsimp only [W]
    rcases h1 : eTot idx₁ with (a₁ | b₁) | ⟨⟩ <;> rcases h2 : eTot idx₂ with (a₂ | b₂) | ⟨⟩
    · have ha : (e₁ a₁).1 ≠ (e₁ a₂).1 := fun h => by
        have ha_eq : a₁ = a₂ := e₁.injective (Subtype.ext h)
        subst ha_eq; exact hne' (h1.trans h2.symm)
      exact h1disj ha
    · exact h12disj _ _
    · have ha : (e₁ a₁).1 ≠ i₀ := (Finset.mem_erase.mp (e₁ a₁).2).1
      exact ((h1disj ha).union_right (h12disj _ _)).union_right (h1Sdisj _)
    · exact (h12disj _ _).symm
    · have hb : (e₂ b₁).1 ≠ (e₂ b₂).1 := fun h => by
        have hb_eq : b₁ = b₂ := e₂.injective (Subtype.ext h)
        subst hb_eq; exact hne' (h1.trans h2.symm)
      exact h2disj hb
    · have hb : (e₂ b₁).1 ≠ j₀ := (Finset.mem_erase.mp (e₂ b₁).2).1
      exact (((h12disj _ _).symm).union_right (h2disj hb)).union_right (h2Sdisj _)
    · have ha : (e₁ a₂).1 ≠ i₀ := (Finset.mem_erase.mp (e₁ a₂).2).1
      exact (((h1disj ha).union_right (h12disj _ _)).union_right (h1Sdisj _)).symm
    · have hb : (e₂ b₂).1 ≠ j₀ := (Finset.mem_erase.mp (e₂ b₂).2).1
      exact ((((h12disj _ _).symm).union_right (h2disj hb)).union_right (h2Sdisj _)).symm
    · exact absurd (h1.trans h2.symm) hne'
  have hW_cov : ⋃ idx, W idx = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    have hx : x ∈ (⋃ i, U₁ i) ∪ (⋃ j, U₂ j) ∪ S := by rw [hcov]; trivial
    rcases hx with (hx1 | hx2) | hxS
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx1
      by_cases hi0 : i = i₀
      · subst hi0
        exact ⟨eTot.symm (Sum.inr ()), by simp [W, B, hi]⟩
      · have hiI : i ∈ I₁ := Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩
        exact ⟨eTot.symm (Sum.inl (Sum.inl (e₁.symm ⟨i, hiI⟩))), by simp [W, hi]⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx2
      by_cases hj0 : j = j₀
      · subst hj0
        exact ⟨eTot.symm (Sum.inr ()), by simp [W, B, hj]⟩
      · have hjI : j ∈ I₂ := Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩
        exact ⟨eTot.symm (Sum.inl (Sum.inr (e₂.symm ⟨j, hjI⟩))), by simp [W, hj]⟩
    · exact ⟨eTot.symm (Sum.inr ()), by simp [W, B, hxS]⟩
  exact natCard_connectedComponents_of_partition W hW_open hW_ne hW_conn hW_disj hW_cov

private lemma fin3_surj_of_ne {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (v : Fin 3) : v = a ∨ v = b ∨ v = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases v <;> simp_all

/-- If a deduplicated list of cevians on `stdTri` has no triple intersections in `stdOpenTri`,
then it cuts `stdOpenTri` into `1 + cks.length + (a * b + b * c + c * a)` regions. -/
private lemma cevian_std_region_of_no_triple (cks : List CevianKind) (hnd : cks.Nodup)
    (hno_triple : ∀ i j k : Fin cks.length,
      (cks[i]).vertex = 0 → (cks[j]).vertex = 1 → (cks[k]).vertex = 2 →
      ∀ X ∈ stdOpenTri,
        ¬ (X ∈ (cks[i]).toSegment ∧ X ∈ (cks[j]).toSegment ∧ X ∈ (cks[k]).toSegment)) :
    let a := (cks.filter (fun ck => ck.vertex == 0)).length
    let b := (cks.filter (fun ck => ck.vertex == 1)).length
    let d := (cks.filter (fun ck => ck.vertex == 2)).length
    Nat.card (ConnectedComponents ↥(stdOpenTri \ ⋃ ck ∈ cks, ck.toSegment)) =
      1 + cks.length + (a * b + b * d + d * a) := by
  intro a b d
  obtain ⟨q₃, habd, hreg, hinter⟩ := cevian_std_region_and_inter_formula cks hnd
  have hq₃_zero : q₃ = 0 := by
    let pairs := Finset.univ.filter fun p : Fin cks.length × Fin cks.length =>
      p.1 < p.2 ∧ (cks[p.1]).vertex ≠ (cks[p.2]).vertex
    have hpairs_card : pairs.card = a * b + b * d + d * a := by
      let s0 := Finset.univ.filter fun i : Fin cks.length => (cks[i]).vertex = 0
      let s1 := Finset.univ.filter fun i : Fin cks.length => (cks[i]).vertex = 1
      let s2 := Finset.univ.filter fun i : Fin cks.length => (cks[i]).vertex = 2
      have hs0 : s0.card = a := (list_filter_length_eq_fin_card cks 0).symm
      have hs1 : s1.card = b := (list_filter_length_eq_fin_card cks 1).symm
      have hs2 : s2.card = d := (list_filter_length_eq_fin_card cks 2).symm
      let allDiff := Finset.univ.filter fun p : Fin cks.length × Fin cks.length =>
        (cks[p.1]).vertex ≠ (cks[p.2]).vertex
      have h2 : 2 * pairs.card = allDiff.card := by
        have h1 : pairs.card + (Finset.univ.filter fun p : Fin cks.length × Fin cks.length =>
            p.2 < p.1 ∧ (cks[p.1]).vertex ≠ (cks[p.2]).vertex).card = allDiff.card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext ⟨i, j⟩
            simp only [pairs, allDiff, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and]
            constructor
            · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
            · intro h
              have hne : i ≠ j := fun heq => h (by subst heq; rfl)
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact Or.inl ⟨hlt, h⟩
              · exact Or.inr ⟨hgt, h⟩
          · rw [Finset.disjoint_left]; intro p hp1 hp2
            simp only [pairs, Finset.mem_filter] at hp1 hp2
            exact lt_asymm hp1.2.1 hp2.2.1
        have hsym : (Finset.univ.filter fun p : Fin cks.length × Fin cks.length =>
            p.2 < p.1 ∧ (cks[p.1]).vertex ≠ (cks[p.2]).vertex).card = pairs.card := by
          refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
          · intro ⟨i, j⟩ hp; simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            exact ⟨hp.1, hp.2.symm⟩
          · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
          · intro ⟨i, j⟩ hp; refine ⟨(j, i), ?_, rfl⟩
            simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            exact ⟨hp.1, hp.2.symm⟩
        omega
      have hall : allDiff.card =
          cks.length * cks.length - (a * a + b * b + d * d) := by
        let same := Finset.univ.filter fun p : Fin cks.length × Fin cks.length =>
          (cks[p.1]).vertex = (cks[p.2]).vertex
        have htot : allDiff.card + same.card = cks.length * cks.length := by
          rw [← Finset.card_union_of_disjoint]
          · have : allDiff ∪ same = Finset.univ := by
              ext p; simp [allDiff, same, ne_eq, em']
            rw [this, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
          · rw [Finset.disjoint_left]; intro p h1 h2
            simp only [allDiff, same, Finset.mem_filter] at h1 h2; exact h1.2 h2.2
        have hsame : same = (s0 ×ˢ s0) ∪ (s1 ×ˢ s1) ∪ (s2 ×ˢ s2) := by
          ext ⟨i, j⟩
          simp only [same, s0, s1, s2, Finset.mem_union, Finset.mem_product, Finset.mem_filter,
            Finset.mem_univ, true_and]
          generalize (cks[i]).vertex = vi; generalize (cks[j]).vertex = vj
          fin_cases vi <;> fin_cases vj <;> decide
        have hd1 : Disjoint (s0 ×ˢ s0) (s1 ×ˢ s1) := by
          rw [Finset.disjoint_left]; intro ⟨i, _⟩ h0 h1
          simp only [s0, s1, Finset.mem_product, Finset.mem_filter] at h0 h1
          exact absurd (h0.1.2.symm.trans h1.1.2) (by decide)
        have hd2 : Disjoint ((s0 ×ˢ s0) ∪ (s1 ×ˢ s1)) (s2 ×ˢ s2) := by
          rw [Finset.disjoint_left]; intro ⟨i, _⟩ h01 h2
          simp only [s0, s1, s2, Finset.mem_union, Finset.mem_product, Finset.mem_filter] at h01 h2
          rcases h01 with h0 | h1
          · exact absurd (h0.1.2.symm.trans h2.1.2) (by decide)
          · exact absurd (h1.1.2.symm.trans h2.1.2) (by decide)
        rw [hsame, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
          Finset.card_product, Finset.card_product, Finset.card_product, hs0, hs1, hs2] at htot
        omega
      have hall' : allDiff.card = (a + b + d) * (a + b + d) - (a * a + b * b + d * d) := by
        rw [hall, ← habd]
      have hsq : (a + b + d) * (a + b + d) - (a * a + b * b + d * d) =
          2 * (a * b + b * d + d * a) := by
        zify [show a * a + b * b + d * d ≤ (a + b + d) * (a + b + d) by nlinarith]; ring
      omega
    let I : Set (ℝ × ℝ) :=
      {X | X ∈ stdOpenTri ∧ ∃ i j : Fin cks.length, i ≠ j ∧
        X ∈ (cks[i]).toSegment ∧ X ∈ (cks[j]).toSegment}
    have hex : ∀ p ∈ pairs, ∃ X ∈ I, X ∈ (cks[p.1]).toSegment ∧ X ∈ (cks[p.2]).toSegment := by
      intro p hp
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨X, ⟨hXU, h1, h2⟩, _⟩ := CevianKind.exists_unique_inter_diff_vertex hp.2
      have hs1 : X ∈ (cks[p.1]).toSegment := (CevianKind.mem_toSegment_iff_mem_toLine _ hXU).mpr h1
      have hs2 : X ∈ (cks[p.2]).toSegment := (CevianKind.mem_toSegment_iff_mem_toLine _ hXU).mpr h2
      exact ⟨X, ⟨hXU, p.1, p.2, ne_of_lt hp.1, hs1, hs2⟩, hs1, hs2⟩
    classical
    let f : Fin cks.length × Fin cks.length → ℝ × ℝ := fun p =>
      if h : p ∈ pairs then (hex p h).choose else (0, 0)
    have hf_inj : Set.InjOn f (pairs : Set (Fin cks.length × Fin cks.length)) := by
      intro p hp q hq heq
      have hp' : p ∈ pairs := Finset.mem_coe.mp hp
      have hq' : q ∈ pairs := Finset.mem_coe.mp hq
      have hX_p := (hex p hp').choose_spec
      have hX_q := (hex q hq').choose_spec
      have hXeq : (hex p hp').choose = (hex q hq').choose := by
        simpa [f, dite_eq_left hp', dite_eq_left hq'] using heq
      generalize (hex p hp').choose = X at hX_p hXeq
      have hXU : X ∈ stdOpenTri := hX_p.1.1
      have hp1 : X ∈ (cks[p.1]).toSegment := hX_p.2.1
      have hp2 : X ∈ (cks[p.2]).toSegment := hX_p.2.2
      have hq1 : X ∈ (cks[q.1]).toSegment := hXeq ▸ hX_q.2.1
      have hq2 : X ∈ (cks[q.2]).toSegment := hXeq ▸ hX_q.2.2
      have hatmost2 : ∀ i : Fin cks.length, X ∈ (cks[i]).toSegment → i = p.1 ∨ i = p.2 := by
        intro i hi
        by_contra hni
        push Not at hni
        have hp_v : (cks[p.1]).vertex ≠ (cks[p.2]).vertex := (Finset.mem_filter.mp hp').2.2
        have hi_v1 : (cks[i]).vertex ≠ (cks[p.1]).vertex := fun hv =>
          CevianKind.disjoint_same_vertex
            (fun heq => hni.1 (List.nodup_iff_injective_getElem.mp hnd heq))
            hv X hXU ⟨(CevianKind.mem_toSegment_iff_mem_toLine _ hXU).mp hi,
              (CevianKind.mem_toSegment_iff_mem_toLine _ hXU).mp hp1⟩
        have hi_v2 : (cks[i]).vertex ≠ (cks[p.2]).vertex := fun hv =>
          CevianKind.disjoint_same_vertex
            (fun heq => hni.2 (List.nodup_iff_injective_getElem.mp hnd heq))
            hv X hXU ⟨(CevianKind.mem_toSegment_iff_mem_toLine _ hXU).mp hi,
              (CevianKind.mem_toSegment_iff_mem_toLine _ hXU).mp hp2⟩
        have hex_v : ∀ v : Fin 3, ∃ m : Fin cks.length,
            (m = i ∨ m = p.1 ∨ m = p.2) ∧ (cks[m]).vertex = v := fun v => by
          rcases fin3_surj_of_ne hi_v1 hi_v2 hp_v v with h | h | h
          · exact ⟨i, Or.inl rfl, h.symm⟩
          · exact ⟨p.1, Or.inr (Or.inl rfl), h.symm⟩
          · exact ⟨p.2, Or.inr (Or.inr rfl), h.symm⟩
        obtain ⟨m0, hm0, h0⟩ := hex_v 0
        obtain ⟨m1, hm1, h1⟩ := hex_v 1
        obtain ⟨m2, hm2, h2⟩ := hex_v 2
        have hseg_m : ∀ m : Fin cks.length, (m = i ∨ m = p.1 ∨ m = p.2) →
            X ∈ (cks[m]).toSegment := by
          rintro m (rfl | rfl | rfl) <;> assumption
        exact hno_triple m0 m1 m2 h0 h1 h2 X hXU
          ⟨hseg_m m0 hm0, hseg_m m1 hm1, hseg_m m2 hm2⟩
      have hq1' := hatmost2 q.1 hq1
      have hq2' := hatmost2 q.2 hq2
      have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp').2.1
      have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp hq').2.1
      rcases hq1' with h1 | h1 <;> rcases hq2' with h2 | h2
      · exact absurd (h1.trans h2.symm) (ne_of_lt hq_lt)
      · exact Prod.ext h1.symm h2.symm
      · exact absurd (lt_trans (h1 ▸ hq_lt) (h2 ▸ hp_lt)) (lt_irrefl _)
      · exact absurd (h1.trans h2.symm) (ne_of_lt hq_lt)
    have hI_fin : I.Finite := by
      have hsub : I ⊆ ⋃ p : Fin cks.length × Fin cks.length, ⋃ (_ : p.1 < p.2),
          ((cks[p.1]).toLine.carrier ∩ (cks[p.2]).toLine.carrier) := by
        rintro X ⟨hXU, i, j, hij, hi, hj⟩
        simp only [mem_iUnion]
        have hi' := (CevianKind.mem_toSegment_iff_mem_toLine _ hXU).mp hi
        have hj' := (CevianKind.mem_toSegment_iff_mem_toLine _ hXU).mp hj
        rcases lt_or_gt_of_ne hij with h | h
        · exact ⟨(i, j), h, hi', hj'⟩
        · exact ⟨(j, i), h, hj', hi'⟩
      refine Set.Finite.subset ?_ hsub
      refine Set.finite_iUnion fun p : Fin cks.length × Fin cks.length =>
        Set.finite_iUnion fun hp : p.1 < p.2 => ?_
      have hne : (cks[p.1]).toLine.carrier ≠ (cks[p.2]).toLine.carrier := fun heq =>
        ne_of_lt hp (List.nodup_iff_injective_getElem.mp hnd (CevianKind.eq_of_carrier_eq heq))
      exact (AffineLine2.inter_subsingleton hne).finite
    have hle : pairs.card ≤ I.ncard := by
      have himg : ((pairs.image f : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) ⊆ I := by
        intro X hX
        rw [Finset.mem_coe, Finset.mem_image] at hX
        obtain ⟨p, hp, rfl⟩ := hX
        simpa [f, dite_eq_left hp] using (hex p hp).choose_spec.1
      calc pairs.card = (pairs.image f).card := (Finset.card_image_of_injOn hf_inj).symm
        _ = ((pairs.image f : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)).ncard := (Set.ncard_coe_finset _).symm
        _ ≤ I.ncard := Set.ncard_le_ncard himg hI_fin
    have h2 : I.ncard + 2 * q₃ = a * b + b * d + d * a := hinter
    omega
  rw [hq₃_zero, add_zero] at hreg
  exact hreg

end Helpers

@[expose] public section

/-- **Zakharov's conjecture on regions cut by cevians.** Let $A$, $B$, $C$ be affinely independent
points of $\mathbb{R}^2$ and $T$ the triangle they span; a cevian is a segment joining a vertex
of $T$ to a point of the open side opposite it. The regions cut out by cevians
$c_1, \dots, c_n$ are the connected components of the interior of $T$ minus
$c_1 \cup \dots \cup c_n$. Then for every $n \ge 0$, the maximum number of regions cut out by
$n$ cevians (not necessarily distinct) is $\lceil (n+1)(n+2)/3 \rceil$ (A007980).

Source: Sela Fried, *Proofs of Ten Conjectures From the OEIS*, Journal of Integer Sequences 29
(2026), Article 26.1.8, Theorem 14 (`jis-2026-26.1.8-thm-14`). -/
public theorem cevian_max_regions (A B C : ℝ × ℝ) (hT : AffineIndependent ℝ ![A, B, C])
    (n : ℕ) :
    let T := convexHull ℝ {A, B, C}
    let IsCevian : Set (ℝ × ℝ) → Prop := fun c =>
      (∃ P ∈ openSegment ℝ B C, c = segment ℝ A P) ∨ (∃ P ∈ openSegment ℝ C A, c = segment ℝ B P) ∨
        ∃ P ∈ openSegment ℝ A B, c = segment ℝ C P
    IsGreatest {r : ℕ | ∃ c : Fin n → Set (ℝ × ℝ), (∀ i, IsCevian (c i)) ∧
        Nat.card (ConnectedComponents ↥(interior T \ ⋃ i, c i)) = r}
      ⌈((n + 1) * (n + 2) : ℚ) / 3⌉₊ := by
  intro T IsCevian
  let e := stdTriHomeo A B C hT
  rw [natCeil_cevian_formula n]
  constructor
  · -- Achievability: take `a = n / 3`, `b = (n + 1) / 3`, `c = (n + 2) / 3` cevians with
    -- distinct ratios in `(0, 1)`, so `α * β * γ < 1` (zero triple intersections).
    let a := n / 3
    let b := (n + 1) / 3
    let d := (n + 2) / 3
    have habd : a + b + d = n := by omega
    have hprod : a * b + b * d + d * a = n ^ 2 / 3 := by
      have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hmod with h | h | h
      · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
        have ha : a = k := by dsimp [a]; omega
        have hb : b = k := by dsimp [b]; omega
        have hd : d = k := by dsimp [d]; omega
        rw [ha, hb, hd]
        have : (3 * k) ^ 2 = 3 * (3 * k ^ 2) := by ring
        rw [this, Nat.mul_div_right _ (by norm_num)]; ring
      · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
        have ha : a = k := by dsimp [a]; omega
        have hb : b = k := by dsimp [b]; omega
        have hd : d = k + 1 := by dsimp [d]; omega
        rw [ha, hb, hd]
        have : (3 * k + 1) ^ 2 = 1 + 3 * (3 * k ^ 2 + 2 * k) := by ring
        rw [this, Nat.add_mul_div_left _ _ (by norm_num)]; ring
      · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
        have ha : a = k := by dsimp [a]; omega
        have hb : b = k + 1 := by dsimp [b]; omega
        have hd : d = k + 1 := by dsimp [d]; omega
        rw [ha, hb, hd]
        have : (3 * k + 2) ^ 2 = 1 + 3 * (3 * k ^ 2 + 4 * k + 1) := by ring
        rw [this, Nat.add_mul_div_left _ _ (by norm_num)]; ring
    let cksA : List CevianKind :=
      (List.range a).map fun (k : ℕ) => CevianKind.fromA (1 / ((k : ℝ) + 2)) (by positivity)
    let cksB : List CevianKind :=
      (List.range b).map fun (k : ℕ) => CevianKind.fromB (1 / ((k : ℝ) + 2)) (by positivity)
    let cksC : List CevianKind :=
      (List.range d).map fun (k : ℕ) => CevianKind.fromC (1 / ((k : ℝ) + 2)) (by positivity)
    let cks : List CevianKind := cksA ++ cksB ++ cksC
    have hlen : cks.length = n := by simp [cks, cksA, cksB, cksC]; omega
    have hnd : cks.Nodup := by
      have hndA : cksA.Nodup := by
        dsimp only [cksA]
        rw [List.nodup_map_iff_inj_on List.nodup_range]
        intro i _ j _ h
        have h1 : (1 : ℝ) / ((i : ℝ) + 2) = 1 / ((j : ℝ) + 2) := by
          injection h
        have h2 : (i : ℝ) + 2 = (j : ℝ) + 2 := by
          field_simp [(by positivity : (i : ℝ) + 2 ≠ 0),
            (by positivity : (j : ℝ) + 2 ≠ 0)] at h1
          linarith
        exact Nat.cast_injective (show (i : ℝ) = (j : ℝ) by linarith)
      have hndB : cksB.Nodup := by
        dsimp only [cksB]
        rw [List.nodup_map_iff_inj_on List.nodup_range]
        intro i _ j _ h
        have h1 : (1 : ℝ) / ((i : ℝ) + 2) = 1 / ((j : ℝ) + 2) := by
          injection h
        have h2 : (i : ℝ) + 2 = (j : ℝ) + 2 := by
          field_simp [(by positivity : (i : ℝ) + 2 ≠ 0),
            (by positivity : (j : ℝ) + 2 ≠ 0)] at h1
          linarith
        exact Nat.cast_injective (show (i : ℝ) = (j : ℝ) by linarith)
      have hndC : cksC.Nodup := by
        dsimp only [cksC]
        rw [List.nodup_map_iff_inj_on List.nodup_range]
        intro i _ j _ h
        have h1 : (1 : ℝ) / ((i : ℝ) + 2) = 1 / ((j : ℝ) + 2) := by
          injection h
        have h2 : (i : ℝ) + 2 = (j : ℝ) + 2 := by
          field_simp [(by positivity : (i : ℝ) + 2 ≠ 0),
            (by positivity : (j : ℝ) + 2 ≠ 0)] at h1
          linarith
        exact Nat.cast_injective (show (i : ℝ) = (j : ℝ) by linarith)
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨hndA, hndB, ?_⟩, hndC, ?_⟩
      · intro x hx y hy hxy
        simp only [cksA, cksB, List.mem_map] at hx hy
        obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, rfl⟩ := hy
        exact CevianKind.noConfusion hxy
      · intro x hx y hy hxy
        simp only [cksA, cksB, cksC, List.mem_append, List.mem_map] at hx hy
        obtain ⟨_, _, rfl⟩ := hy
        rcases hx with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact CevianKind.noConfusion hxy
    -- No triple intersections because every ratio is `< 1`.
    have hno_triple : ∀ ckA ∈ cksA, ∀ ckB ∈ cksB, ∀ ckC ∈ cksC, ∀ X : ℝ × ℝ,
        X ∈ stdOpenTri → ¬ (X ∈ ckA.toSegment ∧ X ∈ ckB.toSegment ∧ X ∈ ckC.toSegment) := by
      intro ckA hA ckB hB ckC hC ⟨x, y⟩ hX ⟨h1, h2, h3⟩
      simp only [cksA, cksB, cksC, List.mem_map] at hA hB hC
      obtain ⟨k₁, _, rfl⟩ := hA
      obtain ⟨k₂, _, rfl⟩ := hB
      obtain ⟨k₃, _, rfl⟩ := hC
      have hL1 := (CevianKind.mem_toSegment_iff_mem_toLine _ hX).mp h1
      have hL2 := (CevianKind.mem_toSegment_iff_mem_toLine _ hX).mp h2
      have hL3 := (CevianKind.mem_toSegment_iff_mem_toLine _ hX).mp h3
      simp only [CevianKind.toLine, AffineLine2.carrier, AffineLine2.eval,
        mem_ofPred_eq] at hL1 hL2 hL3
      have hα_lt : (1 : ℝ) / ((k₁ : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg' (α := ℝ) k₁]
      have hβ_lt : (1 : ℝ) / ((k₂ : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg' (α := ℝ) k₂]
      have hγ_lt : (1 : ℝ) / ((k₃ : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg' (α := ℝ) k₃]
      have hy_lt : y < x := by nlinarith [hX.1]
      have hz_lt : 1 - x - y < y := by nlinarith [hX.2.1]
      have hx_lt : x < 1 - x - y := by nlinarith [hX.2.2]
      linarith
    have hfa : (cks.filter fun ck => ck.vertex == 0).length = a := by
      simp [cks, cksA, cksB, cksC, List.filter_append, List.filter_map, CevianKind.vertex,
        Function.comp_def]
    have hfb : (cks.filter fun ck => ck.vertex == 1).length = b := by
      simp [cks, cksA, cksB, cksC, List.filter_append, List.filter_map, CevianKind.vertex,
        Function.comp_def]
    have hfc : (cks.filter fun ck => ck.vertex == 2).length = d := by
      simp [cks, cksA, cksB, cksC, List.filter_append, List.filter_map, CevianKind.vertex,
        Function.comp_def]
    have hreg := cevian_std_region_of_no_triple cks hnd (fun i j k hi hj hk X hX => by
      have hmem_ck : ∀ m : Fin cks.length,
          ((cks[m]).vertex = 0 → cks[m] ∈ cksA) ∧
          ((cks[m]).vertex = 1 → cks[m] ∈ cksB) ∧
          ((cks[m]).vertex = 2 → cks[m] ∈ cksC) := by
        intro m
        have hm : cks[m] ∈ cks := List.getElem_mem m.isLt
        simp only [cks, List.mem_append] at hm
        rcases hm with (hA | hB) | hC
        · obtain ⟨_, _, heq⟩ := List.mem_map.mp hA
          refine ⟨fun _ => hA, fun h => by rw [← heq] at h; simp [CevianKind.vertex] at h,
            fun h => by rw [← heq] at h; simp [CevianKind.vertex] at h⟩
        · obtain ⟨_, _, heq⟩ := List.mem_map.mp hB
          refine ⟨fun h => by rw [← heq] at h; simp [CevianKind.vertex] at h, fun _ => hB,
            fun h => by rw [← heq] at h; simp [CevianKind.vertex] at h⟩
        · obtain ⟨_, _, heq⟩ := List.mem_map.mp hC
          refine ⟨fun h => by rw [← heq] at h; simp [CevianKind.vertex] at h,
            fun h => by rw [← heq] at h; simp [CevianKind.vertex] at h, fun _ => hC⟩
      exact hno_triple (cks[i]) ((hmem_ck i).1 hi) (cks[j]) ((hmem_ck j).2.1 hj)
        (cks[k]) ((hmem_ck k).2.2 hk) X hX)
    dsimp only at hreg
    rw [hlen, hfa, hfb, hfc, hprod] at hreg
    -- Transport `cks` to triangle `A, B, C` via `e`.
    let c : Fin n → Set (ℝ × ℝ) := fun i => e '' (cks[i.1]'(hlen.symm ▸ i.isLt)).toSegment
    refine ⟨c, ?_, ?_⟩
    · intro i
      exact (stdTriHomeo_isCevian_iff A B C hT _).mp (cks[i.1]'(hlen.symm ▸ i.isLt)).isCevian_std
    · have himg : interior T \ ⋃ i, c i =
          e '' (stdOpenTri \ ⋃ ck ∈ cks, ck.toSegment) := by
        rw [← stdTriHomeo_image_stdOpenTri A B C hT, image_sdiff e.injective]
        congr 1
        ext x
        simp only [c, mem_iUnion, mem_image]
        constructor
        · rintro ⟨i, y, hy, rfl⟩
          exact ⟨y, ⟨cks[i.1]'(hlen.symm ▸ i.isLt), List.getElem_mem _, hy⟩, rfl⟩
        · rintro ⟨y, ⟨ck, hck, hyck⟩, rfl⟩
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hck
          exact ⟨⟨i, hlen ▸ hi⟩, y, hyck, rfl⟩
      rw [himg, natCard_connectedComponents_homeo_image e, hreg]
  · -- Upper bound for any `c : Fin n → Set (ℝ × ℝ)`.
    rintro r ⟨c, hc, rfl⟩
    let c₀ : Fin n → Set (ℝ × ℝ) := fun i => e.symm '' c i
    have hc₀ : ∀ i, ∃ ck : CevianKind, c₀ i = ck.toSegment := by
      intro i
      apply exists_cevianKind_of_isCevian_std
      rw [stdTriHomeo_isCevian_iff A B C hT (c₀ i)]
      have heq : e '' c₀ i = c i := by
        ext x
        simp only [c₀, mem_image]
        exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, heq⟩ => by rw [← heq, e.apply_symm_apply]; exact hz,
          fun hx => ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩⟩
      rw [heq]
      exact hc i
    let ckFun : Fin n → CevianKind := fun i => (hc₀ i).choose
    have hckFun : ∀ i, c₀ i = (ckFun i).toSegment := fun i => (hc₀ i).choose_spec
    classical
    let cks : List CevianKind := (List.ofFn ckFun).dedup
    have hnd : cks.Nodup := List.nodup_dedup _
    have hlen_le : cks.length ≤ n := by
      calc cks.length ≤ (List.ofFn ckFun).length := List.Sublist.length_le (List.dedup_sublist _)
        _ = n := List.length_ofFn
    have hunion : (⋃ i, c₀ i) = ⋃ ck ∈ cks, ck.toSegment := by
      ext p
      simp only [mem_iUnion, hckFun, cks, List.mem_dedup, List.mem_ofFn]
      constructor
      · rintro ⟨i, hi⟩; exact ⟨ckFun i, ⟨i, rfl⟩, hi⟩
      · rintro ⟨_, ⟨i, rfl⟩, hi⟩; exact ⟨i, hi⟩
    have himg : interior T \ ⋃ i, c i =
        e '' (stdOpenTri \ ⋃ ck ∈ cks, ck.toSegment) := by
      rw [← hunion, ← stdTriHomeo_image_stdOpenTri A B C hT, image_sdiff e.injective]
      congr 1
      ext x
      simp only [c₀, mem_iUnion, mem_image]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨e.symm x, ⟨i, x, hi, rfl⟩, e.apply_symm_apply x⟩
      · rintro ⟨y, ⟨i, z, hz, rfl⟩, rfl⟩
        exact ⟨i, by simpa using hz⟩
    rw [himg, natCard_connectedComponents_homeo_image e]
    obtain ⟨q₃, habc, hreg, _⟩ := cevian_std_region_and_inter_formula cks hnd
    have hpair_le := pair_sum_le_sq_div_three
      (cks.filter fun ck => ck.vertex == 0).length
      (cks.filter fun ck => ck.vertex == 1).length
      (cks.filter fun ck => ck.vertex == 2).length
    rw [habc] at hpair_le
    have hsq_le : cks.length ^ 2 / 3 ≤ n ^ 2 / 3 :=
      Nat.div_le_div_right (Nat.pow_le_pow_left hlen_le 2)
    omega

/-- **Zakharov's conjecture on intersection points of cevians.** Let $A$, $B$, $C$ be affinely
independent points of $\mathbb{R}^2$ and $T$ the triangle they span; a cevian is a segment
joining a vertex of $T$ to a point of the open side opposite it. Let $n \ge 0$ and let
$c_1, \dots, c_n$ be cevians such that the interior of $T$ minus $c_1 \cup \dots \cup c_n$ has
exactly $\lceil (n+1)(n+2)/3 \rceil$ connected components. Then the number of points of the
interior of $T$ that lie on $c_i$ and on $c_j$ for some $i \ne j$ is $\lfloor n^2/3 \rfloor$
(A000212).

Source: Sela Fried, *Proofs of Ten Conjectures From the OEIS*, Journal of Integer Sequences 29
(2026), Article 26.1.8, Corollary 15 (`jis-2026-26.1.8-cor-15`). -/
public theorem cevian_max_regions_intersection_count (A B C : ℝ × ℝ)
    (hT : AffineIndependent ℝ ![A, B, C]) (n : ℕ) :
    let T := convexHull ℝ {A, B, C}
    let IsCevian : Set (ℝ × ℝ) → Prop := fun c =>
      (∃ P ∈ openSegment ℝ B C, c = segment ℝ A P) ∨ (∃ P ∈ openSegment ℝ C A, c = segment ℝ B P) ∨
        ∃ P ∈ openSegment ℝ A B, c = segment ℝ C P
    ∀ c : Fin n → Set (ℝ × ℝ), (∀ i, IsCevian (c i)) →
      Nat.card (ConnectedComponents ↥(interior T \ ⋃ i, c i)) = ⌈((n + 1) * (n + 2) : ℚ) / 3⌉₊ →
        {X | X ∈ interior T ∧ ∃ i j, i ≠ j ∧ X ∈ c i ∧ X ∈ c j}.ncard = n ^ 2 / 3 := by
  intro T IsCevian c hc hmax
  rw [natCeil_cevian_formula n] at hmax
  let e := stdTriHomeo A B C hT
  let c₀ : Fin n → Set (ℝ × ℝ) := fun i => e.symm '' c i
  have hc₀ : ∀ i, ∃ ck : CevianKind, c₀ i = ck.toSegment := by
    intro i
    apply exists_cevianKind_of_isCevian_std
    rw [stdTriHomeo_isCevian_iff A B C hT (c₀ i)]
    have heq : e '' c₀ i = c i := by
      ext x
      simp only [c₀, mem_image]
      exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, heq⟩ => by rw [← heq, e.apply_symm_apply]; exact hz,
        fun hx => ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩⟩
    rw [heq]; exact hc i
  let ckFun : Fin n → CevianKind := fun i => (hc₀ i).choose
  have hckFun : ∀ i, c₀ i = (ckFun i).toSegment := fun i => (hc₀ i).choose_spec
  classical
  let cks : List CevianKind := (List.ofFn ckFun).dedup
  have hnd : cks.Nodup := List.nodup_dedup _
  have hlen_le : cks.length ≤ n := by
    calc cks.length ≤ (List.ofFn ckFun).length := List.Sublist.length_le (List.dedup_sublist _)
      _ = n := List.length_ofFn
  have hunion : (⋃ i, c₀ i) = ⋃ ck ∈ cks, ck.toSegment := by
    ext p
    simp only [mem_iUnion, hckFun, cks, List.mem_dedup, List.mem_ofFn]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨ckFun i, ⟨i, rfl⟩, hi⟩
    · rintro ⟨_, ⟨i, rfl⟩, hi⟩; exact ⟨i, hi⟩
  have himg : interior T \ ⋃ i, c i = e '' (stdOpenTri \ ⋃ ck ∈ cks, ck.toSegment) := by
    rw [← hunion, ← stdTriHomeo_image_stdOpenTri A B C hT, image_sdiff e.injective]
    congr 1
    ext x
    simp only [c₀, mem_iUnion, mem_image]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨e.symm x, ⟨i, x, hi, rfl⟩, e.apply_symm_apply x⟩
    · rintro ⟨y, ⟨i, z, hz, rfl⟩, rfl⟩
      exact ⟨i, by simpa using hz⟩
  rw [himg, natCard_connectedComponents_homeo_image e] at hmax
  obtain ⟨q₃, habc, hreg, hinter⟩ := cevian_std_region_and_inter_formula cks hnd
  have hpair_le := pair_sum_le_sq_div_three
    (cks.filter fun ck => ck.vertex == 0).length
    (cks.filter fun ck => ck.vertex == 1).length
    (cks.filter fun ck => ck.vertex == 2).length
  rw [habc] at hpair_le
  have hsq_le : cks.length ^ 2 / 3 ≤ n ^ 2 / 3 :=
    Nat.div_le_div_right (Nat.pow_le_pow_left hlen_le 2)
  -- Equality forces `cks.length = n`, `q₃ = 0`, and `a * b + b * c + c * a = n ^ 2 / 3`!
  have hlen_eq : cks.length = n := by omega
  have hq₃_zero : q₃ = 0 := by omega
  have hprod_eq :
      (cks.filter fun ck => ck.vertex == 0).length *
        (cks.filter fun ck => ck.vertex == 1).length +
      (cks.filter fun ck => ck.vertex == 1).length *
        (cks.filter fun ck => ck.vertex == 2).length +
      (cks.filter fun ck => ck.vertex == 2).length *
        (cks.filter fun ck => ck.vertex == 0).length = n ^ 2 / 3 := by omega
  rw [hq₃_zero, mul_zero, add_zero, hprod_eq] at hinter
  -- Since `cks.length = (List.ofFn ckFun).length`, `ckFun` is injective!
  have hck_inj : Function.Injective ckFun := by
    have hnd_ofFn : (List.ofFn ckFun).Nodup := by
      have hsub := List.dedup_sublist (List.ofFn ckFun)
      have hlen_ofFn : cks.length = (List.ofFn ckFun).length := by rw [hlen_eq, List.length_ofFn]
      exact (List.Sublist.eq_of_length hsub hlen_ofFn) ▸ hnd
    intro i j hij
    have hidx := List.nodup_iff_injective_getElem.mp hnd_ofFn
      (a₁ := ⟨i.1, by simp⟩) (a₂ := ⟨j.1, by simp⟩) (by simpa using hij)
    exact Fin.ext (congrArg (fun x : Fin (List.ofFn ckFun).length => x.1) hidx)
  -- Therefore the intersection set in `interior T` is the image under `e` of `I`.
  have hI_img : {X | X ∈ interior T ∧ ∃ i j, i ≠ j ∧ X ∈ c i ∧ X ∈ c j} =
      e '' {X | X ∈ stdOpenTri ∧ ∃ i j : Fin cks.length, i ≠ j ∧
        X ∈ (cks[i]).toSegment ∧ X ∈ (cks[j]).toSegment} := by
    ext X
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨hXT, i, j, hij, hi, hj⟩
      have hX0 : e.symm X ∈ stdOpenTri := by
        rw [← stdTriHomeo_image_stdOpenTri A B C hT] at hXT
        obtain ⟨Y, hY, rfl⟩ := hXT
        simpa [e] using hY
      have hi0 : e.symm X ∈ (ckFun i).toSegment := by
        rw [← hckFun i]; exact mem_image_of_mem e.symm hi
      have hj0 : e.symm X ∈ (ckFun j).toSegment := by
        rw [← hckFun j]; exact mem_image_of_mem e.symm hj
      have hi_mem : ckFun i ∈ cks := by simp [cks, List.mem_dedup]
      have hj_mem : ckFun j ∈ cks := by simp [cks, List.mem_dedup]
      obtain ⟨i', hi', hci'⟩ := List.getElem_of_mem hi_mem
      obtain ⟨j', hj', hcj'⟩ := List.getElem_of_mem hj_mem
      refine ⟨e.symm X, ⟨hX0, ⟨i', hi'⟩, ⟨j', hj'⟩, ?_, hci'.symm ▸ hi0, hcj'.symm ▸ hj0⟩,
        e.apply_symm_apply X⟩
      intro heq
      have hval : i' = j' := congrArg Fin.val heq
      subst hval
      exact hij (hck_inj (hci'.symm.trans hcj'))
    · rintro ⟨Y, ⟨hY0, i, j, hij, hi, hj⟩, rfl⟩
      have hYT : e Y ∈ interior T := by
        rw [← stdTriHomeo_image_stdOpenTri A B C hT]
        exact mem_image_of_mem e hY0
      have hi_mem : cks[i] ∈ List.ofFn ckFun := List.mem_dedup.mp (List.getElem_mem i.isLt)
      have hj_mem : cks[j] ∈ List.ofFn ckFun := List.mem_dedup.mp (List.getElem_mem j.isLt)
      obtain ⟨i', hci'⟩ := List.mem_ofFn.mp hi_mem
      obtain ⟨j', hcj'⟩ := List.mem_ofFn.mp hj_mem
      refine ⟨hYT, i', j', ?_, ?_, ?_⟩
      · intro heq; subst heq
        have hidx := List.nodup_iff_injective_getElem.mp hnd (hci'.symm.trans hcj')
        exact hij hidx
      · have : Y ∈ c₀ i' := by rw [hckFun i', hci']; exact hi
        obtain ⟨Z, hZ, hZY⟩ := this
        have : e Y = Z := by rw [← hZY, e.apply_symm_apply]
        rwa [this]
      · have : Y ∈ c₀ j' := by rw [hckFun j', hcj']; exact hj
        obtain ⟨Z, hZ, hZY⟩ := this
        have : e Y = Z := by rw [← hZY, e.apply_symm_apply]
        rwa [this]
  rw [hI_img, Set.ncard_image_of_injective _ e.injective, hinter]

private lemma twoFan_upper_region_count (n : ℕ) (hn : 3 ≤ n) (K : Set (ℝ × ℝ))
    (hpts_K : ∀ X ∈ twoFanPts n, X ∈ K)
    (hpair_pos :
      (((List.range ((n - 1) / 2)).map fun i => twoFanLineP n (i + 1)) ++
        ((List.range ((n - 1) / 2)).map fun i => twoFanLineQ n (i + 1))).Pairwise
          (fun L₁ L₂ => L₁.carrier ≠ L₂.carrier)) :
    let k := (n - 1) / 2
    let ls_pos : List AffineLine2 :=
      ((List.range k).map fun i => twoFanLineP n (i + 1)) ++
      ((List.range k).map fun i => twoFanLineQ n (i + 1))
    let U_pos : Set (ℝ × ℝ) := K ∩ {X | 0 < X.2}
    let I_pos : Set (ℝ × ℝ) :=
      {X | 0 < X.2 ∧ ∃ s < n, ∃ t < n, X ∈ twoFanRayP n s ∧ X ∈ twoFanRayQ n t}
    1 + ls_pos.length +
        ∑ idx : Fin ls_pos.length,
          ((ls_pos[idx]).carrier ∩ U_pos ∩
            ⋃ j : Fin ls_pos.length, ⋃ (_ : j < idx), (ls_pos[j]).carrier).ncard =
      1 + 2 * k + I_pos.ncard := by
  intro k ls_pos U_pos I_pos
  let upperP : List AffineLine2 := (List.range k).map fun i => twoFanLineP n (i + 1)
  let upperQ : List AffineLine2 := (List.range k).map fun i => twoFanLineQ n (i + 1)
  have hls_pos_len : ls_pos.length = 2 * k := by simp [ls_pos]; omega
  obtain ⟨hI₁_fin, hsum⟩ := sum_seq_inter_eq_sum_deg_sub_one U_pos ls_pos hpair_pos
  classical
  let F₁ : Finset (ℝ × ℝ) := hI₁_fin.toFinset
  have hF₁_raw : (F₁ : Set (ℝ × ℝ)) =
      {X | X ∈ U_pos ∧ ∃ i j : Fin ls_pos.length, i ≠ j ∧
        X ∈ (ls_pos[i]).carrier ∧ X ∈ (ls_pos[j]).carrier} := hI₁_fin.coe_toFinset
  rw [hsum F₁ hF₁_raw]
  suffices hsum_eq : (∑ X ∈ F₁,
      ({i : Fin ls_pos.length | X ∈ (ls_pos[i]).carrier}.ncard - 1)) = I_pos.ncard by
    rw [hsum_eq, hls_pos_len]
  have hpair_get : ∀ i j : Fin ls_pos.length, i < j → (ls_pos[i]).carrier ≠ (ls_pos[j]).carrier :=
    fun i j hij => List.pairwise_iff_getElem.mp hpair_pos i.1 j.1 i.isLt j.isLt hij
  have hF₁_eq : (F₁ : Set (ℝ × ℝ)) = I_pos := by
    rw [hF₁_raw]
    ext X
    simp only [I_pos, mem_ofPred_eq]
    constructor
    · rintro ⟨hXU, j, idx, hne, hj, hidx⟩
      have hy : 0 < X.2 := hXU.2
      have hdisjP : ∀ i₁ i₂ : ℕ, i₁ < k → i₂ < k → i₁ ≠ i₂ →
          X ∈ (twoFanLineP n (i₁ + 1)).carrier → X ∈ (twoFanLineP n (i₂ + 1)).carrier → False := by
        intro i₁ i₂ hi₁ hi₂ hne' h1 h2
        have hP1 : (-1, 0) ∈ (twoFanLineP n (i₁ + 1)).carrier := by
          simp [twoFanLineP, AffineLine2.carrier, AffineLine2.eval]
        have hP2 : (-1, 0) ∈ (twoFanLineP n (i₂ + 1)).carrier := by
          simp [twoFanLineP, AffineLine2.carrier, AffineLine2.eval]
        have hLne : (twoFanLineP n (i₁ + 1)).carrier ≠ (twoFanLineP n (i₂ + 1)).carrier := by
          intro heq
          have h := twoFanLineP_inj_upper (n := n) (by omega) (by omega) (by omega) (by omega) heq
          omega
        have hXP := AffineLine2.inter_subsingleton hLne ⟨h1, h2⟩ ⟨hP1, hP2⟩
        rw [hXP] at hy; norm_num at hy
      have hdisjQ : ∀ i₁ i₂ : ℕ, i₁ < k → i₂ < k → i₁ ≠ i₂ →
          X ∈ (twoFanLineQ n (i₁ + 1)).carrier → X ∈ (twoFanLineQ n (i₂ + 1)).carrier → False := by
        intro i₁ i₂ hi₁ hi₂ hne' h1 h2
        have hQ1 : (1, 0) ∈ (twoFanLineQ n (i₁ + 1)).carrier := by
          simp [twoFanLineQ, AffineLine2.carrier, AffineLine2.eval]
        have hQ2 : (1, 0) ∈ (twoFanLineQ n (i₂ + 1)).carrier := by
          simp [twoFanLineQ, AffineLine2.carrier, AffineLine2.eval]
        have hLne : (twoFanLineQ n (i₁ + 1)).carrier ≠ (twoFanLineQ n (i₂ + 1)).carrier := by
          intro heq
          have h := twoFanLineQ_inj_upper (n := n) (by omega) (by omega) (by omega) (by omega) heq
          omega
        have hXQ := AffineLine2.inter_subsingleton hLne ⟨h1, h2⟩ ⟨hQ1, hQ2⟩
        rw [hXQ] at hy; norm_num at hy
      have hup : upperP.length = k := by simp [upperP]
      by_cases hjP : j.1 < k
      · have hj_eq : ls_pos[j] = twoFanLineP n (j.1 + 1) := by
          simp [ls_pos, List.getElem_append_left (hup.symm ▸ hjP), upperP]
        by_cases hidxP : idx.1 < k
        · have hidx_eq : ls_pos[idx] = twoFanLineP n (idx.1 + 1) := by
            simp [ls_pos, List.getElem_append_left (hup.symm ▸ hidxP), upperP]
          exact absurd (hdisjP j.1 idx.1 hjP hidxP (fun h => hne (Fin.ext h))
            (hj_eq ▸ hj) (hidx_eq ▸ hidx)) False.elim
        · have hidx_eq : ls_pos[idx] = twoFanLineQ n (idx.1 - k + 1) := by
            have hge : upperP.length ≤ idx.1 := by omega
            simp [ls_pos, List.getElem_append_right hge, upperP, hup]
          refine ⟨hy, j.1 + 1, by omega, idx.1 - k + 1, by omega, ?_, ?_⟩
          · have hk_def : k = (n - 1) / 2 := rfl
            have heq := Set.ext_iff.mp (twoFanRayP_inter_upper (n := n) (s := j.1 + 1)
              (by omega) (by omega)) X
            exact (heq.mpr ⟨hj_eq ▸ hj, hy⟩).1
          · have hk_def : k = (n - 1) / 2 := rfl
            have heq := Set.ext_iff.mp (twoFanRayQ_inter_upper (n := n) (t := idx.1 - k + 1)
              (by omega) (by omega)) X
            exact (heq.mpr ⟨hidx_eq ▸ hidx, hy⟩).1
      · have hj_ge : upperP.length ≤ j.1 := by omega
        have hj_eq : ls_pos[j] = twoFanLineQ n (j.1 - k + 1) := by
          simp [ls_pos, List.getElem_append_right hj_ge, upperP, hup]
        by_cases hidxP : idx.1 < k
        · have hidx_eq : ls_pos[idx] = twoFanLineP n (idx.1 + 1) := by
            simp [ls_pos, List.getElem_append_left (hup.symm ▸ hidxP), upperP]
          refine ⟨hy, idx.1 + 1, by omega, j.1 - k + 1, by omega, ?_, ?_⟩
          · have hk_def : k = (n - 1) / 2 := rfl
            have heq := Set.ext_iff.mp (twoFanRayP_inter_upper (n := n) (s := idx.1 + 1)
              (by omega) (by omega)) X
            exact (heq.mpr ⟨hidx_eq ▸ hidx, hy⟩).1
          · have hk_def : k = (n - 1) / 2 := rfl
            have heq := Set.ext_iff.mp (twoFanRayQ_inter_upper (n := n) (t := j.1 - k + 1)
              (by omega) (by omega)) X
            exact (heq.mpr ⟨hj_eq ▸ hj, hy⟩).1
        · have hidx_ge : upperP.length ≤ idx.1 := by omega
          have hidx_eq : ls_pos[idx] = twoFanLineQ n (idx.1 - k + 1) := by
            simp [ls_pos, List.getElem_append_right hidx_ge, upperP, hup]
          exact absurd (hdisjQ (j.1 - k) (idx.1 - k) (by omega) (by omega)
            (fun h => hne (Fin.ext (by omega))) (hj_eq ▸ hj) (hidx_eq ▸ hidx)) False.elim
    · rintro ⟨hy, s, hs, t, ht, hXs, hXt⟩
      have hXK : X ∈ K := hpts_K X (Or.inr ⟨hy.ne', s, hs, t, ht, hXs, hXt⟩)
      have hs0 : 0 < s := by
        by_contra h0; push Not at h0
        obtain ⟨r, _, rfl⟩ := hXs; simp [Nat.le_zero.mp h0, Real.sin_pi] at hy
      have hs2 : 2 * s < n := by
        by_contra hge; push Not at hge
        obtain ⟨r, hr, rfl⟩ := hXs
        rcases eq_or_lt_of_le hge with heq | hlt
        · have harg : Real.pi - 2 * Real.pi * s / n = 0 := by
            have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
            have h2s : 2 * (s : ℝ) = n := by exact_mod_cast heq.symm
            rw [← h2s]; field_simp [hn0]; ring
          simp [harg] at hy
        · have := sin_pi_sub_angle_neg hlt hs; nlinarith
      have ht0 : 0 < t := by
        by_contra h0; push Not at h0
        obtain ⟨r, _, rfl⟩ := hXt; simp [Nat.le_zero.mp h0] at hy
      have ht2 : 2 * t < n := by
        by_contra hge; push Not at hge
        obtain ⟨r, hr, rfl⟩ := hXt
        rcases eq_or_lt_of_le hge with heq | hlt
        · have harg : 2 * Real.pi * t / n = Real.pi := by
            have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
            have h2t : 2 * (t : ℝ) = n := by exact_mod_cast heq.symm
            rw [← h2t]; field_simp [hn0]
          simp [harg, Real.sin_pi] at hy
        · have := sin_angle_neg hlt ht; nlinarith
      have hup : upperP.length = k := by simp [upperP]
      let j : Fin ls_pos.length := ⟨s - 1, by omega⟩
      let idx : Fin ls_pos.length := ⟨k + (t - 1), by omega⟩
      refine ⟨⟨hXK, hy⟩, j, idx,
        fun h => by have := congrArg Fin.val h; dsimp [j, idx] at this; omega, ?_, ?_⟩
      · have : ls_pos[j] = twoFanLineP n s := by
          simp [j, ls_pos, List.getElem_append_left (show s - 1 < upperP.length by omega),
            upperP, show s - 1 + 1 = s by omega]
        rw [this]; exact twoFanRayP_subset_line n s hXs
      · have : ls_pos[idx] = twoFanLineQ n t := by
          simp [idx, ls_pos, List.getElem_append_right (show upperP.length ≤ k + (t - 1) by omega),
            upperP, hup, show t - 1 + 1 = t by omega]
        rw [this]; exact twoFanRayQ_subset_line n t hXt
  have hdeg2 : ∀ X ∈ F₁,
      (Finset.univ.filter fun i : Fin ls_pos.length => X ∈ (ls_pos[i]).carrier).card = 2 := by
    intro X hXF
    have hXI : X ∈ I_pos := hF₁_eq ▸ Finset.mem_coe.mpr hXF
    obtain ⟨hy, s, hs, t, ht, hXs, hXt⟩ := hXI
    have hA_le : ∀ i₁ i₂ : Fin ls_pos.length,
        X ∈ (ls_pos[i₁]).carrier → X ∈ (ls_pos[i₂]).carrier →
        (i₁.1 < k ∧ i₂.1 < k ∨ k ≤ i₁.1 ∧ k ≤ i₂.1) → i₁ = i₂ := by
      intro i₁ i₂ h1 h2 hsame
      by_contra hne
      have hup : upperP.length = k := by simp [upperP]
      rcases hsame with ⟨h1k, h2k⟩ | ⟨h1k, h2k⟩
      · have heq1 : ls_pos[i₁] = twoFanLineP n (i₁.1 + 1) := by
          simp [ls_pos, List.getElem_append_left (hup.symm ▸ h1k), upperP]
        have heq2 : ls_pos[i₂] = twoFanLineP n (i₂.1 + 1) := by
          simp [ls_pos, List.getElem_append_left (hup.symm ▸ h2k), upperP]
        have hP1 : (-1, 0) ∈ (ls_pos[i₁]).carrier := by
          rw [heq1]; simp [twoFanLineP, AffineLine2.carrier, AffineLine2.eval]
        have hP2 : (-1, 0) ∈ (ls_pos[i₂]).carrier := by
          rw [heq2]; simp [twoFanLineP, AffineLine2.carrier, AffineLine2.eval]
        have hLne : (ls_pos[i₁]).carrier ≠ (ls_pos[i₂]).carrier := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hpair_get i₁ i₂ hlt
          · exact (hpair_get i₂ i₁ hgt).symm
        have hXP := AffineLine2.inter_subsingleton hLne ⟨h1, h2⟩ ⟨hP1, hP2⟩
        rw [hXP] at hy; norm_num at hy
      · have heq1 : ls_pos[i₁] = twoFanLineQ n (i₁.1 - k + 1) := by
          simp [ls_pos, List.getElem_append_right (hup.symm ▸ h1k), upperP, hup]
        have heq2 : ls_pos[i₂] = twoFanLineQ n (i₂.1 - k + 1) := by
          simp [ls_pos, List.getElem_append_right (hup.symm ▸ h2k), upperP, hup]
        have hQ1 : (1, 0) ∈ (ls_pos[i₁]).carrier := by
          rw [heq1]; simp [twoFanLineQ, AffineLine2.carrier, AffineLine2.eval]
        have hQ2 : (1, 0) ∈ (ls_pos[i₂]).carrier := by
          rw [heq2]; simp [twoFanLineQ, AffineLine2.carrier, AffineLine2.eval]
        have hLne : (ls_pos[i₁]).carrier ≠ (ls_pos[i₂]).carrier := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hpair_get i₁ i₂ hlt
          · exact (hpair_get i₂ i₁ hgt).symm
        have hXQ := AffineLine2.inter_subsingleton hLne ⟨h1, h2⟩ ⟨hQ1, hQ2⟩
        rw [hXQ] at hy; norm_num at hy
    let A := Finset.univ.filter fun i : Fin ls_pos.length => X ∈ (ls_pos[i]).carrier
    have hge2 : 2 ≤ A.card := by
      have hXraw := hF₁_raw ▸ Finset.mem_coe.mpr hXF
      obtain ⟨_, j, idx, hne, hj, hidx⟩ := hXraw
      exact Finset.one_lt_card.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩,
        idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx⟩, hne⟩
    have hle2 : A.card ≤ 2 := by
      let side : Fin ls_pos.length → Bool := fun i => decide (i.1 < k)
      have hinj : Set.InjOn side (A : Set (Fin ls_pos.length)) := by
        intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_coe, A, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        apply hA_le i₁ i₂ hi₁ hi₂
        by_cases h1 : i₁.1 < k <;> by_cases h2 : i₂.1 < k <;> simp [side, h1, h2] at heq
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨not_lt.mp h1, not_lt.mp h2⟩
      calc A.card = (A.image side).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset Bool).card := Finset.card_le_card (Finset.subset_univ _)
        _ = 2 := by decide
    exact le_antisymm hle2 hge2
  have hsum1 : (∑ X ∈ F₁,
      ({i : Fin ls_pos.length | X ∈ (ls_pos[i]).carrier}.ncard - 1)) = F₁.card := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun X hXF => ?_
    have hnc : ({i : Fin ls_pos.length | X ∈ (ls_pos[i]).carrier} : Set _).ncard =
        (Finset.univ.filter fun i : Fin ls_pos.length => X ∈ (ls_pos[i]).carrier).card := by
      rw [show ({i : Fin ls_pos.length | X ∈ (ls_pos[i]).carrier} : Set _) =
          ((Finset.univ.filter fun i : Fin ls_pos.length => X ∈ (ls_pos[i]).carrier) : Set _) by
        ext i; simp, Set.ncard_coe_finset]
    rw [hnc, hdeg2 X hXF]
  rw [hsum1, ← Set.ncard_coe_finset, hF₁_eq]

private lemma twoFan_lower_region_count (n : ℕ) (hn : 3 ≤ n) (K : Set (ℝ × ℝ))
    (hpts_K : ∀ X ∈ twoFanPts n, X ∈ K)
    (hpair_neg :
      (((List.range ((n - 1) / 2)).map fun i => twoFanLineP n (n - 1 - i)) ++
        ((List.range ((n - 1) / 2)).map fun i => twoFanLineQ n (n - 1 - i))).Pairwise
          (fun L₁ L₂ => L₁.carrier ≠ L₂.carrier)) :
    let k := (n - 1) / 2
    let ls_neg : List AffineLine2 :=
      ((List.range k).map fun i => twoFanLineP n (n - 1 - i)) ++
      ((List.range k).map fun i => twoFanLineQ n (n - 1 - i))
    let U_neg : Set (ℝ × ℝ) := K ∩ {X | X.2 < 0}
    let I_neg : Set (ℝ × ℝ) :=
      {X | X.2 < 0 ∧ ∃ s < n, ∃ t < n, X ∈ twoFanRayP n s ∧ X ∈ twoFanRayQ n t}
    1 + ls_neg.length +
        ∑ idx : Fin ls_neg.length,
          ((ls_neg[idx]).carrier ∩ U_neg ∩
            ⋃ j : Fin ls_neg.length, ⋃ (_ : j < idx), (ls_neg[j]).carrier).ncard =
      1 + 2 * k + I_neg.ncard := by
  intro k ls_neg U_neg I_neg
  let lowerP : List AffineLine2 := (List.range k).map fun i => twoFanLineP n (n - 1 - i)
  let lowerQ : List AffineLine2 := (List.range k).map fun i => twoFanLineQ n (n - 1 - i)
  have hls_neg_len : ls_neg.length = 2 * k := by simp [ls_neg]; omega
  obtain ⟨hI₂_fin, hsum⟩ := sum_seq_inter_eq_sum_deg_sub_one U_neg ls_neg hpair_neg
  classical
  let F₂ : Finset (ℝ × ℝ) := hI₂_fin.toFinset
  have hF₂_raw : (F₂ : Set (ℝ × ℝ)) =
      {X | X ∈ U_neg ∧ ∃ i j : Fin ls_neg.length, i ≠ j ∧
        X ∈ (ls_neg[i]).carrier ∧ X ∈ (ls_neg[j]).carrier} := hI₂_fin.coe_toFinset
  rw [hsum F₂ hF₂_raw]
  suffices hsum_eq : (∑ X ∈ F₂,
      ({i : Fin ls_neg.length | X ∈ (ls_neg[i]).carrier}.ncard - 1)) = I_neg.ncard by
    rw [hsum_eq, hls_neg_len]
  have hpair_get : ∀ i j : Fin ls_neg.length, i < j → (ls_neg[i]).carrier ≠ (ls_neg[j]).carrier :=
    fun i j hij => List.pairwise_iff_getElem.mp hpair_neg i.1 j.1 i.isLt j.isLt hij
  have hF₂_eq : (F₂ : Set (ℝ × ℝ)) = I_neg := by
    rw [hF₂_raw]
    ext X
    simp only [I_neg, mem_ofPred_eq]
    constructor
    · rintro ⟨hXU, j, idx, hne, hj, hidx⟩
      have hy : X.2 < 0 := hXU.2
      have hdisjP : ∀ i₁ i₂ : ℕ, i₁ < k → i₂ < k → i₁ ≠ i₂ →
          X ∈ (twoFanLineP n (n - 1 - i₁)).carrier →
          X ∈ (twoFanLineP n (n - 1 - i₂)).carrier → False := by
        intro i₁ i₂ hi₁ hi₂ hne' h1 h2
        have hP1 : (-1, 0) ∈ (twoFanLineP n (n - 1 - i₁)).carrier := by
          simp [twoFanLineP, AffineLine2.carrier, AffineLine2.eval]
        have hP2 : (-1, 0) ∈ (twoFanLineP n (n - 1 - i₂)).carrier := by
          simp [twoFanLineP, AffineLine2.carrier, AffineLine2.eval]
        have hLne : (twoFanLineP n (n - 1 - i₁)).carrier ≠
            (twoFanLineP n (n - 1 - i₂)).carrier := by
          intro heq
          have h := twoFanLineP_inj_lower (n := n) (by omega) (by omega) (by omega) (by omega) heq
          omega
        have hXP := AffineLine2.inter_subsingleton hLne ⟨h1, h2⟩ ⟨hP1, hP2⟩
        rw [hXP] at hy; norm_num at hy
      have hdisjQ : ∀ i₁ i₂ : ℕ, i₁ < k → i₂ < k → i₁ ≠ i₂ →
          X ∈ (twoFanLineQ n (n - 1 - i₁)).carrier →
          X ∈ (twoFanLineQ n (n - 1 - i₂)).carrier → False := by
        intro i₁ i₂ hi₁ hi₂ hne' h1 h2
        have hQ1 : (1, 0) ∈ (twoFanLineQ n (n - 1 - i₁)).carrier := by
          simp [twoFanLineQ, AffineLine2.carrier, AffineLine2.eval]
        have hQ2 : (1, 0) ∈ (twoFanLineQ n (n - 1 - i₂)).carrier := by
          simp [twoFanLineQ, AffineLine2.carrier, AffineLine2.eval]
        have hLne : (twoFanLineQ n (n - 1 - i₁)).carrier ≠
            (twoFanLineQ n (n - 1 - i₂)).carrier := by
          intro heq
          have h := twoFanLineQ_inj_lower (n := n) (by omega) (by omega) (by omega) (by omega) heq
          omega
        have hXQ := AffineLine2.inter_subsingleton hLne ⟨h1, h2⟩ ⟨hQ1, hQ2⟩
        rw [hXQ] at hy; norm_num at hy
      have hlo : lowerP.length = k := by simp [lowerP]
      by_cases hjP : j.1 < k
      · have hj_eq : ls_neg[j] = twoFanLineP n (n - 1 - j.1) := by
          simp [ls_neg, List.getElem_append_left (hlo.symm ▸ hjP), lowerP]
        by_cases hidxP : idx.1 < k
        · have hidx_eq : ls_neg[idx] = twoFanLineP n (n - 1 - idx.1) := by
            simp [ls_neg, List.getElem_append_left (hlo.symm ▸ hidxP), lowerP]
          exact absurd (hdisjP j.1 idx.1 hjP hidxP (fun h => hne (Fin.ext h))
            (hj_eq ▸ hj) (hidx_eq ▸ hidx)) False.elim
        · have hidx_eq : ls_neg[idx] = twoFanLineQ n (n - 1 - (idx.1 - k)) := by
            have hge : lowerP.length ≤ idx.1 := by omega
            simp [ls_neg, List.getElem_append_right hge, lowerP, hlo]
          refine ⟨hy, n - 1 - j.1, by omega, n - 1 - (idx.1 - k), by omega, ?_, ?_⟩
          · have hk_def : k = (n - 1) / 2 := rfl
            have heq := Set.ext_iff.mp (twoFanRayP_inter_lower (n := n) (s := n - 1 - j.1)
              (by omega) (by omega)) X
            exact (heq.mpr ⟨hj_eq ▸ hj, hy⟩).1
          · have hk_def : k = (n - 1) / 2 := rfl
            have heq := Set.ext_iff.mp (twoFanRayQ_inter_lower (n := n) (t := n - 1 - (idx.1 - k))
              (by omega) (by omega)) X
            exact (heq.mpr ⟨hidx_eq ▸ hidx, hy⟩).1
      · have hj_ge : lowerP.length ≤ j.1 := by omega
        have hj_eq : ls_neg[j] = twoFanLineQ n (n - 1 - (j.1 - k)) := by
          simp [ls_neg, List.getElem_append_right hj_ge, lowerP, hlo]
        by_cases hidxP : idx.1 < k
        · have hidx_eq : ls_neg[idx] = twoFanLineP n (n - 1 - idx.1) := by
            simp [ls_neg, List.getElem_append_left (hlo.symm ▸ hidxP), lowerP]
          refine ⟨hy, n - 1 - idx.1, by omega, n - 1 - (j.1 - k), by omega, ?_, ?_⟩
          · have hk_def : k = (n - 1) / 2 := rfl
            have heq := Set.ext_iff.mp (twoFanRayP_inter_lower (n := n) (s := n - 1 - idx.1)
              (by omega) (by omega)) X
            exact (heq.mpr ⟨hidx_eq ▸ hidx, hy⟩).1
          · have hk_def : k = (n - 1) / 2 := rfl
            have heq := Set.ext_iff.mp (twoFanRayQ_inter_lower (n := n) (t := n - 1 - (j.1 - k))
              (by omega) (by omega)) X
            exact (heq.mpr ⟨hj_eq ▸ hj, hy⟩).1
        · have hidx_ge : lowerP.length ≤ idx.1 := by omega
          have hidx_eq : ls_neg[idx] = twoFanLineQ n (n - 1 - (idx.1 - k)) := by
            simp [ls_neg, List.getElem_append_right hidx_ge, lowerP, hlo]
          exact absurd (hdisjQ (j.1 - k) (idx.1 - k) (by omega) (by omega)
            (fun h => hne (Fin.ext (by omega))) (hj_eq ▸ hj) (hidx_eq ▸ hidx)) False.elim
    · rintro ⟨hy, s, hs, t, ht, hXs, hXt⟩
      have hXK : X ∈ K := hpts_K X (Or.inr ⟨hy.ne, s, hs, t, ht, hXs, hXt⟩)
      have hs1 : n < 2 * s := by
        by_contra hle; push Not at hle
        obtain ⟨r, hr, rfl⟩ := hXs
        rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs0
        · simp [Real.sin_pi] at hy
        · rcases eq_or_lt_of_le hle with heq | hlt
          · have harg : Real.pi - 2 * Real.pi * s / n = 0 := by
              have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
              have h2s : 2 * (s : ℝ) = n := by exact_mod_cast heq
              rw [← h2s]; field_simp [hn0]; ring
            simp [harg] at hy
          · have := sin_pi_sub_angle_pos hs0 hlt; nlinarith
      have ht1 : n < 2 * t := by
        by_contra hle; push Not at hle
        obtain ⟨r, hr, rfl⟩ := hXt
        rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht0
        · simp at hy
        · rcases eq_or_lt_of_le hle with heq | hlt
          · have harg : 2 * Real.pi * t / n = Real.pi := by
              have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
              have h2t : 2 * (t : ℝ) = n := by exact_mod_cast heq
              rw [← h2t]; field_simp [hn0]
            simp [harg, Real.sin_pi] at hy
          · have := sin_angle_pos ht0 hlt; nlinarith
      have hlo : lowerP.length = k := by simp [lowerP]
      let j : Fin ls_neg.length := ⟨n - 1 - s, by omega⟩
      let idx : Fin ls_neg.length := ⟨k + (n - 1 - t), by omega⟩
      refine ⟨⟨hXK, hy⟩, j, idx,
        fun h => by have := congrArg Fin.val h; dsimp [j, idx] at this; omega, ?_, ?_⟩
      · have : ls_neg[j] = twoFanLineP n s := by
          simp [j, ls_neg, List.getElem_append_left (show n - 1 - s < lowerP.length by omega),
            lowerP, show n - 1 - (n - 1 - s) = s by omega]
        rw [this]; exact twoFanRayP_subset_line n s hXs
      · have : ls_neg[idx] = twoFanLineQ n t := by
          simp [idx, ls_neg, List.getElem_append_right
            (show lowerP.length ≤ k + (n - 1 - t) by omega),
            lowerP, hlo, show n - 1 - (n - 1 - t) = t by omega]
        rw [this]; exact twoFanRayQ_subset_line n t hXt
  have hdeg2 : ∀ X ∈ F₂,
      (Finset.univ.filter fun i : Fin ls_neg.length => X ∈ (ls_neg[i]).carrier).card = 2 := by
    intro X hXF
    have hXI : X ∈ I_neg := hF₂_eq ▸ Finset.mem_coe.mpr hXF
    obtain ⟨hy, s, hs, t, ht, hXs, hXt⟩ := hXI
    have hA_le : ∀ i₁ i₂ : Fin ls_neg.length,
        X ∈ (ls_neg[i₁]).carrier → X ∈ (ls_neg[i₂]).carrier →
        (i₁.1 < k ∧ i₂.1 < k ∨ k ≤ i₁.1 ∧ k ≤ i₂.1) → i₁ = i₂ := by
      intro i₁ i₂ h1 h2 hsame
      by_contra hne
      have hlo : lowerP.length = k := by simp [lowerP]
      rcases hsame with ⟨h1k, h2k⟩ | ⟨h1k, h2k⟩
      · have heq1 : ls_neg[i₁] = twoFanLineP n (n - 1 - i₁.1) := by
          simp [ls_neg, List.getElem_append_left (hlo.symm ▸ h1k), lowerP]
        have heq2 : ls_neg[i₂] = twoFanLineP n (n - 1 - i₂.1) := by
          simp [ls_neg, List.getElem_append_left (hlo.symm ▸ h2k), lowerP]
        have hP1 : (-1, 0) ∈ (ls_neg[i₁]).carrier := by
          rw [heq1]; simp [twoFanLineP, AffineLine2.carrier, AffineLine2.eval]
        have hP2 : (-1, 0) ∈ (ls_neg[i₂]).carrier := by
          rw [heq2]; simp [twoFanLineP, AffineLine2.carrier, AffineLine2.eval]
        have hLne : (ls_neg[i₁]).carrier ≠ (ls_neg[i₂]).carrier := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hpair_get i₁ i₂ hlt
          · exact (hpair_get i₂ i₁ hgt).symm
        have hXP := AffineLine2.inter_subsingleton hLne ⟨h1, h2⟩ ⟨hP1, hP2⟩
        rw [hXP] at hy; norm_num at hy
      · have heq1 : ls_neg[i₁] = twoFanLineQ n (n - 1 - (i₁.1 - k)) := by
          simp [ls_neg, List.getElem_append_right (hlo.symm ▸ h1k), lowerP, hlo]
        have heq2 : ls_neg[i₂] = twoFanLineQ n (n - 1 - (i₂.1 - k)) := by
          simp [ls_neg, List.getElem_append_right (hlo.symm ▸ h2k), lowerP, hlo]
        have hQ1 : (1, 0) ∈ (ls_neg[i₁]).carrier := by
          rw [heq1]; simp [twoFanLineQ, AffineLine2.carrier, AffineLine2.eval]
        have hQ2 : (1, 0) ∈ (ls_neg[i₂]).carrier := by
          rw [heq2]; simp [twoFanLineQ, AffineLine2.carrier, AffineLine2.eval]
        have hLne : (ls_neg[i₁]).carrier ≠ (ls_neg[i₂]).carrier := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hpair_get i₁ i₂ hlt
          · exact (hpair_get i₂ i₁ hgt).symm
        have hXQ := AffineLine2.inter_subsingleton hLne ⟨h1, h2⟩ ⟨hQ1, hQ2⟩
        rw [hXQ] at hy; norm_num at hy
    let A := Finset.univ.filter fun i : Fin ls_neg.length => X ∈ (ls_neg[i]).carrier
    have hge2 : 2 ≤ A.card := by
      have hXraw := hF₂_raw ▸ Finset.mem_coe.mpr hXF
      obtain ⟨_, j, idx, hne, hj, hidx⟩ := hXraw
      exact Finset.one_lt_card.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩,
        idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx⟩, hne⟩
    have hle2 : A.card ≤ 2 := by
      let side : Fin ls_neg.length → Bool := fun i => decide (i.1 < k)
      have hinj : Set.InjOn side (A : Set (Fin ls_neg.length)) := by
        intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_coe, A, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        apply hA_le i₁ i₂ hi₁ hi₂
        by_cases h1 : i₁.1 < k <;> by_cases h2 : i₂.1 < k <;> simp [side, h1, h2] at heq
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨not_lt.mp h1, not_lt.mp h2⟩
      calc A.card = (A.image side).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset Bool).card := Finset.card_le_card (Finset.subset_univ _)
        _ = 2 := by decide
    exact le_antisymm hle2 hge2
  have hsum2 : (∑ X ∈ F₂,
      ({i : Fin ls_neg.length | X ∈ (ls_neg[i]).carrier}.ncard - 1)) = F₂.card := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun X hXF => ?_
    have hnc : ({i : Fin ls_neg.length | X ∈ (ls_neg[i]).carrier} : Set _).ncard =
        (Finset.univ.filter fun i : Fin ls_neg.length => X ∈ (ls_neg[i]).carrier).card := by
      rw [show ({i : Fin ls_neg.length | X ∈ (ls_neg[i]).carrier} : Set _) =
          ((Finset.univ.filter fun i : Fin ls_neg.length => X ∈ (ls_neg[i]).carrier) : Set _) by
        ext i; simp, Set.ncard_coe_finset]
    rw [hnc, hdeg2 X hXF]
  rw [hsum2, ← Set.ncard_coe_finset, hF₂_eq]

private lemma twoFan_odd_bridge_natCard (n : ℕ) (hn : 3 ≤ n) (K V : Set (ℝ × ℝ))
    (hbox1 : {X : ℝ × ℝ | |X.1| < 1 ∧ |X.2| < 1} ⊆ K)
    {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (C₁ : Fin k₁ → Set (ℝ × ℝ)) (C₂ : Fin k₂ → Set (ℝ × ℝ))
    (hC₁o : ∀ i, IsOpen (C₁ i)) (hC₁c : ∀ i, Convex ℝ (C₁ i))
    (hC₁ne : ∀ i, (C₁ i).Nonempty) (hC₁disj : Pairwise fun i₁ i₂ => Disjoint (C₁ i₁) (C₁ i₂))
    (hC₁cov : ⋃ i, C₁ i = (K ∩ {X | 0 < X.2}) \
      ⋃ L ∈ (((List.range ((n - 1) / 2)).map fun i => twoFanLineP n (i + 1)) ++
        ((List.range ((n - 1) / 2)).map fun i => twoFanLineQ n (i + 1))), L.carrier)
    (hC₂o : ∀ j, IsOpen (C₂ j)) (hC₂c : ∀ j, Convex ℝ (C₂ j))
    (hC₂ne : ∀ j, (C₂ j).Nonempty) (hC₂disj : Pairwise fun j₁ j₂ => Disjoint (C₂ j₁) (C₂ j₂))
    (hC₂cov : ⋃ j, C₂ j = (K ∩ {X | X.2 < 0}) \
      ⋃ L ∈ (((List.range ((n - 1) / 2)).map fun i => twoFanLineP n (n - 1 - i)) ++
        ((List.range ((n - 1) / 2)).map fun i => twoFanLineQ n (n - 1 - i))), L.carrier)
    (hC₁_sub : ∀ i, C₁ i ⊆ V) (hC₂_sub : ∀ j, C₂ j ⊆ V)
    (hC₁_y : ∀ i x, x ∈ C₁ i → 0 < x.2) (hC₂_y : ∀ j x, x ∈ C₂ j → x.2 < 0)
    (h12_disj : ∀ i j, Disjoint (C₁ i) (C₂ j))
    (hS_sub : {X : ℝ × ℝ | -1 < X.1 ∧ X.1 < 1 ∧ X.2 = 0} ⊆ V)
    (hV_cov : (⋃ i, C₁ i) ∪ (⋃ j, C₂ j) ∪ {X : ℝ × ℝ | -1 < X.1 ∧ X.1 < 1 ∧ X.2 = 0} = V) :
    Nat.card (ConnectedComponents ↥V) = k₁ + k₂ - 1 := by
  let k := (n - 1) / 2
  let upperP : List AffineLine2 := (List.range k).map fun i => twoFanLineP n (i + 1)
  let upperQ : List AffineLine2 := (List.range k).map fun i => twoFanLineQ n (i + 1)
  let ls_pos : List AffineLine2 := upperP ++ upperQ
  let lowerP : List AffineLine2 := (List.range k).map fun i => twoFanLineP n (n - 1 - i)
  let lowerQ : List AffineLine2 := (List.range k).map fun i => twoFanLineQ n (n - 1 - i)
  let ls_neg : List AffineLine2 := lowerP ++ lowerQ
  let U_pos : Set (ℝ × ℝ) := K ∩ {X | 0 < X.2}
  let U_neg : Set (ℝ × ℝ) := K ∩ {X | X.2 < 0}
  let S : Set (ℝ × ℝ) := {X | -1 < X.1 ∧ X.1 < 1 ∧ X.2 = 0}
  have hrange_ne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  let smin : ℝ := (Finset.range k).inf' hrange_ne fun i =>
    Real.sin (2 * Real.pi * (i + 1 : ℕ) / n)
  have hsmin_pos : 0 < smin := by
    rw [Finset.lt_inf'_iff]
    intro i hi
    rw [Finset.mem_range] at hi
    exact sin_angle_pos (by omega) (by omega)
  have hsmin_le : ∀ i < k, smin ≤ Real.sin (2 * Real.pi * (i + 1 : ℕ) / n) := fun i hi =>
    Finset.inf'_le (fun j => Real.sin (2 * Real.pi * (j + 1 : ℕ) / n))
      (Finset.mem_range.mpr hi)
  let gap : ℝ → ℝ := fun x => min (1 + min 0 x) (1 - max 0 x)
  let δ : ℝ → ℝ := fun x => min (gap x * smin / 4) 1
  have hgap_pos : ∀ x, -1 < x → x < 1 → 0 < gap x := fun x hx1 hx2 => by
    dsimp only [gap]
    exact lt_min (by linarith [lt_min (by norm_num : (-1 : ℝ) < 0) hx1])
      (by linarith [max_lt (by norm_num : (0 : ℝ) < 1) hx2])
  have hδ_pos : ∀ x, -1 < x → x < 1 → 0 < δ x := fun x hx1 hx2 =>
    lt_min (by have := hgap_pos x hx1 hx2; positivity) (by norm_num)
  have hbox_S : ∀ x, -1 < x → x < 1 → ∀ p : ℝ × ℝ,
      min 0 x - gap x / 2 < p.1 → p.1 < max 0 x + gap x / 2 → |p.2| < δ x →
      p ∈ K ∧ (∀ L ∈ ls_pos, p ∉ L.carrier) ∧ (∀ L ∈ ls_neg, p ∉ L.carrier) := by
    intro x hx1 hx2 p hp1 hp2 hp3
    have hg : 0 < gap x := hgap_pos x hx1 hx2
    have hgs : 0 < gap x * smin := mul_pos hg hsmin_pos
    have hp1_gt : gap x / 2 < p.1 + 1 := by
      have : gap x ≤ 1 + min 0 x := min_le_left _ _
      linarith
    have hp1_lt : gap x / 2 < 1 - p.1 := by
      have : gap x ≤ 1 - max 0 x := min_le_right _ _
      linarith
    have hp1_abs : |p.1| < 1 := by rw [abs_lt]; constructor <;> linarith
    have hp2_lt1 : |p.2| < 1 := lt_of_lt_of_le hp3 (min_le_right _ _)
    have hp2_ltg : |p.2| < gap x * smin / 4 := lt_of_lt_of_le hp3 (min_le_left _ _)
    refine ⟨hbox1 ⟨hp1_abs, hp2_lt1⟩, ?_, ?_⟩
    · intro L hL hpL
      simp only [ls_pos, upperP, upperQ, List.mem_append, List.mem_map, List.mem_range] at hL
      rcases hL with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
      · simp only [twoFanLineP, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq] at hpL
        have hsin : smin ≤ Real.sin (Real.pi - 2 * Real.pi * (i + 1 : ℕ) / n) := by
          rw [Real.sin_pi_sub]; exact hsmin_le i hi
        have hcos : |p.2 * Real.cos (Real.pi - 2 * Real.pi * (i + 1 : ℕ) / n)| ≤ |p.2| := by
          rw [abs_mul]
          calc |p.2| * |Real.cos _| ≤ |p.2| * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
            _ = |p.2| := mul_one _
        have hterm1 : gap x * smin / 2 <
            (p.1 + 1) * Real.sin (Real.pi - 2 * Real.pi * (i + 1 : ℕ) / n) := by
          have : gap x / 2 * smin < (p.1 + 1) * smin := mul_lt_mul_of_pos_right hp1_gt hsmin_pos
          have : (p.1 + 1) * smin ≤
              (p.1 + 1) * Real.sin (Real.pi - 2 * Real.pi * (i + 1 : ℕ) / n) :=
            mul_le_mul_of_nonneg_left hsin (by linarith)
          linarith
        have hL : (p.1 + 1) * Real.sin (Real.pi - 2 * Real.pi * (i + 1 : ℕ) / n) =
            p.2 * Real.cos (Real.pi - 2 * Real.pi * (i + 1 : ℕ) / n) := by linear_combination hpL
        have := (abs_le.mp hcos).2
        linarith
      · simp only [twoFanLineQ, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq] at hpL
        have hsin : smin ≤ Real.sin (2 * Real.pi * (j + 1 : ℕ) / n) := hsmin_le j hj
        have hcos : |p.2 * Real.cos (2 * Real.pi * (j + 1 : ℕ) / n)| ≤ |p.2| := by
          rw [abs_mul]
          calc |p.2| * |Real.cos _| ≤ |p.2| * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
            _ = |p.2| := mul_one _
        have hterm1 : gap x * smin / 2 < (1 - p.1) * Real.sin (2 * Real.pi * (j + 1 : ℕ) / n) := by
          have : gap x / 2 * smin < (1 - p.1) * smin := mul_lt_mul_of_pos_right hp1_lt hsmin_pos
          have : (1 - p.1) * smin ≤ (1 - p.1) * Real.sin (2 * Real.pi * (j + 1 : ℕ) / n) :=
            mul_le_mul_of_nonneg_left hsin (by linarith)
          linarith
        have hL : (1 - p.1) * Real.sin (2 * Real.pi * (j + 1 : ℕ) / n) =
            -(p.2 * Real.cos (2 * Real.pi * (j + 1 : ℕ) / n)) := by linear_combination -hpL
        have := (abs_le.mp hcos).1
        linarith
    · intro L hL hpL
      simp only [ls_neg, lowerP, lowerQ, List.mem_append, List.mem_map, List.mem_range] at hL
      rcases hL with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
      · simp only [twoFanLineP, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq] at hpL
        have hsin_eq : Real.sin (Real.pi - 2 * Real.pi * (n - 1 - i : ℕ) / n) =
            -Real.sin (2 * Real.pi * (i + 1 : ℕ) / n) := by
          have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
          have hcast : ((n - 1 - i : ℕ) : ℝ) = (n : ℝ) - ((i + 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
          rw [Real.sin_pi_sub, hcast,
            show 2 * Real.pi * ((n : ℝ) - ((i + 1 : ℕ) : ℝ)) / n =
              2 * Real.pi - 2 * Real.pi * ((i + 1 : ℕ) : ℝ) / n by field_simp [hn0],
            Real.sin_two_pi_sub]
        have hsin : smin ≤ -Real.sin (Real.pi - 2 * Real.pi * (n - 1 - i : ℕ) / n) := by
          rw [hsin_eq, neg_neg]; exact hsmin_le i hi
        have hcos : |p.2 * Real.cos (Real.pi - 2 * Real.pi * (n - 1 - i : ℕ) / n)| ≤ |p.2| := by
          rw [abs_mul]
          calc |p.2| * |Real.cos _| ≤ |p.2| * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
            _ = |p.2| := mul_one _
        have hterm1 : gap x * smin / 2 <
            (p.1 + 1) * (-Real.sin (Real.pi - 2 * Real.pi * (n - 1 - i : ℕ) / n)) := by
          have : gap x / 2 * smin < (p.1 + 1) * smin := mul_lt_mul_of_pos_right hp1_gt hsmin_pos
          have : (p.1 + 1) * smin ≤
              (p.1 + 1) * (-Real.sin (Real.pi - 2 * Real.pi * (n - 1 - i : ℕ) / n)) :=
            mul_le_mul_of_nonneg_left hsin (by linarith)
          linarith
        have hL : (p.1 + 1) * (-Real.sin (Real.pi - 2 * Real.pi * (n - 1 - i : ℕ) / n)) =
            -(p.2 * Real.cos (Real.pi - 2 * Real.pi * (n - 1 - i : ℕ) / n)) := by
          linear_combination -hpL
        have := (abs_le.mp hcos).1
        linarith
      · simp only [twoFanLineQ, AffineLine2.carrier, AffineLine2.eval, mem_ofPred_eq] at hpL
        have hsin_eq : Real.sin (2 * Real.pi * (n - 1 - j : ℕ) / n) =
            -Real.sin (2 * Real.pi * (j + 1 : ℕ) / n) := by
          have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
          have hcast : ((n - 1 - j : ℕ) : ℝ) = (n : ℝ) - ((j + 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
          rw [hcast,
            show 2 * Real.pi * ((n : ℝ) - ((j + 1 : ℕ) : ℝ)) / n =
              2 * Real.pi - 2 * Real.pi * ((j + 1 : ℕ) : ℝ) / n by field_simp [hn0],
            Real.sin_two_pi_sub]
        have hsin : smin ≤ -Real.sin (2 * Real.pi * (n - 1 - j : ℕ) / n) := by
          rw [hsin_eq, neg_neg]; exact hsmin_le j hj
        have hcos : |p.2 * Real.cos (2 * Real.pi * (n - 1 - j : ℕ) / n)| ≤ |p.2| := by
          rw [abs_mul]
          calc |p.2| * |Real.cos _| ≤ |p.2| * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
            _ = |p.2| := mul_one _
        have hterm1 : gap x * smin / 2 <
            (1 - p.1) * (-Real.sin (2 * Real.pi * (n - 1 - j : ℕ) / n)) := by
          have : gap x / 2 * smin < (1 - p.1) * smin := mul_lt_mul_of_pos_right hp1_lt hsmin_pos
          have : (1 - p.1) * smin ≤
              (1 - p.1) * (-Real.sin (2 * Real.pi * (n - 1 - j : ℕ) / n)) :=
            mul_le_mul_of_nonneg_left hsin (by linarith)
          linarith
        have hL : (1 - p.1) * (-Real.sin (2 * Real.pi * (n - 1 - j : ℕ) / n)) =
            p.2 * Real.cos (2 * Real.pi * (n - 1 - j : ℕ) / n) := by linear_combination hpL
        have := (abs_le.mp hcos).2
        linarith
  have hδ0 : 0 < δ 0 := hδ_pos 0 (by norm_num) (by norm_num)
  have hpt_pos : (0, δ 0 / 2) ∈ U_pos \ ⋃ L ∈ ls_pos, L.carrier := by
    have h1 := hbox_S 0 (by norm_num) (by norm_num) (0, δ 0 / 2)
      (by have := hgap_pos 0 (by norm_num) (by norm_num); simp; linarith)
      (by have := hgap_pos 0 (by norm_num) (by norm_num); simp; linarith)
      (by simp [abs_of_pos (half_pos hδ0), half_lt_self hδ0])
    exact ⟨⟨h1.1, half_pos hδ0⟩, by simp only [mem_iUnion, not_exists]; exact h1.2.1⟩
  have hpt_neg : (0, -(δ 0 / 2)) ∈ U_neg \ ⋃ L ∈ ls_neg, L.carrier := by
    have h1 := hbox_S 0 (by norm_num) (by norm_num) (0, -(δ 0 / 2))
      (by have := hgap_pos 0 (by norm_num) (by norm_num); simp; linarith)
      (by have := hgap_pos 0 (by norm_num) (by norm_num); simp; linarith)
      (by simp [abs_of_pos (half_pos hδ0), half_lt_self hδ0])
    exact ⟨⟨h1.1, neg_lt_zero.mpr (half_pos hδ0)⟩,
      by simp only [mem_iUnion, not_exists]; exact h1.2.2⟩
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hC₁cov.symm ▸ hpt_pos)
  obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp (hC₂cov.symm ▸ hpt_neg)
  have hconn_in_C₁ : ∀ R : Set (ℝ × ℝ), IsPreconnected R →
      R ⊆ U_pos \ ⋃ L ∈ ls_pos, L.carrier → (R ∩ C₁ i₀).Nonempty → R ⊆ C₁ i₀ := by
    intro R hRc hRsub ⟨q, hqR, hqi₀⟩ p hpR
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hC₁cov ▸ hRsub hpR)
    by_contra hni
    have hine : i ≠ i₀ := fun h => hni (h ▸ hi)
    let O₁ := C₁ i₀
    let O₂ := ⋃ j ∈ ({j : Fin k₁ | j ≠ i₀} : Set (Fin k₁)), C₁ j
    have hcovR : R ⊆ O₁ ∪ O₂ := by
      intro r hr
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hC₁cov ▸ hRsub hr)
      by_cases hj0 : j = i₀
      · exact Or.inl (by change r ∈ C₁ i₀; rwa [← hj0])
      · exact Or.inr (mem_iUnion₂.mpr ⟨j, hj0, hj⟩)
    obtain ⟨r, _, hr1, hr2⟩ := hRc O₁ O₂ (hC₁o i₀) (isOpen_biUnion fun j _ => hC₁o j)
      hcovR ⟨q, hqR, hqi₀⟩ ⟨p, hpR, mem_iUnion₂.mpr ⟨i, hine, hi⟩⟩
    obtain ⟨j, hj0, hrj⟩ := mem_iUnion₂.mp hr2
    exact (hC₁disj hj0).le_bot ⟨hrj, hr1⟩
  have hconn_in_C₂ : ∀ R : Set (ℝ × ℝ), IsPreconnected R →
      R ⊆ U_neg \ ⋃ L ∈ ls_neg, L.carrier → (R ∩ C₂ j₀).Nonempty → R ⊆ C₂ j₀ := by
    intro R hRc hRsub ⟨q, hqR, hqj₀⟩ p hpR
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hC₂cov ▸ hRsub hpR)
    by_contra hnj
    have hjne : j ≠ j₀ := fun h => hnj (h ▸ hj)
    let O₁ := C₂ j₀
    let O₂ := ⋃ m ∈ ({m : Fin k₂ | m ≠ j₀} : Set (Fin k₂)), C₂ m
    have hcovR : R ⊆ O₁ ∪ O₂ := by
      intro r hr
      obtain ⟨m, hm⟩ := mem_iUnion.mp (hC₂cov ▸ hRsub hr)
      by_cases hm0 : m = j₀
      · exact Or.inl (by change r ∈ C₂ j₀; rwa [← hm0])
      · exact Or.inr (mem_iUnion₂.mpr ⟨m, hm0, hm⟩)
    obtain ⟨r, _, hr1, hr2⟩ := hRc O₁ O₂ (hC₂o j₀) (isOpen_biUnion fun m _ => hC₂o m)
      hcovR ⟨q, hqR, hqj₀⟩ ⟨p, hpR, mem_iUnion₂.mpr ⟨j, hjne, hj⟩⟩
    obtain ⟨m, hm0, hrm⟩ := mem_iUnion₂.mp hr2
    exact (hC₂disj hm0).le_bot ⟨hrm, hr1⟩
  have hseg_pos : ({(0 : ℝ)} ×ˢ Ioo 0 (δ 0)) ⊆ C₁ i₀ := by
    apply hconn_in_C₁ _ ((convex_singleton 0).prod (convex_Ioo 0 (δ 0))).isPreconnected
    · rintro ⟨t, y⟩ ⟨ht, hy1, hy2⟩
      rw [mem_singleton_iff] at ht; subst ht
      have h1 := hbox_S 0 (by norm_num) (by norm_num) (0, y)
        (by have := hgap_pos 0 (by norm_num) (by norm_num); simp; linarith)
        (by have := hgap_pos 0 (by norm_num) (by norm_num); simp; linarith)
        (by simp [abs_of_pos hy1, hy2])
      exact ⟨⟨h1.1, hy1⟩, by simp only [mem_iUnion, not_exists]; exact h1.2.1⟩
    · exact ⟨(0, δ 0 / 2), ⟨rfl, half_pos hδ0, half_lt_self hδ0⟩, hi₀⟩
  have hseg_neg : ({(0 : ℝ)} ×ˢ Ioo (-δ 0) 0) ⊆ C₂ j₀ := by
    apply hconn_in_C₂ _ ((convex_singleton 0).prod (convex_Ioo (-δ 0) 0)).isPreconnected
    · rintro ⟨t, y⟩ ⟨ht, hy1, hy2⟩
      rw [mem_singleton_iff] at ht; subst ht
      have h1 := hbox_S 0 (by norm_num) (by norm_num) (0, y)
        (by have := hgap_pos 0 (by norm_num) (by norm_num); simp; linarith)
        (by have := hgap_pos 0 (by norm_num) (by norm_num); simp; linarith)
        (by simp [abs_of_neg hy2]; linarith)
      exact ⟨⟨h1.1, hy2⟩, by simp only [mem_iUnion, not_exists]; exact h1.2.2⟩
    · exact ⟨(0, -(δ 0 / 2)), ⟨rfl, by linarith, neg_lt_zero.mpr (half_pos hδ0)⟩, hj₀⟩
  have hbox_in_bridge : ∀ x, -1 < x → x < 1 →
      {p : ℝ × ℝ | min 0 x - gap x / 2 < p.1 ∧ p.1 < max 0 x + gap x / 2 ∧ |p.2| < δ x} ⊆
        C₁ i₀ ∪ C₂ j₀ ∪ S := by
    intro x hx1 hx2
    have hδx : 0 < δ x := hδ_pos x hx1 hx2
    have hδle : δ x ≤ δ 0 := by
      dsimp only [δ, gap]
      have h1 : min (1 + min 0 x) (1 - max 0 x) ≤ min (1 + min 0 (0 : ℝ)) (1 - max 0 (0 : ℝ)) := by
        simp
      exact min_le_min_right 1 (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 hsmin_pos.le) (by norm_num))
    let Rx_pos : Set (ℝ × ℝ) := Ioo (min 0 x - gap x / 2) (max 0 x + gap x / 2) ×ˢ Ioo 0 (δ x)
    let Rx_neg : Set (ℝ × ℝ) := Ioo (min 0 x - gap x / 2) (max 0 x + gap x / 2) ×ˢ Ioo (-δ x) 0
    have hRx_pos : Rx_pos ⊆ C₁ i₀ := by
      apply hconn_in_C₁ _ ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected
      · rintro ⟨t, y⟩ ⟨⟨ht1, ht2⟩, ⟨hy1, hy2⟩⟩
        have h1 := hbox_S x hx1 hx2 (t, y) ht1 ht2 (by simp [abs_of_pos hy1, hy2])
        exact ⟨⟨h1.1, hy1⟩, by simp only [mem_iUnion, not_exists]; exact h1.2.1⟩
      · refine ⟨(0, δ x / 2), ⟨⟨?_, ?_⟩, half_pos hδx, half_lt_self hδx⟩,
          hseg_pos ⟨rfl, half_pos hδx, by linarith⟩⟩
        · have := hgap_pos x hx1 hx2; linarith [min_le_left 0 x]
        · have := hgap_pos x hx1 hx2; linarith [le_max_left 0 x]
    have hRx_neg : Rx_neg ⊆ C₂ j₀ := by
      apply hconn_in_C₂ _ ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected
      · rintro ⟨t, y⟩ ⟨⟨ht1, ht2⟩, ⟨hy1, hy2⟩⟩
        have h1 := hbox_S x hx1 hx2 (t, y) ht1 ht2 (by simp [abs_of_neg hy2]; linarith)
        exact ⟨⟨h1.1, hy2⟩, by simp only [mem_iUnion, not_exists]; exact h1.2.2⟩
      · refine ⟨(0, -(δ x / 2)), ⟨⟨?_, ?_⟩, by linarith, neg_lt_zero.mpr (half_pos hδx)⟩,
          hseg_neg ⟨rfl, by linarith, neg_lt_zero.mpr (half_pos hδx)⟩⟩
        · have := hgap_pos x hx1 hx2; linarith [min_le_left 0 x]
        · have := hgap_pos x hx1 hx2; linarith [le_max_left 0 x]
    rintro ⟨t, y⟩ ⟨ht1, ht2, hy⟩
    rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
    · exact Or.inl (Or.inr (hRx_neg ⟨⟨ht1, ht2⟩, by linarith [abs_of_neg hy_neg ▸ hy], hy_neg⟩))
    · refine Or.inr ⟨?_, ?_, rfl⟩
      · have : gap x ≤ 1 + min 0 x := min_le_left _ _; linarith [hgap_pos x hx1 hx2]
      · have : gap x ≤ 1 - max 0 x := min_le_right _ _; linarith [hgap_pos x hx1 hx2]
    · exact Or.inl (Or.inl (hRx_pos ⟨⟨ht1, ht2⟩, hy_pos, abs_of_pos hy_pos ▸ hy⟩))
  have hbridge_open_R2 : IsOpen (C₁ i₀ ∪ C₂ j₀ ∪ S) := by
    rw [isOpen_iff_forall_mem_open]
    rintro p ((hp1 | hp2) | ⟨hx1, hx2, hy0⟩)
    · exact ⟨C₁ i₀, subset_union_left.trans subset_union_left, hC₁o i₀, hp1⟩
    · exact ⟨C₂ j₀, subset_union_right.trans subset_union_left, hC₂o j₀, hp2⟩
    · refine ⟨{q : ℝ × ℝ | min 0 p.1 - gap p.1 / 2 < q.1 ∧
          q.1 < max 0 p.1 + gap p.1 / 2 ∧ |q.2| < δ p.1},
        hbox_in_bridge p.1 hx1 hx2, ?_, ?_⟩
      · exact (isOpen_lt continuous_const continuous_fst).inter
          ((isOpen_lt continuous_fst continuous_const).inter
            (isOpen_lt continuous_snd.abs continuous_const))
      · refine ⟨by linarith [min_le_right 0 p.1, hgap_pos p.1 hx1 hx2],
          by linarith [le_max_right 0 p.1, hgap_pos p.1 hx1 hx2],
          by simp [hy0, hδ_pos p.1 hx1 hx2]⟩
  have hbridge_conn_R2 : IsPreconnected (C₁ i₀ ∪ C₂ j₀ ∪ S) := by
    let B₀ : Set (ℝ × ℝ) := Ioo (min 0 (0 : ℝ) - gap 0 / 2) (max 0 (0 : ℝ) + gap 0 / 2) ×ˢ
      Ioo (-δ 0) (δ 0)
    have hB₀_sub : B₀ ⊆ C₁ i₀ ∪ C₂ j₀ ∪ S := by
      rintro ⟨t, y⟩ ⟨⟨ht1, ht2⟩, ⟨hy1, hy2⟩⟩
      exact hbox_in_bridge 0 (by norm_num) (by norm_num) ⟨ht1, ht2, abs_lt.mpr ⟨hy1, hy2⟩⟩
    have hB₀_conn : IsPreconnected B₀ := ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected
    have hS_conn : IsPreconnected S := by
      have : S = Ioo (-1 : ℝ) 1 ×ˢ {(0 : ℝ)} := by ext ⟨x, y⟩; simp [S, and_assoc]
      rw [this]
      exact ((convex_Ioo (-1 : ℝ) 1).prod (convex_singleton 0)).isPreconnected
    have h1 : IsPreconnected (C₁ i₀ ∪ B₀) :=
      (hC₁c i₀).isPreconnected.union' ⟨(0, δ 0 / 2), hi₀,
        ⟨by simp; linarith [hgap_pos 0 (by norm_num) (by norm_num)],
         by simp; linarith [hgap_pos 0 (by norm_num) (by norm_num)]⟩,
        by linarith, half_lt_self hδ0⟩ hB₀_conn
    have h2 : IsPreconnected ((C₁ i₀ ∪ B₀) ∪ C₂ j₀) :=
      h1.union' ⟨(0, -(δ 0 / 2)), Or.inr ⟨⟨by
          simp; linarith [hgap_pos 0 (by norm_num) (by norm_num)],
        by simp; linarith [hgap_pos 0 (by norm_num) (by norm_num)]⟩,
        by linarith, by linarith⟩, hj₀⟩ (hC₂c j₀).isPreconnected
    have h3 : IsPreconnected (((C₁ i₀ ∪ B₀) ∪ C₂ j₀) ∪ S) :=
      h2.union' ⟨(0, 0), Or.inl (Or.inr ⟨⟨by
          simp; linarith [hgap_pos 0 (by norm_num) (by norm_num)],
        by simp; linarith [hgap_pos 0 (by norm_num) (by norm_num)]⟩,
        neg_lt_zero.mpr hδ0, hδ0⟩), ⟨by norm_num, by norm_num, rfl⟩⟩ hS_conn
    have heq : (((C₁ i₀ ∪ B₀) ∪ C₂ j₀) ∪ S) = C₁ i₀ ∪ C₂ j₀ ∪ S := by
      ext p; constructor
      · rintro (((h | h) | h) | h)
        · exact Or.inl (Or.inl h)
        · exact hB₀_sub h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((h | h) | h)
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
    rwa [heq] at h3
  let U₁ : Fin k₁ → Set ↥V := fun i => Subtype.val ⁻¹' C₁ i
  let U₂ : Fin k₂ → Set ↥V := fun j => Subtype.val ⁻¹' C₂ j
  let Ssub : Set ↥V := Subtype.val ⁻¹' S
  have hU₁_conn : ∀ i, IsPreconnected (U₁ i) := fun i => by
    have himg : Subtype.val '' U₁ i = C₁ i := by
      ext x; simp only [mem_image, Subtype.exists, U₁, mem_preimage]
      exact ⟨fun ⟨_, _, h, heq⟩ => heq ▸ h, fun h => ⟨x, hC₁_sub i h, h, rfl⟩⟩
    exact (Topology.IsInducing.subtypeVal.isPreconnected_image (s := U₁ i)).mp
      (himg.symm ▸ (hC₁c i).isPreconnected)
  have hU₂_conn : ∀ j, IsPreconnected (U₂ j) := fun j => by
    have himg : Subtype.val '' U₂ j = C₂ j := by
      ext x; simp only [mem_image, Subtype.exists, U₂, mem_preimage]
      exact ⟨fun ⟨_, _, h, heq⟩ => heq ▸ h, fun h => ⟨x, hC₂_sub j h, h, rfl⟩⟩
    exact (Topology.IsInducing.subtypeVal.isPreconnected_image (s := U₂ j)).mp
      (himg.symm ▸ (hC₂c j).isPreconnected)
  have hbridge_conn_sub : IsPreconnected (U₁ i₀ ∪ U₂ j₀ ∪ Ssub) := by
    have himg : Subtype.val '' (U₁ i₀ ∪ U₂ j₀ ∪ Ssub) = C₁ i₀ ∪ C₂ j₀ ∪ S := by
      ext x; simp only [mem_image, Subtype.exists, U₁, U₂, Ssub, mem_union, mem_preimage]
      constructor
      · rintro ⟨_, _, h, rfl⟩; exact h
      · intro h
        refine ⟨x, ?_, h, rfl⟩
        rcases h with (h1 | h2) | hS
        · exact hC₁_sub i₀ h1
        · exact hC₂_sub j₀ h2
        · exact hS_sub hS
    exact (Topology.IsInducing.subtypeVal.isPreconnected_image (s := _)).mp
      (himg.symm ▸ hbridge_conn_R2)
  exact natCard_connectedComponents_bridge hk₁ hk₂ U₁ U₂ Ssub
    (fun i => (hC₁o i).preimage continuous_subtype_val)
    (fun j => (hC₂o j).preimage continuous_subtype_val)
    (fun i => let ⟨x, hx⟩ := hC₁ne i; ⟨⟨x, hC₁_sub i hx⟩, hx⟩)
    (fun j => let ⟨x, hx⟩ := hC₂ne j; ⟨⟨x, hC₂_sub j hx⟩, hx⟩)
    hU₁_conn hU₂_conn
    (fun i₁ i₂ h => (hC₁disj h).preimage Subtype.val)
    (fun j₁ j₂ h => (hC₂disj h).preimage Subtype.val)
    (fun i j => (h12_disj i j).preimage Subtype.val)
    (fun i => (Set.disjoint_left.mpr fun x hx1 hxS =>
      by linarith [hC₁_y i x hx1, hxS.2.2]).preimage Subtype.val)
    (fun j => (Set.disjoint_left.mpr fun x hx2 hxS =>
      by linarith [hC₂_y j x hx2, hxS.2.2]).preimage Subtype.val)
    (by
      ext ⟨x, hx⟩
      simp only [U₁, U₂, Ssub, mem_union, mem_iUnion, mem_preimage, mem_univ, iff_true]
      rw [← hV_cov] at hx
      simpa [S, mem_union, mem_iUnion] using hx)
    i₀ j₀
    (by
      have : U₁ i₀ ∪ U₂ j₀ ∪ Ssub = Subtype.val ⁻¹' (C₁ i₀ ∪ C₂ j₀ ∪ S) := by
        ext; simp [U₁, U₂, Ssub]
      rw [this]; exact hbridge_open_R2.preimage continuous_subtype_val)
    hbridge_conn_sub

/-- **Blomberg's conjecture on regions cut out by two equal fans.** Let $n \ge 3$, $P = (-1, 0)$
and $Q = (1, 0)$. From $P$ draw the $n$ closed rays at angles $\pi - 2\pi s/n$ for $0 \le s < n$,
and from $Q$ the $n$ closed rays at angles $2\pi t/n$ for $0 \le t < n$, and let $U$ be the union
of these rays. Then there is a real $R_0$ such that for every real $R \ge R_0$, if $K_R$ is the
convex hull of the points of $U$ on the circle $x^2 + y^2 = R^2$, the interior of $K_R$ minus $U$
has $(n^2 + 8n - 5)/4$ connected components for odd $n$ and $(n^2 + 2n)/4$ for even $n$
(A338041).

The points lie on the circle, so $K_R$ is the polygon joining consecutive points, and the
connected components are the regions into which the rays cut it.

Source: Sela Fried, *Proofs of Ten Conjectures From the OEIS*, Journal of Integer Sequences 29
(2026), Article 26.1.8, Corollary 21 (`jis-2026-26.1.8-cor-21`). -/
public theorem two_fan_region_count_diag (n : ℕ) (hn : 3 ≤ n) :
    let rayP : ℕ → Set (ℝ × ℝ) := fun s => {X | ∃ r : ℝ, 0 ≤ r ∧
      X = (-1 + r * Real.cos (Real.pi - 2 * Real.pi * s / n),
        r * Real.sin (Real.pi - 2 * Real.pi * s / n))}
    let rayQ : ℕ → Set (ℝ × ℝ) := fun t => {X | ∃ r : ℝ, 0 ≤ r ∧
      X = (1 + r * Real.cos (2 * Real.pi * t / n), r * Real.sin (2 * Real.pi * t / n))}
    let rays : Set (ℝ × ℝ) := (⋃ s ∈ Finset.range n, rayP s) ∪ ⋃ t ∈ Finset.range n, rayQ t
    ∃ R₀ : ℝ, ∀ R ≥ R₀,
      (Nat.card (ConnectedComponents
          ↥(interior (convexHull ℝ {X | X.1 ^ 2 + X.2 ^ 2 = R ^ 2 ∧ X ∈ rays}) \ rays)) : ℚ) =
        if Odd n then ((n : ℚ) ^ 2 + 8 * n - 5) / 4 else ((n : ℚ) ^ 2 + 2 * n) / 4 := by
  intro rayP rayQ rays
  -- First pick `M > 2` bounding every point in `twoFanPts n` (and a small neighborhood of `P, Q`).
  have hpts_fin : (twoFanPts n).Finite := twoFanPts_finite n
  let ptsF : Finset (ℝ × ℝ) := hpts_fin.toFinset
  let M : ℝ := max 3 (ptsF.sup' ⟨(-1, 0), hpts_fin.mem_toFinset.mpr (Or.inl (Or.inl rfl))⟩
    fun X => max |X.1| |X.2| + 1)
  have hM_ge : 3 ≤ M := le_max_left _ _
  have hM_bound : ∀ X ∈ twoFanPts n, |X.1| < M ∧ |X.2| < M := by
    intro X hX
    have h1 : max |X.1| |X.2| + 1 ≤ M :=
      (Finset.le_sup' (fun Y : ℝ × ℝ => max |Y.1| |Y.2| + 1)
        (hpts_fin.mem_toFinset.mpr hX)).trans (le_max_right _ _)
    exact ⟨by linarith [le_max_left |X.1| |X.2|], by linarith [le_max_right |X.1| |X.2|]⟩
  have hsin_pos : 0 < Real.sin (2 * Real.pi / n) := by
    have := sin_angle_pos (n := n) (t := 1) (by norm_num) (by omega)
    simpa using this
  -- Choose `R₀` large enough that `(-M, M) × (-M, M)` lies inside the open box in `interior K_R`.
  let R₀ : ℝ := max (2 * M + 1) (4 * M / Real.sin (2 * Real.pi / n) + 2)
  refine ⟨R₀, fun R hR => ?_⟩
  have hR_gt2 : 2 < R := by
    have : 2 * M + 1 ≤ R := (le_max_left _ _).trans hR
    linarith
  let K := interior (convexHull ℝ {X : ℝ × ℝ | X.1 ^ 2 + X.2 ^ 2 = R ^ 2 ∧ X ∈ rays})
  have hbox : {X : ℝ × ℝ | |X.1| < M ∧ |X.2| < M} ⊆ K := by
    intro X ⟨hX1, hX2⟩
    apply box_subset_interior_twoFanHull n hn R hR_gt2
    refine ⟨?_, ?_⟩
    · have : 2 * M + 1 ≤ R := (le_max_left _ _).trans hR
      linarith
    · have : 4 * M / Real.sin (2 * Real.pi / n) + 2 ≤ R := (le_max_right _ _).trans hR
      have h1 : 4 * M / Real.sin (2 * Real.pi / n) < R - 1 := by linarith
      rw [div_lt_iff₀ hsin_pos] at h1
      linarith
  have hK_open : IsOpen K := isOpen_interior
  have hK_conv : Convex ℝ K := (convex_convexHull ℝ _).interior
  -- Define upper and lower open convex halves of `K`.
  let U_pos : Set (ℝ × ℝ) := K ∩ {X | 0 < X.2}
  let U_neg : Set (ℝ × ℝ) := K ∩ {X | X.2 < 0}
  have hU_pos_open : IsOpen U_pos := hK_open.inter (isOpen_lt continuous_const continuous_snd)
  have hU_neg_open : IsOpen U_neg := hK_open.inter (isOpen_lt continuous_snd continuous_const)
  have hU_pos_conv : Convex ℝ U_pos := hK_conv.inter (by
    intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have : b = 1 := by linarith
      subst this; simpa using hy
    · nlinarith)
  have hU_neg_conv : Convex ℝ U_neg := hK_conv.inter (by
    intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have : b = 1 := by linarith
      subst this; simpa using hy
    · nlinarith)
  have hU_pos_ne : U_pos.Nonempty :=
    ⟨(0, 1), hbox ⟨by simp; linarith, by simp; linarith⟩, by norm_num⟩
  have hU_neg_ne : U_neg.Nonempty :=
    ⟨(0, -1), hbox ⟨by simp; linarith, by simp; linarith⟩, by norm_num⟩
  -- Build the lists of `k := (n - 1) / 2` upper P-lines and `k` upper Q-lines.
  let k := (n - 1) / 2
  have hk_pos : 1 ≤ k := by omega
  let upperP : List AffineLine2 := (List.range k).map fun i => twoFanLineP n (i + 1)
  let upperQ : List AffineLine2 := (List.range k).map fun i => twoFanLineQ n (i + 1)
  let ls_pos : List AffineLine2 := upperP ++ upperQ
  let lowerP : List AffineLine2 := (List.range k).map fun i => twoFanLineP n (n - 1 - i)
  let lowerQ : List AffineLine2 := (List.range k).map fun i => twoFanLineQ n (n - 1 - i)
  let ls_neg : List AffineLine2 := lowerP ++ lowerQ
  have hls_pos_len : ls_pos.length = 2 * k := by simp [ls_pos, upperP, upperQ]; omega
  have hls_neg_len : ls_neg.length = 2 * k := by simp [ls_neg, lowerP, lowerQ]; omega
  -- Pairwise distinctness of `ls_pos` and `ls_neg`.
  have hpair_pos : ls_pos.Pairwise (fun L₁ L₂ => L₁.carrier ≠ L₂.carrier) := by
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
      intro i j hi hj hlt heq
      rw [List.mem_range] at hi hj
      have := twoFanLineP_inj_upper (n := n) (by omega) (by omega) (by omega) (by omega) heq
      omega
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
      intro i j hi hj hlt heq
      rw [List.mem_range] at hi hj
      have := twoFanLineQ_inj_upper (n := n) (by omega) (by omega) (by omega) (by omega) heq
      omega
    · intro L₁ hL₁ L₂ hL₂
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hL₁
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hL₂
      rw [List.mem_range] at hi hj
      exact twoFanLineP_ne_twoFanLineQ (sin_pi_sub_angle_pos (by omega) (by omega)).ne'
  have hpair_neg : ls_neg.Pairwise (fun L₁ L₂ => L₁.carrier ≠ L₂.carrier) := by
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
      intro i j hi hj hlt heq
      rw [List.mem_range] at hi hj
      have := twoFanLineP_inj_lower (n := n) (by omega) (by omega) (by omega) (by omega) heq
      omega
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
      intro i j hi hj hlt heq
      rw [List.mem_range] at hi hj
      have := twoFanLineQ_inj_lower (n := n) (by omega) (by omega) (by omega) (by omega) heq
      omega
    · intro L₁ hL₁ L₂ hL₂
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hL₁
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hL₂
      rw [List.mem_range] at hi hj
      exact twoFanLineP_ne_twoFanLineQ (sin_pi_sub_angle_neg (by omega) (by omega)).ne
  -- Every line in `ls_pos` meets `U_pos` (at `r = 1`), and every line in `ls_neg` meets `U_neg`.
  have hmeet_pos : ∀ L ∈ ls_pos, (L.carrier ∩ U_pos).Nonempty := by
    intro L hL
    simp only [ls_pos, upperP, upperQ, List.mem_append, List.mem_map, List.mem_range] at hL
    rcases hL with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · let X : ℝ × ℝ := (-1 + Real.cos (Real.pi - 2 * Real.pi * (i + 1 : ℕ) / n),
        Real.sin (Real.pi - 2 * Real.pi * (i + 1 : ℕ) / n))
      refine ⟨X, twoFanRayP_subset_line n (i + 1) ⟨1, by norm_num, by simp [X]⟩, hbox ⟨?_, ?_⟩,
        sin_pi_sub_angle_pos (by omega) (by omega)⟩
      · have := Real.abs_cos_le_one (Real.pi - 2 * Real.pi * (i + 1 : ℕ) / n)
        have h1 : |-1 + Real.cos (Real.pi - 2 * Real.pi * (i + 1 : ℕ) / n)| ≤ 2 := by
          have := abs_add_le (-1 : ℝ) (Real.cos (Real.pi - 2 * Real.pi * (i + 1 : ℕ) / n))
          rw [abs_neg, abs_one] at this; linarith
        linarith
      · have := Real.abs_sin_le_one (Real.pi - 2 * Real.pi * (i + 1 : ℕ) / n)
        linarith
    · let X : ℝ × ℝ := (1 + Real.cos (2 * Real.pi * (j + 1 : ℕ) / n),
        Real.sin (2 * Real.pi * (j + 1 : ℕ) / n))
      refine ⟨X, twoFanRayQ_subset_line n (j + 1) ⟨1, by norm_num, by simp [X]⟩, hbox ⟨?_, ?_⟩,
        sin_angle_pos (by omega) (by omega)⟩
      · have := Real.abs_cos_le_one (2 * Real.pi * (j + 1 : ℕ) / n)
        have h1 : |1 + Real.cos (2 * Real.pi * (j + 1 : ℕ) / n)| ≤ 2 := by
          have := abs_add_le (1 : ℝ) (Real.cos (2 * Real.pi * (j + 1 : ℕ) / n))
          rw [abs_one] at this; linarith
        linarith
      · have := Real.abs_sin_le_one (2 * Real.pi * (j + 1 : ℕ) / n)
        linarith
  have hmeet_neg : ∀ L ∈ ls_neg, (L.carrier ∩ U_neg).Nonempty := by
    intro L hL
    simp only [ls_neg, lowerP, lowerQ, List.mem_append, List.mem_map, List.mem_range] at hL
    rcases hL with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · let X : ℝ × ℝ := (-1 + Real.cos (Real.pi - 2 * Real.pi * (n - 1 - i : ℕ) / n),
        Real.sin (Real.pi - 2 * Real.pi * (n - 1 - i : ℕ) / n))
      refine ⟨X, twoFanRayP_subset_line n (n - 1 - i) ⟨1, by norm_num, by simp [X]⟩, hbox ⟨?_, ?_⟩,
        sin_pi_sub_angle_neg (by omega) (by omega)⟩
      · have := Real.abs_cos_le_one (Real.pi - 2 * Real.pi * (n - 1 - i : ℕ) / n)
        have h1 : |-1 + Real.cos (Real.pi - 2 * Real.pi * (n - 1 - i : ℕ) / n)| ≤ 2 := by
          have := abs_add_le (-1 : ℝ) (Real.cos (Real.pi - 2 * Real.pi * (n - 1 - i : ℕ) / n))
          rw [abs_neg, abs_one] at this; linarith
        linarith
      · have := Real.abs_sin_le_one (Real.pi - 2 * Real.pi * (n - 1 - i : ℕ) / n)
        linarith
    · let X : ℝ × ℝ := (1 + Real.cos (2 * Real.pi * (n - 1 - j : ℕ) / n),
        Real.sin (2 * Real.pi * (n - 1 - j : ℕ) / n))
      refine ⟨X, twoFanRayQ_subset_line n (n - 1 - j) ⟨1, by norm_num, by simp [X]⟩, hbox ⟨?_, ?_⟩,
        sin_angle_neg (by omega) (by omega)⟩
      · have := Real.abs_cos_le_one (2 * Real.pi * (n - 1 - j : ℕ) / n)
        have h1 : |1 + Real.cos (2 * Real.pi * (n - 1 - j : ℕ) / n)| ≤ 2 := by
          have := abs_add_le (1 : ℝ) (Real.cos (2 * Real.pi * (n - 1 - j : ℕ) / n))
          rw [abs_one] at this; linarith
        linarith
      · have := Real.abs_sin_le_one (2 * Real.pi * (n - 1 - j : ℕ) / n)
        linarith
  -- Show `U_pos \ rays` and `U_neg \ rays` agree with removing `ls_pos` and `ls_neg`.
  have hU_pos_diff : U_pos \ rays = U_pos \ ⋃ L ∈ ls_pos, L.carrier := by
    ext X
    simp only [mem_sdiff]
    refine and_congr_right fun hX => not_congr ?_
    have hy : 0 < X.2 := hX.2
    constructor
    · intro hXr
      simp only [rays, mem_union, mem_iUnion, Finset.mem_range] at hXr
      rcases hXr with ⟨s, hs, hXs⟩ | ⟨t, ht, hXt⟩
      · have hs0 : 0 < s := by
          by_contra h0; push Not at h0
          obtain ⟨r, _, rfl⟩ := hXs
          simp [Nat.le_zero.mp h0, Real.sin_pi] at hy
        have hs2 : 2 * s < n := by
          by_contra hge; push Not at hge
          obtain ⟨r, hr, rfl⟩ := hXs
          rcases eq_or_lt_of_le hge with heq | hlt
          · have harg : Real.pi - 2 * Real.pi * s / n = 0 := by
              have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
              have h2s : 2 * (s : ℝ) = n := by exact_mod_cast heq.symm
              rw [← h2s]; field_simp [hn0]; ring
            simp [harg] at hy
          · have := sin_pi_sub_angle_neg hlt hs
            nlinarith
        refine mem_iUnion.mpr ⟨twoFanLineP n s, mem_iUnion.mpr ⟨?_, twoFanRayP_subset_line n s hXs⟩⟩
        simp only [ls_pos, upperP, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl ⟨s - 1, by omega, by congr 1; omega⟩
      · have ht0 : 0 < t := by
          by_contra h0; push Not at h0
          obtain ⟨r, _, rfl⟩ := hXt
          simp [Nat.le_zero.mp h0] at hy
        have ht2 : 2 * t < n := by
          by_contra hge; push Not at hge
          obtain ⟨r, hr, rfl⟩ := hXt
          rcases eq_or_lt_of_le hge with heq | hlt
          · have harg : 2 * Real.pi * t / n = Real.pi := by
              have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
              have h2t : 2 * (t : ℝ) = n := by exact_mod_cast heq.symm
              rw [← h2t]; field_simp [hn0]
            simp [harg, Real.sin_pi] at hy
          · have := sin_angle_neg hlt ht
            nlinarith
        refine mem_iUnion.mpr ⟨twoFanLineQ n t, mem_iUnion.mpr ⟨?_, twoFanRayQ_subset_line n t hXt⟩⟩
        simp only [ls_pos, upperQ, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inr ⟨t - 1, by omega, by congr 1; omega⟩
    · intro hXL
      simp only [mem_iUnion, ls_pos, upperP, upperQ, List.mem_append, List.mem_map,
        List.mem_range] at hXL
      rcases hXL with ⟨_, (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩), hXmem⟩
      · have hray : X ∈ twoFanRayP n (i + 1) := by
          have hk_def : k = (n - 1) / 2 := rfl
          have heq := Set.ext_iff.mp (twoFanRayP_inter_upper (n := n) (s := i + 1)
            (by omega) (by omega)) X
          exact (heq.mpr ⟨hXmem, hy⟩).1
        exact Or.inl (mem_iUnion₂.mpr ⟨i + 1, Finset.mem_range.mpr (by omega), hray⟩)
      · have hray : X ∈ twoFanRayQ n (j + 1) := by
          have hk_def : k = (n - 1) / 2 := rfl
          have heq := Set.ext_iff.mp (twoFanRayQ_inter_upper (n := n) (t := j + 1)
            (by omega) (by omega)) X
          exact (heq.mpr ⟨hXmem, hy⟩).1
        exact Or.inr (mem_iUnion₂.mpr ⟨j + 1, Finset.mem_range.mpr (by omega), hray⟩)
  have hU_neg_diff : U_neg \ rays = U_neg \ ⋃ L ∈ ls_neg, L.carrier := by
    ext X
    simp only [mem_sdiff]
    refine and_congr_right fun hX => not_congr ?_
    have hy : X.2 < 0 := hX.2
    constructor
    · intro hXr
      simp only [rays, mem_union, mem_iUnion, Finset.mem_range] at hXr
      rcases hXr with ⟨s, hs, hXs⟩ | ⟨t, ht, hXt⟩
      · have hs1 : n < 2 * s := by
          by_contra hle; push Not at hle
          obtain ⟨r, hr, rfl⟩ := hXs
          rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs0
          · simp [Real.sin_pi] at hy
          · rcases eq_or_lt_of_le hle with heq | hlt
            · have harg : Real.pi - 2 * Real.pi * s / n = 0 := by
                have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
                have h2s : 2 * (s : ℝ) = n := by exact_mod_cast heq
                rw [← h2s]; field_simp [hn0]; ring
              simp [harg] at hy
            · have := sin_pi_sub_angle_pos hs0 hlt
              nlinarith
        refine mem_iUnion.mpr ⟨twoFanLineP n s, mem_iUnion.mpr ⟨?_, twoFanRayP_subset_line n s hXs⟩⟩
        simp only [ls_neg, lowerP, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl ⟨n - 1 - s, by omega, by congr 1; omega⟩
      · have ht1 : n < 2 * t := by
          by_contra hle; push Not at hle
          obtain ⟨r, hr, rfl⟩ := hXt
          rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht0
          · simp at hy
          · rcases eq_or_lt_of_le hle with heq | hlt
            · have harg : 2 * Real.pi * t / n = Real.pi := by
                have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
                have h2t : 2 * (t : ℝ) = n := by exact_mod_cast heq
                rw [← h2t]; field_simp [hn0]
              simp [harg, Real.sin_pi] at hy
            · have := sin_angle_pos ht0 hlt
              nlinarith
        refine mem_iUnion.mpr ⟨twoFanLineQ n t, mem_iUnion.mpr ⟨?_, twoFanRayQ_subset_line n t hXt⟩⟩
        simp only [ls_neg, lowerQ, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inr ⟨n - 1 - t, by omega, by congr 1; omega⟩
    · intro hXL
      simp only [mem_iUnion, ls_neg, lowerP, lowerQ, List.mem_append, List.mem_map,
        List.mem_range] at hXL
      rcases hXL with ⟨_, (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩), hXmem⟩
      · have hray : X ∈ twoFanRayP n (n - 1 - i) := by
          have hk_def : k = (n - 1) / 2 := rfl
          have heq := Set.ext_iff.mp (twoFanRayP_inter_lower (n := n) (s := n - 1 - i)
            (by omega) (by omega)) X
          exact (heq.mpr ⟨hXmem, hy⟩).1
        exact Or.inl (mem_iUnion₂.mpr ⟨n - 1 - i, Finset.mem_range.mpr (by omega), hray⟩)
      · have hray : X ∈ twoFanRayQ n (n - 1 - j) := by
          have hk_def : k = (n - 1) / 2 := rfl
          have heq := Set.ext_iff.mp (twoFanRayQ_inter_lower (n := n) (t := n - 1 - j)
            (by omega) (by omega)) X
          exact (heq.mpr ⟨hXmem, hy⟩).1
        exact Or.inr (mem_iUnion₂.mpr ⟨n - 1 - j, Finset.mem_range.mpr (by omega), hray⟩)
  -- Apply the master partition theorem to `U_pos` and `U_neg`!
  obtain ⟨k₁, C₁, hC₁o, hC₁c, hC₁ne, hC₁disj, hC₁cov, hk₁_eq⟩ :=
    convex_sdiff_lines_partition U_pos hU_pos_open hU_pos_conv hU_pos_ne ls_pos hpair_pos hmeet_pos
  obtain ⟨k₂, C₂, hC₂o, hC₂c, hC₂ne, hC₂disj, hC₂cov, hk₂_eq⟩ :=
    convex_sdiff_lines_partition U_neg hU_neg_open hU_neg_conv hU_neg_ne ls_neg hpair_neg hmeet_neg
  -- Compute `k₁` and `k₂` in terms of `I_pos` and `I_neg` (off-axis intersections).
  let I_pos : Set (ℝ × ℝ) :=
    {X | 0 < X.2 ∧ ∃ s < n, ∃ t < n, X ∈ twoFanRayP n s ∧ X ∈ twoFanRayQ n t}
  let I_neg : Set (ℝ × ℝ) :=
    {X | X.2 < 0 ∧ ∃ s < n, ∃ t < n, X ∈ twoFanRayP n s ∧ X ∈ twoFanRayQ n t}
  have hI_pos_sub : I_pos ⊆ twoFanPts n := fun X ⟨hy, h⟩ => Or.inr ⟨hy.ne', h⟩
  have hI_neg_sub : I_neg ⊆ twoFanPts n := fun X ⟨hy, h⟩ => Or.inr ⟨hy.ne, h⟩
  have hI_pos_fin : I_pos.Finite := hpts_fin.subset hI_pos_sub
  have hI_neg_fin : I_neg.Finite := hpts_fin.subset hI_neg_sub
  -- Every intersection of two lines in `ls_pos` inside `U_pos` has degree EXACTLY 2 (one P, one Q).
  have hk₁_val : k₁ = 1 + 2 * k + I_pos.ncard := by
    rw [hk₁_eq]
    exact twoFan_upper_region_count n hn K (fun X hX => hbox (hM_bound X hX)) hpair_pos
  have hk₂_val : k₂ = 1 + 2 * k + I_neg.ncard := by
    rw [hk₂_eq]
    exact twoFan_lower_region_count n hn K (fun X hX => hbox (hM_bound X hX)) hpair_neg
  -- Relate `I_pos.ncard + I_neg.ncard` to `(twoFanPts n).ncard`.
  have hpts_card : (twoFanPts n).ncard = 2 + I_pos.ncard + I_neg.ncard := by
    have hunion : twoFanPts n = {(-1, 0), (1, 0)} ∪ (I_pos ∪ I_neg) := by
      ext X
      simp only [twoFanPts, I_pos, I_neg, mem_union, mem_ofPred_eq]
      constructor
      · rintro (h | ⟨hy, h⟩)
        · exact Or.inl h
        · rcases lt_or_gt_of_ne hy with hlt | hgt
          · exact Or.inr (Or.inr ⟨hlt, h⟩)
          · exact Or.inr (Or.inl ⟨hgt, h⟩)
      · rintro (h | ⟨hy, h⟩ | ⟨hy, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hy.ne', h⟩
        · exact Or.inr ⟨hy.ne, h⟩
    have hd1 : Disjoint ({(-1, 0), (1, 0)} : Set (ℝ × ℝ)) (I_pos ∪ I_neg) := by
      rw [Set.disjoint_left]
      rintro X (rfl | rfl) (⟨hy, _⟩ | ⟨hy, _⟩) <;> norm_num at hy
    have hd2 : Disjoint I_pos I_neg := by
      rw [Set.disjoint_left]
      intro X h1 h2; linarith [h1.1, h2.1]
    rw [hunion, Set.ncard_union_eq hd1 (Set.toFinite _) (hI_pos_fin.union hI_neg_fin),
      Set.ncard_union_eq hd2 hI_pos_fin hI_neg_fin,
      Set.ncard_pair (by norm_num : ((-1 : ℝ), (0 : ℝ)) ≠ (1, 0))]
    omega
  -- Pull in the exact value of `(twoFanPts n).ncard` from `two_fan_ray_intersection_count_diag`!
  have hdiag := two_fan_ray_intersection_count_diag n (by omega)
  change ((twoFanPts n).ncard : ℚ) = _ at hdiag
  -- Now split on `Odd n` vs `Even n`!
  let V := K \ rays
  have hC₁_sub : ∀ i, C₁ i ⊆ V := fun i x hx => by
    have h1 : x ∈ U_pos \ rays := hU_pos_diff ▸ hC₁cov ▸ mem_iUnion.mpr ⟨i, hx⟩
    exact ⟨h1.1.1, h1.2⟩
  have hC₂_sub : ∀ j, C₂ j ⊆ V := fun j x hx => by
    have h1 : x ∈ U_neg \ rays := hU_neg_diff ▸ hC₂cov ▸ mem_iUnion.mpr ⟨j, hx⟩
    exact ⟨h1.1.1, h1.2⟩
  have hC₁_y : ∀ i x, x ∈ C₁ i → 0 < x.2 := fun i x hx =>
    (hC₁cov ▸ mem_iUnion.mpr ⟨i, hx⟩).1.2
  have hC₂_y : ∀ j x, x ∈ C₂ j → x.2 < 0 := fun j x hx =>
    (hC₂cov ▸ mem_iUnion.mpr ⟨j, hx⟩).1.2
  have h12_disj : ∀ i j, Disjoint (C₁ i) (C₂ j) := fun i j => by
    rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hC₁_y i x hx1, hC₂_y j x hx2]
  by_cases ho : Odd n
  · rw [ite_eq_left ho] at hdiag ⊢
    -- For odd `n`: `V = (⋃ i, C₁ i) ∪ (⋃ j, C₂ j) ∪ S` where `S = (-1, 1) × {0}`.
    let S : Set (ℝ × ℝ) := {X | -1 < X.1 ∧ X.1 < 1 ∧ X.2 = 0}
    have hS_sub : S ⊆ V := by
      rintro ⟨x, y⟩ ⟨hx1, hx2, rfl⟩
      refine ⟨hbox ⟨by rw [abs_lt]; constructor <;> linarith, by simp; linarith⟩, ?_⟩
      intro hrays
      simp only [rays, mem_union, mem_iUnion, Finset.mem_range] at hrays
      rcases hrays with ⟨s, hs, r, hr, heq⟩ | ⟨t, ht, r, hr, heq⟩
      · simp only [Prod.mk.injEq] at heq
        rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs0
        · simp [Real.cos_pi] at heq; linarith
        · have hne : Real.sin (Real.pi - 2 * Real.pi * s / n) ≠ 0 := by
            have h2s : 2 * s ≠ n := by
              obtain ⟨m, rfl⟩ := ho; omega
            rcases lt_or_gt_of_ne h2s with hlt | hgt
            · exact (sin_pi_sub_angle_pos hs0 hlt).ne'
            · exact (sin_pi_sub_angle_neg hgt hs).ne
          have hr0 : r = 0 := (mul_eq_zero.mp heq.2.symm).resolve_right hne
          rw [hr0] at heq; simp at heq; linarith
      · simp only [Prod.mk.injEq] at heq
        rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht0
        · simp [Real.cos_zero] at heq; linarith
        · have hne : Real.sin (2 * Real.pi * t / n) ≠ 0 := by
            have h2t : 2 * t ≠ n := by
              obtain ⟨m, rfl⟩ := ho; omega
            rcases lt_or_gt_of_ne h2t with hlt | hgt
            · exact (sin_angle_pos ht0 hlt).ne'
            · exact (sin_angle_neg hgt ht).ne
          have hr0 : r = 0 := (mul_eq_zero.mp heq.2.symm).resolve_right hne
          rw [hr0] at heq; simp at heq; linarith
    have hV_cov : (⋃ i, C₁ i) ∪ (⋃ j, C₂ j) ∪ S = V := by
      ext X
      constructor
      · rintro ((h1 | h2) | hS)
        · obtain ⟨i, hi⟩ := mem_iUnion.mp h1; exact hC₁_sub i hi
        · obtain ⟨j, hj⟩ := mem_iUnion.mp h2; exact hC₂_sub j hj
        · exact hS_sub hS
      · rintro ⟨hXK, hXr⟩
        rcases lt_trichotomy X.2 0 with hy_neg | hy_zero | hy_pos
        · exact Or.inl (Or.inr (hC₂cov ▸ hU_neg_diff ▸ ⟨⟨hXK, hy_neg⟩, hXr⟩))
        · refine Or.inr ⟨?_, ?_, hy_zero⟩
          · by_contra hle; push Not at hle
            apply hXr; left
            refine mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (by omega), -1 - X.1, by linarith, ?_⟩
            ext <;> simp [Real.cos_pi, Real.sin_pi, hy_zero]
          · by_contra hle; push Not at hle
            apply hXr; right
            refine mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (by omega), X.1 - 1, by linarith, ?_⟩
            ext <;> simp [Real.cos_zero, Real.sin_zero, hy_zero]
        · exact Or.inl (Or.inl (hC₁cov ▸ hU_pos_diff ▸ ⟨⟨hXK, hy_pos⟩, hXr⟩))
    have hcard : Nat.card (ConnectedComponents ↥V) = k₁ + k₂ - 1 :=
      twoFan_odd_bridge_natCard n hn K V
        (fun X ⟨h1, h2⟩ => hbox ⟨by linarith, by linarith⟩)
        (by omega) (by omega) C₁ C₂
        hC₁o hC₁c hC₁ne hC₁disj hC₁cov
        hC₂o hC₂c hC₂ne hC₂disj hC₂cov
        hC₁_sub hC₂_sub hC₁_y hC₂_y h12_disj hS_sub hV_cov
    change (Nat.card (ConnectedComponents ↥V) : ℚ) = _
    rw [hcard, hk₁_val, hk₂_val]
    have htot : (1 + 2 * k + I_pos.ncard) + (1 + 2 * k + I_neg.ncard) - 1 =
        4 * k + (twoFanPts n).ncard - 1 := by omega
    rw [htot]
    have hge1 : 1 ≤ 4 * k + (twoFanPts n).ncard := by omega
    rw [Nat.cast_sub hge1]
    push_cast
    rw [hdiag]
    obtain ⟨m, hm⟩ := ho
    have hk_eq : (k : ℚ) = ((n : ℚ) - 1) / 2 := by
      have : 2 * k + 1 = n := by dsimp [k]; omega
      have hQ : (2 * k + 1 : ℚ) = n := by exact_mod_cast this
      linarith
    rw [hk_eq]
    ring
  · rw [ite_eq_right ho] at hdiag ⊢
    -- Even `n`: the `x`-axis is completely covered by `rayP 0 ∪ rayP (n/2) ∪ rayQ 0 ∪ rayQ (n/2)`,
    -- so `V = (⋃ i, C₁ i) ∪ (⋃ j, C₂ j)` is a disjoint union of `k₁ + k₂` open convex sets.
    have hV_cov : (⋃ i, C₁ i) ∪ (⋃ j, C₂ j) = V := by
      ext X
      constructor
      · rintro (h1 | h2)
        · obtain ⟨i, hi⟩ := mem_iUnion.mp h1; exact hC₁_sub i hi
        · obtain ⟨j, hj⟩ := mem_iUnion.mp h2; exact hC₂_sub j hj
      · rintro ⟨hXK, hXr⟩
        rcases lt_trichotomy X.2 0 with hy_neg | hy_zero | hy_pos
        · exact Or.inr (hC₂cov ▸ hU_neg_diff ▸ ⟨⟨hXK, hy_neg⟩, hXr⟩)
        · -- `X.2 = 0` contradicts `X ∉ rays` because `n` is even!
          exfalso; apply hXr
          obtain ⟨m, rfl⟩ := Nat.not_odd_iff_even.mp ho
          by_cases hx : -1 ≤ X.1
          · left
            refine mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr (by omega), X.1 + 1, by linarith, ?_⟩
            have harg : Real.pi - 2 * Real.pi * (m : ℝ) / ((m + m : ℕ) : ℝ) = 0 := by
              have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
              push_cast; field_simp [hm0]; ring
            rw [harg]; ext <;> simp [hy_zero]
          · left
            refine mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (by omega), -1 - X.1, by linarith, ?_⟩
            ext <;> simp [Real.cos_pi, Real.sin_pi, hy_zero]
        · exact Or.inl (hC₁cov ▸ hU_pos_diff ▸ ⟨⟨hXK, hy_pos⟩, hXr⟩)
    let eSum : Fin (k₁ + k₂) ≃ Fin k₁ ⊕ Fin k₂ := finSumFinEquiv.symm
    let W : Fin (k₁ + k₂) → Set ↥V := fun idx =>
      Subtype.val ⁻¹' Sum.elim C₁ C₂ (eSum idx)
    have hW_open : ∀ idx, IsOpen (W idx) := fun idx => by
      dsimp only [W]
      rcases eSum idx with i | j
      · exact (hC₁o i).preimage continuous_subtype_val
      · exact (hC₂o j).preimage continuous_subtype_val
    have hW_ne : ∀ idx, (W idx).Nonempty := fun idx => by
      dsimp only [W]
      rcases eSum idx with i | j
      · obtain ⟨x, hx⟩ := hC₁ne i; exact ⟨⟨x, hC₁_sub i hx⟩, hx⟩
      · obtain ⟨x, hx⟩ := hC₂ne j; exact ⟨⟨x, hC₂_sub j hx⟩, hx⟩
    have hW_conn : ∀ idx, IsPreconnected (W idx) := fun idx => by
      dsimp only [W]
      rcases eSum idx with i | j
      · have himg : Subtype.val '' (Subtype.val ⁻¹' C₁ i : Set ↥V) = C₁ i := by
          ext x; simp only [mem_image, Subtype.exists, mem_preimage]
          exact ⟨fun ⟨y, _, h, heq⟩ => heq ▸ h, fun h => ⟨x, hC₁_sub i h, h, rfl⟩⟩
        exact (Topology.IsInducing.subtypeVal.isPreconnected_image
          (s := (Subtype.val ⁻¹' C₁ i : Set ↥V))).mp (himg.symm ▸ (hC₁c i).isPreconnected)
      · have himg : Subtype.val '' (Subtype.val ⁻¹' C₂ j : Set ↥V) = C₂ j := by
          ext x; simp only [mem_image, Subtype.exists, mem_preimage]
          exact ⟨fun ⟨y, _, h, heq⟩ => heq ▸ h, fun h => ⟨x, hC₂_sub j h, h, rfl⟩⟩
        exact (Topology.IsInducing.subtypeVal.isPreconnected_image
          (s := (Subtype.val ⁻¹' C₂ j : Set ↥V))).mp (himg.symm ▸ (hC₂c j).isPreconnected)
    have hW_disj : Pairwise fun idx₁ idx₂ => Disjoint (W idx₁) (W idx₂) := by
      intro idx₁ idx₂ hne
      have hne' : eSum idx₁ ≠ eSum idx₂ := fun h => hne (eSum.injective h)
      dsimp only [W]
      rcases h1 : eSum idx₁ with i₁ | j₁ <;> rcases h2 : eSum idx₂ with i₂ | j₂
      · exact (hC₁disj (fun h => hne' (by rw [h1, h2, h]))).preimage Subtype.val
      · exact (h12_disj i₁ j₂).preimage Subtype.val
      · exact (h12_disj i₂ j₁).symm.preimage Subtype.val
      · exact (hC₂disj (fun h => hne' (by rw [h1, h2, h]))).preimage Subtype.val
    have hW_cov : ⋃ idx, W idx = univ := by
      ext ⟨x, hx⟩
      simp only [mem_iUnion, W, mem_preimage, mem_univ, iff_true]
      rw [← hV_cov] at hx
      rcases hx with h1 | h2
      · obtain ⟨i, hi⟩ := mem_iUnion.mp h1
        exact ⟨eSum.symm (Sum.inl i), by simpa using hi⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.mp h2
        exact ⟨eSum.symm (Sum.inr j), by simpa using hj⟩
    change (Nat.card (ConnectedComponents ↥V) : ℚ) = _
    rw [natCard_connectedComponents_of_partition W hW_open hW_ne hW_conn hW_disj hW_cov,
      hk₁_val, hk₂_val]
    have htot : (1 + 2 * k + I_pos.ncard) + (1 + 2 * k + I_neg.ncard) =
        4 * k + (twoFanPts n).ncard := by omega
    rw [htot]
    push_cast
    rw [hdiag]
    obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp ho
    have hk_eq : (k : ℚ) = ((n : ℚ) - 2) / 2 := by
      have : 2 * k + 2 = n := by dsimp [k]; omega
      have hQ : (2 * k + 2 : ℚ) = n := by exact_mod_cast this
      linarith
    rw [hk_eq]
    ring

end

end MetaMathlibExt
