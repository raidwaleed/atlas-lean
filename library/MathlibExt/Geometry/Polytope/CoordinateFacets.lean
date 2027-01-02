/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Polytope.Faces
import MathlibExt.Geometry.Convex.CenteredSimplex
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Facets of the coordinate simplex

For a simplex of dimension at least two, the zero sets of the barycentric coordinates
on the simplex are precisely its facets. For the origin and coordinate vectors these
coordinates are the slack in the sum bound and the ordinary coordinates.
-/

open Set

namespace MathlibExt.Geometry.Polytope

private theorem facets_of_basis {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} (hn : 2 ≤ n)
    (b : AffineBasis ι ℝ E) (hc : Fintype.card ι = n + 1) :
    let s := (finite_range b).toFinset
    let P := convexHull ℝ (range b)
    let F := fun i => {x ∈ P | b.coord i x = 0}
    Function.Injective F ∧ (∀ i, F i = convexHull ℝ (b '' {i}ᶜ)) ∧
      ∀ S : Set E, (S ∈ faces s ∧ S.Nonempty ∧
        Module.finrank ℝ (affineSpan ℝ S).direction = n - 1) ↔ ∃ i, S = F i := by
  classical
  intro s P F
  have hs : (s : Set E) = range b := (finite_range b).coe_toFinset
  have hmem (j : ι) : b j ∈ P := subset_convexHull ℝ _ (mem_range_self j)
  have hpre (i : ι) : b ⁻¹' F i = {i}ᶜ := by
    ext j
    simp [F, hmem, b.coord_apply, eq_comm]
  have hinj : Function.Injective F := by
    intro i j hij
    apply Set.singleton_injective
    rw [← compl_compl ({i} : Set ι), ← hpre i, hij, hpre j, compl_compl]
  -- Negating the linear part changes minimization of a coordinate into maximization.
  have hface (i : ι) : F i ∈ faces s := by
    change IsExposed ℝ (convexHull ℝ (s : Set E)) (F i)
    rw [hs]
    rintro ⟨z, hz, hz0⟩
    let l : StrongDual ℝ E := -(b.coord i).linear.toContinuousLinearMap
    have hl (x y : E) : l y ≤ l x ↔ b.coord i x ≤ b.coord i y := by
      change -(b.coord i).linear y ≤ -(b.coord i).linear x ↔ _
      rw [neg_le_neg_iff, congrFun (b.coord i).decomp' x, congrFun (b.coord i).decomp' y]
      exact sub_le_sub_iff_right _
    have hpos (x : E) (hx : x ∈ P) : 0 ≤ b.coord i x := by
      rw [show P = _ from b.convexHull_eq_nonneg_coord] at hx
      exact hx i
    refine ⟨l, Set.ext fun x => ?_⟩
    change (x ∈ P ∧ b.coord i x = 0) ↔ x ∈ P ∧ ∀ y ∈ P, l y ≤ l x
    refine and_congr_right fun hx => ⟨fun h y hy => (hl x y).mpr (h ▸ hpos y hy), ?_⟩
    intro hm
    exact le_antisymm (((hl x z).mp (hm z hz)).trans_eq hz0) (hpos x hx)
  have hspan (S : Set E) (hS : S ∈ faces s) : S = convexHull ℝ (b '' (b ⁻¹' S)) := by
    rw [image_preimage_eq_inter_range, ← hs]
    exact eq_convexHull_inter_of_mem_faces hS
  have hcut (i : ι) : F i = convexHull ℝ (b '' {i}ᶜ) := by
    rw [← hpre i]
    exact hspan _ (hface i)
  refine ⟨hinj, hcut, fun S => ⟨?_, ?_⟩⟩
  · rintro ⟨hS, hne, hdim⟩
    let T := b ⁻¹' S
    have heq : S = convexHull ℝ (b '' T) := hspan S hS
    have ht : T.Nonempty := by rwa [heq, convexHull_nonempty_iff, image_nonempty] at hne
    rw [heq, affineSpan_convexHull, direction_affineSpan,
      (b.ind.affineIndepOn T).finrank_vectorSpan_image (toFinite T) ht] at hdim
    have hcard : Tᶜ.ncard = 1 := by
      rw [ncard_compl, Nat.card_eq_fintype_card, hc]
      omega
    obtain ⟨i, hi⟩ := ncard_eq_one.mp hcard
    refine ⟨i, ?_⟩
    rw [hcut i, ← hi, compl_compl]
    exact heq
  · rintro ⟨i, rfl⟩
    have hcard : ({i}ᶜ : Set ι).ncard = n := by
      rw [ncard_compl, Nat.card_eq_fintype_card, hc, ncard_singleton, Nat.add_sub_cancel]
    have ht : ({i}ᶜ : Set ι).Nonempty := (ncard_pos (toFinite _)).mp (by omega)
    refine ⟨hface i, ?_⟩
    rw [hcut i, convexHull_nonempty_iff, image_nonempty, affineSpan_convexHull,
      direction_affineSpan, (b.ind.affineIndepOn _).finrank_vectorSpan_image (toFinite _) ht, hcard]
    exact ⟨ht, rfl⟩

/-- **Facets of the coordinate simplex.** For $n\ge 2$, let $P$ be the convex hull of the
origin (indexed by `none`) and the coordinate unit vectors (indexed by `some i`) in
$\mathbb R^n$. It consists of the points with nonnegative coordinates summing to at most one,
and its dimension is $n$. The $n+1$ facets are distinct. Opposite the origin the sum is one;
opposite $e_i$ the $i$-th coordinate is zero. Each cut is the convex hull of all the other
vertices. These are exactly the nonempty faces of affine dimension $n-1$.

This result is derived here. -/
public theorem coordinate_simplex_facets (n : ℕ) (hn : 2 ≤ n) :
    let v : Option (Fin n) → Fin n → ℝ := fun i => i.elim 0 (fun j => Pi.single j 1)
    let s := (finite_range v).toFinset
    let P := convexHull ℝ (range v)
    let F := fun i : Option (Fin n) => {x ∈ P | i.elim (∑ j, x j = 1) (fun j => x j = 0)}
    P = {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1} ∧ dim s = n ∧
    Function.Injective F ∧ (∀ i, F i = convexHull ℝ (v '' {i}ᶜ)) ∧
      ∀ S : Set (Fin n → ℝ), (S ∈ faces s ∧ S.Nonempty ∧
        Module.finrank ℝ (affineSpan ℝ S).direction = n - 1) ↔ ∃ i, S = F i := by
  intro v s P F
  have eval (w : Option (Fin n) → ℝ) (j : Fin n) :
      (∑ i, w i • v i) j = w (some j) := by
    simp [v, Fintype.sum_option, Finset.sum_apply, Pi.single_apply]
  have hind : AffineIndependent ℝ v := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw he
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at he
    have hz (j : Fin n) : w (some j) = 0 := by rw [← eval w j, he]; rfl
    rw [Fintype.sum_option] at hw
    exact Option.forall.mpr ⟨by simpa only [hz, Finset.sum_const_zero, add_zero] using hw, hz⟩
  have hcard : Fintype.card (Option (Fin n)) = n + 1 := by simp
  let b : AffineBasis (Option (Fin n)) ℝ (Fin n → ℝ) :=
    ⟨v, hind, hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by
      rw [Module.finrank_fin_fun]; exact hcard)⟩
  -- The coordinate-vector weights are read off directly. The origin takes the remainder.
  have hsome (x : Fin n → ℝ) (j : Fin n) : b.coord (some j) x = x j :=
    (eval (fun i => b.coord i x) j).symm.trans (congrFun (b.linear_combination_coord_eq_self x) j)
  have hnone (x : Fin n → ℝ) : b.coord none x = 1 - ∑ j, x j := by
    have h := b.sum_coord_apply_eq_one x
    simp only [Fintype.sum_option, hsome] at h
    exact eq_sub_of_add_eq h
  refine ⟨?_, ?_, ?_⟩
  · change convexHull ℝ (range b) = CenteredSimplex.solidSimplex n
    rw [b.convexHull_eq_nonneg_coord]
    ext x
    rw [CenteredSimplex.mem_solidSimplex_iff, mem_ofPred_eq, Option.forall, hnone, sub_nonneg]
    simp only [hsome, and_comm]
  · rw [dim, show (s : Set (Fin n → ℝ)) = range b from (finite_range v).coe_toFinset,
      affineSpan_convexHull, b.tot, AffineSubspace.direction_top]
    simp
  · have heq : F = fun i => {x ∈ P | b.coord i x = 0} := by
      funext i
      ext x
      cases i with
      | none =>
        change (_ ∧ ∑ j, x j = 1) ↔ _ ∧ b.coord none x = 0
        rw [hnone, sub_eq_zero]
        exact and_congr_right fun _ => eq_comm
      | some j => simp [F, hsome]
    rw [heq]
    exact facets_of_basis hn b hcard

end MathlibExt.Geometry.Polytope
