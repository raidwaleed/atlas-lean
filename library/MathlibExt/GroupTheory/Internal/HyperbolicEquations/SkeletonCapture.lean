/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.CaptureCriterion
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.SkeletonCases
import Mathlib.Tactic.Linarith

/-!
# Capturing abelian subgroups on the skeleton of a real tree
-/

@[expose] public section

open MathlibExt.GroupTheory.TreeAction.Internal

universe u v

open Metric MulAction Set

namespace MathlibExt.GroupTheory.Shortening.Internal

variable {G X : Type v} [Group G] {T : Type u} [MetricSpace T] [MulAction G T]
  [IsIsometricSMul G T] {E A : Subgroup G}

omit [IsIsometricSMul G T] in
private theorem between_fixed (h : Tame G T) {g : G} (hg : ¬ IsOfFinOrder g)
    {x y z : T} (hx : g • x = x) (hy : g • y = y) (hz : g • z = z)
    (hne : x ≠ y) (he : dist z x = dist z y) : dist x z + dist z y = dist x y := by
  obtain ⟨m, -, h₁, h₂, h₃⟩ := h.2.1.2.exists_median h.2.1.1 z x y
  by_cases hm : z = m
  · rwa [hm]
  have hp : 0 < dist x y := dist_pos.mpr hne
  rw [dist_comm x m] at h₃
  have hzx : gromovProduct m z x = 0 := by rw [gromovProduct_eq, dist_comm m z]; linarith
  have hzy : gromovProduct m z y = 0 := by rw [gromovProduct_eq, dist_comm m z]; linarith
  have hxy : gromovProduct m x y = 0 := by rw [gromovProduct_eq]; linarith
  let F := Metric.TreeAction.Internal.arc G z x ⊓ stabilizer G y
  have : Finite F := h.finite_tripod hzx hxy hzy (dist_pos.mpr (Ne.symm hm))
    (by linarith) (by linarith)
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (isOfFinOrder_of_finite (⟨g, ⟨hz, hx⟩, hy⟩ : F))
  exact (hg (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, congrArg (fun a : F => a.val) hpow⟩)).elim

-- In a tame isometric action, an abelian subgroup containing an infinite-order element fixes a
-- point if each of its elements fixes a point.
private theorem Tame.elliptic_of_abelian (h : Tame G T) (ha : Approx.IsAbelian E)
    (hinf : ∃ g ∈ E, ¬ IsOfFinOrder g) (hf : ∀ g ∈ E, ∃ x : T, g • x = x) :
    E ∈ Elliptic G T := by
  classical
  obtain ⟨g, hg, hn⟩ := hinf
  obtain ⟨x, hx⟩ := hf g hg
  by_cases he : E ≤ stabilizer G x
  · exact ⟨x, he⟩
  obtain ⟨b, hb, hbx⟩ := Set.not_subset.mp (show ¬ (E : Set G) ⊆ stabilizer G x from he)
  have hy : g • b • x = b • x := by rw [← mul_smul, (ha g hg b hb).eq, mul_smul, hx]
  have hxy : x ≠ b • x := fun h => hbx h.symm
  have hh (c : G) (hc : c ∈ E) : ∃ z : T, c • z = z ∧
      dist x z + dist z (b • x) = dist x (b • x) ∧ dist x z = dist z (b • x) := by
    let S : Finset G := {g, b, c}
    have hs : (S : Set G) ⊆ E := by
      intro a ha
      simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> assumption
    have : Nonempty S := ⟨⟨g, by simp [S]⟩⟩
    obtain ⟨z, hz⟩ := h.2.1.2.exists_forall_fixed h.2.1.1 (fun i : S => i.val)
      (fun i => hf i (hs i.property)) (fun i j => hf _ (E.mul_mem (hs i.2) (hs j.2)))
    have hbz : b • z = z := hz ⟨b, by simp [S]⟩
    have he : dist z x = dist z (b • x) := by
      exact (dist_smul b z x).symm.trans (congrArg (fun u => dist u (b • x)) hbz)
    exact ⟨z, hz ⟨c, by simp [S]⟩,
      between_fixed h hn hx hy (hz ⟨g, by simp [S]⟩) hxy he, (dist_comm _ _).trans he⟩
  obtain ⟨z, -, hz, he⟩ := hh g hg
  refine ⟨z, fun c hc => ?_⟩
  obtain ⟨w, hw, h₁, h₂⟩ := hh c hc
  have : z = w := eq_of_dist_add_dist_eq h.2.1.2 hz h₁ (by linarith)
  exact this.symm ▸ (show c ∈ stabilizer G w from hw)

-- Suppose a subgroup acts on a simplicial tree, with edge groups elliptic in a tame action of
-- the ambient group. If each real-tree elliptic subgroup contained in the acting subgroup fixes a
-- vertex, the simplicial action captures all its testable subgroups.
theorem captures_skeleton [MulAction A X] {D : SimpleGraph X} (ht : Tame G T) (hD : D.IsTree)
    (hact : ∀ g : A, ∀ x y, D.Adj x y → D.Adj (g • x) (g • y))
    (he : ∀ x y, D.Adj x y → vertex A x ⊓ vertex A y ∈ Elliptic G T)
    (hfix : ∀ E ∈ Elliptic G T, E ≤ A → ∃ x : X, E ≤ vertex A x) : Captures A X := by
  refine captures_of_elliptics hD hact fun E hE hle hf => ?_
  by_contra hn
  apply hn
  refine hfix E (ht.elliptic_of_abelian hE.1 hE.2.2 ?_) hle
  intro g hg
  obtain ⟨x, hx⟩ := hf g hg
  let a : A := ⟨g, hle hg⟩
  have ha : a • x = x := (mem_vertex (g := a)).mp hx
  obtain ⟨b, hb, hm⟩ := Set.not_subset.mp (show ¬ (E : Set G) ⊆ vertex A x from
    fun h => hn ⟨x, h⟩)
  let k : A := ⟨b, hle hb⟩
  have hk : k • x ≠ x := fun h => hm ((mem_vertex (g := k)).mpr h)
  have hcomm : a * k = k * a := Subtype.ext (hE.1 g hg b hb).eq
  have hy : a • k • x = k • x := by rw [← mul_smul, hcomm, mul_smul, ha]
  obtain ⟨w, hw⟩ := (hD.existsUnique_path x (k • x)).exists
  have hh (y : X) (p : D.Walk x y) (hp : p.IsPath) (hne : y ≠ x) (hy : a • y = y) :
      ∃ t : T, g • t = t := by
    cases p with
    | nil => exact (hne rfl).elim
    | cons hxy p =>
      rename_i z
      have hz : a ∈ stabilizer A z := Labels.stabilizer_path hD hact hp
        (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ p.start_mem_support)
        (show a ∈ (stabilizer A x ⊓ stabilizer A y : Subgroup A) from ⟨ha, hy⟩)
      obtain ⟨t, ht'⟩ := he _ _ hxy
      exact ⟨t, ht' ⟨hx, (mem_vertex (g := a)).mpr hz⟩⟩
  exact hh _ w hw hk hy

end MathlibExt.GroupTheory.Shortening.Internal
