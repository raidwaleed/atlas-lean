/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.AbelianTree
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.SplittingAssembly

/-!
# A criterion for capture on a simplicial tree
-/

@[expose] public section

open MathlibExt.GroupTheory.TreeAction
open MathlibExt.GroupTheory.TreeAction.Internal

open Set MulAction SimpleGraph

namespace MathlibExt.GroupTheory.Shortening.Internal

open Approx

universe v

variable {G X : Type v} [Group G] {T : SimpleGraph X}

-- For capture it suffices to handle testable groups consisting of elliptic elements.
theorem captures_of_elliptics {A : Subgroup G} [MulAction A X] (hT : T.IsTree)
    (hact : ∀ g : A, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y))
    (hfix : ∀ E : Subgroup G, Testable E → E ≤ A →
      (∀ g ∈ E, ∃ x : X, g ∈ vertex A x) → ∃ x : X, E ≤ vertex A x) : Captures A X := by
  intro E he ha
  by_cases hh : ∀ g ∈ E, ∃ x : X, g ∈ vertex A x
  · obtain ⟨x, hx⟩ := hfix E he ha hh
    exact ⟨x, E, le_rfl, hx, ∅, finite_empty, by simp⟩
  push Not at hh
  obtain ⟨g, hg, hn⟩ := hh
  let p := Subgroup.inclusion ha
  let act : MulAction E X := MulAction.compHom X p
  have hc (a b : E) : Commute a b := Subtype.ext (he.1 _ a.2 _ b.2).eq
  have hne (x : X) : (⟨g, hg⟩ : E) • x ≠ x := fun h =>
    hn x ((mem_vertex (g := p ⟨g, hg⟩)).mpr h)
  obtain ⟨x, S, hf, hs⟩ := relative_of_hyperbolic hT (fun a => hact (p a)) hc hne
  refine ⟨x, vertex E x, vertex_le _ _, ?_, E.subtype '' S, hf.image _, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact (mem_vertex (g := p a)).mpr ha
  · change Subgroup.closure (E.subtype '' S ∪ E.subtype '' (stabilizer E x : Set E)) = E
    rw [← image_union, ← MonoidHom.map_closure, hs]
    ext y
    exact ⟨fun ⟨x, _, h⟩ => h ▸ x.2, fun h => ⟨⟨y, h⟩, Subgroup.mem_top _, rfl⟩⟩

private theorem unique_fixed_of_finite_edges [MulAction G X] (hT : T.IsTree)
    (hact : ∀ g : G, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y))
    (hf : ∀ E ∈ edgeStabilizers G T, Finite E) (g : G) (hg : ¬ IsOfFinOrder g)
    (x y : X) (hx : g • x = x) (hy : g • y = y) : x = y := by
  obtain ⟨w, hw⟩ := (hT.existsUnique_path x y).exists
  cases w with
  | nil => rfl
  | cons h w =>
    rename_i z
    have he : g ∈ stabilizer G z := Labels.stabilizer_path hT hact hw
      (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ w.start_mem_support)
      (show g ∈ (stabilizer G x ⊓ stabilizer G y : Subgroup G) from ⟨hx, hy⟩)
    let E := stabilizer G x ⊓ stabilizer G z
    have : Finite E := hf _ ⟨x, z, h, rfl⟩
    obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp
      (isOfFinOrder_of_finite (⟨g, hx, he⟩ : E))
    exact False.elim (hg (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨n, hn, congrArg (fun x : E => (x : G)) hp⟩))

-- An action on a tree with finite edge stabilizers captures every testable abelian subgroup.
theorem captures_finite_edges [MulAction G X] (hT : T.IsTree)
    (hact : ∀ g : G, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y))
    (hf : ∀ E ∈ edgeStabilizers G T, Finite E) : Captures (⊤ : Subgroup G) X := by
  refine captures_of_elliptics hT (fun a => hact a) fun E he _ hx => ?_
  obtain ⟨g, hg, hn⟩ := he.2.2
  obtain ⟨x, h⟩ := hx g hg
  rw [vertex_top] at h
  refine ⟨x, ?_⟩
  rw [vertex_top]
  intro b hb
  refine unique_fixed_of_finite_edges hT hact hf g hn (b • x) x ?_ h
  rw [← mul_smul, (he.1 _ hg _ hb).eq, mul_smul, show g • x = x from h]

-- Finite edge stabilizers also give capture relative to any ambient group.
theorem captures_subgroup {A : Subgroup G} [MulAction A X] (hT : T.IsTree)
    (hact : ∀ g : A, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y))
    (hf : ∀ E ∈ edgeStabilizers A T, Finite E) : Captures A X := by
  refine captures_of_elliptics hT hact fun E he hle hx => ?_
  obtain ⟨g, hg, hn⟩ := he.2.2
  obtain ⟨x, h⟩ := hx g hg
  let u : A := ⟨g, hle hg⟩
  have hu : u • x = x := (mem_vertex (g := u)).mp h
  have hnot : ¬ IsOfFinOrder u := by
    intro hh
    obtain ⟨n, hn', hp⟩ := isOfFinOrder_iff_pow_eq_one.mp hh
    exact hn (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn', congrArg A.subtype hp⟩)
  refine ⟨x, fun b hb => ?_⟩
  let v : A := ⟨b, hle hb⟩
  have hc : u * v = v * u := Subtype.ext (he.1 _ hg _ hb).eq
  refine (mem_vertex (g := v)).mpr (unique_fixed_of_finite_edges hT hact hf u hnot (v • x) x ?_ hu)
  rw [← mul_smul, hc, mul_smul, hu]

end MathlibExt.GroupTheory.Shortening.Internal
