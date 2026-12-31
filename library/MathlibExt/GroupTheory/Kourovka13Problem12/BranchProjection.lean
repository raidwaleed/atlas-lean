/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.TreeCut
import MathlibExt.GroupTheory.Kourovka13Problem12.Hull
import Mathlib.Tactic.Group

/-!
# Equivariant projections of the branches at a vertex
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal.TreeSides

open SimpleGraph MulAction CerednikDrinfeld.Mumford

variable {G X Y : Type*} [Group G] {T : SimpleGraph X} {U : SimpleGraph Y}

/- The interval between two vertices of a simplicial tree is finite, even in a tree
of infinite valence. -/
theorem finite_interval (ht : T.IsTree) (x y : X) :
    {z | T.dist x z + T.dist z y = T.dist x y}.Finite := by
  let I := {z | T.dist x z + T.dist z y = T.dist x y}
  have h (z : I) : T.dist x z.val + T.dist z.val y = T.dist x y := z.property
  let f (z : I) : Fin (T.dist x y + 1) := ⟨T.dist x z.val, by have := h z; omega⟩
  apply Set.finite_coe_iff.mp
  refine Finite.of_injective f ?_
  intro a b hab
  have he : T.dist x a.val = T.dist x b.val := congrArg Fin.val hab
  have hf := four ht x a.val y b.val
  rw [T.dist_comm (u := y) (v := b.val)] at hf
  have ha := h a
  have hb := h b
  apply Subtype.ext
  exact (ht.connected.dist_eq_zero_iff).mp (by omega)

/- A finite subgroup acting without inversions on a tree has a common fixed vertex. -/
theorem finite_fixed_vertex [MulAction G X] [GraphAction G T] (ht : T.IsTree)
    (hn : ∀ x y, T.Adj x y → ∀ g : G, g • x = y → g • y ≠ x)
    (K : Subgroup G) [Finite K] : ∃ z : X, ∀ g ∈ K, g • z = z := by
  obtain ⟨z, hz⟩ := exists_fixed_vertex ht K (fun x y e g => hn x y e g.val)
  exact ⟨z, fun g hg => hz ⟨g, hg⟩⟩

private lemma equivariant_choice {H A B : Type*} [Group H] [MulAction H A] [MulAction H B]
    (P : A → Prop) (hinv : ∀ (g : H) a, P a → P (g • a)) (b : B)
    (hfix : ∀ a, P a → ∃ z : B, ∀ g ∈ stabilizer H a, g • z = z) :
    ∃ q : A → B, ∀ (g : H) a, P a → q (g • a) = g • q a := by
  classical
  let π := Quotient.mk (orbitRel H A)
  have hex (a) : ∃ z : B, P a → ∀ g ∈ stabilizer H a, g • z = z := by
    by_cases h : P a
    · obtain ⟨z, hz⟩ := hfix a h
      exact ⟨z, fun _ => hz⟩
    exact ⟨b, fun ha => (h ha).elim⟩
  choose z hz using hex
  choose k hk using fun a => (show ∃ g : H, g • (π a).out = a from
    Quotient.exact (Quotient.out_eq (π a)).symm)
  refine ⟨fun a => k a • z (π a).out, fun g a ha => ?_⟩
  have e : π (g • a) = π a := Quotient.sound ⟨g, rfl⟩
  have he := hk (g • a)
  dsimp only
  rw [e] at he ⊢
  have h : P (π a).out := by
    have h' := hinv (k a)⁻¹ a ha
    rw [show (k a)⁻¹ • a = (π a).out by rw [inv_smul_eq_iff, hk]] at h'
    exact h'
  have hm : (k (g • a))⁻¹ * (g * k a) ∈ stabilizer H (π a).out := by
    rw [mem_stabilizer_iff, mul_smul, mul_smul, hk, inv_smul_eq_iff, he]
  have hh := hz _ h _ hm
  rw [mul_smul, inv_smul_eq_iff, mul_smul] at hh
  exact hh.symm

private noncomputable def first (ht : T.IsTree) (x y : X) (h : y ≠ x) :=
  (parent ht y x h).choose

private lemma first_spec (ht : T.IsTree) (x y : X) (h : y ≠ x) :
    T.Adj x (first ht x y h) ∧ T.dist y (first ht x y h) < T.dist y x :=
  (parent ht y x h).choose_spec

private lemma first_eq (ht : T.IsTree) (x y z : X) (hy : y ≠ x) (hz : z ≠ x)
    (h : T.dist y z < T.dist y x + T.dist x z) : first ht x y hy = first ht x z hz := by
  obtain ⟨he, hl⟩ := first_spec ht x y hy
  obtain ⟨hf, hh⟩ := first_spec ht x z hz
  refine unique_lower ht he hf hl ?_
  rcases (ht.dist_ne_of_adj y hf).lt_or_gt with h' | h'
  · rw [T.dist_comm (u := y) (v := first ht x z hz), T.dist_comm (u := y) (v := x)] at h'
    rw [T.dist_comm (u := z) (v := first ht x z hz), T.dist_comm (u := z) (v := x)] at hh
    exact (h.ne (through ht hf h' hh)).elim
  exact h'

section Projection

variable [MulAction G X] [GraphAction G T] (x : X) [MulAction (stabilizer G x) Y]
    [GraphAction (stabilizer G x) U]

/- For an action with finite edge groups and a tree action of a vertex stabilizer without
inversions, the group admits a vertex-stabilizer-equivariant map to the second tree, constant
on each branch of the first tree at the chosen vertex. -/
theorem branch_projection (ht : T.IsTree)
    (he : ∀ y, T.Adj x y → Finite (stabilizer G x ⊓ stabilizer G y : Subgroup G))
    (hu : U.IsTree) (hn : ∀ a b, U.Adj a b → ∀ g : stabilizer G x, g • a = b → g • b ≠ a)
    (p : Y) : ∃ ρ : G → Y, ρ 1 = p ∧
      (∀ (h : stabilizer G x) (g : G), ρ (h.val * g) = h • ρ g) ∧
      ∀ g h : G, T.dist (g • x) (h • x) < T.dist (g • x) x + T.dist x (h • x) → ρ g = ρ h := by
  classical
  let H := stabilizer G x
  have fix (h : H) : h.val • x = x := mem_stabilizer_iff.mp h.property
  have hi (h : H) (a : X) (ha : T.Adj x a) : T.Adj x (h • a) := by
    change T.Adj x (h.val • a)
    simpa only [fix] using GraphAction.smul_adj h.val ha
  have hf (y : X) (hy : T.Adj x y) : Finite (stabilizer H y) := by
    have := he y hy
    refine Finite.of_injective (fun k : stabilizer H y =>
      (⟨k.val.val, k.val.property, k.property⟩ : (H ⊓ stabilizer G y : Subgroup G))) ?_
    exact fun _ _ e => Subtype.ext (Subtype.ext
      (congrArg (fun g : (H ⊓ stabilizer G y : Subgroup G) => g.val) e))
  obtain ⟨q, hq⟩ := equivariant_choice (T.Adj x) hi p (fun y hy => by
    have := hf y hy
    exact finite_fixed_vertex hu hn (stabilizer H y))
  let ρ (g : G) := if h : g • x = x then (⟨g, h⟩ : H) • p else q (first ht x (g • x) h)
  have hρ (g : G) (h : g • x ≠ x) : ρ g = q (first ht x (g • x) h) := by
    unfold ρ
    rw [dite_eq_right h]
  refine ⟨ρ, ?_, ?_, ?_⟩
  · unfold ρ
    rw [dite_eq_left (one_smul G x)]
    exact one_smul H p
  · intro h g
    by_cases hg : g • x = x
    · have e : (h.val * g) • x = x := by rw [mul_smul, hg, fix]
      unfold ρ
      rw [dite_eq_left e, dite_eq_left hg, ← mul_smul]
      rfl
    have e : (h.val * g) • x ≠ x := by
      rw [mul_smul]
      exact fun hx => hg (MulAction.injective h.val (hx.trans (fix h).symm))
    obtain ⟨ha, hl⟩ := first_spec ht x (g • x) hg
    rw [hρ _ e, hρ _ hg, ← hq h _ ha]
    congr 1
    obtain ⟨hb, hu⟩ := first_spec ht x _ e
    refine unique_lower ht hb (hi h _ ha) hu ?_
    change T.dist ((h.val * g) • x) (h.val • first ht x (g • x) hg) < _
    rw [mul_smul, dist_smul]
    have hd := dist_smul (T := T) h.val (g • x) x
    rw [fix] at hd
    exact hl.trans_eq hd.symm
  intro g h hh
  have hg : g • x ≠ x := by intro e; rw [e, SimpleGraph.dist_self] at hh; omega
  have hh' : h • x ≠ x := by intro e; rw [e, SimpleGraph.dist_self] at hh; omega
  rw [hρ _ hg, hρ _ hh', first_eq ht x _ _ hg hh' hh]

end Projection

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal.TreeSides
