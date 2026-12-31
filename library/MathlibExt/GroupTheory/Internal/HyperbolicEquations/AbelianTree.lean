/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.CyclicSubtree

/-!
# Abelian groups acting on simplicial trees
-/

@[expose] public section

open MathlibExt.GroupTheory.TreeAction.Internal

open Set MulAction SimpleGraph

namespace MathlibExt.GroupTheory.Shortening.Internal

variable {G X : Type*} [Group G] [MulAction G X] {T : SimpleGraph X}

-- For an abelian action on a tree, the stabilizers of any finite set of vertices
-- are contained in a common vertex stabilizer.
private theorem finite_stabilizers (hT : T.IsTree)
    (hact : ∀ g : G, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y))
    (hc : ∀ g h : G, Commute g h) {K : Set X} (hf : K.Finite) :
    ∃ x : X, ∀ y ∈ K, stabilizer G y ≤ stabilizer G x := by
  induction K, hf using Set.Finite.induction_on with
  | empty => exact ⟨hT.connected.nonempty.some, by simp⟩
  | @insert x K _ _ ih =>
    obtain ⟨o, ho⟩ := ih
    let Y := {z : X | stabilizer G x ≤ stabilizer G z}
    have hY : LinkedVertices T Y := by
      intro a ha b hb
      obtain ⟨w, hw⟩ := (hT.existsUnique_path a b).exists
      exact ⟨w, fun z hz => (le_inf ha hb).trans (Labels.stabilizer_path hT hact hw hz)⟩
    have hi (g : G) (y : X) (hy : y ∈ Y) : g • y ∈ Y := by
      intro u hu
      change u • g • y = g • y
      rw [← mul_smul, (hc u g).eq, mul_smul, show u • y = y from hy hu]
    obtain ⟨p, hp, -, he⟩ := vertex_projection hT hact hY
      ⟨x, show stabilizer G x ≤ stabilizer G x from le_rfl⟩
    refine ⟨p o, fun y hy => ?_⟩
    rcases mem_insert_iff.mp hy with rfl | h
    · exact hp o
    · intro g hg
      have hgo : g • o = o := ho y h hg
      have h₁ := he g (fun z => ⟨fun h => by simpa using hi g⁻¹ _ h, hi g z⟩) o
      rw [hgo] at h₁
      exact h₁.symm

private theorem choose_transporters (G : Type*) [Group G] [MulAction G X]
    {K : Set X} (hf : K.Finite) :
    ∃ S : Set G, S.Finite ∧ ∀ x ∈ K, ∀ y ∈ K, ∀ g : G, g • x = y → ∃ s ∈ S, s • x = y := by
  classical
  have h (p : X × X) : ∃ s : G, (∃ g : G, g • p.1 = p.2) → s • p.1 = p.2 := by
    by_cases hh : ∃ g : G, g • p.1 = p.2
    · exact ⟨hh.choose, fun _ => hh.choose_spec⟩
    · exact ⟨1, fun h => (hh h).elim⟩
  choose r hr using h
  exact ⟨r '' (K ×ˢ K), (hf.prod hf).image _, fun x hx y hy g hg =>
    ⟨r (x, y), ⟨(x, y), ⟨hx, hy⟩, rfl⟩, hr (x, y) ⟨g, hg⟩⟩⟩

-- An abelian action with a fixed-point-free element gives finite generation relative
-- to a single vertex stabilizer.
theorem relative_of_hyperbolic (hT : T.IsTree)
    (hact : ∀ g : G, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y))
    (hc : ∀ g h : G, Commute g h) {g : G} (hg : ∀ x : X, g • x ≠ x) :
    ∃ x : X, ∃ S : Set G, S.Finite ∧ Subgroup.closure (S ∪ (stabilizer G x : Set G)) = ⊤ := by
  obtain ⟨o⟩ := hT.connected.nonempty
  obtain ⟨p⟩ := hT.connected o (g • o)
  obtain ⟨x, hx⟩ := finite_stabilizers hT hact hc p.support.finite_toSet
  obtain ⟨S, hf, hS⟩ := choose_transporters G p.support.finite_toSet
  refine ⟨x, insert g S, hf.insert g, top_unique ?_⟩
  let L := Subgroup.closure (insert g S ∪ (stabilizer G x : Set G))
  intro b _
  obtain ⟨y, hy, t, ht, hz⟩ := cyclic_overlap hT hact hg p (hc b g)
  obtain ⟨s, hs, he⟩ := hS y hy _ hz (t * b) rfl
  have h₁ : s ∈ L := Subgroup.subset_closure (Or.inl (mem_insert_of_mem g hs))
  have h₂ : t ∈ L := (Subgroup.zpowers_le.mpr (show g ∈ L from
    Subgroup.subset_closure (Or.inl (mem_insert _ _)))) ht
  have h₃ : s⁻¹ * (t * b) ∈ stabilizer G y := by
    change (s⁻¹ * (t * b)) • y = y
    rw [mul_smul, ← he, inv_smul_smul]
  have h₄ : s⁻¹ * (t * b) ∈ L := Subgroup.subset_closure (Or.inr (hx y hy h₃))
  have h₅ := L.mul_mem (L.inv_mem h₂) (L.mul_mem h₁ h₄)
  rw [mul_inv_cancel_left, inv_mul_cancel_left] at h₅
  exact h₅

end MathlibExt.GroupTheory.Shortening.Internal
