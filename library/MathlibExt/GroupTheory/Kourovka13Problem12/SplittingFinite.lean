/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.LowestCuts
public import MathlibExt.GroupTheory.Kourovka13Problem12.SplittingGraph

/-!
# Labellings of the graph of splittings of a finitely generated group

That a finitely generated group with more than one end splits over a finite group is a theorem of
J. R. Stallings.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

universe u v

variable {G : Type u} [Group G]

open EndAlg FinSplitting

namespace EndAlg

variable {a b z : EndAlg G}

/- A class nested with two crossing classes is nested with their union. -/
private theorem Nested.sup (hab : ¬ Nested a b) (ha : Nested z a) (hb : Nested z b) :
    Nested z (a ⊔ b) := by
  have h : Nested z (aᶜ ⊓ bᶜ) := by
    refine Nested.inf ?_ (Nested.compl_right.mpr ha) (Nested.compl_right.mpr hb)
    rwa [Nested.compl_left, Nested.compl_right]
  rw [← compl_sup, Nested.compl_right] at h
  exact h

private theorem crossing_both (hp : ¬ Nested z (a ⊓ b)) (hq : ¬ Nested z (a ⊔ b)) :
    ¬ Nested z a := by
  rintro (h | h | h | h)
  · exact hq (Or.inl (h.trans le_sup_left))
  · exact hp (Or.inr (Or.inl (h.trans (compl_le_compl inf_le_left))))
  · exact hq (Or.inr (Or.inr (Or.inl (h.trans le_sup_left))))
  · exact hp (Or.inr (Or.inr (Or.inr (h.trans (compl_le_compl inf_le_left)))))

end EndAlg

/- Suppose that there are finitely many nontrivial classes of least size up to translation and that
only finitely many translates of a class cross any class. If there is a nontrivial class, one of
least size is a cut. -/
theorem exists_isCut_of_finite (S : EdgeSystem.{u, v} G)
    (hfin : ∀ a b : EndAlg G, {g : G | ¬ Nested (g • a) b}.Finite)
    {F : Set (EndAlg G)} (hF : F.Finite) (hcov : ∀ a ∈ leastClasses S, ∃ g : G, g • a ∈ F)
    (hne : ∃ b : EndAlg G, b ≠ ⊥ ∧ b ≠ ⊤) : ∃ a ∈ leastClasses S, IsCut a := by
  let Z (a : EndAlg G) : Set (EndAlg G) := {z | z ∈ leastClasses S ∧ ¬ Nested z a}
  have hZ (a : EndAlg G) : (Z a).Finite := by
    refine (hF.biUnion fun f _ => (hfin f a).image fun g => g • f).subset ?_
    rintro z ⟨hz, hn⟩
    obtain ⟨g, hg⟩ := hcov z hz
    refine Set.mem_biUnion hg ⟨g⁻¹, ?_, inv_smul_smul g z⟩
    change ¬ Nested (g⁻¹ • g • z) a
    rwa [inv_smul_smul]
  obtain ⟨a₀, ha₀, hmin₀⟩ := (measure S.level).wf.has_min {b : EndAlg G | b ≠ ⊥ ∧ b ≠ ⊤} hne
  have hL : a₀ ∈ leastClasses S :=
    ⟨ha₀.1, ha₀.2, fun b h₁ h₂ => not_lt.mp (hmin₀ b ⟨h₁, h₂⟩)⟩
  obtain ⟨a, ha, hmin⟩ := (measure fun a => (Z a).ncard).wf.has_min (leastClasses S) ⟨a₀, hL⟩
  refine ⟨a, ha, ha.1, ha.2.1, fun g => ?_⟩
  by_contra hcross
  let b := g • a
  have hb : b ∈ leastClasses S := smul_mem_leastClasses g ha
  have hZb : (Z b).ncard = (Z a).ncard := by
    have he : Z b = (fun z => g • z) '' Z a := by
      ext z
      constructor
      · rintro ⟨h₁, h₂⟩
        refine ⟨g⁻¹ • z, ⟨smul_mem_leastClasses _ h₁, fun h => h₂ ?_⟩, smul_inv_smul _ _⟩
        rwa [← Nested.smul_iff g⁻¹, inv_smul_smul]
      · rintro ⟨z, ⟨h₁, h₂⟩, rfl⟩
        exact ⟨smul_mem_leastClasses _ h₁, fun h => h₂ ((Nested.smul_iff g).mp h)⟩
    rw [he, Set.ncard_image_of_injective _ (MulAction.injective g)]
  have p₁ : a ⊓ b ≠ ⊥ := fun h => hcross (Or.inr (Or.inl
    (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr h))))
  have p₂ : a ⊓ b ≠ ⊤ := fun h => ha.2.1 (top_unique (h ▸ inf_le_left))
  have q₁ : a ⊔ b ≠ ⊥ := fun h => ha.1 (bot_unique (h ▸ le_sup_left))
  have q₂ : a ⊔ b ≠ ⊤ := fun h => hcross (Or.inr (Or.inr (Or.inl
    (by rw [← codisjoint_iff_compl_le_right, codisjoint_iff]; exact h))))
  have hsum := S.level_inf_add_level_sup a b
  have hba : S.level b = S.level a := EdgeSystem.level_smul g a
  have h₁ := ha.2.2 _ p₁ p₂
  have h₂ := ha.2.2 _ q₁ q₂
  have hp : a ⊓ b ∈ leastClasses S := ⟨p₁, p₂, fun c h h' => by have := ha.2.2 c h h'; omega⟩
  have hq : a ⊔ b ∈ leastClasses S := ⟨q₁, q₂, fun c h h' => by have := ha.2.2 c h h'; omega⟩
  have hmp : (Z a).ncard ≤ (Z (a ⊓ b)).ncard := Nat.le_of_not_lt (hmin _ hp)
  have hmq : (Z a).ncard ≤ (Z (a ⊔ b)).ncard := Nat.le_of_not_lt (hmin _ hq)
  have hU : Z (a ⊓ b) ∪ Z (a ⊔ b) ⊂ Z a ∪ Z b := by
    refine ⟨?_, fun h => ?_⟩
    · rintro z (⟨hz, hn⟩ | ⟨hz, hn⟩)
      · by_contra hcon
        rw [Set.mem_union, not_or] at hcon
        exact hn (Nested.inf hcross (by_contra fun h => hcon.1 ⟨hz, h⟩)
          (by_contra fun h => hcon.2 ⟨hz, h⟩))
      · by_contra hcon
        rw [Set.mem_union, not_or] at hcon
        exact hn (Nested.sup hcross (by_contra fun h => hcon.1 ⟨hz, h⟩)
          (by_contra fun h => hcon.2 ⟨hz, h⟩))
    · rcases h (Or.inr ⟨ha, hcross⟩ : a ∈ Z a ∪ Z b) with h | h
      · exact h.2 (Or.inr (Or.inr (Or.inr (compl_le_compl inf_le_left))))
      · exact h.2 (Or.inl le_sup_left)
  have hI : Z (a ⊓ b) ∩ Z (a ⊔ b) ⊆ Z a ∩ Z b := by
    rintro z ⟨⟨hz, hp⟩, ⟨-, hq⟩⟩
    refine ⟨⟨hz, crossing_both hp hq⟩, ⟨hz, crossing_both (b := a) ?_ ?_⟩⟩
    · rwa [inf_comm]
    · rwa [sup_comm]
  have e₁ := Set.ncard_union_add_ncard_inter _ _ (hZ (a ⊓ b)) (hZ (a ⊔ b))
  have e₂ := Set.ncard_union_add_ncard_inter _ _ (hZ a) (hZ b)
  have e₃ := Set.ncard_lt_ncard hU ((hZ a).union (hZ b))
  have e₄ := Set.ncard_le_ncard hI ((hZ a).inter_of_left _)
  omega

namespace FinSplitting

private theorem finite_of_cover {K : Set (FinSplitting G)} {F : Set (EndAlg G)} (hF : F.Finite)
    (h : ∀ s ∈ K, ∃ a ∈ s, a ∈ F) : K.Finite := by
  refine (hF.biUnion (t := fun f => {s : FinSplitting G | f ∈ s}) fun f _ => ?_).subset ?_
  · exact Set.Subsingleton.finite fun s hs t ht => eq_of_mem hs ht
  intro s hs
  obtain ⟨a, ha, haF⟩ := h s hs
  exact Set.mem_biUnion haF ha

/- There are finitely many splittings of minimal size. -/
private theorem minimal_finite (S : EdgeSystem.{u, v} G)
    (hfin : ∀ a b : EndAlg G, {g : G | ¬ Nested (g • a) b}.Finite)
    {F : Set (EndAlg G)} (hF : F.Finite) (hcov : ∀ a ∈ leastClasses S, ∃ g : G, g • a ∈ F) :
    (minimal S.level).Finite := by
  refine finite_of_cover hF fun s hs => ?_
  obtain ⟨a, ha⟩ := s.exists_mem
  have hcut := isCut ha
  obtain ⟨b, hb, hb'⟩ := exists_isCut_of_finite S hfin hF hcov ⟨a, hcut.ne_bot, hcut.ne_top⟩
  have hle := hs hb'.splitting
  have hr := isSurgeryRank_level S
  rw [rank_eq hr ha, rank_eq hr (mem_splitting hb')] at hle
  obtain ⟨g, hg⟩ := hcov a ⟨hcut.ne_bot, hcut.ne_top, fun c h h' => hle.trans (hb.2.2 c h h')⟩
  exact ⟨_, smul_mem g ha, hg⟩

/- For a finitely generated group there is a finite set of splittings relative to which every
action complex on the splittings with compatibility as adjacency is integrable. -/
theorem exists_integrableRelativeTo (G : Type u) [Group G] [Group.FG G] :
    ∃ S₀ : Set (FinSplitting G), S₀.Finite ∧
      ∀ (A : Type u) [Group A] [MulAction A (FinSplitting G)]
        (C : ActionComplex A (FinSplitting G)), C.R = Compat → C.IntegrableRelativeTo S₀ := by
  obtain ⟨T, hT, hsymm, hgen⟩ := exists_symmetric_generators G
  obtain ⟨F, hF, hcov⟩ := finite_leastClasses hT hsymm hgen
  have hmin := minimal_finite _ finite_crossing hF hcov
  refine ⟨_, hmin, fun A _ _ C hC => ?_⟩
  exact (exists_integrableRelativeTo_of_rank C (φ := id) (I := Set.univ)
    (isSurgeryRank_level (cayleyEdges hT)) finite_crossing Function.injective_id
    (fun x y => by rw [hC]; rfl) isLowerSet_univ (fun s => by simp) hmin).1

/- Compatible splittings of a finitely generated group form a connected graph. -/
theorem connected [Group.FG G] (s t : FinSplitting G) : Relation.ReflTransGen Compat s t :=
  Relation.ReflTransGen.mono (r := fun a b : FinSplitting G => Compat a b ∧ _ ∈ Set.univ)
    (fun _ _ h => h.1) _ _
    (lowerSet_connected (isSurgeryRank_level (cayleyEdges (G := G) Set.finite_empty))
      finite_crossing isLowerSet_univ trivial trivial)

end FinSplitting

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
