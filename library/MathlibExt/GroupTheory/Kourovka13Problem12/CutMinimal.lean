/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.CutFinite

/-!
# Cuts of minimal size
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

universe u v

variable {G : Type u} [Group G]

open EndAlg

/- The directed Cayley edges leaving a set. -/
private def coboundary (T A : Set G) : Set (G × G) := {p | p.1 ∈ A ∧ p.2 ∉ A ∧ p.1⁻¹ * p.2 ∈ T}

/- A set is connected if it is not a union of two nonempty parts with no Cayley edge from the
first one to the second one. -/
private def CayleyConnected (T A : Set G) : Prop :=
  ∀ Y ⊆ A, Y.Nonempty → (∀ x ∈ Y, ∀ y ∈ A, y ∉ Y → x⁻¹ * y ∉ T) → Y = A

variable {T : Set G}

omit [Group G] in
private theorem finite_steps (R : G → G → Prop) {x y : G} (h : Relation.ReflTransGen R x y) :
    ∃ W : Set (G × G), W.Finite ∧ (∀ e ∈ W, R e.1 e.2) ∧
      ∀ A : Set G, x ∈ A → y ∉ A → ∃ e ∈ W, e.1 ∈ A ∧ e.2 ∉ A := by
  induction h with
  | refl => exact ⟨∅, Set.finite_empty, by simp, fun A h h' => (h' h).elim⟩
  | @tail y z _ hy ih =>
    obtain ⟨W, hW, hR, h⟩ := ih
    refine ⟨insert (y, z) W, hW.insert _, ?_, fun A hx hz => ?_⟩
    · rintro e (rfl | he)
      · exact hy
      · exact hR e he
    · by_cases hyA : y ∈ A
      · exact ⟨_, Or.inl rfl, hyA, hz⟩
      · obtain ⟨e, he, h'⟩ := h A hx hyA
        exact ⟨e, Or.inr he, h'⟩

/- There are finitely many connected sets with connected complement and with coboundary of
bounded size containing a given nonempty set of edges. -/
private theorem finite_connected_cuts (n : ℕ) (D : Finset (G × G))
    (hD : D.Nonempty) :
    {A : Set G | ↑D ⊆ coboundary T A ∧ CayleyConnected T A ∧ CayleyConnected T Aᶜ ∧
      (coboundary T A).Finite ∧ (coboundary T A).ncard ≤ n}.Finite := by
  classical
  induction hk : n + 1 - D.card generalizing D with
  | zero =>
    refine Set.finite_empty.subset ?_
    rintro A ⟨h₁, -, -, h₂, h₃⟩
    have := Set.ncard_le_ncard h₁ h₂
    rw [Set.ncard_coe_finset] at this
    omega
  | succ k ih =>
    let R (x y : G) : Prop := x⁻¹ * y ∈ T ∧ (x, y) ∉ D ∧ (y, x) ∉ D
    let Z : Set G := {z | ∃ p ∈ D, Relation.ReflTransGen R p.1 z}
    by_cases hZ : ∃ q ∈ D, q.2 ∈ Z
    · obtain ⟨q, hq, p, hp, hpath⟩ := hZ
      obtain ⟨W, hW, hR, hcross⟩ := finite_steps R hpath
      refine (hW.biUnion (t := fun e => {A : Set G | e ∉ D ∧ ↑(insert e D) ⊆ coboundary T A ∧
        CayleyConnected T A ∧ CayleyConnected T Aᶜ ∧ (coboundary T A).Finite ∧
          (coboundary T A).ncard ≤ n}) fun e he => ?_).subset ?_
      · by_cases hmem : e ∈ D
        · exact Set.finite_empty.subset fun A h => h.1 hmem
        · refine (ih (insert e D) (Finset.insert_nonempty _ _) ?_).subset fun A h => h.2
          rw [Finset.card_insert_of_notMem hmem]
          omega
      · rintro A ⟨h₁, h₂⟩
        obtain ⟨e, he, h₃, h₄⟩ := hcross A (h₁ hp).1 (h₁ hq).2.1
        have h₅ := hR e he
        refine Set.mem_biUnion he ⟨h₅.2.1, ?_, h₂⟩
        rw [Finset.coe_insert]
        exact Set.insert_subset ⟨h₃, h₄, h₅.1⟩ h₁
    · push Not at hZ
      refine (Set.finite_singleton Z).subset ?_
      rintro A ⟨h₁, h₂, h₃, -⟩
      obtain ⟨d, hd⟩ := hD
      have step {x y : G} (hx : x ∈ Z) (hs : x⁻¹ * y ∈ T) (h : x ∈ A ↔ y ∈ A) : y ∈ Z := by
        obtain ⟨p, hp, hpath⟩ := hx
        refine ⟨p, hp, hpath.tail ⟨hs, fun he => ?_, fun he => ?_⟩⟩
        · exact (h₁ he).2.1 (h.mp (h₁ he).1)
        · exact (h₁ he).2.1 (h.mpr (h₁ he).1)
      have e₁ : A ∩ Z = A := h₂ _ Set.inter_subset_left ⟨d.1, (h₁ hd).1, d, hd, .refl⟩
        fun x hx y hy hy' hs => hy' ⟨hy, step hx.2 hs ⟨fun _ => hy, fun _ => hx.1⟩⟩
      refine Set.Subset.antisymm (fun x hx => (e₁.ge hx).2) fun x hx => ?_
      by_contra hxA
      have e₂ : Aᶜ ∩ Z = Aᶜ := h₃ _ Set.inter_subset_left ⟨x, hxA, hx⟩
        fun x hx y hy hy' hs => hy' ⟨hy, step hx.2 hs
          ⟨fun h => (hx.1 h).elim, fun h => (hy h).elim⟩⟩
      exact hZ d hd (e₂.ge (h₁ hd).2.1).2

/- The edges of a Cayley graph. -/
def cayleyEdges (hT : T.Finite) : EdgeSystem.{u, u} G where
  E := {p : G × G // p.1⁻¹ * p.2 ∈ T}
  act :=
    { smul g e := ⟨(g * e.1.1, g * e.1.2), by simpa [mul_assoc] using e.2⟩
      one_smul e := Subtype.ext (Prod.ext (one_mul _) (one_mul _))
      mul_smul g h e := Subtype.ext (Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _)) }
  src e := pure e.1.1
  tgt e := pure e.1.2
  src_smul _ _ _ _ := Iff.rfl
  tgt_smul _ _ _ _ := Iff.rfl
  finite A hA := by
    refine ((hT.biUnion fun s _ => (hA.symmDiff_finite s).image fun x => (x, x * s)).preimage
      Subtype.val_injective.injOn).subset ?_
    rintro ⟨⟨x, y⟩, hs⟩ he
    refine Set.mem_biUnion hs ⟨x, ?_, by simp⟩
    have he' : ¬ (x ∈ A ↔ y ∈ A) := he
    simp only [Set.mem_union, Set.mem_ofPred_eq, mul_inv_cancel_left]
    tauto

/- A set separates a Cayley edge when it contains exactly one of its endpoints. -/
private theorem mem_cut_cayleyEdges (hT : T.Finite) {A : Set G} (e : (cayleyEdges hT).E) :
    e ∈ (cayleyEdges hT).cut A ↔ ¬ (e.1.1 ∈ A ↔ e.1.2 ∈ A) := Iff.rfl

/- The coboundary of an almost invariant set is finite, and its cardinality is at most the size. -/
private theorem coboundary_finite (hT : T.Finite) {A : Set G} (hA : AlmostInvariant A) :
    (coboundary T A).Finite ∧ (coboundary T A).ncard ≤ (cayleyEdges hT).size A := by
  have h : coboundary T A ⊆ Subtype.val '' (cayleyEdges hT).cut A := by
    rintro p ⟨h₁, h₂, h₃⟩
    exact ⟨⟨p, h₃⟩, fun h => h₂ (h.mp h₁), rfl⟩
  have hf := (EdgeSystem.cut_finite (S := cayleyEdges hT) hA).image Subtype.val
  exact ⟨hf.subset h, (Set.ncard_le_ncard h hf).trans
    (Set.ncard_image_of_injective _ Subtype.val_injective).le⟩

/- Almost invariance can be tested on generators. -/
private theorem AlmostInvariant.of_generators (hT : ∀ s ∈ T, s⁻¹ ∈ T)
    (hgen : Subgroup.closure T = ⊤)
    {A : Set G} (h : ∀ s ∈ T, {x | x ∈ A ∧ x * s ∉ A}.Finite) : AlmostInvariant A := by
  intro g
  have step (g s : G) (hs : s ∈ T) (hg : {x | x ∈ A ∧ x * g ∉ A}.Finite) :
      {x | x ∈ A ∧ x * (g * s) ∉ A}.Finite := by
    refine (hg.union ((h s hs).preimage (f := (· * g)) (mul_left_injective g).injOn)).subset ?_
    rintro x ⟨h₁, h₂⟩
    by_cases hx : x * g ∈ A
    · exact Or.inr ⟨hx, by simpa [mul_assoc] using h₂⟩
    · exact Or.inl ⟨h₁, hx⟩
  have hg : g ∈ Subgroup.closure T := by rw [hgen]; trivial
  induction hg using Subgroup.closure_induction_right with
  | one => simp
  | mul_right g _ y hy ih => exact step g y hy ih
  | mul_inv_cancel g _ y hy ih => exact step g y⁻¹ (hT y hy) ih

/- Any set which is neither empty nor everything separates the endpoints of a Cayley edge. -/
private theorem size_pos (hT : T.Finite) (hsymm : ∀ s ∈ T, s⁻¹ ∈ T) (hgen : Subgroup.closure T = ⊤)
    {A : Set G} (hA : AlmostInvariant A) (h₁ : A.Nonempty) (h₂ : Aᶜ.Nonempty) :
    (coboundary T A).Nonempty ∧ 0 < (cayleyEdges hT).size A := by
  have hne : (coboundary T A).Nonempty := by
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty] at hcon
    obtain ⟨x, hx⟩ := h₁
    obtain ⟨y, hy⟩ := h₂
    have step (g s : G) (hs : s ∈ T) (hg : x * g ∈ A) : x * (g * s) ∈ A := by
      by_contra hno
      have : (x * g, x * (g * s)) ∈ coboundary T A := ⟨hg, hno, by simpa [mul_assoc] using hs⟩
      rw [hcon] at this
      exact this
    have all (g : G) : x * g ∈ A := by
      have hg : g ∈ Subgroup.closure T := by rw [hgen]; trivial
      induction hg using Subgroup.closure_induction_right with
      | one => simpa using hx
      | mul_right g _ y hy ih => exact step g y hy ih
      | mul_inv_cancel g _ y hy ih => exact step g y⁻¹ (hsymm y hy) ih
    exact hy (by simpa using all (x⁻¹ * y))
  refine ⟨hne, ?_⟩
  have h := coboundary_finite hT hA
  exact ((Set.ncard_pos h.1).mpr hne).trans_le h.2

/- A representative of minimal size of a nontrivial class of minimal size is connected. -/
private theorem cayleyConnected_of_minimal (hT : T.Finite) (hsymm : ∀ s ∈ T, s⁻¹ ∈ T)
    (hgen : Subgroup.closure T = ⊤) {A : Set G} (hA : AlmostInvariant A) (h₁ : mk A hA ≠ ⊥)
    (h₂ : mk A hA ≠ ⊤)
    (hmin : ∀ b : EndAlg G, b ≠ ⊥ → b ≠ ⊤ → (cayleyEdges hT).size A ≤ (cayleyEdges hT).level b) :
    CayleyConnected T A := by
  intro Y hY hne hsep
  by_contra hYA
  have hZ : (A \ Y).Nonempty := by
    rw [Set.sdiff_nonempty]
    exact fun h => hYA (hY.antisymm h)
  have hYi : AlmostInvariant Y := by
    refine .of_generators hsymm hgen fun s hs => ((hA s).subset ?_)
    rintro x ⟨hx, hx'⟩
    exact ⟨hY hx, fun h => hsep x hx _ h hx' (by simpa using hs)⟩
  have hZi : AlmostInvariant (A \ Y) := hA.inter hYi.compl
  have hsum : (cayleyEdges hT).size Y + (cayleyEdges hT).size (A \ Y) ≤
      (cayleyEdges hT).size A := by
    have key (x y : G) (hs : x⁻¹ * y ∈ T) (hx : x ∈ A) (hy : y ∈ A) : x ∈ Y ↔ y ∈ Y := by
      constructor
      · intro h
        by_contra h'
        exact hsep x h y hy h' hs
      · intro h
        by_contra h'
        exact hsep y h x hx h' (by simpa using hsymm _ hs)
    unfold EdgeSystem.size
    rw [← Set.ncard_union_eq _ (EdgeSystem.cut_finite hYi) (EdgeSystem.cut_finite hZi)]
    · refine Set.ncard_le_ncard ?_ (EdgeSystem.cut_finite hA)
      intro e he
      have hk := key _ _ e.2
      have hx := @hY e.1.1
      have hy := @hY e.1.2
      rw [mem_cut_cayleyEdges]
      rcases he with he | he
      · have he : ¬ (e.1.1 ∈ Y ↔ e.1.2 ∈ Y) := he
        tauto
      · have he : ¬ ((e.1.1 ∈ A ∧ e.1.1 ∉ Y) ↔ (e.1.2 ∈ A ∧ e.1.2 ∉ Y)) := he
        tauto
    · rw [Set.disjoint_left]
      intro e he he'
      have hk := key _ _ e.2
      have hx := @hY e.1.1
      have hy := @hY e.1.2
      have he : ¬ (e.1.1 ∈ Y ↔ e.1.2 ∈ Y) := he
      have he' : ¬ ((e.1.1 ∈ A ∧ e.1.1 ∉ Y) ↔ (e.1.2 ∈ A ∧ e.1.2 ∉ Y)) := he'
      tauto
  have hYc : Yᶜ.Nonempty := hZ.mono (show A \ Y ⊆ Yᶜ from fun x hx => hx.2)
  have hZc : (A \ Y)ᶜ.Nonempty := hne.mono fun x hx h => h.2 hx
  have p₁ := (size_pos hT hsymm hgen hYi hne hYc).2
  have p₂ := (size_pos hT hsymm hgen hZi hZ hZc).2
  have small {X : Set G} (hX : AlmostInvariant X) (hXA : X ⊆ A)
      (hlt : (cayleyEdges hT).size X < (cayleyEdges hT).size A) : X.Finite := by
    rw [← mk_eq_bot (hA := hX)]
    by_contra hb
    have ht : mk X hX ≠ ⊤ := by
      intro h
      apply h₂
      rw [mk_eq_top] at h ⊢
      exact h.subset (Set.compl_subset_compl.mpr hXA)
    have := hmin _ hb ht
    have := EdgeSystem.level_le (S := cayleyEdges hT) hX
    omega
  apply h₁
  rw [mk_eq_bot]
  refine ((small hYi hY (by omega)).union (small hZi Set.sdiff_subset (by omega))).subset ?_
  intro x hx
  by_cases h : x ∈ Y
  · exact Or.inl h
  · exact Or.inr ⟨hx, h⟩

/- The nontrivial classes of least size. -/
def leastClasses (S : EdgeSystem.{u, v} G) : Set (EndAlg G) :=
  {a | a ≠ ⊥ ∧ a ≠ ⊤ ∧ ∀ b : EndAlg G, b ≠ ⊥ → b ≠ ⊤ → S.level a ≤ S.level b}

/- The complement of a nontrivial class of least size is one as well. -/
private theorem compl_mem_leastClasses {S : EdgeSystem.{u, v} G} {a : EndAlg G}
    (h : a ∈ leastClasses S) :
    aᶜ ∈ leastClasses S :=
  ⟨fun e => h.2.1 (compl_eq_bot.mp e), fun e => h.1 (compl_eq_top.mp e), fun b h₁ h₂ => by
    rw [EdgeSystem.level_compl]; exact h.2.2 b h₁ h₂⟩

/- A translate of a nontrivial class of least size is one as well. -/
theorem smul_mem_leastClasses {S : EdgeSystem.{u, v} G} {a : EndAlg G} (g : G)
    (h : a ∈ leastClasses S) : g • a ∈ leastClasses S :=
  ⟨fun e => h.1 (smul_eq_bot.mp e), fun e => h.2.1 (smul_eq_top.mp e), fun b h₁ h₂ => by
    rw [EdgeSystem.level_smul]; exact h.2.2 b h₁ h₂⟩

/- In the Cayley graph of a finite symmetric generating set, only finitely many nontrivial
classes of least size occur up to translation. -/
theorem finite_leastClasses (hT : T.Finite) (hsymm : ∀ s ∈ T, s⁻¹ ∈ T)
    (hgen : Subgroup.closure T = ⊤) : ∃ F : Set (EndAlg G), F.Finite ∧
      ∀ a ∈ leastClasses (cayleyEdges hT), ∃ g : G, g • a ∈ F := by
  classical
  by_cases hex : ∃ a₀, a₀ ∈ leastClasses (cayleyEdges hT)
  swap
  · exact ⟨∅, Set.finite_empty, fun a ha => (hex ⟨a, ha⟩).elim⟩
  obtain ⟨a₀, ha₀⟩ := hex
  let n := (cayleyEdges hT).level a₀
  let K (s : G) := {A : Set G | ↑({((1 : G), s)} : Finset (G × G)) ⊆ coboundary T A ∧
    CayleyConnected T A ∧ CayleyConnected T Aᶜ ∧
      (coboundary T A).Finite ∧ (coboundary T A).ncard ≤ n}
  have hK (s : G) : (K s).Finite := finite_connected_cuts n _ (Finset.singleton_nonempty _)
  let c (A : Set G) : EndAlg G := if h : AlmostInvariant A then mk A h else ⊥
  refine ⟨c '' ⋃ s ∈ T, K s, (hT.biUnion fun s _ => hK s).image c, fun a ha => ?_⟩
  obtain ⟨A, hA, rfl, hs⟩ := (cayleyEdges hT).exists_level_eq a
  have hn : (cayleyEdges hT).level (mk A hA) = n :=
    (ha.2.2 _ ha₀.1 ha₀.2.1).antisymm (ha₀.2.2 _ ha.1 ha.2.1)
  have h₁ : A.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    exact ha.1 rfl
  have h₂ : Aᶜ.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    exact ha.2.1 (mk_eq_top.mpr (h ▸ Set.finite_empty))
  obtain ⟨⟨x, y⟩, hx, hy, hxy⟩ := (size_pos hT hsymm hgen hA h₁ h₂).1
  have hA' := hA.translate x⁻¹
  have hs' : (cayleyEdges hT).size ((fun z => x⁻¹⁻¹ * z) ⁻¹' A) =
      (cayleyEdges hT).level (mk _ hA') := by
    rw [EdgeSystem.size_translate hA, ← smul_mk (hA := hA), EdgeSystem.level_smul, hs]
  have ha' : mk _ hA' ∈ leastClasses (cayleyEdges hT) := by
    rw [← smul_mk (hA := hA)]; exact smul_mem_leastClasses _ ha
  have hn' : (cayleyEdges hT).level (mk _ hA') = n := by
    rw [← smul_mk (hA := hA), EdgeSystem.level_smul, hn]
  refine ⟨x⁻¹, (fun z => x⁻¹⁻¹ * z) ⁻¹' A, Set.mem_biUnion hxy ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.coe_singleton, Set.singleton_subset_iff]
    exact ⟨by simpa using hx, by simpa using hy, by simpa using hxy⟩
  · exact cayleyConnected_of_minimal hT hsymm hgen hA' ha'.1 ha'.2.1
      fun b h₁ h₂ => by rw [hs']; exact ha'.2.2 b h₁ h₂
  · have h := compl_mem_leastClasses ha'
    rw [compl_mk] at h
    exact cayleyConnected_of_minimal hT hsymm hgen hA'.compl h.1 h.2.1
      fun b h₁ h₂ => by rw [EdgeSystem.size_compl, hs']; exact ha'.2.2 b h₁ h₂
  · exact (coboundary_finite hT hA').1
  · exact (coboundary_finite hT hA').2.trans (by rw [hs', hn'])
  · simp only [c, dite_eq_left hA']
    rfl

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
