/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.CutSize
import Mathlib.GroupTheory.OrderOfElement

/-!
# Surgery on nested families of cuts
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

universe u v

variable {G : Type u} [Group G]

namespace EndAlg

variable {a b z a' b' : EndAlg G}

/- A class nested with two crossing classes is nested with their intersection. -/
theorem Nested.inf (hab : ¬ Nested a b) (ha : Nested z a) (hb : Nested z b) :
    Nested z (a ⊓ b) := by
  have hl : aᶜ ≤ (a ⊓ b)ᶜ := compl_le_compl inf_le_left
  have hr : bᶜ ≤ (a ⊓ b)ᶜ := compl_le_compl inf_le_right
  rcases ha with ha | ha | ha | ha
  · rcases hb with hb | hb | hb | hb
    · exact Or.inl (le_inf ha hb)
    · exact Or.inr (Or.inl (hb.trans hr))
    · exact (hab (Or.inr (Or.inr (Or.inl ((compl_le_compl ha).trans hb))))).elim
    · exact Or.inr (Or.inr (Or.inr (hb.trans hr)))
  · exact Or.inr (Or.inl (ha.trans hl))
  · rcases hb with hb | hb | hb | hb
    · exact (hab (Or.inr (Or.inr (Or.inl
        (compl_le_iff_compl_le.mp ((compl_le_compl hb).trans ha)))))).elim
    · exact Or.inr (Or.inl (hb.trans hr))
    · exact Or.inr (Or.inr (Or.inl (le_inf ha hb)))
    · exact Or.inr (Or.inr (Or.inr (hb.trans hr)))
  · exact Or.inr (Or.inr (Or.inr (ha.trans hl)))

private theorem disjoint_corner (h : a ≤ a'ᶜ) : Nested (a ⊓ b) (a' ⊓ b') :=
  Or.inr (Or.inl ((inf_le_left.trans h).trans (compl_le_compl inf_le_left)))

private theorem corner_nested_aux (hab' : ¬ Nested a' b')
    (ha : Nested a a') (hc : ¬ Nested a' b)
    (h₁ : a' < a → Nested a' b) (h₂ : a < a' → Nested a b') (h₃ : a'ᶜ < a → Nested a' b)
    (h₄ : a = a' → b' = b ∨ b ≤ b'ᶜ) : Nested (a ⊓ b) (a' ⊓ b') := by
  have same (he : a = a') : Nested (a ⊓ b) (a' ⊓ b') := by
    rcases h₄ he with h | h
    · rw [he, h]; exact .refl _
    · exact Or.inr (Or.inl ((inf_le_right.trans h).trans (compl_le_compl inf_le_right)))
  rcases ha with ha | ha | ha | ha
  · rcases ha.eq_or_lt with he | hlt
    · exact same he
    rcases h₂ hlt with h | h | h | h
    · exact Or.inl (le_inf (inf_le_left.trans ha) (inf_le_left.trans h))
    · exact Or.inr (Or.inl ((inf_le_left.trans h).trans (compl_le_compl inf_le_right)))
    · exact (hab' (Or.inr (Or.inr (Or.inl ((compl_le_compl ha).trans h))))).elim
    · exact (hab' (Or.inr (Or.inr (Or.inr ((compl_le_compl ha).trans h))))).elim
  · exact disjoint_corner ha
  · have ha' : a'ᶜ ≤ a := compl_le_iff_compl_le.mp ha
    rcases ha'.eq_or_lt with he | hlt
    · exact disjoint_corner he.ge
    · exact (hc (h₃ hlt)).elim
  · have ha' : a' ≤ a := compl_le_compl_iff_le.mp ha
    rcases ha'.eq_or_lt with he | hlt
    · exact same he.symm
    · exact (hc (h₁ hlt)).elim

/- The intersections of two crossing pairs are nested under suitable minimality conditions. -/
private theorem corner_nested (hab : ¬ Nested a b) (hab' : ¬ Nested a' b')
    (ha : Nested a a') (hb : Nested b b')
    (h₁ : a' < a → Nested a' b) (h₂ : a < a' → Nested a b') (h₃ : a'ᶜ < a → Nested a' b)
    (h₃' : aᶜ < a' → Nested a b')
    (h₄ : a = a' → b' = b ∨ b ≤ b'ᶜ) : Nested (a ⊓ b) (a' ⊓ b') := by
  by_cases hc : Nested a' b
  · by_cases hc' : Nested a b'
    · exact (Nested.inf hab (Nested.inf hab' ha hc').symm (Nested.inf hab' hc.symm hb).symm).symm
    · refine (corner_nested_aux hab ha.symm hc' h₂ h₁ h₃' ?_).symm
      intro he
      rcases h₄ he.symm with h | h
      · exact Or.inl h.symm
      · exact Or.inr (le_compl_comm.mp h)
  · exact corner_nested_aux hab' ha hc h₁ h₂ h₃ h₄

/- An element of finite order which makes a class smaller fixes it. -/
private theorem smul_eq_of_le {g : G} (hg : IsOfFinOrder g) (h : g • b ≤ b) : g • b = b := by
  obtain ⟨n, hn, he⟩ := hg.exists_pow_eq_one
  have key (m : ℕ) : g ^ (m + 1) • b ≤ g • b := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, mul_smul]
      exact (smul_le_smul_iff.mpr h).trans ih
  refine h.antisymm ?_
  have := key (n - 1)
  rwa [Nat.sub_add_cancel hn, he, one_smul] at this

/- An element of finite order which makes a class larger fixes it. -/
private theorem smul_eq_of_ge {g : G} (hg : IsOfFinOrder g) (h : b ≤ g • b) : g • b = b := by
  have h' : g⁻¹ • b ≤ b := by rw [← smul_le_smul_iff (g := g), smul_inv_smul]; exact h
  have := smul_eq_of_le hg.inv h'
  rw [← this, smul_inv_smul, this]

/- A class nested with its translates can be oriented so that its distinct translates by a group
of elements of finite order are disjoint. -/
private theorem exists_orientation (F : Subgroup G) (hF : ∀ g ∈ F, IsOfFinOrder g)
    (hb : ∀ g : G, Nested b (g • b)) :
    ∃ b', (b' = b ∨ b' = bᶜ) ∧ ∀ g ∈ F, g • b' = b' ∨ g • b' ≤ b'ᶜ := by
  by_cases h : ∀ g ∈ F, g • b = b ∨ g • b ≤ bᶜ
  · exact ⟨b, Or.inl rfl, h⟩
  push Not at h
  obtain ⟨k, hk, h₁, h₂⟩ := h
  have hlt : k • bᶜ < b := by
    refine lt_of_le_of_ne ?_ ?_
    · rcases (hb k).symm with h | h | h | h
      · exact (h₁ (smul_eq_of_le (hF k hk) h)).elim
      · exact (h₂ h).elim
      · rwa [smul_compl]
      · exact (h₁ (smul_eq_of_ge (hF k hk) (compl_le_compl_iff_le.mp h))).elim
    · intro he
      rw [smul_compl] at he
      exact h₂ (compl_eq_comm.mp he).ge
  refine ⟨bᶜ, Or.inr rfl, fun g hg => ?_⟩
  rw [smul_compl, compl_compl]
  rcases (hb g).symm with h | h | h | h
  · rw [smul_eq_of_le (hF g hg) h]; exact Or.inl rfl
  · exfalso
    have h' : (k * g) • b < b := by
      rw [mul_smul]
      exact (smul_le_smul_iff.mpr h).trans_lt hlt
    exact h'.ne (smul_eq_of_le (hF _ (F.mul_mem hk hg)) h'.le)
  · exact Or.inr h
  · rw [smul_eq_of_ge (hF g hg) (compl_le_compl_iff_le.mp h)]; exact Or.inl rfl

open EdgeSystem

variable {S : EdgeSystem.{u, v} G}

/- The intersection of minimal representatives of two comparable classes is a minimal
representative of the smaller class. -/
private theorem size_inter_eq {A B : Set G} (hA : AlmostInvariant A) (hB : AlmostInvariant B)
    (hAB : mk A hA ≤ mk B hB) (h₁ : S.size A = S.level (mk A hA))
    (h₂ : S.size B = S.level (mk B hB)) :
    mk (A ∩ B) (hA.inter hB) = mk A hA ∧ S.size (A ∩ B) = S.level (mk A hA) := by
  have hi : mk (A ∩ B) (hA.inter hB) = mk A hA := by
    rw [← mk_inf_mk (hA := hA) (hB := hB), inf_eq_left.mpr hAB]
  have hu : mk (A ∪ B) (hA.union hB) = mk B hB := by
    rw [← mk_sup_mk (hA := hA) (hB := hB), sup_eq_right.mpr hAB]
  refine ⟨hi, ?_⟩
  have h := size_inter_add_size_union (S := S) hA hB
  have h₃ := level_le (S := S) (hA.inter hB)
  have h₄ := level_le (S := S) (hA.union hB)
  rw [hi] at h₃
  rw [hu] at h₄
  omega

/- A minimal representative contains a minimal representative invariant under a given finite
group of elements preserving the class. -/
private theorem exists_invariant (F : Subgroup G) [Finite F] {A : Set G} (hA : AlmostInvariant A)
    (hF : ∀ g ∈ F, g • mk A hA = mk A hA) (h : S.size A = S.level (mk A hA)) :
    ∃ A' hA', mk A' hA' = mk A hA ∧ S.size A' = S.level (mk A hA) ∧ A' ⊆ A ∧
      ∀ g ∈ F, (fun x => g⁻¹ * x) ⁻¹' A' = A' := by
  classical
  have key (T : Finset G) (hT : ∀ t ∈ T, t ∈ F) :
      ∃ hA' : AlmostInvariant {x | x ∈ A ∧ ∀ t ∈ T, t⁻¹ * x ∈ A},
        mk _ hA' = mk A hA ∧ S.size {x | x ∈ A ∧ ∀ t ∈ T, t⁻¹ * x ∈ A} = S.level (mk A hA) := by
    induction T using Finset.induction_on with
    | empty => simpa using ⟨hA, h⟩
    | insert t T _ ih =>
      obtain ⟨hA', h₁, h₂⟩ := ih fun t ht => hT t (Finset.mem_insert_of_mem ht)
      have ht := hF t (hT t (Finset.mem_insert_self _ _))
      have he : {x | x ∈ A ∧ ∀ s ∈ insert t T, s⁻¹ * x ∈ A} =
          {x | x ∈ A ∧ ∀ s ∈ T, s⁻¹ * x ∈ A} ∩ (fun x => t⁻¹ * x) ⁻¹' A := by
        ext x
        simp only [Finset.mem_insert, forall_eq_or_imp, Set.mem_ofPred_eq, Set.mem_inter_iff,
          Set.mem_preimage]
        tauto
      have hs := size_inter_eq (S := S) hA' (hA.translate t)
        (by rw [h₁, ← smul_mk (hA := hA), ht]) (by rw [h₁, h₂])
        (by rw [size_translate hA, ← smul_mk (hA := hA), ht, h])
      rw [he]
      exact ⟨hA'.inter (hA.translate t), hs.1.trans h₁, by rw [hs.2, h₁]⟩
  have hf : (F : Set G).Finite := Set.toFinite _
  obtain ⟨hA', h₁, h₂⟩ := key hf.toFinset (by simp)
  refine ⟨_, hA', h₁, h₂, fun x hx => hx.1, fun g hg => ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.Finite.mem_toFinset, SetLike.mem_coe]
  constructor
  · rintro ⟨h₃, h₄⟩
    refine ⟨by simpa using h₄ g⁻¹ (F.inv_mem hg), fun t ht => ?_⟩
    have := h₄ (g⁻¹ * t) (F.mul_mem (F.inv_mem hg) ht)
    simpa [mul_assoc] using this
  · rintro ⟨h₃, h₄⟩
    refine ⟨h₄ g hg, fun t ht => ?_⟩
    have := h₄ (g * t) (F.mul_mem hg ht)
    simpa [mul_assoc] using this

/- The size estimate for surgery. -/
private theorem surgery_size (F : Subgroup G) [Finite F] {A B : Set G} (hA : AlmostInvariant A)
    (hB : AlmostInvariant B) (hF : ∀ g ∈ F, g • mk A hA = mk A hA)
    (h₁ : S.size A = S.level (mk A hA)) (h₂ : S.size B = S.level (mk B hB))
    (h₃ : 2 * (S.inner A B).ncard ≤ S.size B)
    (ho : ∀ g ∈ F, g • mk B hB = mk B hB ∨ g • mk B hB ≤ (mk B hB)ᶜ) :
    ∃ b', (b' = mk B hB ∨ b' = (mk B hB)ᶜ) ∧ (∀ g ∈ F, g • b' = b' ∨ g • b' ≤ b'ᶜ) ∧
      2 * S.level (mk A hA ⊓ b') ≤ S.level (mk A hA) + S.level (mk B hB) := by
  by_cases hfix : ∀ g ∈ F, g • mk B hB = mk B hB
  · have h := size_inter_add_size_inter_compl (S := S) hA hB
    have h₄ := level_le (S := S) (hA.inter hB)
    have h₅ := level_le (S := S) (hA.inter hB.compl)
    rw [← mk_inf_mk (hA := hA) (hB := hB)] at h₄
    rw [← mk_inf_mk (hA := hA) (hB := hB.compl), ← compl_mk (hA := hB)] at h₅
    rcases le_total (S.level (mk A hA ⊓ mk B hB)) (S.level (mk A hA ⊓ (mk B hB)ᶜ)) with hle | hle
    · exact ⟨_, Or.inl rfl, ho, by omega⟩
    · exact ⟨_, Or.inr rfl, fun g hg => Or.inl (by rw [smul_compl, hfix g hg]), by omega⟩
  push Not at hfix
  obtain ⟨g, hg, hne⟩ := hfix
  have hd := (ho g hg).resolve_left hne
  obtain ⟨A', hA', hm, hs, hsub, hinv⟩ := exists_invariant F hA hF h₁
  refine ⟨_, Or.inl rfl, ho, ?_⟩
  have hC := hB.translate g
  have h := size_inter_diff_add (S := S) hA' hB hC
  have he : (S.inner A' ((fun x => g⁻¹ * x) ⁻¹' B)).ncard = (S.inner A' B).ncard := by
    have := ncard_inner_translate (S := S) hA' hB g
    rwa [hinv g hg] at this
  have hle := Set.ncard_le_ncard (inner_mono (S := S) (C := B) hsub) (inner_finite hB)
  have h₄ := level_le (S := S) (hA'.inter (hB.inter hC.compl))
  have h₅ := level_le (S := S) (hA'.inter (hC.inter hB.compl))
  have e₁ : mk _ (hA'.inter (hB.inter hC.compl)) = mk A hA ⊓ mk B hB := by
    rw [← mk_inf_mk (hA := hA') (hB := hB.inter hC.compl), ← mk_inf_mk (hA := hB) (hB := hC.compl),
      ← compl_mk (hA := hC), ← smul_mk (hA := hB), hm, inf_eq_left.mpr (le_compl_comm.mp hd)]
  have e₂ : mk _ (hA'.inter (hC.inter hB.compl)) = g • (mk A hA ⊓ mk B hB) := by
    rw [← mk_inf_mk (hA := hA') (hB := hC.inter hB.compl), ← mk_inf_mk (hA := hC) (hB := hB.compl),
      ← compl_mk (hA := hB), ← smul_mk (hA := hB), hm, inf_eq_left.mpr hd, smul_inf, hF g hg]
  rw [e₁] at h₄
  rw [e₂, level_smul] at h₅
  omega

/- A family of classes closed under complements and translations whose members are pairwise
nested. -/
structure IsNestedFamily (U : Set (EndAlg G)) : Prop where
  compl : ∀ a ∈ U, aᶜ ∈ U
  smul : ∀ g : G, ∀ a ∈ U, g • a ∈ U
  nested : ∀ a ∈ U, ∀ b ∈ U, Nested a b

private theorem exists_good_minimal (S : EdgeSystem.{u, v} G) {U : Set (EndAlg G)}
    (hU : IsNestedFamily U) (hcr : {z | z ∈ U ∧ ¬ Nested z b}.Finite)
    (hne : ∃ z ∈ U, ¬ Nested z b) {B : Set G} (hB : AlmostInvariant B) :
    ∃ A, ∃ hA : AlmostInvariant A, Minimal (· ∈ {z | z ∈ U ∧ ¬ Nested z b}) (mk A hA) ∧
      S.size A = S.level (mk A hA) ∧ 2 * (S.inner A B).ncard ≤ S.size B := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨a₁, -, h₁⟩ := hcr.exists_le_minimal hz
  have hc : a₁ᶜ ∈ {z | z ∈ U ∧ ¬ Nested z b} :=
    ⟨hU.compl _ h₁.prop.1, fun h => h₁.prop.2 (Nested.compl_left.mp h)⟩
  obtain ⟨a₂, hle, h₂⟩ := hcr.exists_le_minimal hc
  obtain ⟨A₁, hA₁, rfl, hs₁⟩ := S.exists_level_eq a₁
  obtain ⟨A₂, hA₂, rfl, hs₂⟩ := S.exists_level_eq a₂
  have h := size_inter_eq (S := S) hA₂ hA₁.compl hle hs₂
    (by rw [size_compl, ← compl_mk (hA := hA₁), level_compl, hs₁])
  have hd : A₁ ∩ (A₂ ∩ A₁ᶜ) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false]
    tauto
  have hi := ncard_inner_add_le (S := S) hB hd
  by_cases hle' : 2 * (S.inner A₁ B).ncard ≤ S.size B
  · exact ⟨A₁, hA₁, h₁, hs₁, hle'⟩
  · exact ⟨_, hA₂.inter hA₁.compl, by rw [h.1]; exact h₂, by rw [h.1, h.2], by omega⟩

/- Surgery: a nested family crossed by a class nested with its translates has a member whose
intersection with this class or its complement is a cut nested with the family, of size at most the
mean of the two sizes. -/
theorem surgery (S : EdgeSystem.{u, v} G) {U : Set (EndAlg G)} (hU : IsNestedFamily U)
    (hb : ∀ g : G, Nested b (g • b)) (hfin : ∀ a ∈ U, {g : G | ¬ Nested (g • a) b}.Finite)
    (hcr : {z | z ∈ U ∧ ¬ Nested z b}.Finite) (hne : ∃ z ∈ U, ¬ Nested z b) :
    ∃ a ∈ U, ¬ Nested a b ∧ ∃ b', (b' = b ∨ b' = bᶜ) ∧ IsCut (a ⊓ b') ∧
      (∀ z ∈ U, Nested z (a ⊓ b')) ∧ 2 * S.level (a ⊓ b') ≤ S.level a + S.level b := by
  obtain ⟨B, hB, rfl, hsB⟩ := S.exists_level_eq b
  obtain ⟨A, hA, hmin, hsA, hI⟩ := exists_good_minimal S hU hcr hne hB
  let F := MulAction.stabilizer G (mk A hA)
  have hF : ∀ g ∈ F, g • mk A hA = mk A hA := fun g hg => hg
  have : Finite F := by
    refine Set.Finite.to_subtype ((hfin _ hmin.prop.1).subset fun g hg => ?_)
    change ¬ Nested (g • mk A hA) _
    rw [hF g hg]
    exact hmin.prop.2
  have ho : ∀ g ∈ F, IsOfFinOrder g := fun g hg =>
    F.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨g, hg⟩ : F))
  obtain ⟨b', hb', hor⟩ := exists_orientation F ho hb
  have hsize : ∃ c, (c = mk B hB ∨ c = (mk B hB)ᶜ) ∧ (∀ g ∈ F, g • c = c ∨ g • c ≤ cᶜ) ∧
      2 * S.level (mk A hA ⊓ c) ≤ S.level (mk A hA) + S.level (mk B hB) := by
    rcases hb' with rfl | rfl
    · exact surgery_size F hA hB hF hsA hsB hI hor
    · obtain ⟨c, h₁, h₂, h₃⟩ := surgery_size F hA hB.compl hF hsA
        (by rw [size_compl, ← compl_mk (hA := hB), level_compl, hsB])
        (by rwa [inner_compl, size_compl]) hor
      rw [← compl_mk (hA := hB)] at h₁ h₃
      rw [level_compl] at h₃
      rw [compl_compl] at h₁
      exact ⟨c, h₁.symm, h₂, h₃⟩
  obtain ⟨c, hc, hor, hle⟩ := hsize
  have hcn (z : EndAlg G) : Nested z c ↔ Nested z (mk B hB) := by
    rcases hc with rfl | rfl
    · exact Iff.rfl
    · exact Nested.compl_right
  have hac : ¬ Nested (mk A hA) c := fun h => hmin.prop.2 ((hcn _).mp h)
  have hc' (g : G) : Nested c (g • c) := by
    rcases hc with rfl | rfl
    · exact hb g
    · rw [smul_compl, Nested.compl_left, Nested.compl_right]; exact hb g
  have low (z : EndAlg G) (hz : z ∈ U) (hlt : z < mk A hA) : Nested z c := by
    by_contra h
    exact hmin.not_prop_of_lt hlt ⟨hz, fun h' => h ((hcn z).mpr h')⟩
  refine ⟨_, hmin.prop.1, hmin.prop.2, c, hc, ⟨?_, ?_, ?_⟩, ?_, hle⟩
  · intro h
    exact hac (Or.inr (Or.inl (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr h))))
  · intro h
    have : mk A hA = ⊤ := top_unique (h ▸ inf_le_left)
    exact hac (Or.inr (Or.inr (Or.inl (by rw [this, compl_top]; exact bot_le))))
  · intro g
    rw [smul_inf]
    have hinv (z : EndAlg G) (h : Nested (g⁻¹ • z) c) : Nested z (g • c) := by
      rwa [← Nested.smul_iff g⁻¹, inv_smul_smul]
    have hlt (z : EndAlg G) (h : z < g • mk A hA) : g⁻¹ • z < mk A hA := by
      rw [lt_iff_le_not_ge] at h ⊢
      rw [← smul_le_smul_iff (g := g), ← smul_le_smul_iff (g := g) (b := g⁻¹ • z),
        smul_inv_smul]
      exact h
    refine corner_nested hac (by rwa [Nested.smul_iff]) (hU.nested _ hmin.prop.1 _
      (hU.smul g _ hmin.prop.1)) (hc' g) (low _ (hU.smul g _ hmin.prop.1)) ?_ ?_ ?_ ?_
    · exact fun h => hinv _ (low _ (hU.smul _ _ hmin.prop.1) (hlt _ h))
    · exact fun h => Nested.compl_left.mp (low _ (hU.compl _ (hU.smul g _ hmin.prop.1)) h)
    · exact fun h => Nested.compl_left.mp
        (hinv _ (low _ (hU.smul _ _ (hU.compl _ hmin.prop.1)) (hlt _ h)))
    · intro h
      rcases hor g h.symm with h | h
      · exact Or.inl h
      · exact Or.inr (le_compl_comm.mp h)
  · intro z hz
    have hn := hU.nested _ hmin.prop.1 z hz
    by_cases h : Nested z c
    · exact Nested.inf hac hn.symm h
    have hz' : z ∈ {z | z ∈ U ∧ ¬ Nested z (mk B hB)} := ⟨hz, fun h' => h ((hcn z).mpr h')⟩
    have hz'' : zᶜ ∈ {z | z ∈ U ∧ ¬ Nested z (mk B hB)} :=
      ⟨hU.compl z hz, fun h' => hz'.2 (Nested.compl_left.mp h')⟩
    apply Nested.symm
    rcases hn with hn | hn | hn | hn
    · exact Or.inl (inf_le_left.trans hn)
    · exact Or.inr (Or.inl (inf_le_left.trans hn))
    · exact Or.inr (Or.inl (inf_le_left.trans
        (hmin.le_of_le hz'' (compl_le_iff_compl_le.mp hn))))
    · exact Or.inl (inf_le_left.trans (hmin.le_of_le hz' (compl_le_compl_iff_le.mp hn)))

end EndAlg

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
