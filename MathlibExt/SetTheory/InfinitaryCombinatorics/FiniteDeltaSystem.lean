/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Regular
public import MathlibExt.SetTheory.InfinitaryCombinatorics.DeltaSystem
import Mathlib.Data.Set.Card
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# The Δ-system lemma for infinite families of finite sets

At an uncountable regular cardinal `κ`, every family of at least `κ` finite sets contains a
Δ-system of size `κ`. Conversely, at every uncountable singular cardinal `κ`, there is a family
of `κ` two-element subsets of `κ` containing no Δ-system of size `κ`.

## References

* J. D. Monk, *Notes on Set Theory* (July 22, 2024), Theorem 21.29 and Proposition 21.30.
-/

@[expose] public section

open Cardinal Ordinal Set

namespace MetaMathlibExt

universe u

private theorem exists_deltaSystem_of_ncard_eq {α : Type u} {κ : Cardinal.{u}}
    (hunc : ℵ₀ < κ) (hreg : κ.IsRegular) :
    ∀ n : ℕ, ∀ A : Set (Set α), (∀ s ∈ A, s.Finite ∧ s.ncard = n) → κ ≤ #A →
      ∃ B ⊆ A, κ ≤ #B ∧ ∃ r : Set α, IsDeltaSystem B r
  | 0, A, hA, hsize => by
    exfalso
    have hsub : A ⊆ {(∅ : Set α)} := fun s hs ↦ by
      rw [mem_singleton_iff]
      exact (Set.ncard_eq_zero (hA s hs).1).mp (hA s hs).2
    have hle : #A ≤ 1 := (Cardinal.mk_le_mk_of_subset hsub).trans (by rw [Cardinal.mk_singleton])
    have h1lt : (1 : Cardinal.{u}) < κ := by simpa using hreg.nat_lt 1
    exact (hsize.trans hle).not_gt h1lt
  | n + 1, A, hA, hsize => by
    classical
    by_cases hpt : ∃ x : α, κ ≤ #{s ∈ A | x ∈ s}
    · obtain ⟨x, hx⟩ := hpt
      let Ax : Set (Set α) := {s ∈ A | x ∈ s}
      let A' : Set (Set α) := (fun s ↦ s \ {x}) '' Ax
      have hinj : InjOn (fun s : Set α ↦ s \ {x}) Ax := by
        intro s₁ hs₁ s₂ hs₂ hseq
        have h1 : insert x (s₁ \ {x}) = s₁ := by
          ext y
          by_cases hy : y = x <;> simp [hy, hs₁.2]
        have h2 : insert x (s₂ \ {x}) = s₂ := by
          ext y
          by_cases hy : y = x <;> simp [hy, hs₂.2]
        change s₁ \ {x} = s₂ \ {x} at hseq
        rw [← h1, ← h2, hseq]
      have hA'card : κ ≤ #A' := by
        rw [Cardinal.mk_image_eq_of_injOn _ _ hinj]
        exact hx
      have hA'n : ∀ t ∈ A', t.Finite ∧ t.ncard = n := by
        rintro t ⟨s, ⟨hsA, hxs⟩, rfl⟩
        refine ⟨(hA s hsA).1.sdiff, ?_⟩
        rw [Set.ncard_sdiff_singleton_of_mem hxs, (hA s hsA).2]
        omega
      obtain ⟨B', hB'A', hB'size, r', hB'Δ⟩ :=
        exists_deltaSystem_of_ncard_eq hunc hreg n A' hA'n hA'card
      let B : Set (Set α) := insert x '' B'
      have hBsub : B ⊆ A := by
        rintro s ⟨t, htB', rfl⟩
        obtain ⟨u, ⟨huA, hxu⟩, rfl⟩ := hB'A' htB'
        have hu : insert x (u \ {x}) = u := by
          ext y
          by_cases hy : y = x <;> simp [hy, hxu]
        rwa [hu]
      have hxnot : ∀ t ∈ B', x ∉ t := by
        intro t htB'
        obtain ⟨u, _, rfl⟩ := hB'A' htB'
        simp
      have hinsInj : InjOn (insert x) B' := by
        intro t₁ ht₁ t₂ ht₂ heq
        have h1 : insert x t₁ \ {x} = t₁ := by
          ext y
          by_cases hy : y = x <;> simp [hy, hxnot t₁ ht₁]
        have h2 : insert x t₂ \ {x} = t₂ := by
          ext y
          by_cases hy : y = x <;> simp [hy, hxnot t₂ ht₂]
        rw [← h1, ← h2, heq]
      have hBsize : κ ≤ #B := by
        rw [Cardinal.mk_image_eq_of_injOn _ _ hinsInj]
        exact hB'size
      refine ⟨B, hBsub, hBsize, insert x r', ?_⟩
      rintro s₁ ⟨t₁, ht₁, rfl⟩ s₂ ⟨t₂, ht₂, rfl⟩ hne
      have htne : t₁ ≠ t₂ := fun h ↦ hne (congrArg (insert x) h)
      rw [← Set.insert_inter_distrib, hB'Δ ht₁ ht₂ htne]
    · push Not at hpt
      let S : Set (Set (Set α)) := {C | C ⊆ A ∧ C.PairwiseDisjoint id}
      have hzorn : ∃ B, Maximal (fun C ↦ C ∈ S) B := by
        refine zorn_subset S fun c hc hchain ↦ ⟨⋃₀ c, ⟨?_, ?_⟩, fun C hC ↦ subset_sUnion_of_mem hC⟩
        · exact sUnion_subset fun C hC ↦ (hc hC).1
        · rintro s ⟨C₁, hC₁, hs₁⟩ t ⟨C₂, hC₂, ht₂⟩ hst
          rcases hchain.total hC₁ hC₂ with hle | hle
          · exact (hc hC₂).2 (hle hs₁) ht₂ hst
          · exact (hc hC₁).2 hs₁ (hle ht₂) hst
      obtain ⟨B, hBmax⟩ := hzorn
      have hBA : B ⊆ A := hBmax.prop.1
      have hBdisj : B.PairwiseDisjoint id := hBmax.prop.2
      have hBΔ : IsDeltaSystem B ∅ := fun s hs t ht hst ↦
        Set.disjoint_iff_inter_eq_empty.mp (hBdisj hs ht hst)
      refine ⟨B, hBA, ?_, ∅, hBΔ⟩
      by_contra hlt
      have hBlt : #B < κ := lt_of_not_ge hlt
      let U : Set α := ⋃ s : B, (s : Set α)
      have hUlt : #U < κ := by
        rw [Cardinal.card_iUnion_lt_iff_forall_of_isRegular hreg hBlt]
        intro s
        have : Finite (s : Set α) := (hA s.1 (hBA s.2)).1.to_subtype
        exact (Cardinal.lt_aleph0_of_finite (s : Set α)).trans hunc
      let Hit : Set (Set α) := ⋃ x : U, {s ∈ A | x.1 ∈ s}
      have hHitlt : #Hit < κ := by
        rw [Cardinal.card_iUnion_lt_iff_forall_of_isRegular hreg hUlt]
        intro x
        exact hpt x.1
      have hnotSub : ¬ A ⊆ Hit := fun hsub ↦
        (hsize.trans (Cardinal.mk_le_mk_of_subset hsub)).not_gt hHitlt
      obtain ⟨s₀, hs₀A, hs₀Hit⟩ := Set.not_subset.mp hnotSub
      have hdisj_s₀ : ∀ t ∈ B, Disjoint s₀ t := by
        intro t htB
        rw [Set.disjoint_left]
        intro x hxs₀ hxt
        have hxU : x ∈ U := mem_iUnion.mpr ⟨⟨t, htB⟩, hxt⟩
        exact hs₀Hit (mem_iUnion.mpr ⟨⟨x, hxU⟩, hs₀A, hxs₀⟩)
      have hs₀notB : s₀ ∉ B := by
        intro hs₀B
        have hne : s₀.Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [(hA s₀ hs₀A).2]; omega)
        obtain ⟨x, hxs₀⟩ := hne
        exact Set.disjoint_left.mp (hdisj_s₀ s₀ hs₀B) hxs₀ hxs₀
      have hinsS : insert s₀ B ∈ S := by
        refine ⟨Set.insert_subset hs₀A hBA, ?_⟩
        rw [Set.pairwiseDisjoint_insert]
        exact ⟨hBdisj, fun t ht _ ↦ hdisj_s₀ t ht⟩
      have hle : insert s₀ B ⊆ B := hBmax.le_of_ge hinsS (subset_insert s₀ B)
      exact hs₀notB (hle (mem_insert s₀ B))

/-- At an uncountable regular cardinal `κ`, every family of at least `κ` finite sets
contains a Δ-system of size exactly `κ`. In particular, taking `κ = ℵ₁` gives an
uncountable Δ-system inside any uncountable family of finite sets. -/
theorem exists_deltaSystem_of_isRegular {α : Type u} {κ : Cardinal.{u}}
    (hunc : ℵ₀ < κ) (hreg : κ.IsRegular) (A : Set (Set α))
    (hfin : ∀ s ∈ A, s.Finite) (hsize : κ ≤ #A) :
    ∃ B ⊆ A, #B = κ ∧ ∃ r : Set α, IsDeltaSystem B r := by
  have hex_n : ∃ n : ℕ, κ ≤ #{s ∈ A | s.ncard = n} := by
    by_contra hall
    push Not at hall
    have hcov : A = ⋃ n : ULift.{u} ℕ, {s ∈ A | s.ncard = n.down} := by
      ext s
      simp only [mem_iUnion, mem_ofPred_eq]
      exact ⟨fun hs ↦ ⟨⟨s.ncard⟩, hs, rfl⟩, fun ⟨_, hs, _⟩ ↦ hs⟩
    have hulift : #(ULift.{u} ℕ) < κ := by
      rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
      exact hunc
    have hAlt : #A < κ := by
      rw [hcov, Cardinal.card_iUnion_lt_iff_forall_of_isRegular hreg hulift]
      intro n
      exact hall n.down
    exact hsize.not_gt hAlt
  obtain ⟨n, hn⟩ := hex_n
  have hAn : ∀ s ∈ {s ∈ A | s.ncard = n}, s.Finite ∧ s.ncard = n :=
    fun s hs ↦ ⟨hfin s hs.1, hs.2⟩
  obtain ⟨B₀, hB₀sub, hB₀size, r, hB₀Δ⟩ :=
    exists_deltaSystem_of_ncard_eq hunc hreg n {s ∈ A | s.ncard = n} hAn hn
  obtain ⟨B, hBB₀, hBcard⟩ := Cardinal.le_mk_iff_exists_subset.mp hB₀size
  exact ⟨B, hBB₀.trans (hB₀sub.trans fun _ hs ↦ hs.1), hBcard, r, hB₀Δ.mono hBB₀⟩

/-- At an uncountable singular cardinal `κ`, there is a family of `κ` two-element subsets
of `κ` with no Δ-system of size `κ`, even if the root is allowed to be empty. -/
theorem exists_family_of_pairs_without_deltaSystem {κ : Cardinal.{u}}
    (hunc : ℵ₀ < κ) (hsing : κ.IsSingular) :
    ∃ A : Set (Set κ.ord.ToType), #A = κ ∧ (∀ s ∈ A, #s = 2) ∧
      ∀ B ⊆ A, #B = κ → ∀ r : Set κ.ord.ToType, ¬ IsDeltaSystem B r := by
  classical
  let _ := hunc
  let cf : Cardinal.{u} := κ.ord.cof
  have hcf_lt : cf < κ := hsing.cof_ord_lt
  obtain ⟨f, hf⟩ := Ordinal.exists_isFundamentalSeq (o := κ.ord) rfl
  let I : Type u := cf.ord.ToType
  have hI_card : #I = cf := by
    rw [Cardinal.mk_toType, Cardinal.card_ord]
  let α (i : I) : Ordinal.{u} := (f (Ordinal.ToType.toOrd i)).1
  have hα_lt (i : I) : α i < κ.ord := (f (Ordinal.ToType.toOrd i)).2
  have hα_card_lt (i : I) : (α i).card < κ := Cardinal.lt_ord.mp (hα_lt i)
  let P : Type u := Σ i : I, (α i).ToType
  have hP_le : #P ≤ κ := by
    rw [Cardinal.mk_sigma]
    calc
      Cardinal.sum (fun i : I ↦ #((α i).ToType))
        ≤ Cardinal.sum (fun _ : I ↦ κ) :=
          Cardinal.sum_le_sum _ _ fun i ↦ by
            rw [Cardinal.mk_toType]
            exact (hα_card_lt i).le
      _ = #I * κ := by
        rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id]
      _ ≤ κ * κ := mul_le_mul_of_nonneg_right (hI_card.le.trans hcf_lt.le) zero_le
      _ = κ := Cardinal.mul_eq_self hsing.aleph0_le
  have hκ_le_P : κ ≤ #P := by
    have hlim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hsing.aleph0_le
    have hex_i : ∀ x : κ.ord.ToType, ∃ i : I, (Ordinal.ToType.toOrd x).1 < α i := by
      intro x
      have hox1 : (Ordinal.ToType.toOrd x).1 + 1 < κ.ord :=
        hlim.add_one_lt (Ordinal.ToType.toOrd x).2
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hf.isCofinal_range ⟨(Ordinal.ToType.toOrd x).1 + 1, hox1⟩
      let i : I := Ordinal.ToType.mk j
      refine ⟨i, lt_of_lt_of_le (Order.lt_succ _) ?_⟩
      change (Ordinal.ToType.toOrd x).1 + 1 ≤ (f (Ordinal.ToType.toOrd i)).1
      have hidx : Ordinal.ToType.toOrd i = j := Ordinal.ToType.mk.symm_apply_apply j
      rw [hidx]
      exact hj
    let g : κ.ord.ToType → P := fun x ↦
      let i : I := Classical.choose (hex_i x)
      ⟨i, Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd x).1, Classical.choose_spec (hex_i x)⟩⟩
    have hg_inj : Function.Injective g := by
      intro x₁ x₂ heq
      let proj : P → Ordinal.{u} := fun p ↦ (Ordinal.ToType.toOrd p.2).1
      have hproj : ∀ x, proj (g x) = (Ordinal.ToType.toOrd x).1 := fun x ↦ by
        simp [proj, g, Ordinal.ToType.toOrd]
      have hteq : Ordinal.ToType.toOrd x₁ = Ordinal.ToType.toOrd x₂ :=
        Subtype.ext (by rw [← hproj x₁, ← hproj x₂, heq])
      exact Ordinal.ToType.mk.symm.injective hteq
    have hmk : #(κ.ord.ToType) = κ := by
      rw [Cardinal.mk_toType, Cardinal.card_ord]
    rw [← hmk]
    exact Cardinal.mk_le_of_injective hg_inj
  have hP_eq : #P = κ := le_antisymm hP_le hκ_le_P
  let X : Type u := I ⊕ P
  have hX_eq : #X = #(κ.ord.ToType) := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, hI_card, hP_eq,
      Cardinal.add_eq_right hsing.aleph0_le hcf_lt.le, Cardinal.mk_toType, Cardinal.card_ord]
  obtain ⟨e⟩ := Cardinal.eq.mp hX_eq
  let pair : P → Set X := fun p ↦ {Sum.inl p.1, Sum.inr p}
  have hpair_inj : Function.Injective pair := by
    intro p q heq
    have hmem : Sum.inr p ∈ pair q := by
      rw [← heq]
      simp [pair]
    simp only [pair, mem_insert_iff, mem_singleton_iff, reduceCtorEq, Sum.inr.injEq,
      false_or] at hmem
    exact hmem
  let A₀ : Set (Set X) := Set.range pair
  let A : Set (Set κ.ord.ToType) := (fun s ↦ e '' s) '' A₀
  have hA_card : #A = κ := by
    have hinj_img : InjOn (fun s : Set X ↦ e '' s) A₀ :=
      (Set.image_injective.mpr e.injective).injOn
    rw [Cardinal.mk_image_eq_of_injOn _ _ hinj_img, Cardinal.mk_range_eq pair hpair_inj, hP_eq]
  have hA_pairs : ∀ s ∈ A, #s = 2 := by
    rintro s ⟨_, ⟨p, rfl⟩, rfl⟩
    rw [Cardinal.mk_image_eq e.injective]
    have hne : (Sum.inl p.1 : X) ∉ ({Sum.inr p} : Set X) := by simp
    rw [Cardinal.mk_insert hne, Cardinal.mk_singleton, one_add_one_eq_two]
  refine ⟨A, hA_card, hA_pairs, fun B hBA hBcard r hBΔ ↦ ?_⟩
  let B₀ : Set (Set X) := (fun s ↦ e.symm '' s) '' B
  have hB₀sub : B₀ ⊆ A₀ := by
    rintro t ⟨s, hsB, rfl⟩
    obtain ⟨u, huA₀, rfl⟩ := hBA hsB
    simpa [Equiv.symm_image_image] using huA₀
  have hB₀card : #B₀ = κ := by
    rw [Cardinal.mk_image_eq_of_injOn _ _ (Set.image_injective.mpr e.symm.injective).injOn, hBcard]
  have hB₀Δ : IsDeltaSystem B₀ (e.symm '' r) := by
    rintro t₁ ⟨s₁, hs₁, rfl⟩ t₂ ⟨s₂, hs₂, rfl⟩ hne
    have hsne : s₁ ≠ s₂ := fun h ↦ hne (congrArg (e.symm '' ·) h)
    rw [← Set.image_inter e.symm.injective, hBΔ hs₁ hs₂ hsne]
  let r₀ : Set X := e.symm '' r
  by_cases hr : r₀ = ∅
  · let anchor : B₀ → I := fun t ↦ (Classical.choose (hB₀sub t.2)).1
    have hanchor_inj : Function.Injective anchor := by
      intro t₁ t₂ heq
      by_contra hne
      have htne : t₁.1 ≠ t₂.1 := fun h ↦ hne (Subtype.ext h)
      set p₁ := Classical.choose (hB₀sub t₁.2)
      set p₂ := Classical.choose (hB₀sub t₂.2)
      have hp₁ : pair p₁ = t₁.1 := Classical.choose_spec (hB₀sub t₁.2)
      have hp₂ : pair p₂ = t₂.1 := Classical.choose_spec (hB₀sub t₂.2)
      have hmem : Sum.inl p₁.1 ∈ t₁.1 ∩ t₂.1 := by
        refine ⟨?_, ?_⟩
        · rw [← hp₁]; simp [pair]
        · rw [← hp₂, show p₁.1 = p₂.1 from heq]; simp [pair]
      have hinter : t₁.1 ∩ t₂.1 = ∅ := hr ▸ hB₀Δ t₁.2 t₂.2 htne
      rw [hinter] at hmem
      exact hmem
    have hle : #B₀ ≤ #I := Cardinal.mk_le_of_injective hanchor_inj
    rw [hB₀card, hI_card] at hle
    exact hle.not_gt hcf_lt
  · obtain ⟨z, hzr⟩ := Set.nonempty_iff_ne_empty.mpr hr
    have hmem_all : ∀ t ∈ B₀, z ∈ t := by
      intro t ht
      have hex_other : ∃ t' ∈ B₀, t' ≠ t := by
        by_contra hnone
        push Not at hnone
        have hsub : B₀ ⊆ {t} := fun t' ht' ↦ mem_singleton_iff.mpr (hnone t' ht')
        have hle : #B₀ ≤ 1 :=
          (Cardinal.mk_le_mk_of_subset hsub).trans (by rw [Cardinal.mk_singleton])
        rw [hB₀card] at hle
        exact hle.not_gt (by simpa using hsing.natCast_lt 1)
      obtain ⟨t', ht', hne⟩ := hex_other
      have hinter : t ∩ t' = r₀ := hB₀Δ ht ht' hne.symm
      exact (hinter.symm ▸ hzr).1
    cases z with
    | inr p₀ =>
      have hsub : B₀ ⊆ {pair p₀} := by
        intro t ht
        obtain ⟨p, rfl⟩ := hB₀sub ht
        have hz := hmem_all (pair p) ht
        simp only [pair, mem_insert_iff, mem_singleton_iff, reduceCtorEq, false_or] at hz
        rw [mem_singleton_iff, (Sum.inr.inj hz).symm]
      have hle : #B₀ ≤ 1 :=
        (Cardinal.mk_le_mk_of_subset hsub).trans (by rw [Cardinal.mk_singleton])
      rw [hB₀card] at hle
      exact hle.not_gt (by simpa using hsing.natCast_lt 1)
    | inl i₀ =>
      have hsub : B₀ ⊆ (fun y : (α i₀).ToType ↦ pair ⟨i₀, y⟩) '' Set.univ := by
        intro t ht
        obtain ⟨⟨i, y⟩, rfl⟩ := hB₀sub ht
        have hz := hmem_all (pair ⟨i, y⟩) ht
        simp only [pair, mem_insert_iff, mem_singleton_iff, reduceCtorEq, or_false] at hz
        have hi : i = i₀ := (Sum.inl.inj hz).symm
        subst hi
        exact ⟨y, mem_univ y, rfl⟩
      have hle : #B₀ ≤ #((α i₀).ToType) :=
        (Cardinal.mk_le_mk_of_subset hsub).trans
          ((Cardinal.mk_image_le).trans (by rw [Cardinal.mk_univ]))
      rw [hB₀card, Cardinal.mk_toType] at hle
      exact hle.not_gt (hα_card_lt i₀)

end MetaMathlibExt
