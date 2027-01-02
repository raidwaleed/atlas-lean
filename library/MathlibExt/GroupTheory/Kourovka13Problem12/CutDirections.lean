/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.CutFinite
public import MathlibExt.GroupTheory.Kourovka13Problem12.SplittingRecovery
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Finite

/-!
# Directions of translates of almost invariant sets
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open Filter EndAlg MulAction

universe u

variable {G : Type u} [Group G]

private theorem almost_mem {A : Set G} (h : AlmostInvariant A) (s : G) :
    ∀ᶠ g in cofinite, g ∈ A → g * s ∈ A := by
  change {g : G | ¬ (g ∈ A → g * s ∈ A)}.Finite
  simpa only [not_imp] using h s

private theorem almost_inv_mem {A : Set G} (h : AlmostInvariant A) (s : G) :
    ∀ᶠ g in cofinite, g⁻¹ ∈ A → g⁻¹ * s ∈ A := by
  change {g : G | ¬ (g⁻¹ ∈ A → g⁻¹ * s ∈ A)}.Finite
  simp only [not_imp]
  exact (h s).preimage inv_injective.injOn

/- Let `A` and `B` be almost invariant sets of a finitely generated group. For all but finitely
many `g` in `B` with `g⁻¹` not in `A`, the translate of `A` by `g` is contained in `B`. -/
theorem AlmostInvariant.eventual_subset [Group.FG G] {A B : Set G}
    (hA : AlmostInvariant A) (hB : AlmostInvariant B) :
    ∀ᶠ g in cofinite, g ∈ B → g⁻¹ ∉ A → ∀ x ∈ A, g * x ∈ B := by
  obtain ⟨D, hd, hf⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  let T := D ∪ (fun x => x⁻¹) ⁻¹' D
  have hf' : T.Finite := hf.union (hf.preimage inv_injective.injOn)
  have hs : ∀ x ∈ T, x⁻¹ ∈ T := by
    rintro x (hx | hx)
    · exact Or.inr (by simpa using hx)
    · exact Or.inl hx
  have ht : Subgroup.closure T = ⊤ := top_unique (hd ▸ Subgroup.closure_mono Set.subset_union_left)
  filter_upwards [(frontierPoints_finite hf' hA).eventually_all.mpr (fun x _ => almost_mem hB x),
    (frontierPoints_finite hf' hB).eventually_all.mpr (fun x _ => almost_inv_mem hA.compl x)]
    with g h₁ h₂ hg hgi x hx
  let P := (fun y => g⁻¹ * y) ⁻¹' Aᶜ
  have hp (y) (hy : y ∈ frontierPoints T P) : y ∈ B := by
    change y ∈ frontierPoints T ((fun z => g⁻¹ * z) ⁻¹' Aᶜ) at hy
    rw [mem_frontierPoints_preimage, frontierPoints_compl] at hy
    simpa using h₁ _ hy hg
  have hq (y) (hy : y ∈ frontierPoints T B) : y ∈ P := h₂ y hy hgi
  have one : 1 ∈ P := by simpa [P] using hgi
  exact (mem_or_mem_of_frontierPoints hs ht hp hq one (g * x)).resolve_left (by simpa [P] using hx)

/- In a finitely generated group, for a fixed class `b` and all but finitely many `g`, the
translate of the side not containing `g⁻¹` lies on one side of `b`. -/
private theorem AlmostInvariant.eventual_direction [Group.FG G] {A : Set G}
    (hA : AlmostInvariant A) (b : EndAlg G) :
    ∀ᶠ g in cofinite, g⁻¹ ∉ A → g • mk A hA ≤ b ∨ g • mk A hA ≤ bᶜ := by
  obtain ⟨B, hB, rfl⟩ := exists_rep b
  filter_upwards [hA.eventual_subset hB, hA.eventual_subset hB.compl] with g h k hg
  rw [smul_mk, compl_mk, mk_le_mk, mk_le_mk]
  by_cases hm : g ∈ B
  · left
    apply Set.finite_empty.subset
    rintro x ⟨hx, hn⟩
    exact (hn (by simpa using h hm hg (g⁻¹ * x) hx)).elim
  · right
    apply Set.finite_empty.subset
    rintro x ⟨hx, hn⟩
    exact (hn (by simpa only [mul_inv_cancel_left] using k hm hg (g⁻¹ * x) hx)).elim

/- In a finitely generated group, for almost every `g` belonging to `B`, some orientation of the
translated cut is contained in the class of `B`. -/
theorem AlmostInvariant.eventual_side [Group.FG G] {B : Set G} (hB : AlmostInvariant B)
    (a : EndAlg G) : ∀ᶠ g : G in cofinite, g ∈ B → g • a ≤ mk B hB ∨ g • aᶜ ≤ mk B hB := by
  obtain ⟨A, hA, rfl⟩ := exists_rep a
  filter_upwards [hA.eventual_subset hB, hA.compl.eventual_subset hB] with g h k hg
  rw [compl_mk, smul_mk, smul_mk, mk_le_mk, mk_le_mk]
  by_cases hm : g⁻¹ ∈ A
  · right
    apply Set.finite_empty.subset
    rintro x ⟨hx, hn⟩
    exact (hn (by simpa using k hg (not_not.mpr hm) (g⁻¹ * x) hx)).elim
  · left
    apply Set.finite_empty.subset
    rintro x ⟨hx, hn⟩
    exact (hn (by simpa using h hg hm (g⁻¹ * x) hx)).elim

private theorem no_cut_inside {a b : EndAlg G} (ha : a ≠ ⊥) (h : a < b)
    (he : b ≤ a ∨ b ≤ aᶜ) : False := by
  rcases he with he | he
  · exact h.not_ge he
  exact ha ((inf_eq_left.mpr (h.le.trans he)).symm.trans inf_compl_eq_bot)

/- In a finitely generated group, only finitely many translates of any one class are strictly
between two fixed classes `a ≠ ⊥` and `b ≠ ⊤`. -/
private theorem finite_between [Group.FG G] {a b : EndAlg G} (ha : a ≠ ⊥) (hb : b ≠ ⊤)
    (c : EndAlg G) : {g : G | a < g • c ∧ g • c < b}.Finite := by
  obtain ⟨C, hC, rfl⟩ := exists_rep c
  have ev : ∀ᶠ g : G in cofinite, ¬ (a < g • mk C hC ∧ g • mk C hC < b) := by
    filter_upwards [hC.eventual_direction a, hC.compl.eventual_direction bᶜ]
      with g h k hg
    by_cases hm : g⁻¹ ∈ C
    · have hh := k (not_not.mpr hm)
      rw [← compl_mk (hA := hC), EndAlg.smul_compl] at hh
      exact no_cut_inside (mt compl_eq_bot.mp hb) (compl_lt_compl_iff_lt.mpr hg.2) hh
    · exact no_cut_inside ha hg.1 (h hm)
  change {g : G | ¬ ¬ (a < g • mk C hC ∧ g • mk C hC < b)}.Finite at ev
  simpa only [not_not] using ev

/- An almost invariant class whose two sides both admit nontrivial subdivisions has
finite stabilizer in a finitely generated group. -/
theorem finite_side_stabilizer [Group.FG G] {a : EndAlg G}
    (h₁ : ∃ b, b ≠ ⊥ ∧ b < a) (h₂ : ∃ c, c ≠ ⊥ ∧ c < aᶜ) : Finite (stabilizer G a) := by
  obtain ⟨A, hA, rfl⟩ := exists_rep a
  obtain ⟨b, hb, hba⟩ := h₁
  obtain ⟨c, hc, hca⟩ := h₂
  have ev : ∀ᶠ g : G in cofinite, g ∉ stabilizer G (mk A hA) := by
    filter_upwards [hA.eventual_direction b, hA.compl.eventual_direction c] with g h k he
    rw [mem_stabilizer_iff] at he
    by_cases hm : g⁻¹ ∈ A
    · have hh := k (not_not.mpr hm)
      rw [← compl_mk (hA := hA), EndAlg.smul_compl, he] at hh
      exact no_cut_inside hc hca hh
    · rw [he] at h
      exact no_cut_inside hb hba (h hm)
  apply Set.Finite.to_subtype
  change {g : G | ¬ ¬ (g ∈ stabilizer G (mk A hA))}.Finite at ev
  exact ev.subset (fun _ hg => not_not.mpr hg)

namespace SplittingSystem

variable (S : SplittingSystem G) [Group.FG G]

/- A finite compatible family of splittings of a finitely generated group is discrete. -/
theorem discrete : S.Discrete := by
  intro a b
  let J := {c : EndAlg G | c ∈ S.sides ∧ a.val < c ∧ c < b.val}
  have h (s : FinSplitting G) : {c : EndAlg G | c ∈ s ∧ a.val < c ∧ c < b.val}.Finite := by
    obtain ⟨d, hd⟩ := s.exists_mem
    have fin (e : EndAlg G) := finite_between (S.isCut a).ne_bot (S.isCut b).ne_top e
    apply (((fin d).image (fun g => g • d)).union ((fin dᶜ).image (fun g => g • dᶜ))).subset
    rintro c ⟨hc, hac, hcb⟩
    rw [FinSplitting.mem_def, FinSplitting.eq_family hd] at hc
    obtain ⟨g, rfl | rfl⟩ := hc
    · exact Or.inl ⟨g, ⟨hac, hcb⟩, rfl⟩
    · exact Or.inr ⟨g, ⟨hac, hcb⟩, rfl⟩
  have hj : J.Finite := by
    apply (S.finite.biUnion (fun s _ => h s)).subset
    rintro c ⟨⟨s, hs, hc⟩, hlt⟩
    exact Set.mem_biUnion hs ⟨hc, hlt⟩
  exact (hj.preimage (f := fun c : S.sides => c.val) Subtype.val_injective.injOn).subset
    fun c hc => ⟨c.property, hc⟩

private theorem points_in (hp : S.Proper) (a : S.sides) {A : Set G} (hA : AlmostInvariant A)
    (ha : EndAlg.mk A hA = a.val) : ∀ᶠ g : G in cofinite, g ∈ A → a ∈ (g • S.mid a).view := by
  have avoid (b : S.sides) : ∀ᶠ g : G in cofinite, g • b ≠ a := by
    change {g : G | ¬ g • b ≠ a}.Finite
    simpa only [not_not] using S.transporter_finite hp a b
  filter_upwards [hA.eventual_side a.val, avoid a, avoid (S.flip a)] with g h hn hn' hg
  rw [ha] at h
  rw [smul_mid]
  change g • a < a ∨ S.flip (g • a) < a
  rw [← smul_flip]
  exact (h hg).imp (fun h => lt_of_le_of_ne h hn) (fun h => lt_of_le_of_ne h hn')

omit [Group.FG G] in
private theorem opposite {a b : S.sides} (h : a < b)
    (he : a.val ≤ b.valᶜ ∨ a.valᶜ ≤ b.valᶜ) : False := by
  rcases he with he | he
  · exact (S.isCut a).ne_bot (le_bot_iff.mp ((le_inf (show a.val ≤ b.val from h.le) he).trans
      inf_compl_eq_bot.le))
  · exact h.not_ge (compl_le_compl_iff_le.mp he)

/- The orbit trace of each side in a finitely generated group with finite side stabilizers
recovers the original class of almost invariant sets. -/
theorem recovers (hp : S.Proper) : S.Recovers := by
  apply S.recovers_of_exists S.discrete hp
  intro a
  obtain ⟨A, hA, ha⟩ := exists_rep a.val
  refine ⟨S.mid a, Eq.trans ?_ ha⟩
  apply mk_eq_mk.mpr
  constructor
  · have ev : ∀ᶠ g : G in cofinite, g ∉ S.traceSet (S.mid a) a \ A := by
      filter_upwards [hA.compl.eventual_side a.val] with g h bad
      have he := h bad.2
      rw [← compl_mk (hA := hA), ha, EndAlg.smul_compl] at he
      have hc : a ∈ (g • S.mid a).view := bad.1
      rw [smul_mid] at hc
      rcases hc with h | h
      · exact S.opposite h he
      · apply S.opposite h
        change (g • a.val)ᶜ ≤ a.valᶜ ∨ (g • a.val)ᶜᶜ ≤ a.valᶜ
        rw [compl_compl]; exact he.symm
    change {g : G | ¬ ¬ (g ∈ S.traceSet (S.mid a) a \ A)}.Finite at ev
    exact ev.subset fun _ hg => not_not.mpr hg
  · have ev := S.points_in hp a hA ha
    change {g : G | ¬ (g ∈ A → a ∈ (g • S.mid a).view)}.Finite at ev
    exact ev.subset fun _ hg h => hg.2 (h hg.1)

end SplittingSystem

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
