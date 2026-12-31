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
import Mathlib.Tactic.NormNum

/-!
# A family of pairs without a large Δ-system at a singular cardinal

A Δ-system is a family of sets such that any two distinct members have the same intersection, its
root. At an uncountable regular cardinal `κ`, every family of `κ` finite sets contains a Δ-system
of size `κ`. This fails at every singular cardinal `κ`, already for sets with two elements.

Since `κ` is singular, there is a map `f` from `κ` to a set `J` of size less than `κ` such that
every fiber of `f` has size less than `κ`. The family consists of the pairs `{f k, k}` for `k` in
`κ`, in a disjoint union of `J` and `κ`; this union has size `κ`. For distinct `k` and `l` the
pairs `{f k, k}` and `{f l, l}` have exactly the point `f k` in common if `f k = f l`, and are
disjoint otherwise. So on the points of a Δ-system among these pairs the map `f` is injective or
constant. In both cases the number of points is less than `κ`.
-/

@[expose] public section

open Cardinal

namespace MathlibExt.SetTheory.DeltaSystemWanted

universe u

/-- For a map `f : K → J`, the pair that consists of the point `k` of `K` and of its image `f k`,
in the disjoint union of `J` and `K`. -/
private def pair {J K : Type u} (f : K → J) (k : K) : Set (J ⊕ K) := {Sum.inl (f k), Sum.inr k}

private theorem mem_pair {J K : Type u} {f : K → J} {k : K} {x : J ⊕ K} :
    x ∈ pair f k ↔ x = Sum.inl (f k) ∨ x = Sum.inr k := Iff.rfl

private theorem pair_injective {J K : Type u} (f : K → J) : Function.Injective (pair f) :=
  fun k l h => by
    have : Sum.inr k ∈ pair f l := h ▸ Or.inr rfl
    simpa [mem_pair] using this

/-- Let `f` map `K` to `J`, and let `S` be a set of points of `K` whose pairs form a Δ-system in the
disjoint union of `J` and `K`. Then `f` is injective or constant on `S`. -/
private theorem injOn_or_const {J K : Type u} {f : K → J} {S : Set K} {r : Set (J ⊕ K)}
    (h : MetaMathlibExt.IsDeltaSystem (pair f '' S) r) :
    Set.InjOn f S ∨ ∃ j, ∀ k ∈ S, f k = j := by
  by_cases hf : Set.InjOn f S
  · exact Or.inl hf
  obtain ⟨k, hk, l, hl, hkl, hne⟩ : ∃ k ∈ S, ∃ l ∈ S, f k = f l ∧ k ≠ l := by
    simpa [Set.InjOn] using hf
  have hr {a b : K} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) : pair f a ∩ pair f b = r :=
    h (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb) ((pair_injective f).ne hab)
  have hj : Sum.inl (f k) ∈ r := hr hk hl hne ▸ ⟨Or.inl rfl, Or.inl (congrArg _ hkl)⟩
  refine Or.inr ⟨f k, fun a ha => ?_⟩
  by_cases hak : a = k
  · rw [hak]
  · rw [← hr ha hk hak] at hj
    simpa [mem_pair, eq_comm] using hj.1

private theorem mk_Iio_card_lt (κ : Cardinal.{u}) (i : κ.ord.ToType) : #(Set.Iio i) < κ := by
  have h := mk_Iio_lt i (by rw [mk_toType, card_ord, Ordinal.type_toType])
  rwa [mk_toType, card_ord] at h

/-- For a singular cardinal `κ` there is a map from a set of size `κ` to a set of smaller size all
of whose fibers have size less than `κ`. -/
private theorem exists_small_fibers {κ : Cardinal.{u}} (h : κ.IsSingular) :
    ∃ (J : Type u) (f : κ.ord.ToType → J), #J < κ ∧ ∀ j, #(f ⁻¹' {j}) < κ := by
  obtain ⟨s, hs, hs'⟩ := Order.exists_cof_eq κ.ord.ToType
  choose f hf hle using hs
  refine ⟨s, fun k => ⟨f k, hf k⟩, ?_, fun j => ?_⟩
  · rw [hs', Ordinal.cof_toType]
    exact h.cof_ord_lt
  · refine lt_of_le_of_lt (mk_le_mk_of_subset (t := insert (j : κ.ord.ToType) (Set.Iio ↑j)) ?_) ?_
    · intro k hk
      have : f k = j := congrArg Subtype.val hk
      exact (this ▸ hle k : k ≤ j).eq_or_lt
    · exact mk_insert_le.trans_lt (add_lt_of_lt h.aleph0_le (mk_Iio_card_lt κ _)
        (one_lt_aleph0.trans_le h.aleph0_le))

/-- At an uncountable singular cardinal `κ`, there is a family of `κ` two-element subsets
of `κ` with no Δ-system of size `κ`, even if the root is allowed to be empty. -/
theorem exists_family_of_pairs_without_deltaSystem {κ : Cardinal.{u}}
    (hunc : ℵ₀ < κ) (hsing : κ.IsSingular) :
    ∃ A : Set (Set κ.ord.ToType), #A = κ ∧ (∀ s ∈ A, #s = 2) ∧
      ∀ B ⊆ A, #B = κ → ∀ r : Set κ.ord.ToType, ¬ MetaMathlibExt.IsDeltaSystem B r := by
  classical
  have h₀ : ℵ₀ ≤ κ := hunc.le
  obtain ⟨J, f, hJ, hf⟩ := exists_small_fibers hsing
  have hκ : #(κ.ord.ToType) = κ := by rw [mk_toType, card_ord]
  obtain ⟨e⟩ : Nonempty (J ⊕ κ.ord.ToType ≃ κ.ord.ToType) := by
    rw [← Cardinal.eq, mk_sum, lift_id, lift_id, hκ, add_eq_right h₀ hJ.le]
  have himg : Function.Injective fun s : Set (J ⊕ κ.ord.ToType) => e '' s :=
    e.injective.image_injective
  refine ⟨Set.range fun k => e '' pair f k, ?_, ?_, fun B hB hBκ r hr => ?_⟩
  · exact (mk_range_eq _ (himg.comp (pair_injective f))).trans hκ
  · rintro _ ⟨k, rfl⟩
    rw [mk_image_eq e.injective, pair, mk_insert (by simp), mk_singleton]
    exact one_add_one_eq_two
  · obtain ⟨S, rfl⟩ := Set.subset_range_iff_exists_image_eq.1 hB
    have hS : #S = κ := (mk_image_eq (himg.comp (pair_injective f))).symm.trans hBκ
    have hd : MetaMathlibExt.IsDeltaSystem (pair f '' S) (e ⁻¹' r) := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      rw [← hr (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb) (himg.ne hab),
        ← Set.image_inter e.injective, Set.preimage_image_eq _ e.injective]
    rcases injOn_or_const hd with h | ⟨j, h⟩
    · have := mk_le_of_injective (Set.injOn_iff_injective.1 h)
      exact (this.trans_lt hJ).ne hS
    · exact ((mk_le_mk_of_subset (show S ⊆ f ⁻¹' {j} from h)).trans_lt (hf j)).ne hS

end MathlibExt.SetTheory.DeltaSystemWanted
