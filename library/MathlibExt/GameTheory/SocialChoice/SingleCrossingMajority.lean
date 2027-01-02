/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.VotingRules
import Mathlib.Order.Interval.Finset.Fin

/-!
# The Gans–Smart theorem on majority voting with single-crossing preferences

The alternatives are linearly ordered and the voters are listed. A profile of strict linear
preferences is single-crossing when, for `x < y`, every voter after one who prefers `y` to `x` also
prefers `y` to `x`. `gansSmart_singleCrossing_majority` states that the majority relation is then
the preference of the median voter if the number of voters is odd. If it is even and positive, then
`x` beats `y` by majority if and only if both middle voters prefer `x` to `y`.

Source: J. S. Gans and M. Smart, *Majority voting with single-crossing preferences*, Journal of
Public Economics 59 (1996), 219–237, <https://doi.org/10.1016/0047-2727(95)01503-5> (not read;
unverified).
-/

public section

namespace MathlibExt.GameTheory.SocialChoice.SingleCrossingMajority

open Finset MathlibExt.GameTheory.SocialChoice.CondorcetCycle MathlibExt.GameTheory.SocialChoice
open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile StrictTotalOrder)

variable {X : Type*} [LinearOrder X] {n : ℕ}

-- For `x < y`, the voters who prefer `y` to `x` form an upper set. So there are at least `n - m` of
-- them if voter `m` is one of them, and at most `n - 1 - m` otherwise.
private theorem upper (P : Profile X (Fin n))
    (hP : ∀ x y, x < y → ∀ i j, i < j → (P i).lt y x → (P j).lt y x) {x y : X} (hxy : x < y)
    (m : Fin n) : ((P m).lt y x → n - m ≤ (supporters P y x).card) ∧
      (¬ (P m).lt y x → (supporters P y x).card ≤ n - 1 - m) := by
  constructor
  · intro h
    rw [← Fin.card_Ici]
    refine card_le_card fun j hj => ?_
    simp only [supporters, mem_filter, mem_univ, true_and]
    rcases (mem_Ici.mp hj).lt_or_eq with h' | h'
    · exact hP x y hxy m j h' h
    · exact h' ▸ h
  · intro h
    rw [← Fin.card_Ioi]
    refine card_le_card fun j hj => ?_
    simp only [supporters, mem_filter, mem_univ, true_and] at hj
    rw [mem_Ioi]
    by_contra hjm
    rcases (not_lt.mp hjm).lt_or_eq with h' | h'
    · exact h (hP x y hxy j m h' hj)
    · exact h (h' ▸ hj)

omit [LinearOrder X] in
-- Every voter supports exactly one of two different alternatives.
private theorem card_add (P : Profile X (Fin n)) {x y : X} (hne : x ≠ y) :
    (supporters P x y).card + (supporters P y x).card = n := by
  rw [← card_union_of_disjoint]
  · have : supporters P x y ∪ supporters P y x = univ := by
      ext i
      simpa [supporters] using (P i).total hne
    rw [this, card_univ, Fintype.card_fin]
  · rw [disjoint_left]
    intro i hi hj
    simp only [supporters, mem_filter, mem_univ, true_and] at hi hj
    exact (P i).irrefl x ((P i).trans hi hj)

omit [LinearOrder X] in
private theorem not_lt_iff (T : StrictTotalOrder X) {x y : X} (hne : x ≠ y) :
    ¬ T.lt x y ↔ T.lt y x :=
  ⟨fun h => (T.total hne).resolve_left h, fun h h' => T.irrefl x (T.trans h' h)⟩

/-- **Gans–Smart single-crossing majority theorem.** Let `X` be a linearly ordered set of
alternatives, and let voters `0, …, n - 1` have strict linear preferences `≻_i` on `X`. Suppose that
the profile is single-crossing: for all `x < y` in `X` and all voters `i < j`, if `y ≻_i x`, then
`y ≻_j x`. An alternative `x` beats `y` by majority if more than `n / 2` voters prefer `x` to `y`.

1. Let `n = 2 k + 1` be odd, so that voter `k` is the median voter. Then `x` beats `y` by majority
if and only if `x ≻_k y`. So the majority relation is a strict linear order. An alternative is a
Condorcet winner, that is, it beats every other alternative by majority, if and only if voter `k`
prefers it to every other alternative. If `X` is finite and nonempty, there is a Condorcet winner.
2. Let `n = 2 k + 2` be even and positive, so that voters `k` and `k + 1` are the two middle voters.
Then `x` beats `y` by majority if and only if both middle voters prefer `x` to `y`.

Source: J. S. Gans and M. Smart, *Majority voting with single-crossing preferences*, Journal of
Public Economics 59 (1996), 219–237, <https://doi.org/10.1016/0047-2727(95)01503-5> (not read;
unverified). The proof is derived here. -/
theorem gansSmart_singleCrossing_majority (k : ℕ) :
    (∀ P : Profile X (Fin (2 * k + 1)),
      (∀ x y, x < y → ∀ i j, i < j → (P i).lt y x → (P j).lt y x) →
      (∀ x y, MajorityPrefers P x y ↔ (P ⟨k, by omega⟩).lt x y) ∧
      IsStrictTotalOrder X (MajorityPrefers P) ∧
      (∀ x, IsCondorcetWinner P x ↔ ∀ y, y ≠ x → (P ⟨k, by omega⟩).lt x y) ∧
      (Finite X → Nonempty X → ∃ x, IsCondorcetWinner P x)) ∧
    ∀ P : Profile X (Fin (2 * k + 2)),
      (∀ x y, x < y → ∀ i j, i < j → (P i).lt y x → (P j).lt y x) →
      ∀ x y, MajorityPrefers P x y ↔
        (P ⟨k, by omega⟩).lt x y ∧ (P ⟨k + 1, by omega⟩).lt x y := by
  constructor
  · intro P hP
    have key : ∀ x y, MajorityPrefers P x y ↔ (P ⟨k, by omega⟩).lt x y := by
      intro x y
      rw [MajorityPrefers, Fintype.card_fin]
      rcases lt_trichotomy x y with h | rfl | h
      · obtain ⟨h1, h2⟩ := upper P hP h ⟨k, by omega⟩
        have hc := card_add P h.ne
        rw [← not_iff_not, not_lt_iff _ h.ne]
        simp only at h1 h2
        constructor
        · intro hm
          by_contra hn
          have := h2 hn
          omega
        · intro hm
          have := h1 hm
          omega
      · have : supporters P x x = ∅ := by
          ext i
          simpa [supporters] using (P i).irrefl x
        rw [this]
        simp [(P _).irrefl x]
      · obtain ⟨h1, h2⟩ := upper P hP h ⟨k, by omega⟩
        simp only at h1 h2
        constructor
        · intro hm
          by_contra hn
          have := h2 hn
          omega
        · intro hm
          have := h1 hm
          omega
    have hrel : MajorityPrefers P = (P ⟨k, by omega⟩).lt := by
      funext x y
      exact propext (key x y)
    have hord : IsStrictTotalOrder X (MajorityPrefers P) := by
      rw [hrel]
      infer_instance
    refine ⟨key, hord, fun x => forall₂_congr fun y _ => key x y, fun _ _ => ?_⟩
    obtain ⟨x, -, hx⟩ := (Finite.wellFounded_of_trans_of_irrefl (MajorityPrefers P)).has_min
      Set.univ Set.univ_nonempty
    exact ⟨x, fun y hy => (key x y).mpr <|
      (not_lt_iff _ hy).mp fun h => hx y (Set.mem_univ y) ((key y x).mpr h)⟩
  · intro P hP x y
    rw [MajorityPrefers, Fintype.card_fin]
    rcases lt_trichotomy x y with h | rfl | h
    · obtain ⟨h1, h2⟩ := upper P hP h ⟨k, by omega⟩
      obtain ⟨h3, h4⟩ := upper P hP h ⟨k + 1, by omega⟩
      have hc := card_add P h.ne
      simp only at h1 h2 h3 h4
      constructor
      · intro hm
        constructor
        · by_contra hn
          have := h1 ((not_lt_iff _ h.ne).mp hn)
          omega
        · by_contra hn
          have := h3 ((not_lt_iff _ h.ne).mp hn)
          omega
      · rintro ⟨-, hm⟩
        have := h4 ((not_lt_iff _ h.ne').mpr hm)
        omega
    · have : supporters P x x = ∅ := by
        ext i
        simpa [supporters] using (P i).irrefl x
      rw [this]
      simp [(P _).irrefl x]
    · obtain ⟨h1, h2⟩ := upper P hP h ⟨k, by omega⟩
      obtain ⟨h3, h4⟩ := upper P hP h ⟨k + 1, by omega⟩
      simp only at h1 h2 h3 h4
      constructor
      · intro hm
        constructor
        · by_contra hn
          have := h2 hn
          omega
        · by_contra hn
          have := h4 hn
          omega
      · rintro ⟨hm, -⟩
        have := h1 hm
        omega

end MathlibExt.GameTheory.SocialChoice.SingleCrossingMajority
