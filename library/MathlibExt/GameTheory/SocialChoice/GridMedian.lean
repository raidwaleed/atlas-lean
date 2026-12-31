/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Bounds.Basic
import Mathlib.Data.Set.Finite.Lemmas

/-! # Generalized median voter schemes on integer grids

A threshold is eligible when the voters reporting peaks at or below it form an allowed
coalition there. Two coalitions of the same size need not have the same eligibility.
-/

namespace MathlibExt.GameTheory.SocialChoice.GridMedian

open Set

variable {n : ℕ}

/-- A left-coalition system on the nonempty integer interval `[a, b]` for `n` voters.
Allowed coalitions are closed under taking supersets, and the families increase with the
threshold. Every coalition is allowed at `b`, the full electorate is allowed at `a`, and the
empty coalition is excluded below `b`. All three conditions are part of the system, even
though existence of a minimum needs only the nonempty interval and the condition at `b`. -/
@[expose] public def LeftCoalitions (a b : ℤ) (L : ℤ → Set (Set (Fin n))) : Prop :=
  a ≤ b ∧
  (∀ i ∈ Icc a b, ∀ S ∈ L i, ∀ T, S ⊆ T → T ∈ L i) ∧
  (∀ i ∈ Icc a b, ∀ j ∈ Icc a b, i ≤ j → L i ⊆ L j) ∧
  L b = univ ∧ univ ∈ L a ∧ ∀ i ∈ Ico a b, ∅ ∉ L i

/-- The graph of a generalized median voter scheme on integers. The family `L` is a
left-coalition system on `[a, b]`, each reported peak lies in this interval, and `y` is the
least `i` in the interval for which the set of voters reporting peaks at or below `i`
belongs to `L i`. -/
@[expose] public def GeneralizedMedian (a b : ℤ) (L : ℤ → Set (Set (Fin n)))
    (p : Fin n → ℤ) (y : ℤ) : Prop :=
  LeftCoalitions a b L ∧ (∀ j, p j ∈ Icc a b) ∧
    IsLeast {i ∈ Icc a b | {j | p j ≤ i} ∈ L i} y

variable {a b : ℤ} {L : ℤ → Set (Set (Fin n))} {p : Fin n → ℤ} {y : ℤ}

/-- For every left-coalition system and every profile of peaks in its integer interval,
there is exactly one integer satisfying the generalized median rule. -/
public theorem existsUnique_generalizedMedian (hL : LeftCoalitions a b L)
    (hp : ∀ j, p j ∈ Icc a b) : ∃! y : ℤ, GeneralizedMedian a b L p y := by
  let s := {i ∈ Icc a b | {j | p j ≤ i} ∈ L i}
  have hs : s.Finite := (finite_Icc a b).subset fun _ hi => hi.1
  have hb : b ∈ s := ⟨⟨hL.1, le_rfl⟩, by rw [hL.2.2.2.1]; exact mem_univ _⟩
  obtain ⟨x, hx, hmin⟩ := s.exists_min_image id hs ⟨b, hb⟩
  have least : IsLeast s x := ⟨hx, fun i hi => hmin i hi⟩
  exact ⟨x, ⟨hL, hp, least⟩, fun _ h => h.2.2.unique least⟩

/-- For a generalized median `y` and any threshold `i` in its interval, `y ≤ i` exactly
when the voters reporting at or below `i` form an allowed coalition at `i`. -/
public theorem GeneralizedMedian.le_iff (hy : GeneralizedMedian a b L p y)
    {i : ℤ} (hi : i ∈ Icc a b) : y ≤ i ↔ {j | p j ≤ i} ∈ L i := by
  obtain ⟨⟨_, hup, hmono, _⟩, _, ⟨hy, hstop⟩, hleast⟩ := hy
  refine ⟨fun h => ?_, fun h => hleast ⟨hi, h⟩⟩
  exact hup i hi _ (hmono y hy i hi h hstop) _ fun _ hj => le_trans hj h

/-- The generalized median rule for a left-coalition system on `[a, b]` maps each profile
of `n` peaks in the interval to the least eligible position in that interval. -/
public noncomputable def rule (hL : LeftCoalitions a b L) (p : Fin n → Icc a b) : Icc a b :=
  let h := (existsUnique_generalizedMedian (p := fun j => (p j : ℤ)) hL
    (fun j => (p j).property)).exists
  ⟨h.choose, h.choose_spec.2.2.1.1⟩

/-- For any left-coalition system and any interval-valued profile, the selected integer
satisfies the generalized median specification. -/
public theorem rule_spec (hL : LeftCoalitions a b L) (p : Fin n → Icc a b) :
    GeneralizedMedian a b L (fun j => (p j : ℤ)) (rule hL p) :=
  (existsUnique_generalizedMedian (p := fun j => (p j : ℤ)) hL
    (fun j => (p j).property)).exists.choose_spec

/-- For every left-coalition system, increasing reported peaks pointwise cannot decrease
the selected position. -/
public theorem rule_mono (hL : LeftCoalitions a b L) : Monotone (rule hL) := by
  intro p q hpq
  apply ((rule_spec hL p).le_iff (rule hL q).property).2
  refine hL.2.1 _ (rule hL q).property _ (rule_spec hL q).2.2.1.2 _ ?_
  exact fun j hj => le_trans (Subtype.coe_le_coe.mpr (hpq j)) hj

/-- For every left-coalition system, if all voters report the same position in its interval,
the rule selects that position. -/
public theorem rule_unanimous (hL : LeftCoalitions a b L) (x : Icc a b) :
    rule hL (fun _ => x) = x := by
  let y := rule hL (fun _ => x)
  have hy := rule_spec hL (fun _ => x)
  obtain ⟨hab, _, hmono, _, hall, hempty⟩ := hL
  apply le_antisymm
  · apply (hy.le_iff x.property).2
    simp only [le_refl, ofPred_true]
    exact hmono a ⟨le_rfl, hab⟩ x x.property x.property.1 hall
  · apply le_of_not_gt
    intro h
    have hstop : {j : Fin n | (x : ℤ) ≤ y} ∈ L y := hy.2.2.1.2
    have hxy : ¬ (x : ℤ) ≤ y := not_le.mpr h
    simp only [hxy, ofPred_false] at hstop
    exact hempty y ⟨y.property.1, lt_of_lt_of_le h x.property.2⟩ hstop

section Box

variable {d : ℕ} {lo hi : Fin d → ℤ} {systems : Fin d → ℤ → Set (Set (Fin n))}

/-- Given one left-coalition system per coordinate of a finite integer box, the grid rule
applies each system to the corresponding coordinates of the `n` reported peaks. -/
@[expose] public noncomputable def gridRule
    (h : ∀ k, LeftCoalitions (lo k) (hi k) (systems k))
    (p : Fin n → (k : Fin d) → Icc (lo k) (hi k)) (k : Fin d) : Icc (lo k) (hi k) :=
  rule (h k) (fun j => p j k)

/-- For a fixed family of left-coalition systems on a finite integer box, a rule on profiles
of `n` peaks equals the grid rule if and only if every output coordinate is the generalized
median of the reports in that coordinate, for every profile. -/
public theorem eq_gridRule_iff (h : ∀ k, LeftCoalitions (lo k) (hi k) (systems k))
    (f : (Fin n → (k : Fin d) → Icc (lo k) (hi k)) → (k : Fin d) → Icc (lo k) (hi k)) :
    f = gridRule h ↔ ∀ p k,
      GeneralizedMedian (lo k) (hi k) (systems k) (fun j => (p j k : ℤ)) (f p k) := by
  constructor
  · rintro rfl p k
    exact rule_spec (h k) (fun j => p j k)
  · intro hf
    funext p k
    exact Subtype.ext ((hf p k).2.2.unique (rule_spec (h k) (fun j => p j k)).2.2)

end Box

end MathlibExt.GameTheory.SocialChoice.GridMedian
