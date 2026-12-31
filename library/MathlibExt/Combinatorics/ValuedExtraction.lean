/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Interval.Set.Defs

/-!
# Three optional blocks in two periods

The block indices `0, 1, 2` stand for `A, B, C`, and the first and second periods have
indices `0, 1`. Only `B` requires a predecessor. The plan does not have to use either period.
-/

@[expose] public section

namespace ValuedExtraction

/-- Each of three blocks is omitted (`none`) or assigned to a single one of two periods. -/
abbrev Plan := Fin 3 → Option (Fin 2)

/-- Block data and two tonnage capacities. Prices and costs need not be nonnegative.
The geomechanical test is supplied separately from these numbers. -/
structure Data where
  /-- Tonnes of material in each block. -/
  tonnage : Fin 3 → ℝ
  /-- Commodity fraction in each block. -/
  grade : Fin 3 → ℝ
  /-- Fraction of the commodity recovered from each block. -/
  recovery : Fin 3 → ℝ
  /-- Price per tonne of recovered commodity. -/
  price : Fin 3 → ℝ
  /-- Extraction cost per tonne of material. -/
  cost : Fin 3 → ℝ
  /-- Maximum tonnage extracted in each period. -/
  capacity : Fin 2 → ℝ
  /-- Each block has strictly positive tonnage. -/
  positive : ∀ i, 0 < tonnage i
  /-- Each grade is a fraction. -/
  grade_mem : ∀ i, grade i ∈ Set.Icc (0 : ℝ) 1
  /-- Each recovery is a fraction. -/
  recovery_mem : ∀ i, recovery i ∈ Set.Icc (0 : ℝ) 1
  /-- The period capacities are nonnegative. -/
  capacity_nonneg : ∀ t, 0 ≤ capacity t

/-- A block's value is the revenue from its recovered commodity less the cost of extracting
its entire tonnage, whether or not the plan selects it. -/
noncomputable def value (d : Data) (i : Fin 3) : ℝ :=
  d.tonnage i * (d.grade i * d.recovery i * d.price i - d.cost i)

/-- The sole precedence arc is from `A` to `B`. Block `C` has no incident arc. -/
def precedence : Digraph (Fin 3) where
  Adj i j := i = 0 ∧ j = 1

/-- If a block is extracted, each predecessor must be extracted in a strictly earlier
period. Omitting the successor imposes no restriction on its predecessor. The source concerns
only the scheduling convention, not the block model.

Source: [O. Koné, C. Artigues, P. Lopez and M. Mongeau, *Event-based MILP models for
resource-constrained project scheduling problems* (author version, §2.1, p. 5, (4), (6)
and the expression after (9))][kone2011eventbasedauthor] (not read; unverified) -/
def Ordered (p : Plan) : Prop :=
  ∀ i j, precedence.Adj i j → ∀ t, p j = some t → ∃ s < t, p i = some s

/-- A valid plan passes the supplied geomechanical test `P`, respects precedence and
fits each period's own tonnage capacity. This does not certify the test as a safety criterion.

Source: [T. B. Johnson, *Optimum Open Pit Mine Production Scheduling* (PhD thesis,
University of California, Berkeley, 1968)][johnson1968openpit] (not read; unverified) -/
def Valid (d : Data) (P : Plan → Prop) (p : Plan) : Prop :=
  P p ∧ Ordered p ∧ ∀ t, (∑ i, if p i = some t then d.tonnage i else 0) ≤ d.capacity t

/-- The precedence graph is acyclic. A plan respects precedence exactly when it omits `B` or
extracts `A` in the first period and `B` in the second. For any block data the value is
recovered revenue minus total cost. The empty plan is valid exactly when the supplied test
accepts it, and each period used by a valid plan has strictly positive capacity. -/
theorem plans_values_and_obstruction :
    precedence.IsAcyclic ∧
    (∀ p : Plan, Ordered p ↔ p 1 = none ∨ (p 0 = some 0 ∧ p 1 = some 1)) ∧
    ∀ d : Data,
      (∀ i, value d i = d.tonnage i * d.grade i * d.recovery i * d.price i -
        d.tonnage i * d.cost i) ∧
      (∀ P, Valid d P (fun _ => none) ↔ P (fun _ => none)) ∧
      (∀ P p, Valid d P p → ∀ i t, p i = some t → 0 < d.capacity t) := by
  refine ⟨Digraph.isAcyclic_iff_wellFounded.mpr ?_, fun p => ⟨?_, ?_⟩, fun d => ⟨?_, ?_, ?_⟩⟩
  · apply (wellFounded_lt (α := Fin 3)).mono
    rintro i j ⟨rfl, rfl⟩
    decide
  · intro hp
    cases hB : p 1 with
    | none => exact Or.inl rfl
    | some t =>
      obtain ⟨s, hst, hA⟩ := hp 0 1 ⟨rfl, rfl⟩ t hB
      have times : ∀ s t : Fin 2, s < t → s = 0 ∧ t = 1 := by decide
      obtain ⟨rfl, rfl⟩ := times s t hst
      exact Or.inr ⟨hA, rfl⟩
  · rintro hp i j ⟨rfl, rfl⟩ t ht
    rcases hp with hB | ⟨hA, hB⟩
    · simp [hB] at ht
    · rw [hB, Option.some.injEq] at ht
      subst t
      exact ⟨0, by decide, hA⟩
  · intro i
    simp only [value, mul_sub, mul_assoc]
  · intro P
    refine ⟨fun h => h.1, fun h => ⟨h, ?_, ?_⟩⟩
    · simp [Ordered]
    · intro t
      simpa using d.capacity_nonneg t
  · intro P p hp i t hi
    have hle : (if p i = some t then d.tonnage i else 0) ≤
        ∑ j, if p j = some t then d.tonnage j else 0 := by
      apply Finset.single_le_sum _ (Finset.mem_univ i)
      intro j _
      split_ifs
      · exact (d.positive j).le
      · exact le_rfl
    rw [ite_eq_left hi] at hle
    exact (d.positive i).trans_le (hle.trans (hp.2.2 t))

end ValuedExtraction
