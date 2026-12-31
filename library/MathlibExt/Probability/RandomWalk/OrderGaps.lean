/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Data.Fin.Rev

/-!
# Time reversal of a finite random walk

`identDistrib_reversed_walk` identifies the joint law of the entire path, not just the law
of each position. Reversing the order of the increments does not change their signs.
-/

open MeasureTheory ProbabilityTheory

namespace MathlibExt

variable {Ω : Type*} [MeasurableSpace Ω]

-- It suffices that the increment vector has the same law in both orders.
private theorem identDistrib_reversed_walk_of_increments {P : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ}
    (h : IdentDistrib (fun ω (i : Fin n) => X i.rev ω) (fun ω i => X i ω) P P) :
    let S := fun ω (j : Fin (n + 1)) => ∑ i : Fin n, if i.val < j.val then X i ω else 0
    IdentDistrib (fun ω (j : Fin (n + 1)) => S ω (Fin.last n) - S ω j.rev) S P P := by
  intro S
  let path (x : Fin n → ℝ) (j : Fin (n + 1)) := ∑ i : Fin n, if i.val < j.val then x i else 0
  have hm : Measurable path := by
    refine Measurable.of_eval fun j => Finset.measurable_sum _ fun i _ => ?_
    exact (measurable_pi_apply i).fun_ite_const measurable_const
  have hrev : (fun ω (j : Fin (n + 1)) => S ω (Fin.last n) - S ω j.rev) =
      path ∘ (fun ω (i : Fin n) => X i.rev ω) := by
    funext ω j
    dsimp only [S, path, Function.comp_apply]
    rw [← Finset.sum_sub_distrib, ← Fin.rev_bijective.sum_comp (fun i : Fin n =>
      if i.val < j.val then X i.rev ω else 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    -- Reversal acts on n increments but on n + 1 times.
    have hcut : i.rev.val < j.val ↔ ¬ i.val < j.rev.val := by
      simp only [Fin.val_rev]
      omega
    simp only [Fin.val_last, ite_eq_left i.isLt, Fin.rev_rev, hcut, ite_not]
    split <;> simp
  rw [hrev]
  exact h.comp hm

/-- **Time reversal of a finite random walk.** Let `n ≥ 1` and let `X` be independent,
identically distributed measurable real increments on a probability space. Write `S j` for the
sum of the first `j` increments, with `S 0 = 0`. The vector of `S n - S (n - j)` for `0 ≤ j ≤ n`
has the same joint law as the vector of `S j`, without any symmetry assumption on the law of `X i`.

The proof works for `n = 0` too. Independence already implies that `P` is a probability measure,
and `IdentDistrib` supplies the almost everywhere measurability needed for the joint law. -/
public theorem identDistrib_reversed_walk (P : Measure Ω) [_hP : IsProbabilityMeasure P]
    (n : ℕ) (X : Fin n → Ω → ℝ) (_hn : 1 ≤ n) (_hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hlaw : ∀ i j, IdentDistrib (X i) (X j) P P) :
    let S := fun ω (j : Fin (n + 1)) => ∑ i : Fin n, if i.val < j.val then X i ω else 0
    IdentDistrib (fun ω (j : Fin (n + 1)) => S ω (Fin.last n) - S ω j.rev) S P P :=
  identDistrib_reversed_walk_of_increments (X := X)
    (IdentDistrib.pi (fun i => hlaw i.rev i) (hind.precomp Fin.rev_injective) hind)

end MathlibExt
