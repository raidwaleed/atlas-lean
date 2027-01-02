/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# MAX-CUT: the random cut and local search

For a finite simple graph `G : SimpleGraph V`, an assignment `x : V → Bool` cuts the edge
`s(a, b)` when `x a ≠ x b` (`cutsEdge`), and `cutCount G x` counts the cut edges of
`G.edgeFinset`.

## Main results

* `sum_cutCount`: summed over all `2 ^ |V|` assignments, the cut size is `2 ^ (|V| - 1) * |E|`,
  so a uniformly random assignment cuts half the edges in expectation.
* `locally_optimal_cut_ge`: a locally optimal cut (no single-vertex flip increases it) cuts at
  least half the edges, so local search is a `1/2`-approximation.

## References

* J. Kleinberg and É. Tardos, *Algorithm Design*, Addison-Wesley, 2006, Section 12.4.
* M. Mitzenmacher and E. Upfal, *Probability and Computing*, Cambridge University Press, 2005,
  Chapter 6.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MaxCut

variable {V : Type*}

/-- Whether the assignment `x` cuts the edge `e`, that is, gives its endpoints different
values. -/
def cutsEdge (x : V → Bool) : Sym2 V → Bool :=
  Sym2.lift ⟨fun a b => decide (x a ≠ x b), fun a b => by simp only [ne_comm]⟩

@[simp]
theorem cutsEdge_mk (x : V → Bool) (a b : V) : cutsEdge x s(a, b) = decide (x a ≠ x b) := rfl

variable [Fintype V]

/-- The number of edges of `G` cut by the assignment `x`. -/
def cutCount (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) : ℕ :=
  (G.edgeFinset.filter fun e => cutsEdge x e).card

private lemma cutCount_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) :
    (cutCount G x : ℝ) = ∑ e ∈ G.edgeFinset, (if cutsEdge x e then (1:ℝ) else 0) :=
  Finset.natCast_card_filter _ _

variable [DecidableEq V]

/-- Each edge is cut by exactly half of the assignments. -/
private lemma sum_cutsEdge (G : SimpleGraph V) [DecidableRel G.Adj] {e : Sym2 V}
    (he : e ∈ G.edgeFinset) :
    (∑ x : V → Bool, (if cutsEdge x e then (1:ℝ) else 0)) = 2 ^ (Fintype.card V - 1) := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := SimpleGraph.not_isDiag_of_mem_edgeFinset he
    -- Flipping one endpoint pairs assignments that cut this edge with those that do not.
    have hflip : Function.Involutive fun x : V → Bool => Function.update x a (!x a) :=
      fun x => by simp
    have hterm (x : V → Bool) : 1 - (if cutsEdge x s(a, b) then (1:ℝ) else 0) =
        if cutsEdge (Function.update x a (!x a)) s(a, b) then 1 else 0 := by
      cases ha : x a <;> cases hb : x b <;> simp [hab.symm, ha, hb]
    have h := (Finset.sum_congr rfl fun x _ => hterm x).trans (Equiv.sum_comp hflip.toPerm
      fun x : V → Bool => if cutsEdge x s(a, b) then (1:ℝ) else 0)
    have hpow := mul_pow_sub_one (Fintype.card_pos_iff.2 ⟨a⟩ : 0 < Fintype.card V).ne' (2:ℝ)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, nsmul_one, Nat.cast_pow, Nat.cast_ofNat] at h
    linarith

private lemma sum_flip_cutsEdge (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool)
    {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    (∑ v : V, (if cutsEdge (Function.update x v (!x v)) e then (1:ℝ) else 0))
      = (Fintype.card V - 4) * (if cutsEdge x e then (1:ℝ) else 0) + 2 := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := SimpleGraph.not_isDiag_of_mem_edgeFinset he
    set c : ℝ := if cutsEdge x s(a, b) then 1 else 0 with hc
    -- Only the two endpoint flips change the indicator, each by (1 - c) - c.
    have hterm (v : V) : (if cutsEdge (Function.update x v (!x v)) s(a, b) then (1:ℝ) else 0) =
        c + (if v = a then 1 - 2 * c else 0) + (if v = b then 1 - 2 * c else 0) := by
      rcases eq_or_ne v a with rfl | ha
      · cases h : x v <;> cases h' : x b <;> norm_num [hc, hab, hab.symm, h, h']
      · rcases eq_or_ne v b with rfl | hb
        · cases h : x a <;> cases h' : x v <;> norm_num [hc, hab, hab.symm, h, h']
        · simp [hc, ha, hb, ha.symm, hb.symm]
    simp only [hterm, Finset.sum_add_distrib, Fintype.sum_ite_eq', Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring

/-- Expected cut size of a uniform random assignment is half the
edges: the total over all assignments is `2 ^ (|V| - 1) * |E|`. -/
theorem sum_cutCount (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ x : V → Bool, cutCount G x = 2 ^ (Fintype.card V - 1) * G.edgeFinset.card := by
  have h : (∑ x : V → Bool, (cutCount G x : ℝ)) =
      2 ^ (Fintype.card V - 1) * (G.edgeFinset.card : ℝ) := by
    rw [Finset.sum_congr rfl (fun x _ => cutCount_eq_sum G x), Finset.sum_comm,
      Finset.sum_congr rfl (fun e he => sum_cutsEdge G he), Finset.sum_const, nsmul_eq_mul,
      mul_comm]
  exact_mod_cast h

/-- Local-search optimality gives a `1 / 2`-approximation: if no
single-vertex flip increases the cut, then the cut has at least
half the edges. -/
theorem locally_optimal_cut_ge (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool)
    (hlocal : ∀ v : V, cutCount G x ≥ cutCount G (Function.update x v (!x v))) :
    G.edgeFinset.card ≤ 2 * cutCount G x := by
  have hS : (∑ v : V, (cutCount G (Function.update x v (!x v)) : ℝ)) =
      (Fintype.card V - 4) * cutCount G x + 2 * G.edgeFinset.card := by
    simp only [cutCount_eq_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun e he => sum_flip_cutsEdge G x he,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_comm (2:ℝ)]
  have hle : (∑ v : V, (cutCount G (Function.update x v (!x v)) : ℝ)) ≤
      Fintype.card V * cutCount G x := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ (cutCount G x : ℝ)
      fun v _ => Nat.cast_le.2 (hlocal v)
  have hreal : (G.edgeFinset.card : ℝ) ≤ 2 * cutCount G x := by linarith
  exact_mod_cast hreal

end Cslib.Algorithms.Lean.MaxCut
