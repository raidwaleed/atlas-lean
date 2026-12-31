/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Karp–Bax inclusion–exclusion formula for Hamiltonian paths

Let `G : Digraph V` be a directed graph on a finite vertex type `V` with `n = Fintype.card V`
vertices. Mathlib's `Digraph` is any relation on `V`, so loops are allowed. The definitions and
theorems below take decidable equality on `V` and a decidable adjacency relation as Lean instances
where they need them; every directed graph on a finite type has both classically. A walk of `k`
vertices is a tuple `f : Fin k → V` with `G.Adj (f i) (f (i + 1))` for each pair of consecutive
entries; as for Mathlib's `SimpleGraph.Walk`, a walk has at least one vertex, so there is no walk of
`0` vertices. A Hamiltonian path is a walk of `n` vertices whose entries are pairwise distinct and
include every vertex. Walks and paths are ordered tuples: when `n ≥ 2`, a Hamiltonian path and its
reversal are different tuples.

* `walks G S k`: for a finite set `S` of vertices and `k : ℕ`, the walks of `k` vertices all of
  whose vertices lie in `S`; `w(S)` is the number of walks of `n` vertices in `S`.
* `hamiltonianPaths G`: the Hamiltonian paths of `G`.
* `adjMatrixOn G S`: the adjacency matrix `A_S` of the induced subgraph `G[S]`, indexed by `S`.
* `card_hamiltonianPaths_eq_sum`: the number of Hamiltonian paths is
  `∑_{S ⊆ V} (-1)^(n - |S|) w(S)`.
* `card_walks_eq_dotProduct`: `w(S) = 1ᵀ (A_S)^(n - 1) 1`, with `1` the all-ones vector.
* `walkCountTimed G S`: starting from the all-ones vector, applies `A_S` `n - 1` times and sums the
  entries of the result; its annotated charge is `2 (n - 1) |S|^2 + |S| ≤ 2 n^3`
  (`walkCountTimed_ret`, `walkCountTimed_time`, `walkCountTimed_time_le`).

For `n = 0` there are no walks and no Hamiltonian paths, both sides of the inclusion–exclusion
formula and of the matrix formula are `0`, and Lean's truncated subtraction makes the exponent
`n - 1` equal to `0`.

## Cost model

`walkCountTimed` is written in `TimeM ℕ`, whose costs are annotations. A product of the
`|S| × |S|` matrix `A_S` with a vector is charged `2 |S|²` operations (`|S|²` multiplications
and `|S|²` additions, accumulating each entry from `0`); the final sum of the vector is charged
`|S|` additions. Reading matrix entries and building the all-ones start vector are free.

## References

* R. M. Karp, *Dynamic Programming Meets the Principle of Inclusion and Exclusion*, Operations
  Research Letters 1(2), 1982 (not read; unverified).
* E. T. Bax, *Inclusion and Exclusion Algorithm for the Hamiltonian Path Problem*, Information
  Processing Letters 47(4), 1993 (not read; unverified).
* F. V. Fomin and D. Kratsch, *Exact Exponential Algorithms*, Springer, 2010 (not read;
  unverified).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.KarpBax

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]

/-- **Walk condition.** A tuple $f = (f_0, \dots, f_{k-1})$ of vertices of a directed graph $G$
satisfies the walk condition when $f_i f_{i+1}$ is an edge of $G$ for every $i$ with
$i + 1 < k$. The empty tuple and every one-vertex tuple satisfy it. -/
def IsWalkSeq {k : ℕ} (f : Fin k → V) : Prop :=
  ∀ i j : Fin k, (j : ℕ) = i + 1 → G.Adj (f i) (f j)

instance instDecidablePredIsWalkSeq {k : ℕ} : DecidablePred (IsWalkSeq G (k := k)) := by
  unfold IsWalkSeq; infer_instance

/-- **Walks in a vertex set.** For a directed graph $G$ on a finite vertex type, a finite set
$S$ of vertices and $k \in \mathbb{N}$, the walks of $k$ vertices in $S$: the tuples
$(f_0, \dots, f_{k-1})$ of vertices, not necessarily distinct, with every $f_i \in S$ and
$f_i f_{i+1}$ an edge of $G$ for $i + 1 < k$. A walk has at least one vertex, so the set is
empty for $k = 0$. -/
def walks (S : Finset V) (k : ℕ) : Finset (Fin k → V) :=
  univ.filter fun f => 0 < k ∧ (∀ i, f i ∈ S) ∧ IsWalkSeq G f

/-- **Hamiltonian path in a directed graph.** For a directed graph $G$ on a finite vertex type
with $n$ vertices, a tuple $(f_0, \dots, f_{n-1})$ of vertices is a Hamiltonian path when
$n \ge 1$, the entries are pairwise distinct and include every vertex (the map $f$ is a
bijection), and $f_i f_{i+1}$ is an edge of $G$ for $i + 1 < n$. Paths are ordered tuples, and
a path has at least one vertex, so the graph on no vertices has no Hamiltonian path. -/
def IsHamiltonianPath (f : Fin (Fintype.card V) → V) : Prop :=
  0 < Fintype.card V ∧ Function.Bijective f ∧ IsWalkSeq G f

instance instDecidablePredIsHamiltonianPath : DecidablePred (IsHamiltonianPath G) := by
  unfold IsHamiltonianPath; infer_instance

/-- **The Hamiltonian paths of a directed graph.** For a directed graph $G$ on a finite vertex
type with $n$ vertices, the finite set of tuples $(f_0, \dots, f_{n-1})$ that are Hamiltonian
paths of $G$ (`IsHamiltonianPath`). -/
def hamiltonianPaths : Finset (Fin (Fintype.card V) → V) :=
  univ.filter (IsHamiltonianPath G)

/-- **Adjacency matrix of an induced subgraph.** For a directed graph $G$ and a finite set $S$
of vertices, the adjacency matrix $A_S$ of the induced subgraph $G[S]$: the matrix indexed by
$S \times S$ with entry $1$ at $(u, v)$ when $uv$ is an edge of $G$ (a loop when $u = v$), and
$0$ otherwise. -/
def adjMatrixOn (S : Finset V) : Matrix S S ℕ :=
  fun i j => if G.Adj i j then 1 else 0

open Cslib.Algorithms.Lean in
/-- **Walk-count vectors with an operation count.** For a directed graph $G$, a finite set $S$ of
vertices and $k \in \mathbb{N}$, starts from the all-ones vector indexed by $S$ and applies the
adjacency matrix $A_S$ of $G[S]$ (`adjMatrixOn`) $k$ times. Each application is charged $2|S|^2$
arithmetic operations ($|S|^2$ multiplications and $|S|^2$ additions); the start vector is free. -/
def walkVectorTimed (S : Finset V) : ℕ → TimeM ℕ (S → ℕ)
  | 0 => pure 1
  | k + 1 => (walkVectorTimed S k).bind fun v =>
    (TimeM.tick (2 * #S * #S)).bind fun (_ : PUnit.{1}) => pure (adjMatrixOn G S *ᵥ v)

open Cslib.Algorithms.Lean in
/-- **Computing the walk count.** For a directed graph $G$ on a finite vertex type with $n$ vertices
and a finite set $S$ of vertices, computes $(A_S)^{n-1}\mathbf{1}$ with `walkVectorTimed` and sums
its entries, charging $|S|$ additions. The exponent is $0$ when $n = 0$. -/
def walkCountTimed (S : Finset V) : TimeM ℕ ℕ :=
  (walkVectorTimed G S (Fintype.card V - 1)).bind fun v =>
    (TimeM.tick #S).bind fun (_ : PUnit.{1}) => pure (∑ i, v i)

/-- Inclusion–exclusion over the sets containing `R`: for a finite set `R` of vertices,
`∑_{S ⊇ R} (-1)^(n - |S|)` is `1` when `R` is the whole vertex type and `0` otherwise. -/
private theorem sum_neg_one_pow_superset (R : Finset V) :
    ∑ S : Finset V, (-1 : ℤ) ^ (Fintype.card V - #S) * (if R ⊆ S then 1 else 0) =
      if R = univ then 1 else 0 := by
  have e : ∑ S : Finset V, (-1 : ℤ) ^ (Fintype.card V - #S) * (if R ⊆ S then 1 else 0) =
      ∑ T : Finset V, (-1 : ℤ) ^ (Fintype.card V - #Tᶜ) * (if R ⊆ Tᶜ then 1 else 0) :=
    (Fintype.sum_equiv (Equiv.mk compl compl compl_compl compl_compl) _ _ (fun S => by
      simp)).symm
  rw [e]
  have h2 : ∀ T : Finset V, (-1 : ℤ) ^ (Fintype.card V - #Tᶜ) * (if R ⊆ Tᶜ then 1 else 0) =
      if T ∈ (Rᶜ).powerset then (-1 : ℤ) ^ #T else 0 := by
    intro T
    rw [card_compl, Nat.sub_sub_self (card_le_univ T)]
    simp only [mem_powerset, subset_compl_comm (s := R)]
    split_ifs <;> simp
  simp_rw [h2]
  rw [Finset.sum_ite_mem, univ_inter, sum_powerset_neg_one_pow_card]
  simp only [compl_eq_empty_iff]

/-- The walks in `S` are the walks in `V` whose vertex set lies in `S`. -/
private theorem card_walks_eq_sum (S : Finset V) (k : ℕ) :
    ((walks G S k).card : ℤ) =
      ∑ f ∈ walks G univ k, (if univ.image f ⊆ S then 1 else 0) := by
  rw [sum_boole, walks, walks, filter_filter]
  congr 2
  ext f
  simp [image_subset_iff]
  tauto

/-- **Karp–Bax inclusion–exclusion formula.** Let $G$ be a directed graph (loops allowed) on a
finite vertex type $V$ with $n$ vertices, and for $S \subseteq V$ let $w(S)$ be the number of walks
$(v_1, \dots, v_n)$ of $n$ vertices, not necessarily distinct, with every $v_i \in S$ and
$v_i v_{i+1}$ an edge of $G$ (`walks`). Then the number of Hamiltonian paths of $G$ (ordered tuples
listing each of the $n$ vertices once, consecutive entries joined by an edge; `hamiltonianPaths`) is
$\sum_{S \subseteq V} (-1)^{n - |S|} w(S)$. Walks and paths have at least one vertex, so for $n = 0$
both sides are $0$. Equality on $V$ and adjacency are assumed decidable.

Source: R. M. Karp, *Dynamic Programming Meets the Principle of Inclusion and Exclusion*,
Operations Research Letters 1(2), 1982 (not read; unverified); E. T. Bax, *Inclusion and
Exclusion Algorithm for the Hamiltonian Path Problem*, Information Processing Letters 47(4),
1993 (not read; unverified). -/
theorem card_hamiltonianPaths_eq_sum :
    ((hamiltonianPaths G).card : ℤ) =
      ∑ S : Finset V, (-1 : ℤ) ^ (Fintype.card V - #S) *
        ((walks G S (Fintype.card V)).card : ℤ) := by
  simp_rw [card_walks_eq_sum, mul_sum]
  rw [sum_comm]
  simp_rw [sum_neg_one_pow_superset]
  rw [sum_boole, hamiltonianPaths, walks, filter_filter]
  congr 2
  ext f
  have hb : Function.Bijective f ↔ univ.image f = univ := by
    rw [Fintype.bijective_iff_surjective_and_card]
    simp [Finset.eq_univ_iff_forall, Function.Surjective]
  simp only [mem_filter, mem_univ, true_and, IsHamiltonianPath, hb]
  tauto

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem isWalkSeq_succ_iff {m : ℕ} (f : Fin (m + 1) → V) :
    IsWalkSeq G f ↔ ∀ i : Fin m, G.Adj (f i.castSucc) (f i.succ) := by
  constructor
  · intro h i
    exact h _ _ (by simp)
  · intro h i j hij
    have hi : (i : ℕ) < m := by omega
    have e1 : i = (⟨i, hi⟩ : Fin m).castSucc := Fin.ext rfl
    have e2 : j = (⟨i, hi⟩ : Fin m).succ := Fin.ext (by simp [hij])
    rw [e1, e2]
    exact h _

omit [Fintype V] in
/-- Summing the products of adjacency entries along the tuples `a, h₀, …, h_{m-1}` gives the
entry at `a` of `A_S^m 1`. -/
private theorem sum_prod_cons (S : Finset V) :
    ∀ (m : ℕ) (a : S), ∑ h : Fin m → S,
      ∏ i : Fin m, adjMatrixOn G S ((Fin.cons a h : Fin (m + 1) → S) i.castSucc) (h i) =
        (adjMatrixOn G S ^ m *ᵥ 1) a
  | 0, a => by simp
  | m + 1, a => by
    rw [pow_succ', ← mulVec_mulVec, mulVec, dotProduct]
    rw [← (Fin.consEquiv fun _ => (S : Type _)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← sum_prod_cons S m b, mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Fin.prod_univ_succ]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
    congr 1

private theorem card_walks_succ (S : Finset V) (m : ℕ) :
    (walks G S (m + 1)).card = 1 ⬝ᵥ (adjMatrixOn G S ^ m *ᵥ 1) := by
  have h1 : (walks G S (m + 1)).card =
      (univ.filter fun g : Fin (m + 1) → S =>
        ∀ i : Fin m, G.Adj (g i.castSucc) (g i.succ)).card := by
    refine card_bij' (fun f hf i => ⟨f i, ((mem_filter.1 hf).2.2.1 i)⟩) (fun g _ i => g i)
      ?_ ?_ ?_ ?_
    · intro f hf
      simp only [walks, mem_filter, mem_univ, true_and] at hf ⊢
      exact (isWalkSeq_succ_iff G f).1 hf.2.2
    · intro g hg
      simp only [walks, mem_filter, mem_univ, true_and] at hg ⊢
      exact ⟨Nat.succ_pos m, fun i => (g i).2, (isWalkSeq_succ_iff G _).2 hg⟩
    · intro f hf; rfl
    · intro g hg; rfl
  rw [h1, card_eq_sum_ones, sum_filter]
  rw [← (Fin.consEquiv fun _ => (S : Type _)).sum_comp, Fintype.sum_prod_type, dotProduct]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.one_apply, one_mul, ← sum_prod_cons G S m a]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [adjMatrixOn, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_succ]
  rw [prod_boole]
  simp

/-- **Walk counts as powers of the adjacency matrix.** Let $G$ be a directed graph (loops allowed)
on a finite vertex type with $n$ vertices and $S$ a finite set of vertices. The number $w(S)$ of
walks of $n$ vertices in $S$ (`walks`) equals $\mathbf{1}^\top (A_S)^{n-1} \mathbf{1}$, where $A_S$
is the adjacency matrix of the induced subgraph $G[S]$ (`adjMatrixOn`) and $\mathbf{1}$ the all-ones
vector indexed by $S$. For $n = 0$, Lean's truncated subtraction makes the exponent $0$, and both
sides are $0$ (the only $S$ is empty, and a walk has at least one vertex). Equality on $V$ and
adjacency are assumed decidable. -/
theorem card_walks_eq_dotProduct (S : Finset V) :
    (walks G S (Fintype.card V)).card =
      1 ⬝ᵥ (adjMatrixOn G S ^ (Fintype.card V - 1) *ᵥ 1) := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h | h
  · have hS : S = ∅ := by
      have : IsEmpty V := Fintype.card_eq_zero_iff.1 h
      exact Finset.eq_empty_of_isEmpty S
    subst hS
    have hw : walks G ∅ (Fintype.card V) = ∅ := by
      simp [walks, h]
    rw [hw, dotProduct]
    simp
  · obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    rw [hm, card_walks_succ, Nat.add_sub_cancel]

omit [Fintype V] in
/-- **Value of the walk-count vectors.** For a directed graph $G$, a finite set $S$ of vertices
and $k \in \mathbb{N}$, `walkVectorTimed G S k` returns $(A_S)^k \mathbf{1}$, where $A_S$ is
the adjacency matrix of $G[S]$ and $\mathbf{1}$ the all-ones vector indexed by $S$. -/
theorem walkVectorTimed_ret (S : Finset V) (k : ℕ) :
    (walkVectorTimed G S k).ret = adjMatrixOn G S ^ k *ᵥ 1 := by
  induction k with
  | zero => simp [walkVectorTimed]
  | succ k ih =>
    simp [walkVectorTimed, TimeM.bind, ih, pow_succ', mulVec_mulVec]

/-- **Value of the walk count.** For a directed graph $G$ (loops allowed) on a finite
vertex type with $n$ vertices and a finite set $S$ of vertices, `walkCountTimed G S` returns $w(S)$,
the number of walks of $n$ vertices in $S$ (`walks`). Equality on $V$ and adjacency are assumed
decidable. -/
theorem walkCountTimed_ret (S : Finset V) :
    (walkCountTimed G S).ret = (walks G S (Fintype.card V)).card := by
  simp [walkCountTimed, TimeM.bind, walkVectorTimed_ret, card_walks_eq_dotProduct, dotProduct]

omit [Fintype V] [DecidableEq V] in
/-- **Operation count of the walk-count vectors.** For a directed graph $G$, a finite set $S$
of vertices and $k \in \mathbb{N}$, `walkVectorTimed G S k` is charged $2 k |S|^2$ arithmetic
operations in the cost model of the module docstring ($k$ products of the $|S| \times |S|$
matrix $A_S$ with a vector, each charged $2|S|^2$). -/
theorem walkVectorTimed_time (S : Finset V) (k : ℕ) :
    (walkVectorTimed G S k).time = 2 * k * #S * #S := by
  induction k with
  | zero => simp [walkVectorTimed]
  | succ k ih =>
    simp [walkVectorTimed, TimeM.bind, ih]
    ring

omit [DecidableEq V] in
/-- **Annotated charge of the walk count.** For a directed graph $G$ on a finite
vertex type with $n$ vertices and a finite set $S$ of vertices, `walkCountTimed G S` is charged
$2 (n - 1) |S|^2 + |S|$ arithmetic operations in the cost model of the module docstring
($n - 1$ products of the $|S| \times |S|$ matrix $A_S$ with a vector, each charged $2|S|^2$,
and a final sum charged $|S|$). For $n = 0$, Lean's truncated subtraction makes $n - 1$ equal
to $0$. -/
theorem walkCountTimed_time (S : Finset V) :
    (walkCountTimed G S).time = 2 * (Fintype.card V - 1) * #S * #S + #S := by
  simp [walkCountTimed, TimeM.bind, walkVectorTimed_time]

omit [DecidableEq V] in
/-- **Cubic bound on the annotated charge of the walk count.** For a directed graph $G$ on a finite
vertex type with $n$ vertices and a finite set $S$ of vertices, the cost model charges
`walkCountTimed G S` at most $2n^3$ arithmetic operations. -/
theorem walkCountTimed_time_le (S : Finset V) :
    (walkCountTimed G S).time ≤ 2 * Fintype.card V ^ 3 := by
  rw [walkCountTimed_time]
  have hS : #S ≤ Fintype.card V := card_le_univ S
  generalize Fintype.card V = n at hS ⊢
  rcases n with _ | m
  · simp_all
  · rw [Nat.add_sub_cancel]
    have h2 : #S * #S ≤ (m + 1) * (m + 1) := Nat.mul_le_mul hS hS
    nlinarith

end Cslib.Algorithms.Lean.KarpBax
