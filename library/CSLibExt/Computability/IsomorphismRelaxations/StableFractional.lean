/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassingWLEquitable
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Fractional graph isomorphism from stable vertex counts

The shared colors are the exact 1-WL records on the disjoint union. A fractional isomorphism
can put positive mass only between vertices of the same color, at every round. Conversely,
averaging within matching stable classes gives a fractional isomorphism.

By `isEquitableColoring_wlColor_iff_stabilizes`, equitability means the next round splits no
class. `isEquitableColoring_wlColor_of_le` gives such a round by `Fintype.card (V ⊕ W) - 1`.
-/

namespace CSLibExt.Computability.IsomorphismRelaxations

open Matrix Finset
open CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing

variable {V W : Type*} [Fintype V] [Fintype W] {X : Matrix V W ℝ}

-- If each vector averages the other, the weighted sum of squared differences vanishes.
private theorem eq_on_support (hn : ∀ i j, 0 ≤ X i j) (hr : ∀ i, ∑ j, X i j = 1)
    (hc : ∀ j, ∑ i, X i j = 1) {a : V → ℝ} {b : W → ℝ}
    (ha : X *ᵥ b = a) (hb : Xᵀ *ᵥ a = b) (i : V) (j : W) (hij : X i j ≠ 0) :
    a i = b j := by
  let D (u : V) (v : W) := X u v * (a u - b v)
  have row (u : V) : ∑ v, D u v = 0 := by
    have h : ∑ v, X u v * b v = a u := congrFun ha u
    simp only [D, mul_sub, sum_sub_distrib, ← sum_mul, hr, one_mul, h, sub_self]
  have col (v : W) : ∑ u, D u v = 0 := by
    have h : ∑ u, X u v * a u = b v := congrFun hb v
    simp only [D, mul_sub, sum_sub_distrib, ← sum_mul, hc, one_mul, h, sub_self]
  have hz : ∑ u, ∑ v, X u v * (a u - b v) ^ 2 = 0 := by
    simp only [sq, ← mul_assoc]
    change ∑ u, ∑ v, D u v * (a u - b v) = 0
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, row, zero_mul, zero_sub]
    rw [sum_neg_distrib, sum_comm]
    simp only [← sum_mul, col, zero_mul, sum_const_zero, neg_zero]
  have hnn (u : V) (v : W) := mul_nonneg (hn u v) (sq_nonneg (a u - b v))
  have hi := (sum_eq_zero_iff_of_nonneg fun u _ => sum_nonneg fun v _ => hnn u v).mp hz i
    (mem_univ i)
  have h := (sum_eq_zero_iff_of_nonneg fun v _ => hnn i v).mp hi j (mem_univ j)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left hij))

variable {α : Type*}

-- Count a color by summing its indicator over a vertex set or a neighborhood.
private def mark [DecidableEq α] (c : V → α) (a : α) (i : V) : ℝ := if a = c i then 1 else 0

omit [Fintype V] in
private theorem sum_mark [DecidableEq α] (c : V → α) (a : α) (s : Finset V) :
    ∑ i ∈ s, mark c a i = ((s.val.map c).count a : ℝ) := by
  simp only [mark, sum_boole, Multiset.count_map, Finset.card_def, filter_val]

omit [Fintype V] in
private theorem transport [DecidableEq α] {c : V → α} {d : W → α}
    (hr : ∀ i, ∑ j, X i j = 1) (h : ∀ i j, X i j ≠ 0 → c i = d j) (a : α) :
    X *ᵥ mark d a = mark c a := by
  funext i
  change ∑ j, X i j * mark d a j = mark c a i
  calc
    _ = ∑ j, X i j * mark c a i := by
      apply sum_congr rfl
      intro j _
      by_cases hij : X i j = 0
      · rw [hij, zero_mul, zero_mul]
      · rw [mark, mark, h i j hij]
    _ = _ := by rw [← sum_mul, hr, one_mul]

private theorem balanced {c : V → α} {d : W → α} (hr : ∀ i, ∑ j, X i j = 1)
    (hc : ∀ j, ∑ i, X i j = 1) (h : ∀ i j, X i j ≠ 0 → c i = d j) :
    univ.val.map c = univ.val.map d := by
  classical
  apply Multiset.ext.mpr
  intro a
  apply Nat.cast_injective (R := ℝ)
  have hcol : (1 : V → ℝ) ᵥ* X = 1 := by
    funext j
    simpa only [vecMul, one_dotProduct, Pi.one_apply] using hc j
  rw [← sum_mark, ← sum_mark, ← one_dotProduct, ← transport hr h, dotProduct_mulVec,
    hcol, one_dotProduct]

variable (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]

-- The intertwining equation sends neighbor counts through the same averaging operator.
private theorem transport_neighbors [DecidableEq α] {c : V → α} {d : W → α}
    (hr : ∀ i, ∑ j, X i j = 1) (hX : G.adjMatrix ℝ * X = X * H.adjMatrix ℝ)
    (h : ∀ i j, X i j ≠ 0 → c i = d j) (a : α) :
    X *ᵥ H.adjMatrix ℝ *ᵥ mark d a = G.adjMatrix ℝ *ᵥ mark c a := by
  rw [mulVec_mulVec, ← hX, ← mulVec_mulVec, transport hr h]

private theorem neighbors_eq_on_support {c : V → α} {d : W → α}
    (hn : ∀ i j, 0 ≤ X i j) (hr : ∀ i, ∑ j, X i j = 1) (hc : ∀ j, ∑ i, X i j = 1)
    (hX : G.adjMatrix ℝ * X = X * H.adjMatrix ℝ) (h : ∀ i j, X i j ≠ 0 → c i = d j)
    (i : V) (j : W) (hij : X i j ≠ 0) :
    neighborFeatures G c i = neighborFeatures H d j := by
  classical
  have ht : H.adjMatrix ℝ * Xᵀ = Xᵀ * G.adjMatrix ℝ := by
    simpa only [transpose_mul, SimpleGraph.transpose_adjMatrix] using congrArg transpose hX.symm
  apply Multiset.ext.mpr
  intro a
  apply Nat.cast_injective (R := ℝ)
  have e := eq_on_support hn hr hc (transport_neighbors G H hr hX h a)
    (transport_neighbors H G hc ht (fun v u hne => (h u v hne).symm) a) i j hij
  simpa only [SimpleGraph.adjMatrix_mulVec_apply, sum_mark, neighborFeatures] using e

-- Count oriented edges from the class of a to that of b, assuming the former has
-- constant neighbor multiset m.
private theorem edges_between [DecidableEq α] (c : V → α) (a b : α) (m : Multiset α)
    (h : ∀ i, a = c i → neighborFeatures G c i = m) :
    (m.count b : ℝ) * (univ.val.map c).count a = mark c a ⬝ᵥ G.adjMatrix ℝ *ᵥ mark c b := by
  rw [← sum_mark, mul_sum, dotProduct]
  apply sum_congr rfl
  intro i _
  rw [SimpleGraph.adjMatrix_mulVec_apply, sum_mark]
  by_cases hi : a = c i
  · change _ = mark c a i * ((neighborFeatures G c i).count b : ℝ)
    rw [h i hi]
    simp [mark, hi]
  · simp [mark, hi]

-- Average each vertex uniformly over the corresponding class in the other graph.
private theorem of_common_coloring {c : V → α} {d : W → α}
    (h : IsCommonEquitableColoring G H (fun _ => ()) (fun _ => ()) c d) :
    ∃ X : Matrix V W ℝ, (∀ i j, 0 ≤ X i j) ∧ (∀ i, ∑ j, X i j = 1) ∧
      (∀ j, ∑ i, X i j = 1) ∧ G.adjMatrix ℝ * X = X * H.adjMatrix ℝ := by
  classical
  let N (a : α) : ℝ := (univ.val.map c).count a
  have hG (i : V) : N (c i) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Multiset.count_ne_zero.mpr (Multiset.mem_map_of_mem c (mem_univ_val i)))
  have hH (j : W) : N (d j) ≠ 0 := by
    unfold N
    rw [h.1]
    exact Nat.cast_ne_zero.mpr
      (Multiset.count_ne_zero.mpr (Multiset.mem_map_of_mem d (mem_univ_val j)))
  let X : Matrix V W ℝ := Matrix.of fun i j => mark d (c i) j / N (c i)
  have col (i : V) (j : W) : X i j = mark c (d j) i / N (d j) := by
    by_cases he : c i = d j
    · simp [X, mark, he]
    · simp [X, mark, he, Ne.symm he]
  refine ⟨X, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact div_nonneg (by unfold mark; split <;> simp) (Nat.cast_nonneg _)
  · intro i
    simp only [X, of_apply, ← sum_div, sum_mark, ← h.1]
    exact div_self (hG i)
  · intro j
    simp only [col, ← sum_div, sum_mark]
    exact div_self (hH j)
  · ext i j
    rw [SimpleGraph.adjMatrix_mul_apply, SimpleGraph.mul_adjMatrix_apply]
    simp only [col _ j]
    simp only [X, of_apply, ← sum_div, sum_mark]
    apply (div_eq_div_iff (hH j) (hG i)).mpr
    calc
      _ = mark c (c i) ⬝ᵥ G.adjMatrix ℝ *ᵥ mark c (d j) :=
        edges_between G c (c i) (d j) (neighborFeatures G c i) fun u hu =>
          h.isEquitableColoring_left G H u i hu.symm
      _ = mark c (d j) ⬝ᵥ G.adjMatrix ℝ *ᵥ mark c (c i) :=
        G.isSymm_adjMatrix.dotProduct_mulVec_comm
      _ = _ := (edges_between G c (d j) (c i) (neighborFeatures H d j) fun u hu =>
        h.2.2 u j hu.symm).symm

private theorem restrict_neighbors (e : V ↪ W) (c : W → α) (i : V)
    (h : H.neighborSet (e i) = e '' G.neighborSet i) :
    neighborFeatures H c (e i) = neighborFeatures G (c ∘ e) i := by
  have he : H.neighborFinset (e i) = (G.neighborFinset i).map e := by
    apply Finset.coe_injective
    rwa [coe_map, SimpleGraph.coe_neighborFinset, SimpleGraph.coe_neighborFinset]
  rw [neighborFeatures, he, map_val, Multiset.map_map]
  rfl

open scoped Classical in
/-- **Fractional graph isomorphism from stable vertex counts.** Start the disjoint union of two
finite simple graphs in a single color and refine each vertex by its old color and the multiset
of its neighbors' old colors. At any round `k` at which no class splits, the graphs admit a
nonnegative real matrix with unit row and column sums intertwining their adjacency matrices
if and only if each color occurs equally often on the two sides. An absent color has count zero.
The orders need not be assumed equal. The statement for nonempty graphs also holds for empty
vertex types.

Source: [M. Grohe and M. Otto, *Pebble Games and Linear Equations* (arXiv:1204.1990v3,
abstract, p. 1, §1, pp. 2–3, and §4.1, Theorem 4.3, pp. 14–16)][grohe2015pebble]
(not read; unverified). The ATLAS page also credits Tinhofer and Ramana, Scheinerman and
Ullman. The extension to empty graphs is derived here. -/
public theorem fractional_isomorphism_iff_stable_counts {k : ℕ}
    (hstable : IsEquitableColoring (G ⊕g H) (wlColor (G ⊕g H) (fun _ => ()) k)) :
    (∃ X : Matrix V W ℝ, (∀ i j, 0 ≤ X i j) ∧ (∀ i, ∑ j, X i j = 1) ∧
      (∀ j, ∑ i, X i j = 1) ∧ G.adjMatrix ℝ * X = X * H.adjMatrix ℝ) ↔
    let c := wlColor (G ⊕g H) (fun _ => ()) k
    univ.val.map (c ∘ Sum.inl) = univ.val.map (c ∘ Sum.inr) := by
  let f := wlColor (G ⊕g H) (fun _ => ())
  have left (n : ℕ) (i : V) : neighborFeatures (G ⊕g H) (f n) (.inl i) =
      neighborFeatures G (f n ∘ Sum.inl) i :=
    restrict_neighbors G (G ⊕g H) .inl (f n) i (SimpleGraph.neighborSet_sum_inl i)
  have right (n : ℕ) (j : W) : neighborFeatures (G ⊕g H) (f n) (.inr j) =
      neighborFeatures H (f n ∘ Sum.inr) j :=
    restrict_neighbors H (G ⊕g H) .inr (f n) j (SimpleGraph.neighborSet_sum_inr j)
  constructor
  · rintro ⟨X, hn, hr, hc, hX⟩
    have matching (n : ℕ) : ∀ i j, X i j ≠ 0 → (f n ∘ Sum.inl) i = (f n ∘ Sum.inr) j := by
      induction n with
      | zero => intros; rfl
      | succ n ih =>
        intro i j hij
        have e := neighbors_eq_on_support G H hn hr hc hX ih i j hij
        exact Prod.ext (ih i j hij) ((left n i).trans (e.trans (right n j).symm))
    exact balanced hr hc (matching k)
  · intro h
    apply of_common_coloring G H (c := f k ∘ Sum.inl) (d := f k ∘ Sum.inr)
    refine ⟨h, fun _ _ _ => rfl, ?_⟩
    intro i j hij
    exact (left k i).symm.trans ((hstable (.inl i) (.inr j) hij).trans (right k j))

end CSLibExt.Computability.IsomorphismRelaxations
