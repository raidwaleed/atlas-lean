/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Extremal.Zarankiewicz
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# The Kővári–Sós–Turán bound

This file proves the standard upper bound for the Zarankiewicz number by double-counting common
neighborhoods and applying the power-mean inequality.
-/

namespace MetaMathlibExt

@[expose] public section

open Finset Fintype

private theorem kst_degree_sum {m n : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n))
    [DecidableRel G.Adj] (hG : G ≤ completeBipartiteGraph (Fin m) (Fin n)) :
    ∑ u : Fin m, G.degree (.inl u) = #G.edgeFinset := by
  let left : Finset (Fin m ⊕ Fin n) := Finset.univ.map .inl
  let right : Finset (Fin m ⊕ Fin n) := Finset.univ.map .inr
  have hK := SimpleGraph.IsBipartiteWith.completeBipartiteGraph (Fin m) (Fin n)
  have hB₀ : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
    ⟨hK.disjoint, fun {_ _} hadj ↦ hK.mem_of_adj (hG hadj)⟩
  have hB : G.IsBipartiteWith (left : Set _) (right : Set _) := by
    simpa [left, right] using hB₀
  simpa [left] using! SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hB

private theorem kst_card_right_neighbors {m n : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n))
    [DecidableRel G.Adj] (hG : G ≤ completeBipartiteGraph (Fin m) (Fin n)) (u : Fin m) :
    #{w : Fin n | G.Adj (.inl u) (.inr w)} = G.degree (.inl u) := by
  let neighbors : Finset (Fin n) := {w | G.Adj (.inl u) (.inr w)}
  have hneighbors : G.neighborFinset (.inl u) = neighbors.map .inr := by
    ext v
    cases v with
    | inl v =>
      have hnot : ¬ G.Adj (.inl u) (.inl v) := fun h ↦ by simpa using hG h
      simp [hnot]
    | inr w => simp [neighbors]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hneighbors, Finset.card_map]

private theorem kst_common_left_neighbors_le {m n s t : ℕ}
    (G : SimpleGraph (Fin m ⊕ Fin n)) [DecidableRel G.Adj]
    (hs : 1 ≤ s) (hfree : (completeBipartiteGraph (Fin s) (Fin t)).Free G)
    (T : Finset (Fin n)) (hT : #T = t) :
    #{u : Fin m | ∀ w ∈ T, G.Adj (.inl u) (.inr w)} ≤ s - 1 := by
  let common : Finset (Fin m) := {u | ∀ w ∈ T, G.Adj (.inl u) (.inr w)}
  by_contra hle
  change ¬#common ≤ s - 1 at hle
  have hscommon : s ≤ #common := by omega
  obtain ⟨A, hA, hcardA⟩ := Finset.exists_subset_card_eq hscommon
  apply hfree
  rw [SimpleGraph.completeBipartiteGraph_isContained_iff]
  refine ⟨A.map .inl, T.map .inr, by simp [hcardA], by simp [hT], ?_⟩
  intro x hx y hy
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hy
  exact (Finset.mem_filter.mp (hA hu)).2 w hw

private theorem kst_sum_choose_degree_le {m n s t : ℕ}
    (G : SimpleGraph (Fin m ⊕ Fin n)) [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph (Fin m) (Fin n)) (hs : 1 ≤ s)
    (hfree : (completeBipartiteGraph (Fin s) (Fin t)).Free G) :
    ∑ u : Fin m, (G.degree (.inl u)).choose t ≤ (s - 1) * n.choose t := by
  let R (u : Fin m) (T : Finset (Fin n)) := ∀ w ∈ T, G.Adj (.inl u) (.inr w)
  let subsets : Finset (Finset (Fin n)) := Finset.univ.powersetCard t
  have hrow (u : Fin m) : (G.degree (.inl u)).choose t = #(subsets.bipartiteAbove R u) := by
    rw [← kst_card_right_neighbors G hG u, ← Finset.card_powersetCard]
    congr 1
    ext T
    simp [subsets, R, Finset.subset_iff, and_comm]
  simp_rw [hrow]
  rw [Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
  refine (Finset.sum_le_card_nsmul _ _ (s - 1) ?_).trans_eq ?_
  · exact fun T hT ↦ kst_common_left_neighbors_le G hs hfree T (Finset.mem_powersetCard.mp hT).2
  · simp [subsets, Finset.card_powersetCard, Nat.mul_comm]

private theorem kst_shift_pow_mul_choose_le {d n t : ℕ} (hdn : d ≤ n) :
    (d + 1 - t) ^ t * n.choose t ≤ (n + 1 - t) ^ t * d.choose t := by
  -- Compare the factors of the descending factorials by their offset from the last factor.
  have hfactor (i : ℕ) (hi : i ∈ Finset.range t) :
      (d + 1 - t) * (n - i) ≤ (n + 1 - t) * (d - i) := by
    have hit := Finset.mem_range.mp hi
    by_cases htd : t ≤ d
    · rw [show n - i = n + 1 - t + (t - 1 - i) by omega,
        show d - i = d + 1 - t + (t - 1 - i) by omega, Nat.mul_add, Nat.mul_add,
        Nat.mul_comm (d + 1 - t) (n + 1 - t)]
      exact Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (by omega))
    · simp [show d + 1 - t = 0 by omega]
  have hprod := Finset.prod_le_prod hfactor
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose] at hprod
  rw [Nat.mul_left_comm _ t.factorial, Nat.mul_left_comm _ t.factorial] at hprod
  exact Nat.le_of_mul_le_mul_left hprod (Nat.factorial_pos t)

private theorem kst_shifted_moment_le {m n s t : ℕ}
    (G : SimpleGraph (Fin m ⊕ Fin n)) [DecidableRel G.Adj]
    (htn : t ≤ n) (hs : 1 ≤ s)
    (hG : G ≤ completeBipartiteGraph (Fin m) (Fin n))
    (hfree : (completeBipartiteGraph (Fin s) (Fin t)).Free G) :
    ∑ u : Fin m, (G.degree (.inl u) + 1 - t) ^ t ≤ (s - 1) * (n + 1 - t) ^ t := by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.choose_pos htn)
  rw [Nat.mul_comm (s - 1), Nat.mul_assoc]
  refine le_trans ?_ (Nat.mul_le_mul_left _ (kst_sum_choose_degree_le G hG hs hfree))
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ ↦ kst_shift_pow_mul_choose_le ?_
  rw [← kst_card_right_neighbors G hG u]
  simpa using Finset.card_le_univ {w : Fin n | G.Adj (.inl u) (.inr w)}

private theorem kst_excess_pow_le {m n s t : ℕ}
    (G : SimpleGraph (Fin m ⊕ Fin n)) [DecidableRel G.Adj]
    (ht : 0 < t) (htn : t ≤ n) (hs : 1 ≤ s)
    (hG : G ≤ completeBipartiteGraph (Fin m) (Fin n))
    (hfree : (completeBipartiteGraph (Fin s) (Fin t)).Free G) :
    (#G.edgeFinset - (t - 1) * m) ^ t ≤ (s - 1) * (n + 1 - t) ^ t * m ^ (t - 1) := by
  let x (u : Fin m) := G.degree (.inl u) + 1 - t
  have hsum : #G.edgeFinset - (t - 1) * m ≤ ∑ u, x u := by
    rw [Nat.sub_le_iff_le_add, ← kst_degree_sum G hG]
    have hpoint (u : Fin m) : G.degree (.inl u) ≤ x u + (t - 1) := by
      dsimp [x]
      omega
    simpa [Finset.sum_add_distrib, Nat.mul_comm] using
      (Finset.sum_le_sum (s := Finset.univ) fun u _ ↦ hpoint u)
  have hmean := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (f := x)
    (fun _ _ ↦ Nat.zero_le _) (t - 1)
  simp only [Nat.sub_add_cancel ht, Finset.card_univ, Fintype.card_fin, Nat.cast_id] at hmean
  rw [Nat.mul_comm _ (m ^ (t - 1))]
  exact ((Nat.pow_le_pow_left hsum t).trans hmean).trans
    (Nat.mul_le_mul_left _ (kst_shifted_moment_le G htn hs hG hfree))

private theorem kst_root_bound {a b c q : ℝ} {t : ℕ}
    (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hq : 0 ≤ q)
    (h : q ^ t ≤ a * b ^ t * c ^ (t - 1)) :
    q ≤ Real.rpow a (1 / (t : ℝ)) * b * Real.rpow c (1 - 1 / (t : ℝ)) := by
  have hExp : ((t - 1 : ℕ) : ℝ) * (t : ℝ)⁻¹ = 1 - 1 / (t : ℝ) := by
    rw [Nat.cast_sub ht, Nat.cast_one]
    field_simp
  have hroot := Real.rpow_le_rpow (by positivity) h (by positivity : 0 ≤ (t : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast hq ht.ne', Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow ha (by positivity), Real.pow_rpow_inv_natCast hb ht.ne',
    ← Real.rpow_natCast_mul hc, hExp] at hroot
  simpa only [one_div] using! hroot

/-- For natural numbers $m, n, s, t$ with $s \ge 1$ and $t \le n$, the real expression
$(s - 1)^{1/t} (n - t + 1) m^{1 - 1/t}$ is nonnegative, using Lean's real division convention
$1/0 = 0$. For $t > 0$, this expression is the main term of the Kővári–Sós–Turán bound. -/
private theorem kst_main_term_nonneg {n s t : ℕ} (m : ℕ) (hs : 1 ≤ s) (htn : t ≤ n) :
    0 ≤ Real.rpow ((s : ℝ) - 1) (1 / (t : ℝ)) * ((n : ℝ) - t + 1) *
      Real.rpow (m : ℝ) (1 - 1 / (t : ℝ)) := by
  have hsReal : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have htnReal : (t : ℝ) ≤ n := by exact_mod_cast htn
  have ha : 0 ≤ (s : ℝ) - 1 := by linarith
  have hb : 0 ≤ (n : ℝ) - t + 1 := by linarith
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ha _) hb)
    (Real.rpow_nonneg (by positivity) _)

private theorem kst_fixed_graph_bound {m n s t : ℕ}
    (G : SimpleGraph (Fin m ⊕ Fin n)) [DecidableRel G.Adj]
    (ht : 0 < t) (hs : 1 ≤ s) (htn : t ≤ n)
    (hG : G ≤ completeBipartiteGraph (Fin m) (Fin n))
    (hfree : (completeBipartiteGraph (Fin s) (Fin t)).Free G) :
    (#G.edgeFinset : ℝ) ≤
      Real.rpow ((s : ℝ) - 1) (1 / (t : ℝ)) * ((n : ℝ) - (t : ℝ) + 1) *
        Real.rpow (m : ℝ) (1 - 1 / (t : ℝ)) + ((t : ℝ) - 1) * (m : ℝ) := by
  -- Cast only after bounding the truncated excess, which is nonnegative even for an empty graph.
  have hpow := (Nat.cast_le (α := ℝ)).mpr (kst_excess_pow_le G ht htn hs hG hfree)
  simp only [Nat.cast_pow, Nat.cast_mul] at hpow
  have hroot := kst_root_bound ht (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hpow
  rw [Nat.cast_sub hs, Nat.cast_sub (by omega : t ≤ n + 1), Nat.cast_add, Nat.cast_one,
    add_sub_right_comm] at hroot
  have hedge : #G.edgeFinset ≤ #G.edgeFinset - (t - 1) * m + (t - 1) * m :=
    Nat.sub_le_iff_le_add.mp le_rfl
  refine (Nat.cast_le.mpr hedge).trans ?_
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub ht, Nat.cast_one]
  exact add_le_add_left hroot _

/-- **Kővári–Sós–Turán bound.** Let $m, n, s, t$ be natural numbers with $s \ge 1$ and
$1 \le t \le n$. Let $z(m, n; s, t)$ be the Zarankiewicz number, the largest number of edges in a
bipartite graph with parts of sizes $m$ and $n$ that contains no copy of the complete bipartite
graph $K_{s,t}$. Then
$$z(m, n; s, t) \le (s - 1)^{1/t} (n - t + 1) m^{1 - 1/t} + (t - 1) m.$$

Proof: Double-count common right neighborhoods, apply the power-mean inequality, and take a real
$t$-th root, following Kővári–Sós–Turán (1954).

Proves `Wanted` entry `kovari_sos_turan`.

Source: statement `kovari-sos-turan-s1` from https://en.wikipedia.org/wiki/Zarankiewicz_problem.
-/
public theorem kovari_sos_turan (m n s t : ℕ) (ht : 0 < t) (hs : 1 ≤ s)
    (htn : t ≤ n) :
    (SimpleGraph.zarankiewicz m n s t : ℝ) ≤
      Real.rpow ((s : ℝ) - 1) (1 / (t : ℝ)) * ((n : ℝ) - (t : ℝ) + 1) *
        Real.rpow (m : ℝ) (1 - 1 / (t : ℝ)) + ((t : ℝ) - 1) * (m : ℝ) := by
  have htReal : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hsecond : 0 ≤ ((t : ℝ) - 1) * (m : ℝ) :=
    mul_nonneg (by linarith) (by positivity)
  have hrhs := add_nonneg (kst_main_term_nonneg m hs htn) hsecond
  apply (SimpleGraph.zarankiewicz_le_iff_of_nonneg
    (V := Fin m) (W := Fin n) (α := Fin s) (β := Fin t)
    (by simp) (by simp) (by simp) (by simp) hrhs).2
  intro G _ hG hfree
  exact kst_fixed_graph_bound G ht hs htn hG hfree

end

end MetaMathlibExt
