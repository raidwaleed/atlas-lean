/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Chemistry.ChemicalGraphTheory.GraphInvariants
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Bollobás–Erdős extremal Randić connectivity index theorem

Among graphs on $n \ge 2$ vertices without isolated vertices, the Randić connectivity index is
at least $\sqrt{n - 1}$, with equality exactly for the star $K_{1,n-1}$.
-/

@[expose] public section

open Domains.Chemistry.ChemicalGraphTheory

namespace WantedExt.Chemistry.ChemicalGraphTheory

open Finset

/-- For `1 ≤ a, b ≤ k`, both factors `k a - b` and `k b - a` are nonnegative. -/
private lemma degree_pair_factor_nonneg {k a b : ℝ} (hk : 1 ≤ k) (ha : 1 ≤ a) (ha' : a ≤ k)
    (hb : 1 ≤ b) (hb' : b ≤ k) : 0 ≤ (k * a - b) * (k * b - a) := by
  apply mul_nonneg <;> nlinarith

/-- The edge term comparison behind the Bollobás–Erdős bound: for degrees `1 ≤ a, b ≤ k`,
`√k / (k + 1) * (1 / a + 1 / b) ≤ 1 / √(a b)`, with equality exactly when `{a, b} = {1, k}`. -/
private lemma edge_term_le_and_eq_iff {k a b : ℝ} (hk : 1 ≤ k) (ha : 1 ≤ a) (ha' : a ≤ k)
    (hb : 1 ≤ b) (hb' : b ≤ k) :
    Real.sqrt k / (k + 1) * (1 / a + 1 / b) ≤ 1 / Real.sqrt (a * b) ∧
      (Real.sqrt k / (k + 1) * (1 / a + 1 / b) = 1 / Real.sqrt (a * b) ↔
        (a = 1 ∧ b = k) ∨ (a = k ∧ b = 1)) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hk0 : 0 < k + 1 := by linarith
  have hab : 0 < a * b := mul_pos ha0 hb0
  have hs0 : 0 < Real.sqrt (a * b) := Real.sqrt_pos.2 hab
  have hs2 : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt hab.le
  have hr0 : 0 ≤ Real.sqrt k := Real.sqrt_nonneg _
  have hr2 : Real.sqrt k ^ 2 = k := Real.sq_sqrt (by linarith)
  have hD : 0 < (k + 1) * (a * b) := mul_pos hk0 hab
  have hL : Real.sqrt k / (k + 1) * (1 / a + 1 / b) =
      Real.sqrt k * (a + b) / ((k + 1) * (a * b)) := by
    field_simp
    ring
  have hR : 1 / Real.sqrt (a * b) = (k + 1) * Real.sqrt (a * b) / ((k + 1) * (a * b)) := by
    rw [eq_div_iff hD.ne', div_mul_eq_mul_div, one_mul, div_eq_iff hs0.ne']
    linear_combination (-(k + 1)) * hs2
  have hX : 0 ≤ Real.sqrt k * (a + b) := mul_nonneg hr0 (by linarith)
  have hY : 0 ≤ (k + 1) * Real.sqrt (a * b) := mul_nonneg hk0.le hs0.le
  have hsq : (Real.sqrt k * (a + b)) ^ 2 ≤ ((k + 1) * Real.sqrt (a * b)) ^ 2 := by
    have := degree_pair_factor_nonneg hk ha ha' hb hb'
    rw [mul_pow, mul_pow, hr2, hs2]
    nlinarith
  rw [hL, hR, div_le_div_iff_of_pos_right hD, div_left_inj₀ hD.ne']
  refine ⟨(pow_le_pow_iff_left₀ hX hY two_ne_zero).1 hsq, ?_⟩
  rw [← pow_left_inj₀ hX hY two_ne_zero, mul_pow, mul_pow, hr2, hs2]
  constructor
  · intro h
    have h0 : (k * a - b) * (k * b - a) = 0 := by linear_combination -h
    rcases mul_eq_zero.1 h0 with h1 | h1
    · left
      constructor <;> nlinarith
    · right
      constructor <;> nlinarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring

section Graph

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Summing `f u + f v` over the edges `uv` (each counted once, as `u < v`) gives
`∑_u d_u f(u)`. -/
private lemma sum_lt_adj_add (f : Fin n → ℝ) :
    ∑ u, ∑ v, (if u < v ∧ G.Adj u v then f u + f v else 0) =
      ∑ u, (G.degree u : ℝ) * f u := by
  have h1 : ∀ u v, (if u < v ∧ G.Adj u v then f u + f v else 0) =
      (if u < v ∧ G.Adj u v then f u else 0) + (if u < v ∧ G.Adj u v then f v else 0) := by
    intro u v
    split_ifs <;> simp
  have h2 : ∑ u, ∑ v, (if u < v ∧ G.Adj u v then f v else 0) =
      ∑ u, ∑ v, (if v < u ∧ G.Adj u v then f u else 0) := by
    rw [sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    simp only [G.adj_comm v u]
  have h3 : ∀ u v, (if u < v ∧ G.Adj u v then f u else 0) +
      (if v < u ∧ G.Adj u v then f u else 0) = if G.Adj u v then f u else 0 := by
    intro u v
    by_cases h : G.Adj u v
    · rcases lt_or_gt_of_ne (G.ne_of_adj h) with hlt | hlt <;> simp [h, hlt, lt_asymm hlt]
    · simp [h]
  calc ∑ u, ∑ v, (if u < v ∧ G.Adj u v then f u + f v else 0)
      = ∑ u, ∑ v, (if u < v ∧ G.Adj u v then f u else 0) +
          ∑ u, ∑ v, (if u < v ∧ G.Adj u v then f v else 0) := by
        simp only [h1, sum_add_distrib]
    _ = ∑ u, ∑ v, (if u < v ∧ G.Adj u v then f u else 0) +
          ∑ u, ∑ v, (if v < u ∧ G.Adj u v then f u else 0) := by rw [h2]
    _ = ∑ u, ∑ v, (if G.Adj u v then f u else 0) := by
        simp only [← h3, sum_add_distrib]
    _ = ∑ u, (G.degree u : ℝ) * f u := by
        refine sum_congr rfl fun u _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, ← G.card_neighborFinset_eq_degree,
          G.neighborFinset_eq_filter]

end Graph


/-- **Bollobás–Erdős extremal Randić connectivity index theorem.** Let $G$ be a finite simple
graph on $n \ge 2$ vertices with no isolated vertices, so that every vertex degree $d_v$ is at
least $1$. Then its Randić index $R(G) = \sum_{uv \in E(G)} 1/\sqrt{d_u d_v}$ satisfies
$R(G) \ge \sqrt{n - 1}$, with equality if and only if $G$ is isomorphic to the star
$K_{1,n-1}$, the graph in which one vertex is adjacent to every other vertex and there are no
other edges.

Source: X. Li and Y. Shi, *A survey on the Randić index*, MATCH Communications in Mathematical
and in Computer Chemistry 59 (2008) 127–156 (Theorem 2.13, p. 131), which states that the star
attains the minimum of $R$ over the graphs of order $n$ without isolated vertices, crediting
B. Bollobás and P. Erdős (1998) and, independently, L. Pavlović and I. Gutman (2001); S. O and
Y. Shi, *Sharp bounds for the Randić index of graphs with given minimum and maximum degree*,
Discrete Applied Mathematics 247 (2018) 111–115, https://doi.org/10.1016/j.dam.2018.03.064;
read in arXiv version 1705.05963v1 (Section 1, p. 2), which states that every graph of order $n$
without isolated vertices has $R \ge \sqrt{n - 1}$, with equality if and only if it is a star,
crediting B. Bollobás and P. Erdős (1998). -/
public theorem sqrt_sub_one_le_randicConnectivityIndex (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hn : 2 ≤ n) (hdeg : ∀ v : Fin n, 1 ≤ G.degree v) :
    Real.sqrt ((n : ℝ) - 1) ≤ randicConnectivityIndex G ∧
      (randicConnectivityIndex G = Real.sqrt ((n : ℝ) - 1) ↔
        ∃ c : Fin n, Nonempty (G ≃g SimpleGraph.starGraph c)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk : (1 : ℝ) ≤ (n : ℝ) - 1 := by linarith
  have hdb : ∀ v, (1 : ℝ) ≤ G.degree v ∧ (G.degree v : ℝ) ≤ (n : ℝ) - 1 := by
    intro v
    have h1 := G.degree_lt_card_verts v
    rw [Fintype.card_fin] at h1
    have h2 : (G.degree v : ℝ) + 1 ≤ n := by exact_mod_cast h1
    exact ⟨by exact_mod_cast hdeg v, by linarith⟩
  have hcast : ∀ d : ℕ, (d : ℝ) = (n : ℝ) - 1 ↔ d = n - 1 := by
    intro d
    rw [show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega), Nat.cast_one],
      Nat.cast_inj]
  set c : ℝ := Real.sqrt ((n : ℝ) - 1) / ((n : ℝ) - 1 + 1) with hc
  have hterm : ∀ u v : Fin n,
      c * (1 / (G.degree u : ℝ) + 1 / G.degree v) ≤
          1 / Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)) ∧
        (c * (1 / (G.degree u : ℝ) + 1 / G.degree v) =
            1 / Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)) ↔
          (G.degree u = 1 ∧ G.degree v = n - 1) ∨ (G.degree u = n - 1 ∧ G.degree v = 1)) := by
    intro u v
    have h := edge_term_le_and_eq_iff hk (hdb u).1 (hdb u).2 (hdb v).1 (hdb v).2
    refine ⟨h.1, h.2.trans ?_⟩
    simp only [hcast, Nat.cast_eq_one]
  have hle : ∀ u v : Fin n,
      (if u < v ∧ G.Adj u v then c * (1 / (G.degree u : ℝ) + 1 / G.degree v) else 0) ≤
        if u < v ∧ G.Adj u v then 1 / Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ))
        else 0 := by
    intro u v
    split_ifs
    · exact (hterm u v).1
    · exact le_refl _
  have hLsum : ∑ u, ∑ v,
      (if u < v ∧ G.Adj u v then c * (1 / (G.degree u : ℝ) + 1 / G.degree v) else 0) =
        Real.sqrt ((n : ℝ) - 1) := by
    have hmul : ∀ u v : Fin n,
        (if u < v ∧ G.Adj u v then c * (1 / (G.degree u : ℝ) + 1 / G.degree v) else 0) =
          c * (if u < v ∧ G.Adj u v then 1 / (G.degree u : ℝ) + 1 / G.degree v else 0) := by
      intro u v
      split_ifs <;> simp
    simp only [hmul, ← mul_sum]
    rw [sum_lt_adj_add G (fun u => 1 / (G.degree u : ℝ))]
    have hone : ∑ u, (G.degree u : ℝ) * (1 / G.degree u) = n := by
      rw [sum_congr rfl fun u _ =>
        mul_one_div_cancel (lt_of_lt_of_le one_pos (hdb u).1).ne']
      simp
    rw [hone, hc, sub_add_cancel]
    field_simp
  have hiff : randicConnectivityIndex G = Real.sqrt ((n : ℝ) - 1) ↔
      ∀ u v, u < v → G.Adj u v →
        (G.degree u = 1 ∧ G.degree v = n - 1) ∨ (G.degree u = n - 1 ∧ G.degree v = 1) := by
    rw [← hLsum, randicConnectivityIndex, eq_comm,
      sum_eq_sum_iff_of_le fun u _ => sum_le_sum fun v _ => hle u v]
    refine ⟨fun h u v huv hadj => ?_, fun h u _ => ?_⟩
    · have hu := (sum_eq_sum_iff_of_le fun v _ => hle u v).1 (h u (mem_univ _)) v (mem_univ _)
      simp only [huv, hadj, and_self, ↓reduceIte] at hu
      exact (hterm u v).2.1 hu
    · refine (sum_eq_sum_iff_of_le fun v _ => hle u v).2 fun v _ => ?_
      by_cases hP : u < v ∧ G.Adj u v
      · simp only [hP]
        exact (hterm u v).2.2 (h u v hP.1 hP.2)
      · simp only [hP, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · rw [← hLsum, randicConnectivityIndex]
    exact sum_le_sum fun u _ => sum_le_sum fun v _ => hle u v
  rw [hiff]
  constructor
  · intro hok
    have hok' : ∀ u v, G.Adj u v →
        (G.degree u = 1 ∧ G.degree v = n - 1) ∨ (G.degree u = n - 1 ∧ G.degree v = 1) := by
      intro u v hadj
      rcases lt_or_gt_of_ne (G.ne_of_adj hadj) with hlt | hlt
      · exact hok u v hlt hadj
      · rcases hok v u hlt hadj.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩
    obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj ⟨0, by omega⟩).1 (hdeg _)
    obtain ⟨c0, hc0⟩ : ∃ c0, G.degree c0 = n - 1 := by
      rcases hok' _ w hw with ⟨-, h⟩ | ⟨h, -⟩
      · exact ⟨w, h⟩
      · exact ⟨_, h⟩
    have huniv : G.IsUniversal c0 :=
      (G.degree_eq_card_sub_one c0).1 (by rw [Fintype.card_fin]; exact hc0)
    have hleaf : ∀ x, x ≠ c0 → G.degree x = 1 := by
      intro x hx
      rcases hok' c0 x (huniv hx.symm) with ⟨h1, h2⟩ | ⟨-, h2⟩
      · omega
      · exact h2
    have hadj : ∀ x y, G.Adj x y ↔ x ≠ y ∧ (x = c0 ∨ y = c0) := by
      intro x y
      constructor
      · intro h
        refine ⟨G.ne_of_adj h, ?_⟩
        by_cases hx : x = c0
        · exact Or.inl hx
        right
        obtain ⟨z, -, hz⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.1 (hleaf x hx)
        exact (hz y h).trans (hz c0 (huniv (Ne.symm hx)).symm).symm
      · rintro ⟨hne, rfl | rfl⟩
        · exact huniv hne
        · exact (huniv hne.symm).symm
    exact ⟨c0, ⟨⟨Equiv.refl _, fun {a b} => by simp [hadj]⟩⟩⟩
  · rintro ⟨c0, ⟨φ⟩⟩ u v _ hadj
    have hs : (SimpleGraph.starGraph c0).Adj (φ u) (φ v) := φ.map_adj_iff.2 hadj
    rw [SimpleGraph.starGraph_adj] at hs
    have hdu : G.degree u = (SimpleGraph.starGraph c0).degree (φ u) := (φ.degree_eq u).symm
    have hdv : G.degree v = (SimpleGraph.starGraph c0).degree (φ v) := (φ.degree_eq v).symm
    rcases hs with ⟨hne, hu | hv⟩
    · have hv : φ v ≠ c0 := fun h => hne (hu.trans h.symm)
      right
      rw [hdu, hdv, hu, SimpleGraph.degree_starGraph_center, Fintype.card_fin,
        SimpleGraph.degree_starGraph_of_ne_center hv]
      exact ⟨rfl, rfl⟩
    · have hu : φ u ≠ c0 := fun h => hne (h.trans hv.symm)
      left
      rw [hdu, hdv, hv, SimpleGraph.degree_starGraph_center, Fintype.card_fin,
        SimpleGraph.degree_starGraph_of_ne_center hu]
      exact ⟨rfl, rfl⟩

end WantedExt.Chemistry.ChemicalGraphTheory
