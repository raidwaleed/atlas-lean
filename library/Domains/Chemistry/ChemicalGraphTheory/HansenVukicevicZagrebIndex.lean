/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Chemistry.ChemicalGraphTheory.GraphInvariants
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Tactic.IntervalCases

/-!
# Hansen–Vukičević Zagreb index inequality for chemical graphs

For every chemical graph, a graph of maximum degree at most $4$, the first Zagreb index per
vertex is at most the second Zagreb index per edge, $M_1/n \le M_2/m$. Equality holds for
regular graphs and for semiregular bipartite graphs, and the inequality fails for some graphs
with a vertex of larger degree.
-/

@[expose] public section

open Domains.Chemistry.ChemicalGraphTheory

namespace WantedExt.Chemistry.ChemicalGraphTheory

open Finset

section Auxiliary

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- The sum of `F u v` over the ordered pairs `(u, v)` of adjacent vertices of `G`. -/
private def adjSum (F : Fin n → Fin n → ℝ) : ℝ :=
  ∑ u, ∑ v, if G.Adj u v then F u v else 0

private lemma adjSum_congr {F H : Fin n → Fin n → ℝ}
    (hFH : ∀ u v, G.Adj u v → F u v = H u v) : adjSum G F = adjSum G H := by
  unfold adjSum
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  split_ifs with h
  · exact hFH u v h
  · rfl

private lemma adjSum_add (F H : Fin n → Fin n → ℝ) :
    adjSum G (fun u v => F u v + H u v) = adjSum G F + adjSum G H := by
  unfold adjSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  split_ifs <;> simp

private lemma adjSum_swap (h : Fin n → ℝ) :
    adjSum G (fun _ v => h v) = adjSum G (fun u _ => h u) := by
  unfold adjSum
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [G.adj_comm v u]

private lemma adjSum_row (h : Fin n → ℝ) :
    adjSum G (fun u _ => h u) = ∑ u, (G.degree u : ℝ) * h u := by
  unfold adjSum
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← G.card_neighborFinset_eq_degree,
    G.neighborFinset_eq_filter]

private lemma adjSum_const (c : ℝ) :
    adjSum G (fun _ _ => c) = 2 * (G.edgeFinset.card : ℝ) * c := by
  have h := adjSum_row G (fun _ => c)
  rw [h, ← sum_mul, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]
  push_cast
  ring

private lemma adjSum_degree_add :
    adjSum G (fun u v => (G.degree u : ℝ) + G.degree v) = 2 * (zagrebFirstIndex G : ℝ) := by
  have h := adjSum_add G (fun u _ => (G.degree u : ℝ)) (fun _ v => (G.degree v : ℝ))
  rw [h, adjSum_swap, adjSum_row]
  simp only [zagrebFirstIndex]
  push_cast
  simp only [sq]
  ring

private lemma adjSum_degree_mul :
    adjSum G (fun u v => (G.degree u : ℝ) * G.degree v) = 2 * (zagrebSecondIndex G : ℝ) := by
  set X : Fin n → Fin n → ℝ := fun u v =>
    if u < v ∧ G.Adj u v then (G.degree u : ℝ) * G.degree v else 0 with hX
  have hsplit : ∀ u v : Fin n,
      (if G.Adj u v then (G.degree u : ℝ) * G.degree v else 0) = X u v + X v u := by
    intro u v
    by_cases h : G.Adj u v
    · rcases lt_or_gt_of_ne (G.ne_of_adj h) with hlt | hlt
      · simp [hX, h, hlt, lt_asymm hlt]
      · simp [hX, h, hlt, lt_asymm hlt, G.adj_symm h, mul_comm]
    · have h' : ¬ G.Adj v u := fun h' => h h'.symm
      simp [hX, h, h']
  have hM2 : (zagrebSecondIndex G : ℝ) = ∑ u, ∑ v, X u v := by
    simp only [hX, zagrebSecondIndex]
    push_cast
    rfl
  have hcomm : ∑ u, ∑ v, X v u = ∑ u, ∑ v, X u v := sum_comm
  unfold adjSum
  simp only [hsplit, sum_add_distrib, hcomm, hM2]
  ring

private lemma adjSum_inv_add :
    adjSum G (fun u v => 1 / (G.degree u : ℝ) + 1 / G.degree v) =
      2 * ∑ u, (G.degree u : ℝ) * (1 / G.degree u) := by
  have h := adjSum_add G (fun u _ => 1 / (G.degree u : ℝ)) (fun _ v => 1 / (G.degree v : ℝ))
  rw [h, adjSum_swap, adjSum_row]
  ring

private lemma sum_filter_adj (F : Fin n → Fin n → ℝ) :
    ∑ p ∈ univ.filter (fun p : Fin n × Fin n => G.Adj p.1 p.2), F p.1 p.2 = adjSum G F := by
  rw [sum_filter, Fintype.sum_prod_type]
  rfl

private lemma degree_pos_of_adj {u v : Fin n} (h : G.Adj u v) : 1 ≤ G.degree u :=
  (G.degree_pos_iff_exists_adj u).2 ⟨v, h⟩

end Auxiliary

/-- For degree pairs in a chemical graph, a strictly larger sum of reciprocal degrees
`1 / a + 1 / b < 1 / c + 1 / d`, cleared of denominators, forces `c * d ≤ a * b`. -/
private lemma chem_degree_pair_antivary (a b c d : ℕ) (ha : 1 ≤ a) (ha' : a ≤ 4) (hb : 1 ≤ b)
    (hb' : b ≤ 4) (hc : 1 ≤ c) (hc' : c ≤ 4) (hd : 1 ≤ d) (hd' : d ≤ 4)
    (h : (a + b) * (c * d) < (c + d) * (a * b)) : c * d ≤ a * b := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> omega


/-- **Hansen–Vukičević Zagreb index inequality for chemical graphs.** Let $G$ be a finite simple
graph on $n \ge 1$ vertices with $m \ge 1$ edges and vertex degrees $d_v$. If $G$ is a chemical
graph, that is $d_v \le 4$ for every vertex $v$, then

$$\frac{M_1(G)}{n} \le \frac{M_2(G)}{m},$$

as real numbers, where $M_1 = \sum_v d_v^2$ and $M_2 = \sum_{uv \in E(G)} d_u d_v$. The
statement allows isolated vertices and several connected components.

Source: B. Liu and Z. You, *A survey on comparing Zagreb indices*, MATCH Communications in
Mathematical and in Computer Chemistry 65 (2011) 581–593 (Theorem 2.1, p. 582), which states
the inequality for all chemical graphs, crediting P. Hansen and D. Vukičević (2007);
S. Stevanović, *On a relation between the Zagreb indices*, Croatica Chemica Acta 84(1) (2011)
17–19, https://doi.org/10.5562/cca1579 (p. 17), which states the inequality for connected
graphs and reports it proved for chemical graphs. The statement above, like Liu and You's, has
no connectivity hypothesis. -/
public theorem zagrebFirstIndex_div_le_zagrebSecondIndex_div_of_degree_le_four (n : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 1 ≤ n) (hm : 1 ≤ G.edgeFinset.card)
    (hchem : ∀ v : Fin n, G.degree v ≤ 4) :
    (zagrebFirstIndex G : ℝ) / n ≤ (zagrebSecondIndex G : ℝ) / G.edgeFinset.card := by
  set s := univ.filter (fun p : Fin n × Fin n => G.Adj p.1 p.2) with hs
  have hpos : ∀ p ∈ s, 1 ≤ G.degree p.1 ∧ 1 ≤ G.degree p.2 := by
    intro p hp
    simp only [hs, mem_filter, mem_univ, true_and] at hp
    exact ⟨degree_pos_of_adj G hp, degree_pos_of_adj G hp.symm⟩
  have hanti : AntivaryOn (fun p : Fin n × Fin n => (G.degree p.1 : ℝ) * G.degree p.2)
      (fun p => 1 / (G.degree p.1 : ℝ) + 1 / G.degree p.2) (s : Set (Fin n × Fin n)) := by
    intro p hp q hq hlt
    obtain ⟨ha, hb⟩ := hpos p hp
    obtain ⟨hc, hd⟩ := hpos q hq
    have ha' : (0 : ℝ) < G.degree p.1 := by exact_mod_cast ha
    have hb' : (0 : ℝ) < G.degree p.2 := by exact_mod_cast hb
    have hc' : (0 : ℝ) < G.degree q.1 := by exact_mod_cast hc
    have hd' : (0 : ℝ) < G.degree q.2 := by exact_mod_cast hd
    simp only at hlt ⊢
    rw [div_add_div _ _ ha'.ne' hb'.ne', div_add_div _ _ hc'.ne' hd'.ne',
      div_lt_div_iff₀ (by positivity) (by positivity)] at hlt
    have key : (((G.degree p.1 + G.degree p.2) * (G.degree q.1 * G.degree q.2) : ℕ) : ℝ) <
        (((G.degree q.1 + G.degree q.2) * (G.degree p.1 * G.degree p.2) : ℕ) : ℝ) := by
      push_cast
      linarith
    have hnat := chem_degree_pair_antivary _ _ _ _ ha (hchem _) hb (hchem _) hc (hchem _) hd
      (hchem _) (by exact_mod_cast key)
    exact_mod_cast hnat
  have hcheb := hanti.card_mul_sum_le_sum_mul_sum
  have hfg : ∀ p ∈ s, (G.degree p.1 : ℝ) * G.degree p.2 *
      (1 / (G.degree p.1 : ℝ) + 1 / G.degree p.2) = (G.degree p.1 : ℝ) + G.degree p.2 := by
    intro p hp
    obtain ⟨ha, hb⟩ := hpos p hp
    have ha' : (G.degree p.1 : ℝ) ≠ 0 := by exact_mod_cast (show G.degree p.1 ≠ 0 by omega)
    have hb' : (G.degree p.2 : ℝ) ≠ 0 := by exact_mod_cast (show G.degree p.2 ≠ 0 by omega)
    field_simp
    ring
  rw [sum_congr rfl hfg] at hcheb
  have hcard : (s.card : ℝ) = 2 * G.edgeFinset.card := by
    rw [cast_card]
    exact (sum_filter_adj G fun _ _ => 1).trans ((adjSum_const G 1).trans (mul_one _))
  have hM1 : ∑ p ∈ s, ((G.degree p.1 : ℝ) + G.degree p.2) = 2 * (zagrebFirstIndex G : ℝ) :=
    (sum_filter_adj G _).trans (adjSum_degree_add G)
  have hM2 : ∑ p ∈ s, (G.degree p.1 : ℝ) * G.degree p.2 = 2 * (zagrebSecondIndex G : ℝ) :=
    (sum_filter_adj G _).trans (adjSum_degree_mul G)
  have hN : ∑ p ∈ s, (1 / (G.degree p.1 : ℝ) + 1 / G.degree p.2) =
      2 * ∑ u, (G.degree u : ℝ) * (1 / G.degree u) :=
    (sum_filter_adj G _).trans (adjSum_inv_add G)
  have hle : ∑ u, (G.degree u : ℝ) * (1 / G.degree u) ≤ n := by
    calc ∑ u, (G.degree u : ℝ) * (1 / G.degree u) ≤ ∑ _u : Fin n, (1 : ℝ) := by
          refine sum_le_sum fun u _ => ?_
          by_cases h : (G.degree u : ℝ) = 0
          · simp [h]
          · rw [mul_one_div_cancel h]
      _ = n := by simp
  rw [hcard, hM1, hM2, hN] at hcheb
  have hM2nn : (0 : ℝ) ≤ zagrebSecondIndex G := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hle hM2nn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hmpos : (0 : ℝ) < G.edgeFinset.card := by exact_mod_cast hm
  rw [div_le_div_iff₀ hnpos hmpos]
  nlinarith

/-- **Equality for regular graphs.** If a finite simple graph $G$ on $n \ge 1$ vertices with
$m \ge 1$ edges is $d$-regular, then $M_1(G)/n = M_2(G)/m$. The statement has no bound on $d$.

Source: B. Liu and Z. You, *A survey on comparing Zagreb indices*, MATCH Communications in
Mathematical and in Computer Chemistry 65 (2011) 581–593 (Theorem 2.1, p. 582), which states
equality for chemical graphs in which every edge joins vertices with the same pair of degrees,
crediting P. Hansen and D. Vukičević (2007). The source does not prove the case $d > 4$. -/
public theorem zagrebFirstIndex_div_eq_zagrebSecondIndex_div_of_isRegularOfDegree (n : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) (hn : 1 ≤ n)
    (hm : 1 ≤ G.edgeFinset.card) (hreg : G.IsRegularOfDegree d) :
    (zagrebFirstIndex G : ℝ) / n = (zagrebSecondIndex G : ℝ) / G.edgeFinset.card := by
  have hdeg : ∀ v, G.degree v = d := hreg.degree_eq
  have hM2 : 2 * (zagrebSecondIndex G : ℝ) = 2 * (G.edgeFinset.card : ℝ) * ((d : ℝ) * d) := by
    rw [← adjSum_degree_mul, ← adjSum_const]
    exact adjSum_congr G fun u v _ => by rw [hdeg u, hdeg v]
  have hM1 : (zagrebFirstIndex G : ℝ) = n * ((d : ℝ) * d) := by
    simp [zagrebFirstIndex, hdeg, sq]
  have hnpos : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hmpos : (G.edgeFinset.card : ℝ) ≠ 0 := by
    exact_mod_cast (show G.edgeFinset.card ≠ 0 by omega)
  rw [div_eq_div_iff hnpos hmpos, hM1]
  have hM2' : (zagrebSecondIndex G : ℝ) = (G.edgeFinset.card : ℝ) * ((d : ℝ) * d) := by
    linarith
  rw [hM2']
  ring

/-- **Equality for semiregular bipartite graphs.** Let $G$ be a finite simple graph on $n \ge 1$
vertices with $m \ge 1$ edges whose vertices split into a set $A$ of vertices of degree $a$ and
its complement, of vertices of degree $b$, such that every edge joins a vertex of $A$ to a
vertex outside $A$. Then $M_1(G)/n = M_2(G)/m$. The statement has no bound on $a$ or $b$.

Source: B. Liu and Z. You, *A survey on comparing Zagreb indices*, MATCH Communications in
Mathematical and in Computer Chemistry 65 (2011) 581–593 (Theorem 2.1, p. 582), which states
equality for chemical graphs in which every edge joins vertices with the same pair of degrees,
crediting P. Hansen and D. Vukičević (2007). The source does not prove the case of degrees above
$4$. -/
public theorem zagrebFirstIndex_div_eq_zagrebSecondIndex_div_of_semiregular_bipartite
    (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a b : ℕ) (A : Set (Fin n))
    (hn : 1 ≤ n) (hm : 1 ≤ G.edgeFinset.card) (hA : ∀ v ∈ A, G.degree v = a)
    (hB : ∀ v ∉ A, G.degree v = b) (hbip : ∀ u v : Fin n, G.Adj u v → (u ∈ A ↔ v ∉ A)) :
    (zagrebFirstIndex G : ℝ) / n = (zagrebSecondIndex G : ℝ) / G.edgeFinset.card := by
  have hpair : ∀ u v, G.Adj u v →
      (G.degree u = a ∧ G.degree v = b) ∨ (G.degree u = b ∧ G.degree v = a) := by
    intro u v h
    by_cases hu : u ∈ A
    · exact Or.inl ⟨hA u hu, hB v ((hbip u v h).1 hu)⟩
    · have hv : v ∈ A := by
        by_contra hv
        exact hu ((hbip u v h).2 hv)
      exact Or.inr ⟨hB u hu, hA v hv⟩
  obtain ⟨e, he⟩ := card_pos.mp hm
  induction e using Sym2.ind with
  | h u v =>
  have huv : G.Adj u v := by simpa using he
  have hab : 1 ≤ a ∧ 1 ≤ b := by
    have h1 := degree_pos_of_adj G huv
    have h2 := degree_pos_of_adj G huv.symm
    rcases hpair u v huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> omega
  have ha : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hb : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hall : ∀ w, (G.degree w : ℝ) ≠ 0 := by
    intro w
    by_cases hw : w ∈ A
    · rw [hA w hw]; exact ha
    · rw [hB w hw]; exact hb
  set m : ℝ := (G.edgeFinset.card : ℝ) with hmdef
  have hM1 : 2 * (zagrebFirstIndex G : ℝ) = 2 * m * ((a : ℝ) + b) := by
    rw [← adjSum_degree_add, ← adjSum_const]
    refine adjSum_congr G fun x y hxy => ?_
    rcases hpair x y hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
    ring
  have hM2 : 2 * (zagrebSecondIndex G : ℝ) = 2 * m * ((a : ℝ) * b) := by
    rw [← adjSum_degree_mul, ← adjSum_const]
    refine adjSum_congr G fun x y hxy => ?_
    rcases hpair x y hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
    ring
  have hN : 2 * (n : ℝ) = 2 * m * (1 / (a : ℝ) + 1 / b) := by
    have hsum : ∑ w, (G.degree w : ℝ) * (1 / G.degree w) = n := by
      rw [sum_congr rfl fun w _ => mul_one_div_cancel (hall w)]
      simp
    rw [← hsum, ← adjSum_inv_add, ← adjSum_const]
    refine adjSum_congr G fun x y hxy => ?_
    rcases hpair x y hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
    ring
  have hnpos : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hmpos : m ≠ 0 := by
    rw [hmdef]; exact_mod_cast (show G.edgeFinset.card ≠ 0 by omega)
  rw [div_eq_div_iff hnpos hmpos]
  have hM1' : (zagrebFirstIndex G : ℝ) = m * ((a : ℝ) + b) := by linarith
  have hM2' : (zagrebSecondIndex G : ℝ) = m * ((a : ℝ) * b) := by linarith
  have hN' : (n : ℝ) = m * (1 / (a : ℝ) + 1 / b) := by linarith
  rw [hM1', hM2', hN']
  field_simp
  ring

/-- **The inequality is not valid for all graphs.** For the disjoint union $K_{1,5} \cup K_3$
of the star $K_{1,5}$ and the triangle $K_3$, with $n = 9$ vertices, $m = 8$ edges and a vertex
of degree $5$, one has $M_1 = 42$ and $M_2 = 37$, so that

$$\frac{M_2}{m} = \frac{37}{8} < \frac{14}{3} = \frac{M_1}{n}.$$

Source: S. Stevanović, *On a relation between the Zagreb indices*, Croatica Chemica Acta 84(1)
(2011) 17–19, https://doi.org/10.5562/cca1579 (p. 18), which gives $K_{1,5} \cup K_3$ as the
smallest counterexample, found by P. Hansen and D. Vukičević; B. Liu and Z. You, *A survey on
comparing Zagreb indices*, MATCH Communications in Mathematical and in Computer Chemistry 65
(2011) 581–593 (p. 583). The values of $M_1$, $M_2$ and $m$ are computed here. -/
public theorem zagrebSecondIndex_div_lt_zagrebFirstIndex_div_starK15UnionTriangleGraph :
    zagrebFirstIndex starK15UnionTriangleGraph = 42 ∧
      zagrebSecondIndex starK15UnionTriangleGraph = 37 ∧
      starK15UnionTriangleGraph.edgeFinset.card = 8 ∧
      (∃ v : Fin 9, 4 < starK15UnionTriangleGraph.degree v) ∧
      (zagrebSecondIndex starK15UnionTriangleGraph : ℝ) /
          starK15UnionTriangleGraph.edgeFinset.card <
        (zagrebFirstIndex starK15UnionTriangleGraph : ℝ) / 9 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ⟨0, by decide +kernel⟩, ?_⟩
  have h1 : zagrebFirstIndex starK15UnionTriangleGraph = 42 := by decide +kernel
  have h2 : zagrebSecondIndex starK15UnionTriangleGraph = 37 := by decide +kernel
  have h3 : starK15UnionTriangleGraph.edgeFinset.card = 8 := by decide +kernel
  rw [h1, h2, h3]
  norm_num

end WantedExt.Chemistry.ChemicalGraphTheory
