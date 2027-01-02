/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import MathlibExt.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.BitIndices

/-!
# Distinct sizes of maximal cliques

We refute the proposed asymptotic along a subsequence. In a join of complements of stars,
a maximal clique takes either a centre or all its leaves at each position. Choose the numbers
of leaves so that the differences encode binary digits. This alone misses the small sizes:
every position contributes at least one vertex. Two more vertices will select cliques involving
just one centre and part of a new row of vertices. The rows perturb the binary construction,
but the low digits can absorb the perturbation. In detail, for each `m ≥ 8` our graph has
`n ≥ 2^(2m)` vertices and realizes every size from `3` through `n - 2m - 3`. Thus along this
subsequence `g(n) ≥ n - log₂ n - 5`. We need no bound for the intervening orders.

Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`UM-30007094` (`EP-927`)), CC BY 4.0. Original source: T. F. Bloom, Erdős Problems,
Problem #927, https://www.erdosproblems.com/927 (not read; unverified). We keep the
Moon–Moser convention of inclusion-maximal cliques and the real logarithms in the statement.
For comparison: Formal Conjectures, `ErdosProblems/927.lean` (not read; unverified).
The proof here is independent.
-/

namespace MathlibExt.GraphTheory.MaximalCliqueSizeCountErdosProblem927Wanted

open Filter Finset Sum

/-- `g(n)`: the largest number of distinct sizes of maximal cliques of a graph on `n` vertices
(`SimpleGraph.maximalCliqueSizes`, MathlibExt). -/
@[expose] public noncomputable def maxCliqueSizeCount (n : ℕ) : ℕ :=
  Finset.univ.sup fun G : SimpleGraph (Fin n) => G.maximalCliqueSizes.ncard

/-- `log* x`: the number of times the natural logarithm must be iterated, starting from `x`, to
get a value below `1`. -/
@[expose] public noncomputable def iteratedLog (x : ℝ) : ℕ :=
  sInf {k : ℕ | Real.log^[k] x < 1}

/-- Erdős Problem 927: `g(n) = n - log₂ n - log* n + O(1)`. -/
@[expose] public def cliqueSizeCountAsymptotic : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
    |(maxCliqueSizeCount n : ℝ) - (n - Real.logb 2 n - iteratedLog n)| ≤ C

-- Work with compatibility including the diagonal. A set equal to its common neighbourhood
-- is a maximal clique after removing the loops, also after relabelling the vertices.
private def Full {V : Type} (r : V → V → Prop) (s : Finset V) : Prop :=
  ∀ x, x ∈ s ↔ ∀ y ∈ s, r x y

private lemma count_of_full {V : Type} [Fintype V] (r : V → V → Prop) (a b : ℕ)
    (h : ∀ k ∈ Icc a b, ∃ s : Finset V, Full r s ∧ s.card = k) :
    b + 1 - a ≤ maxCliqueSizeCount (Fintype.card V) := by
  let e := Fintype.equivFin V
  let G : SimpleGraph (Fin (Fintype.card V)) :=
    { Adj := fun x y => x ≠ y ∧ r (e.symm x) (e.symm y) ∧ r (e.symm y) (e.symm x)
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hs : ↑(Icc a b) ⊆ G.maximalCliqueSizes := by
    intro k hk
    obtain ⟨s, hs, rfl⟩ := h k hk
    refine ⟨s.map e.toEmbedding, ⟨?_, ?_⟩, card_map _⟩
    · intro x hx y hy hxy
      rw [mem_coe, mem_map_equiv] at hx hy
      exact ⟨hxy, (hs _).mp hx _ hy, (hs _).mp hy _ hx⟩
    · intro t ht hst x hx
      refine mem_map_equiv.mpr ((hs _).mpr fun y hy => ?_)
      obtain rfl | hne := eq_or_ne x (e y)
      · simpa using (hs y).mp hy y hy
      · simpa using (ht hx (hst (mem_map.mpr ⟨y, hy, rfl⟩)) hne).2.1
  have hf : G.maximalCliqueSizes.Finite :=
    (Set.finite_range (Finset.card : Finset (Fin (Fintype.card V)) → ℕ)).subset
      fun _ ⟨s, _, he⟩ => ⟨s, he⟩
  rw [← Nat.card_Icc, ← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard hs hf).trans (le_sup (f := fun H : SimpleGraph _ =>
    H.maximalCliqueSizes.ncard) (mem_univ G))

-- Join two compatibility relations using the indicated cross edges.
private def link {V W : Type} (r : V → V → Prop) (s : W → W → Prop) (c : V → W → Prop) :
    V ⊕ W → V ⊕ W → Prop
  | inl x, inl y => r x y
  | inr x, inr y => s x y
  | inl x, inr y | inr y, inl x => c x y

private abbrev Block (m d : ℕ) := Fin m ⊕ (i : Fin m) × Fin (d * 2 ^ i.val + 1)

private def compatible (m d : ℕ) : Block m d → Block m d → Prop :=
  link (fun _ _ => True) (fun _ _ => True) fun i p => i ≠ p.1

private def pick {m : ℕ} (d : ℕ) (s : Finset (Fin m)) : Finset (Block m d) :=
  sᶜ.disjSum (s.sigma fun _ => univ)

private lemma full_pick {m : ℕ} (d : ℕ) (s : Finset (Fin m)) :
    Full (compatible m d) (pick d s) := by
  rintro (i | p) <;> simp [pick, compatible, link, Sum.forall, Sigma.forall]
  grind

private lemma card_pick {m : ℕ} (d : ℕ) (s : Finset (Fin m)) :
    (pick d s).card = m + d * ∑ i ∈ s, 2 ^ i.val := by
  have h : s.card ≤ m := by simpa using s.card_le_univ
  simp only [pick, card_disjSum, card_compl, Fintype.card_fin, card_sigma, card_univ,
    sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← mul_sum]
  omega

private lemma all_digits (m : ℕ) : ∑ i : Fin m, 2 ^ i.val = 2 ^ m - 1 := by
  simp [Fin.sum_univ_eq_sum_range (2 ^ ·), Nat.geomSum_eq]

private lemma card_block (m d : ℕ) :
    Fintype.card (Block m d) = 2 * m + d * (2 ^ m - 1) := by
  simp only [Block, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma,
    sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one, ← mul_sum, all_digits]
  omega

private lemma digits {m k : ℕ} (hk : k < 2 ^ m) :
    ∃ s : Finset (Fin m), ∑ i ∈ s, 2 ^ i.val = k := by
  refine ⟨k.bitIndices.toFinset.attachFin fun i hi => (Nat.pow_lt_pow_iff_right one_lt_two).mp
    ((Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp hi)).trans_lt hk), ?_⟩
  exact (sum_map _ Fin.valEmbedding (2 ^ ·)).symm.trans
    (by simp [map_valEmbedding_attachFin, List.sum_toFinset _ Nat.bitIndices_nodup])

-- The high block encodes multiples of 2^m; the low block encodes 0 through 2^(m+1) - 1.
-- Each high centre owns a row of 2m extra vertices. All rows form one clique together
-- with the high leaves. A high centre sees its own row but none of the other rows.
private abbrev High (m : ℕ) := Block m (2 ^ m)
private abbrev Low (m : ℕ) := Block (m + 1) 1
private abbrev Rows (m : ℕ) := Fin m × Fin (2 * m)
private abbrev Vertex (m : ℕ) := (High m ⊕ Rows m) ⊕ (Low m ⊕ Bool)

private def sees {m : ℕ} : High m → Rows m → Prop
  | inl i, p => i = p.1
  | inr _, _ => True

private def leftSide (m : ℕ) : High m ⊕ Rows m → High m ⊕ Rows m → Prop :=
  link (compatible m (2 ^ m)) (fun _ _ => True) sees

-- A selector sees the high centres and an initial segment in each row, nothing else.
private def cutoff {m : ℕ} (i : Fin m) (b : Bool) : Fin (2 * m) :=
  ⟨i.val + (if b then m else 0), by split <;> omega⟩

private def cross {m : ℕ} : High m ⊕ Rows m → Low m ⊕ Bool → Prop
  | _, inl _ => True
  | inl (inl _), inr _ => True
  | inl (inr _), inr _ => False
  | inr p, inr b => p.2 ≤ cutoff p.1 b

private def relation (m : ℕ) : Vertex m → Vertex m → Prop :=
  link (leftSide m) (link (compatible (m + 1) 1) Eq (fun _ _ => False)) cross

private def extras {m : ℕ} (s : Finset (Fin m)) : Finset (Rows m) :=
  univ.filter fun p => ∀ i ∈ sᶜ, i = p.1

private lemma full_left {m : ℕ} (s : Finset (Fin m)) :
    Full (leftSide m) ((pick (2 ^ m) s).disjSum (extras s)) := by
  rintro ((i | q) | p) <;>
    simp [leftSide, compatible, link, pick, extras, sees, Sum.forall, Sigma.forall] <;> grind

private lemma full_large {m : ℕ} (s : Finset (Fin m)) (t : Finset (Fin (m + 1))) :
    Full (relation m) (((pick (2 ^ m) s).disjSum (extras s)).disjSum
      ((pick 1 t).disjSum ∅)) := by
  rintro (x | y | b)
  · simpa [relation, link, cross] using full_left s x
  · simpa only [relation, Sum.forall, inl_mem_disjSum, inr_mem_disjSum, link, cross,
      notMem_empty, false_implies, implies_true, and_true, true_and] using full_pick 1 t y
  · obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (pick 1 t).card by rw [card_pick]; omega)
    exact iff_of_false (by simp) fun h => h (inr (inl z)) (by simpa)

private lemma small {m : ℕ} (i : Fin m) (b : Bool) :
    ∃ s : Finset (Vertex m), Full (relation m) s ∧ s.card = (cutoff i b).val + 3 := by
  refine ⟨(({inl i} : Finset (High m)).disjSum ({i} ×ˢ Iic (cutoff i b))).disjSum
    (disjSum ∅ {b}), ?_, ?_⟩
  · rintro ((j | ⟨k, p⟩) | y | c)
    · cases j with
      | inl j =>
        suffices j = i ↔ ∀ a ≤ cutoff i b, j = i by
          simpa [relation, leftSide, compatible, link, cross, sees, Sum.forall]
        exact ⟨fun h _ _ => h, fun h => h _ le_rfl⟩
      | inr j =>
        cases b <;> simp [relation, leftSide, link, cross, Sum.forall]
    all_goals cases b <;> simp [relation, leftSide, link, cross, sees, Sum.forall] <;> grind
  · simp [Fin.card_Iic]; omega

private lemma row_bound {m : ℕ} (hm : 8 ≤ m) : m * (2 * m) ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ]
    nlinarith

-- With a high choice fixed, the low choice fills an interval of length 2^(m+1).
private lemma fill {m x : ℕ} (s : Finset (Fin m)) (hx : x < 2 ^ (m + 1)) :
    ∃ u : Finset (Vertex m), Full (relation m) u ∧
      u.card = 2 * m + 1 + (2 ^ m * (∑ i ∈ s, 2 ^ i.val) + (extras s).card + x) := by
  obtain ⟨t, ht⟩ := digits hx
  refine ⟨_, full_large s t, ?_⟩
  simp only [card_disjSum, card_empty, card_pick, ht, one_mul]
  omega

-- The starts of consecutive intervals differ by at most 2^m plus the size of the rows.
-- The first starts at zero: with all high centres present no row can contribute.
private lemma through {m a x : ℕ} (hm : 8 ≤ m) (ha : a < 2 ^ m) (s : Finset (Fin m))
    (hs : ∑ i ∈ s, 2 ^ i.val = a) (hx : x < 2 ^ m * a + (extras s).card + 2 ^ (m + 1)) :
    ∃ u : Finset (Vertex m), Full (relation m) u ∧ u.card = 2 * m + 1 + x := by
  induction a using Nat.strong_induction_on generalizing s with
  | ind a ih =>
    have hsize : (extras s).card ≤ 2 ^ m :=
      (card_le_univ _).trans (by simpa using row_bound hm)
    by_cases h : 2 ^ m * a + (extras s).card ≤ x
    · obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le h
      simpa only [hs] using fill s (show y < 2 ^ (m + 1) by omega)
    cases a with
    | zero =>
      have he : extras (∅ : Finset (Fin m)) = ∅ := filter_eq_empty_iff.mpr fun p _ h =>
        absurd ((h ⟨0, by omega⟩ (by simp)).trans (h ⟨1, by omega⟩ (by simp)).symm) (by simp)
      rw [mul_zero] at h
      simpa only [sum_empty, mul_zero, he, card_empty, zero_add] using
        fill (∅ : Finset (Fin m)) (show x < 2 ^ (m + 1) by rw [pow_succ]; omega)
    | succ a =>
      obtain ⟨t, ht⟩ := digits (show a < 2 ^ m by omega)
      apply ih a (by omega) (by omega) t ht
      rw [Nat.mul_succ] at h
      rw [pow_succ]
      omega

private lemma card_vertex (m : ℕ) : Fintype.card (Vertex m) =
    4 * m + 3 + 2 ^ m * (2 ^ m - 1) + m * (2 * m) + 2 ^ (m + 1) := by
  rw [Fintype.card_sum, Fintype.card_sum, card_block, Fintype.card_sum, card_block,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, one_mul]
  have : 0 < 2 ^ (m + 1) := by positivity
  omega

-- Every size from 3 up to the number of vertices other than centres and selectors occurs.
private lemma construction {m : ℕ} (hm : 8 ≤ m) :
    ∃ n : ℕ, 2 ^ (2 * m) ≤ n ∧ n ≤ maxCliqueSizeCount n + 2 * m + 5 := by
  refine ⟨Fintype.card (Vertex m), ?_, ?_⟩
  · rw [card_vertex, two_mul, pow_add, Nat.mul_sub_left_distrib, mul_one, pow_succ]
    omega
  · suffices h : Fintype.card (Vertex m) - (2 * m + 3) + 1 - 3 ≤
        maxCliqueSizeCount (Fintype.card (Vertex m)) by omega
    apply count_of_full (relation m)
    intro k hk
    obtain ⟨hk, hle⟩ := mem_Icc.mp hk
    by_cases hlo : k < 2 * m + 1
    · by_cases h : k - 3 < m
      · simpa [cutoff, Nat.sub_add_cancel hk] using small (m := m) ⟨k - 3, h⟩ false
      · have he : k - 3 - m + m + 3 = k := by omega
        simpa [cutoff, he] using small (m := m) ⟨k - 3 - m, by omega⟩ true
    obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hlo)
    apply through hm (Nat.sub_lt (by positivity : 0 < 2 ^ m) (by decide : 0 < 1))
      univ (all_digits m)
    have he : extras (univ : Finset (Fin m)) = univ := by simp [extras]
    rw [he, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [card_vertex] at hle
    omega

-- Iterating the natural logarithm eventually goes below one: until then it drops by at
-- least one per step. On the other hand, each fixed iterate tends to infinity.
private lemma eventually_lt_iteratedLog (k : ℕ) : ∀ᶠ n : ℕ in atTop, k < iteratedLog n := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ i ∈ range (k + 1), 1 ≤ Real.log^[i] n :=
    (eventually_all_finset _).mpr fun i _ => ((Real.tendsto_log_atTop.iterate i).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [h] with n hn
  refine le_csInf ?_ fun i hi => not_lt.mp fun hik => (hn i (mem_range.mpr hik)).not_gt hi
  by_contra! h
  have hge (k : ℕ) : 1 ≤ Real.log^[k] n := not_lt.mp (Set.eq_empty_iff_forall_notMem.mp h k)
  have hle (k : ℕ) : Real.log^[k] n ≤ (n : ℝ) - k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Nat.cast_succ]
      linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le (hge k))]
  linarith [hle n, hge n]

/-- **Resolution of Erdős Problem 927.** It is not the case that there is a real $C$ such that
for all sufficiently large $n$, $|g(n) - (n - \log_2 n - \log^* n)| \le C$, where $g(n)$ is the
largest number of distinct sizes of maximal cliques of a simple graph on $\{0, \dots, n-1\}$
(a maximal clique being a finite clique contained in no larger finite clique) and $\log^* x$ is
the least number of times the natural logarithm must be applied to $x$ to obtain a value below $1$.
Equivalently, for every real $C$ there are infinitely many $n$ with
$|g(n) - (n - \log_2 n - \log^* n)| > C$. That is, the proposition
[Erdős Problem 927 (number of sizes of maximal cliques)](clique-size-count-asymptotic.md) is false.

Source: T. F. Bloom, Erdős Problems, Problem #927, https://www.erdosproblems.com/927
(not read; unverified).

Source: J. H. Spencer, On cliques in graphs, Israel J. Math. (1971), 419–421
(not read; unverified). -/
public theorem cliqueSizeCountAsymptotic_refuted : ¬ cliqueSizeCountAsymptotic := by
  rintro ⟨C, h⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (C + 5)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.and (eventually_lt_iteratedLog k))
  let m := N + 8
  obtain ⟨n, hn, hg⟩ := construction (m := m) (by omega)
  have hn' : 2 * m < n := Nat.lt_two_pow_self.trans_le hn
  obtain ⟨hb, hl⟩ := hN n (by omega)
  have hlog : (2 : ℝ) * m ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (Nat.cast_pos.mpr (by omega))]
    exact_mod_cast hn
  have hg' : (n : ℝ) ≤ maxCliqueSizeCount n + (2 : ℝ) * m + 5 := by exact_mod_cast hg
  have hl' : (k : ℝ) < iteratedLog n := by exact_mod_cast hl
  linarith only [hk, hlog, hg', hl', (abs_le.mp hb).2]

end MathlibExt.GraphTheory.MaximalCliqueSizeCountErdosProblem927Wanted
