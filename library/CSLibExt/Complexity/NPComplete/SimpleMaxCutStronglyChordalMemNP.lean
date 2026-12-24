/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutStronglyChordalDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsMemNP
import CSLibExt.Complexity.NPComplete.GeodeticSetMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import Mathlib.Combinatorics.Colex
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Nat.Periodic
import Mathlib.Tactic.Linarith

/-!
# SIMPLE MAX CUT for strongly chordal graphs is in NP

A certificate consists of `K` distinct edges of the graph, the vertices on one side of a cut that
all these edges cross, and two ranks for each endpoint of an edge. The ranks certify that the
graph is strongly chordal, by the following characterization, which is proved here from the
definition.

Let a vertex *meet* itself and its neighbours. A finite graph is strongly chordal if and only if
its vertices have row ranks `σ` and column ranks `τ` such that `q` meets `s` whenever
`σ p ≤ σ q`, `τ r ≤ τ s`, `p` meets both `r` and `s`, and `q` meets `r`.

* `strong_of_ranked`: such ranks suffice. In a cycle, let `p` have the least row rank, and let `r`
  and `s` be its neighbours on the cycle, in the order of their column ranks. Every vertex of the
  cycle that meets `r` also meets `s`. In a cycle of length at least four this gives a chord, and
  in an even cycle of length at least six an odd chord.
* `exists_ranking`: every finite strongly chordal graph has such ranks. By `exists_sorted` there
  are orders of the rows and of the columns for which each of them is sorted lexicographically with
  respect to the other. If they violate the condition, then `exists_zigzag` gives a sequence that
  closes up to a `Hole`: a cyclic sequence of even length `n ≥ 6` whose terms at odd cyclic
  separations below `n` meet if and only if they are consecutive. By `no_hole`, a strongly chordal
  graph has none.

An isolated vertex meets only itself and needs no ranks. So the certificate has polynomial length,
although the number of vertices is written in binary.

## References

* D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 6 (1985),
  434-451, doi:10.1016/0196-6774(85)90012-4, Table 1 (SIMPLE MAX CUT for strongly chordal graphs,
  open there).
* C. M. H. de Figueiredo, A. A. de Melo, D. Sasaki and A. Silva, "Revising Johnson's table for the
  21st century", Discrete Applied Mathematics 323 (2022), 184-200, doi:10.1016/j.dam.2021.05.021,
  Table 1 (entry N [108]: R. Sucupira, L. Faria and S. Klein, SBPO 2013).
* R. Adhikary, K. Bose, S. Mukherjee and B. Roy, "Complexity of maximum cut on interval graphs",
  Discrete & Computational Geometry 70 (2023), 307-322, doi:10.1007/s00454-022-00472-y, Theorem 1.
* M. Farber, "Characterizations of strongly chordal graphs", Discrete Mathematics 43 (1983),
  173-189, doi:10.1016/0012-365X(83)90154-1.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutStronglyChordal

open StronglyChordalSplitHamiltonianPath (IsStronglyChordal)

/-! ### Rankings of a strongly chordal graph -/

section Rankings

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- `y` lies in the closed neighbourhood of `x`. -/
private def Meets (G : SimpleGraph V) (x y : V) : Prop := x = y ∨ G.Adj x y

private theorem Meets.symm {x y : V} (h : Meets G x y) : Meets G y x := h.imp Eq.symm Adj.symm

private theorem cycleGraph_adj_of_lt {n : ℕ} {i j : Fin n} (h : i.val < j.val) :
    (cycleGraph n).Adj i j ↔ j.val = i.val + 1 ∨ i.val = 0 ∧ j.val + 1 = n := by
  rw [cycleGraph_adj', Fin.sub_val_of_le h.le, Fin.coe_sub_iff_lt.mpr h]
  omega

/-- In a chordal graph, two vertices that meet `a` meet each other if a sequence with consecutive
terms meeting joins them and its other terms do not meet `a`. -/
private theorem meets_of_detour (hG : ∀ k, 4 ≤ k → ¬(cycleGraph k).IsIndContained G) {a : V}
    {f : ℕ → V} {m : ℕ} (h₀ : Meets G a (f 0)) (h₁ : Meets G a (f m))
    (hs : ∀ i < m, Meets G (f i) (f (i + 1))) (ha : ∀ i, 0 < i → i < m → ¬Meets G a (f i)) :
    Meets G (f 0) (f m) := by
  by_contra hne
  let S : Set V := {v | v = f 0 ∨ v = f m ∨ ¬Meets G a v}
  have hS (i) (hi : i ≤ m) : f i ∈ S := by
    rcases Nat.eq_zero_or_pos i with rfl | hi₀
    · exact .inl rfl
    rcases hi.eq_or_lt with rfl | hi₁
    · exact .inr (.inl rfl)
    · exact .inr (.inr (ha i hi₀ hi₁))
  have hr (i) (hi : i ≤ m) : (G.induce S).Reachable ⟨f 0, hS 0 (Nat.zero_le _)⟩ ⟨f i, hS i hi⟩ := by
    induction i with
    | zero => exact .rfl
    | succ i ih =>
      refine (ih (by omega)).trans ?_
      rcases hs i hi with he | he
      · rw [show (⟨f i, hS i (by omega)⟩ : S) = ⟨f (i + 1), hS _ hi⟩ from Subtype.ext he]
      · exact Adj.reachable he
  obtain ⟨p, hp⟩ := (hr m le_rfl).exists_walk_length_eq_dist
  have hpath := p.isPath_of_length_eq_dist hp
  let c (i : ℕ) : V := p.getVert i
  have c₀ : c 0 = f 0 := by simp [c]
  have c₁ : c p.length = f m := by simp [c]
  have inj {i j} (hi : i ≤ p.length) (hj : j ≤ p.length) (h : c i = c j) : i = j :=
    hpath.getVert_injOn hi hj (Subtype.ext h)
  have adj {i j} (hij : i < j) (hj : j ≤ p.length) : G.Adj (c i) (c j) ↔ j = i + 1 := by
    refine ⟨fun h => ?_, fun h => h ▸ p.adj_getVert_succ (by omega)⟩
    have h' : (G.induce S).Adj (p.getVert i) (p.getVert j) := h
    have := (G.induce S).dist_le (((p.take i).append h'.toWalk).append (p.drop j))
    simp only [Walk.length_append, Walk.take_length, Walk.drop_length, Adj.length_toWalk] at this
    omega
  have ne_a (i) : c i ≠ a := by
    intro h
    rcases (p.getVert i).2 with h' | h' | h'
    · exact hne (by rwa [← h', show (p.getVert i : V) = a from h])
    · exact hne (by rw [← h', show (p.getVert i : V) = a from h]; exact h₀.symm)
    · exact h' (.inl h.symm)
  have adj_a {i} (hi : i ≤ p.length) : G.Adj a (c i) ↔ i = 0 ∨ i = p.length := by
    constructor
    · intro h
      rcases (p.getVert i).2 with h' | h' | h'
      · exact .inl (inj hi (Nat.zero_le _) (h'.trans c₀.symm))
      · exact .inr (inj hi le_rfl (h'.trans c₁.symm))
      · exact (h' (.inr h)).elim
    · rintro (rfl | rfl)
      · exact (c₀ ▸ h₀).resolve_left (ne_a _).symm
      · exact (c₁ ▸ h₁).resolve_left (ne_a _).symm
  have hl : 2 ≤ p.length := by
    by_contra! h
    rcases (show p.length = 0 ∨ p.length = 1 by omega) with h | h
    · exact hne (.inl (by rw [← c₀, ← c₁, h]))
    · exact hne (.inr (by rw [← c₀, ← c₁, h]; exact (adj (by omega) h.ge).mpr rfl))
  let e (i : Fin (p.length + 2)) : V := if i.val = 0 then a else c (i.val - 1)
  have pair (i j : Fin (p.length + 2)) (h : i.val < j.val) :
      e i ≠ e j ∧ (G.Adj (e i) (e j) ↔ (cycleGraph (p.length + 2)).Adj i j) := by
    rw [cycleGraph_adj_of_lt h]
    simp only [e, show j.val ≠ 0 by omega, ite_false]
    split_ifs with hi
    · exact ⟨(ne_a _).symm, (adj_a (by omega)).trans (by omega)⟩
    · exact ⟨fun he => by have := inj (by omega) (by omega) he; omega,
        (adj (by omega) (by omega)).trans (by omega)⟩
  refine hG (p.length + 2) (by omega) ⟨⟨⟨e, fun i j he => ?_⟩, fun {i j} => ?_⟩⟩
  · rcases lt_trichotomy i.val j.val with h | h | h
    · exact ((pair i j h).1 he).elim
    · exact Fin.ext h
    · exact ((pair j i h).1 he.symm).elim
  · rcases lt_trichotomy i.val j.val with h | h | h
    · exact (pair i j h).2
    · simp [Fin.ext h]
    · rw [G.adj_comm, (cycleGraph _).adj_comm]
      exact (pair j i h).2

/-- A sequence of period `n` whose terms at an odd distance less than `n` meet exactly when they are
cyclically consecutive. -/
private def Hole (G : SimpleGraph V) (n : ℕ) (x : ℕ → V) : Prop :=
  (∀ i, x (i + n) = x i) ∧
    ∀ i d, d % 2 = 1 → d < n → (Meets G (x i) (x (i + d)) ↔ d = 1 ∨ d + 1 = n)

private theorem no_hole (hG : IsStronglyChordal G) {n : ℕ} (hn : 6 ≤ n) (hp : n % 2 = 0)
    {x : ℕ → V} (h : Hole G n x) : False := by
  obtain ⟨hx, h⟩ := h
  have next (i) : Meets G (x i) (x (i + 1)) := (h i 1 rfl (by omega)).mpr (.inl rfl)
  have step (i) : x i ≠ x (i + 1) := by
    intro he
    have hm := meets_of_detour hG.1 (a := x i) (f := fun t => x (i + 2 + t)) (m := n - 3)
      (he ▸ next (i + 1)) ?_ (fun t _ => next _) fun t ht ht' => ?_
    · have := (h (i + 2) (n - 3) (by omega) (by omega)).mp hm
      omega
    · rw [show i + 2 + (n - 3) = i + (n - 1) by omega]
      exact (h _ _ (by omega) (by omega)).mpr (by omega)
    · by_cases ht₂ : t % 2 = 0
      · rw [he, show i + 2 + t = i + 1 + (t + 1) by omega, h _ _ (by omega) (by omega)]
        omega
      · rw [show i + 2 + t = i + (t + 2) by omega, h _ _ (by omega) (by omega)]
        omega
  have inj (i d) (hd : 0 < d) (hd' : d < n) : x i ≠ x (i + d) := by
    intro he
    rcases Nat.mod_two_eq_zero_or_one d with hd₂ | hd₂
    · have h₁ := next (i + d)
      rw [← he, add_assoc, h _ _ (by omega) (by omega)] at h₁
      have h₂ := (he ▸ next i).symm
      rw [show i + d = i + 1 + (d - 1) by omega, h _ _ (by omega) (by omega)] at h₂
      omega
    · rcases (h i d hd₂ hd').mp (.inl he) with rfl | hd₁
      · exact step i he
      · exact step (i + d) (by rw [add_assoc, hd₁, hx, he])
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 3 := ⟨n - 3, by omega⟩
  have adj (i j : Fin (l + 3)) (hij : i.val < j.val) (ha : (cycleGraph (l + 3)).Adj i j) :
      G.Adj (x i) (x j) := by
    rw [cycleGraph_adj_of_lt hij] at ha
    have hj : (j : ℕ) = i + (j - i) := by omega
    rw [hj]
    exact ((h i (j - i) (by omega) (by omega)).mpr (by omega)).resolve_left
      (inj _ _ (by omega) (by omega))
  let e : cycleGraph (l + 3) →g G := ⟨fun i => x i, fun {i j} ha => by
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · exact adj i j hij ha
    · exact (ha.ne (Fin.ext hij)).elim
    · exact (adj j i hij ha.symm).symm⟩
  have he : Function.Injective e := fun i j hij => by
    have aux (i j : Fin (l + 3)) (hlt : i.val < j.val) : x i ≠ x j := by
      have := inj i (j - i) (by omega) (by omega)
      rwa [Nat.add_sub_cancel' hlt.le] at this
    rcases lt_trichotomy i.val j.val with hlt | hlt | hlt
    · exact (aux i j hlt hij).elim
    · exact Fin.ext hlt
    · exact (aux j i hlt hij.symm).elim
  obtain ⟨i, j, hij, hj, hodd, h₃, h₃', ha⟩ := hG.2 _ _ (cycleGraph.isCycle_cycle.map he)
    (by simpa [Nat.even_iff] using hp) (by simpa using hn)
  simp only [Walk.length_map, cycleGraph.length_cycle, Nat.odd_iff] at hj hodd h₃'
  have vert (k) (hk : k < l + 3) : ((cycleGraph.cycle l).map e).getVert k = x (l + 3 - k) := by
    rw [Walk.getVert_map, cycleGraph.getVert_cycle hk.le]
    change x ((l + 3 - k) % (l + 3)) = _
    rcases Nat.eq_zero_or_pos k with rfl | hk₀
    · simpa using (hx 0).symm
    · rw [Nat.mod_eq_of_lt (by omega)]
  rw [vert _ (by omega), vert _ hj, G.adj_comm, show l + 3 - i = l + 3 - j + (j - i) by omega] at ha
  have := (h _ _ hodd (by omega)).mp (.inr ha)
  omega

/-- `σ` lists the rows of `N` in increasing lexicographic order, where the last column in the order
`τ` counts most: at the last column where two rows differ, the later row has the entry. -/
private def Sorted {m n : ℕ} (N : V → V → Prop) (σ : V ≃ Fin m) (τ : V ≃ Fin n) : Prop :=
  ∀ ⦃x y c⦄, σ x < σ y → N x c → ¬N y c →
    ∃ e, τ c < τ e ∧ N y e ∧ ¬N x e ∧ ∀ d, τ e < τ d → (N x d ↔ N y d)

open Classical Finset in
/-- A symmetric relation on a finite set has orders of its rows and columns that are sorted with
respect to each other: take two orders for which the sum of `2 ^ (σ x + τ y)` over all `x`, `y` with
`N x y` is largest. -/
private theorem exists_sorted [Fintype V] (N : V → V → Prop) (hN : ∀ x y, N x y → N y x) :
    ∃ σ τ : V ≃ Fin (Fintype.card V), Sorted N σ τ ∧ Sorted N τ σ := by
  let row (τ : V ≃ Fin (Fintype.card V)) (x : V) : Finset ℕ :=
    (univ.filter (N x)).map (τ.toEmbedding.trans Fin.valEmbedding)
  let S (σ τ : V ≃ Fin (Fintype.card V)) : ℕ := ∑ x, 2 ^ (σ x : ℕ) * ∑ i ∈ row τ x, 2 ^ i
  have mem {τ x c} : (τ c : ℕ) ∈ row τ x ↔ N x c := by simp [row, Fin.val_inj]
  have symm (σ τ) : S σ τ = S τ σ := by
    simp only [S, row, sum_map, sum_filter, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [show N x y ↔ N y x from ⟨hN _ _, hN _ _⟩]
    split_ifs <;> simp [mul_comm]
  have key (σ τ) (h : ∀ σ', S σ' τ ≤ S σ τ) : Sorted N σ τ := by
    intro x y c hxy hx hy
    have hne : y ∈ univ.erase x :=
      mem_erase.mpr ⟨fun he => lt_irrefl _ (he ▸ hxy), mem_univ y⟩
    have hle : ∑ i ∈ row τ x, 2 ^ i ≤ ∑ i ∈ row τ y, 2 ^ i := by
      by_contra! hlt
      apply (h ((Equiv.swap x y).trans σ)).not_gt
      simp only [S, ← add_sum_erase univ _ (mem_univ x), ← add_sum_erase _ _ hne, ← add_assoc]
      refine add_lt_add_of_lt_of_le ?_ (sum_le_sum fun u hu => ?_)
      · have := mul_add_mul_lt_mul_add_mul (pow_lt_pow_right₀ one_lt_two hxy) hlt
        simp
        linarith
      · simp only [mem_erase, mem_univ, and_true] at hu
        simp [Equiv.swap_apply_of_ne_of_ne hu.2 hu.1]
    rw [geomSum_le_geomSum_iff_toColex_le_toColex le_rfl] at hle
    have hne' : row τ x ≠ row τ y := fun he => hy (mem.mp (he ▸ mem.mpr hx))
    obtain ⟨w, hw, hd⟩ := Colex.lt_iff_exists_filter_lt.mp (hle.lt_of_ne (by simpa using hne'))
    obtain ⟨e, he, rfl⟩ := mem_map.mp (mem_sdiff.mp hw).1
    have agree (d) (hed : τ e < τ d) : N x d ↔ N y d := by
      have := Finset.ext_iff.mp hd (τ d)
      simpa [mem, hed] using this
    have hxe : ¬N x e := fun hh => (mem_sdiff.mp hw).2 (mem.mpr hh)
    have hye : N y e := by simpa using he
    refine ⟨e, ?_, hye, hxe, agree⟩
    by_contra! hle'
    rcases hle'.eq_or_lt with heq | hlt
    · exact hy (τ.injective heq ▸ hye)
    · exact hy ((agree c hlt).mp hx)
  have : Nonempty (V ≃ Fin (Fintype.card V)) := ⟨Fintype.equivFin V⟩
  obtain ⟨⟨σ, τ⟩, h⟩ := Finite.exists_max fun p : (V ≃ Fin (Fintype.card V)) × (V ≃ Fin _) =>
    S p.1 p.2
  exact ⟨σ, τ, key σ τ fun σ' => h (σ', τ), key τ σ fun τ' => by
    rw [symm, symm τ]; exact h (σ, τ')⟩

/-- Let `N` be symmetric, let the orders `σ` and `τ` be sorted with respect to each other, and let
`σ p < σ q`, `τ r < τ s`, `N p s` and `N q r`. Follow the last differences between rows and between
columns from `p`, `q`, `r`, `s`. This gives a sequence from `q` to `s` which alternates between rows
and columns and in which a row and a column are related exactly when they are consecutive. Its rows
after `q` are not related to `r`, and `p` is not related to its columns before `s`. -/
private theorem exists_zigzag {m n : ℕ} {N : V → V → Prop} (hN : ∀ x y, N x y → N y x)
    {σ : V ≃ Fin m} {τ : V ≃ Fin n} (h₁ : Sorted N σ τ) (h₂ : Sorted N τ σ) (p q r s : V)
    (hpq : σ p < σ q) (hrs : τ r < τ s) (hps : N p s) (hqr : N q r) :
    ∃ (l : ℕ) (f : ℕ → V), l % 2 = 1 ∧ f 0 = q ∧ f l = s ∧
      (∀ i j, i ≤ l → j ≤ l → i % 2 = 0 → j % 2 = 1 →
        (N (f i) (f j) ↔ i + 1 = j ∨ j + 1 = i)) ∧
      (∀ j, j < l → j % 2 = 1 → τ s < τ (f j) ∧ ¬N p (f j)) ∧
      ∀ i, 0 < i → i ≤ l → i % 2 = 0 → σ q < σ (f i) ∧ ¬N (f i) r := by
  by_cases hqs : N q s
  · refine ⟨1, fun i => if i = 0 then q else s, rfl, rfl, rfl, fun i j _ _ _ _ => ?_,
      fun j _ _ => ?_, fun i _ _ _ => ?_⟩
    · obtain rfl : i = 0 := by omega
      obtain rfl : j = 1 := by omega
      simpa using hqs
    all_goals omega
  obtain ⟨t, hst, hqt, hpt, ht⟩ := h₁ hpq hps hqs
  obtain ⟨u, hqu, hsu, hru, hu⟩ := h₂ hrs (hN _ _ hqr) (mt (hN _ _) hqs)
  obtain ⟨l, g, hl, hg, hg', hz, hc, hr⟩ :=
    exists_zigzag hN h₁ h₂ q u s t hqu hst hqt (hN _ _ hsu)
  refine ⟨l + 2, fun i => if i = 0 then q else if i ≤ l + 1 then g (l + 1 - i) else s,
    by omega, rfl, by simp, fun i j hi hj hi' hj' => ?_, fun j hj hj' => ?_, fun i hi hi' he => ?_⟩
  · have hj₀ : j ≠ 0 := by omega
    by_cases hi₀ : i = 0
    · by_cases hj₁ : j ≤ l + 1
      · simp only [hi₀, hj₀, hj₁, ite_true, ite_false]
        by_cases hj₂ : j = 1
        · simp [hj₂, hg', hqt]
        · simp only [(hc (l + 1 - j) (by omega) (by omega)).2, false_iff]
          omega
      · simp only [hi₀, hj₀, hj₁, ite_true, ite_false, hqs, false_iff]
        omega
    · have hi₁ : i ≤ l + 1 := by omega
      by_cases hj₁ : j ≤ l + 1
      · simp only [hi₀, hi₁, hj₀, hj₁, ite_true, ite_false]
        rw [hz _ _ (by omega) (by omega) (by omega) (by omega)]
        omega
      · simp only [hi₀, hi₁, hj₀, hj₁, ite_true, ite_false]
        by_cases hi₂ : i = l + 1
        · simp only [hi₂, Nat.sub_self, hg, hN _ _ hsu, true_iff]
          omega
        · simp only [(hr (l + 1 - i) (by omega) (by omega) (by omega)).2, false_iff]
          omega
  · simp only [show j ≠ 0 by omega, show j ≤ l + 1 by omega, ite_true, ite_false]
    by_cases hj₁ : j = 1
    · simpa [hj₁, hg'] using ⟨hst, hpt⟩
    · obtain ⟨h, h'⟩ := hc (l + 1 - j) (by omega) (by omega)
      exact ⟨hst.trans h, fun hh => h' ((ht _ h).mp hh)⟩
  · simp only [show i ≠ 0 by omega, show i ≤ l + 1 by omega, ite_true, ite_false]
    by_cases hi₁ : i = l + 1
    · simpa [hi₁, hg] using ⟨hqu, fun h => hru (hN _ _ h)⟩
    · obtain ⟨h, h'⟩ := hr (l + 1 - i) (by omega) (by omega) (by omega)
      exact ⟨hqu.trans h, fun hh => h' (hN _ _ ((hu _ h).mp (hN _ _ hh)))⟩
termination_by m - σ q
decreasing_by omega

private theorem add_mod_cases {n d : ℕ} (i : ℕ) (hd : d < n) :
    (i + d) % n = i % n + d ∧ i % n + d < n ∨ (i + d) % n + n = i % n + d := by
  rw [← Nat.mod_add_mod]
  rcases lt_or_ge (i % n + d) n with h | h
  · exact .inl ⟨Nat.mod_eq_of_lt h, h⟩
  · have := Nat.mod_lt i (show 0 < n by omega)
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem exists_ranking [Fintype V] (hG : IsStronglyChordal G) :
    ∃ σ τ : V ≃ Fin (Fintype.card V), ∀ p q r s, σ p ≤ σ q → τ r ≤ τ s →
      Meets G p r → Meets G p s → Meets G q r → Meets G q s := by
  obtain ⟨σ, τ, h₁, h₂⟩ := exists_sorted (Meets G) fun _ _ => Meets.symm
  refine ⟨σ, τ, fun p q r s hpq hrs hpr hps hqr => ?_⟩
  rcases hpq.eq_or_lt with he | hpq
  · rwa [← σ.injective he]
  rcases hrs.eq_or_lt with he | hrs
  · rwa [← τ.injective he]
  by_contra hqs
  obtain ⟨l, f, hl, hf, hf', hz, hc, hr⟩ :=
    exists_zigzag (fun _ _ => Meets.symm) h₁ h₂ p q r s hpq hrs hps hqr
  have hl₁ : l ≠ 1 := by
    rintro rfl
    exact hqs (hf ▸ hf' ▸ (hz 0 1 (by omega) le_rfl rfl rfl).mpr (.inl rfl))
  let y (i : ℕ) : V := if i ≤ l then f i else if i = l + 1 then p else r
  have hy (i j : ℕ) (hi : i < l + 3) (hj : j < l + 3) (hi' : i % 2 = 0) (hj' : j % 2 = 1) :
      Meets G (y i) (y j) ↔ i + 1 = j ∨ j + 1 = i ∨ i = 0 ∧ j = l + 2 := by
    by_cases hi₁ : i ≤ l
    · by_cases hj₁ : j ≤ l
      · simp only [y, hi₁, hj₁, ite_true, hz i j hi₁ hj₁ hi' hj']
        omega
      · obtain rfl : j = l + 2 := by omega
        simp only [y, hi₁, ite_true, show ¬l + 2 ≤ l by omega, show l + 2 ≠ l + 1 by omega,
          ite_false]
        rcases Nat.eq_zero_or_pos i with rfl | hi₀
        · simp [hf, hqr]
        · simp only [(hr i hi₀ hi₁ hi').2, false_iff]
          omega
    · obtain rfl : i = l + 1 := by omega
      by_cases hj₁ : j ≤ l
      · simp only [y, hj₁, ite_true, show ¬l + 1 ≤ l by omega, ite_false]
        rcases hj₁.eq_or_lt with rfl | hj₂
        · simp [hf', hps]
        · simp only [(hc j hj₂ hj').2, false_iff]
          omega
      · obtain rfl : j = l + 2 := by omega
        simp [y, hpr]
  refine no_hole hG (n := l + 3) (x := fun i => y (i % (l + 3))) (by omega) (by omega)
    ⟨fun i => by simp, fun i d hd hd' => ?_⟩
  have hi := Nat.mod_lt i (show 0 < l + 3 by omega)
  have hj := Nat.mod_lt (i + d) (show 0 < l + 3 by omega)
  have hij := add_mod_cases i hd'
  rcases Nat.mod_two_eq_zero_or_one (i % (l + 3)) with hi₂ | hi₂
  · rw [hy _ _ hi hj hi₂ (by omega)]
    omega
  · rw [show Meets G (y (i % (l + 3))) (y ((i + d) % (l + 3))) ↔ _ from
      ⟨Meets.symm, Meets.symm⟩, hy _ _ hj hi (by omega) hi₂]
    omega

private theorem strong_of_ranked (σ τ : V → ℕ) (h : ∀ p q r s, σ p ≤ σ q → τ r ≤ τ s →
    Meets G p r → Meets G p s → Meets G q r → Meets G q s) : IsStronglyChordal G := by
  -- in a closed sequence with consecutive terms meeting, some two terms at distance two have
  -- closed neighbourhoods that are nested among the vertices of the sequence
  have nested {n : ℕ} {x : ℕ → V} (hn : 0 < n) (hx : Function.Periodic x n)
      (hs : ∀ i, Meets G (x i) (x (i + 1))) :
      ∃ i, (∀ j, Meets G (x j) (x i) → Meets G (x j) (x (i + 2))) ∨
        ∀ j, Meets G (x j) (x (i + 2)) → Meets G (x j) (x i) := by
    obtain ⟨k, -, hk⟩ := Finset.exists_min_image (Finset.range n) (fun i => σ (x i)) ⟨0, by simpa⟩
    have hk' (j) : σ (x (k + n - 1 + 1)) ≤ σ (x j) := by
      rw [show k + n - 1 + 1 = k + n by omega, hx, ← hx.map_mod_nat j]
      exact hk _ (Finset.mem_range.mpr (Nat.mod_lt _ hn))
    refine ⟨k + n - 1, ?_⟩
    have h₁ := (hs (k + n - 1)).symm
    have h₂ := hs (k + n - 1 + 1)
    rcases le_total (τ (x (k + n - 1))) (τ (x (k + n - 1 + 2))) with ht | ht
    · exact .inl fun j => h _ _ _ _ (hk' j) ht h₁ h₂
    · exact .inr fun j => h _ _ _ _ (hk' j) ht h₂ h₁
  constructor
  · rintro k hk ⟨f⟩
    let x (i : ℕ) : V := f ⟨i % k, Nat.mod_lt _ (by omega)⟩
    have near (i d) (hd : 0 < d) (hd' : d < k) :
        Meets G (x i) (x (i + d)) ↔ d = 1 ∨ d + 1 = k := by
      have hi := Nat.mod_lt i (show 0 < k by omega)
      have hj := Nat.mod_lt (i + d) (show 0 < k by omega)
      have hij := add_mod_cases i hd'
      simp only [Meets, x, f.injective.eq_iff, f.map_adj_iff, Fin.mk.injEq]
      rw [or_iff_right (by omega)]
      rcases lt_or_ge (i % k) ((i + d) % k) with hlt | hlt
      · rw [cycleGraph_adj_of_lt (by exact hlt)]
        simp only
        omega
      · rw [(cycleGraph k).adj_comm, cycleGraph_adj_of_lt (show (i + d) % k < i % k by omega)]
        simp only
        omega
    obtain ⟨i, hi | hi⟩ := nested (n := k) (x := x) (by omega) (fun i => by simp [x])
      fun i => (near i 1 (by omega) (by omega)).mpr (.inl rfl)
    · have := (near i 2 (by omega) (by omega)).mp (hi i (.inl rfl))
      omega
    · have := (near i 2 (by omega) (by omega)).mp (hi (i + 2) (.inl rfl)).symm
      omega
  · intro v c hc he hl
    let x (i : ℕ) : V := c.getVert (i % c.length)
    have next (i) : Meets G (x i) (x (i + 1)) := by
      have hi := Nat.mod_lt i (show 0 < c.length by omega)
      rcases add_mod_cases i (show 1 < c.length by omega) with hij | hij
      · simp only [x, hij.1]
        exact .inr (c.adj_getVert_succ hi)
      · have := c.adj_getVert_succ hi
        rw [show i % c.length + 1 = c.length by omega, c.getVert_length] at this
        simp only [x, show (i + 1) % c.length = 0 by omega, c.getVert_zero]
        exact .inr this
    have : ∃ i, Meets G (x i) (x (i + 3)) := by
      obtain ⟨i, hi | hi⟩ := nested (n := c.length) (x := x) (by omega) (fun i => by simp [x]) next
      · refine ⟨i + c.length - 1, ?_⟩
        have := hi (i + c.length - 1) (by
          have := next (i + c.length - 1)
          rwa [show i + c.length - 1 + 1 = i + c.length by omega,
            show x (i + c.length) = x i by simp [x]] at this)
        rwa [show i + c.length - 1 + 3 = i + 2 + c.length by omega,
          show x (i + 2 + c.length) = x (i + 2) by simp [x]]
      · exact ⟨i, (hi (i + 3) (next (i + 2)).symm).symm⟩
    obtain ⟨i, hi⟩ := this
    have hi₁ := Nat.mod_lt i (show 0 < c.length by omega)
    have hj₁ := Nat.mod_lt (i + 3) (show 0 < c.length by omega)
    have hij := add_mod_cases i (show 3 < c.length by omega)
    rw [Nat.even_iff] at he
    have ha : G.Adj (x i) (x (i + 3)) := hi.resolve_left fun h => by
      have := hc.getVert_injOn' (show i % c.length ≤ c.length - 1 by omega)
        (show (i + 3) % c.length ≤ c.length - 1 by omega) h
      omega
    rcases lt_or_ge (i % c.length) ((i + 3) % c.length) with hlt | hlt
    · exact ⟨_, _, hlt, hj₁, by rw [Nat.odd_iff]; omega, by omega, by omega, ha⟩
    · exact ⟨_, _, by omega, hi₁, by rw [Nat.odd_iff]; omega, by omega, by omega, ha.symm⟩

end Rankings

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.Karp (edgeGraph)
open MaxCut (MaxCutInstance MaxCutFeasible)
open MinimumEquivalentDigraph (exists_polyNodupPairs length_encode_list_le size_decodeNat_le)
open GeodeticSet (Reads Tests)

/-! ### The certificate on decoded data -/

/-- A vertex with its row rank and its column rank. -/
private abbrev Row := ℕ × ℕ × ℕ

/-- The selected crossing edges, the vertices on one side of the cut, and the ranks. -/
private abbrev Cert := List (ℕ × ℕ) × List ℕ × List Row

/-- `u` and `v` are equal or joined by an edge listed in `E`. -/
private def Near (E : List (ℕ × ℕ)) (u v : ℕ) : Prop :=
  u = v ∨ ∃ e ∈ E, (e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u)

/-- `MaxCut.WellFormed`, written with bounded list quantifiers, duplicate-freeness and comparisons
of natural numbers. -/
private def Simple (n : ℕ) (E : List (ℕ × ℕ)) : Prop :=
  E.Nodup ∧ ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ ¬∃ d ∈ E, d.1 = e.2 ∧ d.2 = e.1

/-- `T` lists distinct entries of `E`, each with exactly one endpoint in `S`. -/
private def Crossing (E T : List (ℕ × ℕ)) (S : List ℕ) : Prop :=
  T.Nodup ∧ ∀ e ∈ T, (∃ d ∈ E, d.1 = e.1 ∧ d.2 = e.2) ∧ (e.1 ∈ S ∧ e.2 ∉ S ∨ e.1 ∉ S ∧ e.2 ∈ S)

/-- `L` has a row for each endpoint of an edge, and its ranks satisfy the hypothesis of
`strong_of_ranked` for the vertices it lists. -/
private def Ranks (E : List (ℕ × ℕ)) (L : List Row) : Prop :=
  (∀ e ∈ E, (∃ a ∈ L, a.1 = e.1) ∧ ∃ a ∈ L, a.1 = e.2) ∧
    ∀ p ∈ L, ∀ q ∈ L, ∀ r ∈ L, ∀ s ∈ L, ¬q.2.1 < p.2.1 → ¬s.2.2 < r.2.2 →
      Near E p.1 r.1 → Near E p.1 s.1 → Near E q.1 r.1 → Near E q.1 s.1

/-- The certificate `c` proves that `i` is a yes-instance. -/
private def Accept (i : MaxCutInstance) (c : Cert) : Prop :=
  Simple i.1 i.2.1 ∧ Crossing i.2.1 c.1 c.2.1 ∧ c.1.length = i.2.2 ∧ 0 < i.2.2 ∧
    Ranks i.2.1 c.2.2

section Tests

variable {X A : Type} [BitstringEncoding X] [BitstringEncoding A]

private theorem tests_nodup {E : X → List (ℕ × ℕ)} : Reads E → Tests fun x => (E x).Nodup
  | ⟨_, hf, h⟩ =>
    let ⟨_, ht, k⟩ := exists_polyNodupPairs
    ⟨_, hf.comp ht, fun _ _ hx => k _ _ (h hx)⟩

private theorem tests_length {L : X → List A} {a : X → ℕ} :
    Reads L → Reads a → Tests fun x => (L x).length = a x :=
  Decoded.Reads.lenEq (l := L) (j := a)

private theorem tests_accept : Tests fun p : MaxCutInstance × Cert => Accept p.1 p.2 := by
  unfold Accept Simple Crossing Ranks Near
  apply_rules (maxDepth := 500) [tests_nodup, tests_length, Tests.and, Tests.or, Tests.not,
    Tests.imp, Tests.all, Tests.any, Tests.mem, Tests.eq, Tests.lt, Reads.const, Reads.input,
    Reads.fst, Reads.snd]

end Tests

/-! ### Soundness -/

private theorem near_iff {n : ℕ} {E : List (ℕ × ℕ)} {u v : Fin n} :
    Near E u v ↔ Meets (edgeGraph n E) u v := by
  have h (a b : ℕ) : (∃ e ∈ E, e.1 = a ∧ e.2 = b) ↔ (a, b) ∈ E := by simp
  simp only [Near, and_or_left, exists_or, h, Meets, edgeGraph, SimpleGraph.fromRel_adj,
    Fin.val_inj]
  tauto

private theorem Ranks.sound {E : List (ℕ × ℕ)} {L : List Row} (h : Ranks E L) (n : ℕ) :
    IsStronglyChordal (edgeGraph n E) := by
  classical
  obtain ⟨hE, hL⟩ := h
  have cover (v : Fin n) : ∃ a : Row, ∀ w, (edgeGraph n E).Adj v w → a ∈ L ∧ a.1 = v := by
    by_cases hv : ∃ w, (edgeGraph n E).Adj v w
    · obtain ⟨w, -, hw | hw⟩ := hv
      · obtain ⟨a, ha⟩ := (hE _ hw).1
        exact ⟨a, fun _ _ => ha⟩
      · obtain ⟨a, ha⟩ := (hE _ hw).2
        exact ⟨a, fun _ _ => ha⟩
    · exact ⟨0, fun w hw => (hv ⟨w, hw⟩).elim⟩
  choose a ha using cover
  refine strong_of_ranked (fun v => (a v).2.1) (fun v => (a v).2.2)
    fun p q r s hpq hrs hpr hps hqr => ?_
  by_cases hp : ∃ w, (edgeGraph n E).Adj p w
  · -- a vertex which meets a nonisolated vertex is not isolated
    have act {u v} (hu : ∃ w, (edgeGraph n E).Adj u w) (h : Meets (edgeGraph n E) u v) :
        ∃ w, (edgeGraph n E).Adj v w := by
      rcases h with rfl | h
      · exact hu
      · exact ⟨u, h.symm⟩
    have hr := act hp hpr
    have hs := act hp hps
    have hq := act hr hqr.symm
    obtain ⟨hp₁, hp₂⟩ := ha p _ hp.choose_spec
    obtain ⟨hq₁, hq₂⟩ := ha q _ hq.choose_spec
    obtain ⟨hr₁, hr₂⟩ := ha r _ hr.choose_spec
    obtain ⟨hs₁, hs₂⟩ := ha s _ hs.choose_spec
    have := hL _ hp₁ _ hq₁ _ hr₁ _ hs₁ hpq.not_gt hrs.not_gt
    rw [hp₂, hq₂, hr₂, hs₂] at this
    exact near_iff.mp (this (near_iff.mpr hpr) (near_iff.mpr hps) (near_iff.mpr hqr))
  · have alone {v} (h : Meets (edgeGraph n E) p v) : p = v := h.resolve_right fun h => hp ⟨v, h⟩
    rwa [← alone hps, alone hpr]

private theorem Accept.sound {i : MaxCutInstance} {c : Cert} (h : Accept i c) :
    WellFormed i ∧ MaxCutFeasible i := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨T, S, L⟩ := c
  obtain ⟨⟨hE, hE'⟩, ⟨hT, hT'⟩, hl, hK, hL⟩ := h
  simp only [Prod.exists, exists_eq_right_right, exists_eq_right, Prod.mk.eta] at hE' hT'
  refine ⟨⟨⟨hE, hE'⟩, hL.sound n, hK⟩, S.toFinset.filter (· < n), by simp,
    E.filter (· ∈ T), List.filter_sublist, ?_, fun e he => ?_⟩
  · rw [← hl]
    exact (hT.subperm fun e he => by simp [he, hT' e he]).length_le
  · obtain ⟨he, heT⟩ := List.mem_filter.mp he
    have := (hT' e (of_decide_eq_true heT)).2
    simpa [hE' e he] using this

/-! ### Completeness -/

private theorem Accept.exists {x : List Bool} {i : MaxCutInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : MaxCutFeasible i) :
    ∃ c, Accept i c ∧ (bitEncode c).length ≤ 60 * (x.length + 1) ^ 2 := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨⟨hE, hE'⟩, hG, hK⟩ := hw
  obtain ⟨S, -, T, hT, hl, hS⟩ := hf
  obtain ⟨σ, τ, h⟩ := exists_ranking hG
  dsimp only at *
  let row (v : Fin n) : Row := (v, σ v, τ v)
  let ends : List (Fin n) := E.pmap (fun e he => ⟨e.1, he.1⟩) hE' ++
    E.pmap (fun e he => ⟨e.2, he.2.1⟩) hE'
  have mem₁ {e} (he : e ∈ E) : (⟨e.1, (hE' e he).1⟩ : Fin n) ∈ ends :=
    List.mem_append_left _ (List.mem_pmap_of_mem he)
  have mem₂ {e} (he : e ∈ E) : (⟨e.2, (hE' e he).2.1⟩ : Fin n) ∈ ends :=
    List.mem_append_right _ (List.mem_pmap_of_mem he)
  have hends : ends.length = 2 * E.length := by simp [ends, two_mul]
  have hTK : (T.take K).Sublist E := (List.take_sublist _ _).trans hT
  refine ⟨(T.take K, (ends.map Fin.val).filter (· ∈ S), ends.map row),
    ⟨⟨hE, by simpa using hE'⟩, ⟨hE.sublist hTK, fun e he => ?_⟩, by simp [hl], hK,
      fun e he => ⟨⟨_, List.mem_map_of_mem (mem₁ he), rfl⟩, _, List.mem_map_of_mem (mem₂ he), rfl⟩,
      ?_⟩, ?_⟩
  · have heE := hTK.subset he
    have m₁ : e.1 ∈ ends.map Fin.val := List.mem_map_of_mem (mem₁ heE)
    have m₂ : e.2 ∈ ends.map Fin.val := List.mem_map_of_mem (mem₂ heE)
    exact ⟨⟨e, heE, rfl, rfl⟩, by simpa [m₁, m₂] using hS e (List.mem_of_mem_take he)⟩
  · simp only [List.forall_mem_map]
    intro p _ q _ r _ s _ hpq hrs hpr hps hqr
    exact near_iff.mpr (h p q r s (not_lt.mp hpq) (not_lt.mp hrs) (near_iff.mp hpr)
      (near_iff.mp hps) (near_iff.mp hqr))
  · have hEx : E.length ≤ x.length := decoded_middle_list_length_le hx
    have hn : n.size ≤ x.length + 1 := by
      rw [← show decodeNat (firstFrame x) = n from Option.some.inj (decode_pair_fields hx).1]
      exact (size_decodeNat_le _).trans (by have := length_frames x; omega)
    have size {m : ℕ} (hm : m < n) : m.size ≤ x.length + 1 := (Nat.size_le_size hm.le).trans hn
    have b₁ := length_encode_list_le (T.take K) (3 * (x.length + 1) + 1) fun e he => by
      have := hE' e (hTK.subset he)
      have h₁ := size this.1
      have h₂ := size this.2.1
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      omega
    have b₂ := list_nat_encode_length_le ((ends.map Fin.val).filter (· ∈ S)) (x.length + 1)
      fun v hv => by
        obtain ⟨u, -, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hv).1
        exact size u.isLt
    have b₃ := length_encode_list_le (ends.map row) (5 * (x.length + 1) + 2) <| by
      simp only [List.forall_mem_map]
      intro v _
      have h₁ := size v.isLt
      have h₂ := size (show (σ v : ℕ) < n from (σ v).isLt.trans_eq (Fintype.card_fin _))
      have h₃ := size (show (τ v : ℕ) < n from (τ v).isLt.trans_eq (Fintype.card_fin _))
      change (delimit (bitEncode (v : ℕ)) ++ (delimit (bitEncode (σ v : ℕ)) ++
        bitEncode (τ v : ℕ))).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
      omega
    have l₁ := hTK.length_le
    have l₂ := List.length_filter_le (· ∈ S) (ends.map Fin.val)
    rw [List.length_map] at l₂ b₃
    change (delimit (bitEncode (T.take K)) ++ (delimit (bitEncode ((ends.map Fin.val).filter
      (· ∈ S))) ++ bitEncode (ends.map row))).length ≤ _
    simp only [List.length_append, length_delimit]
    have m₁ := b₁.trans (Nat.mul_le_mul_right _ (l₁.trans hEx))
    have m₂ := b₂.trans (Nat.mul_le_mul_right _ (l₂.trans (by omega : _ ≤ 2 * x.length)))
    have m₃ := b₃.trans (Nat.mul_le_mul_right _ (by omega : _ ≤ 2 * x.length))
    nlinarith

/-- **SIMPLE MAX CUT for strongly chordal graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem simpleMaxCutStronglyChordal_mem_NP :
    simpleMaxCutStronglyChordalDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨g, hg, hk⟩ := tests_accept
  have nat := polyDecodable_nat
  have pairs := polyDecodable_list (polyDecodable_prod nat nat)
  refine DirectedTwoDisjointConnectingPaths.mem_NP_of_check (α := MaxCutInstance) (β := Cert)
    (P := fun i => WellFormed i ∧ MaxCutFeasible i) (check := fun i c => decide (Accept i c))
    (R := fun x w => g (delimit x ++ w)) (fun x => ?_) (fun {x w i c} hx hw => ?_)
    (polyDecodable_prod nat (polyDecodable_prod pairs nat))
    (polyDecodable_prod pairs (polyDecodable_prod (polyDecodable_list nat)
      (polyDecodable_list (polyDecodable_prod nat (polyDecodable_prod nat nat)))))
    (fun hX hW => (polyPack hX hW).comp hg) (Polynomial.C 60 * (Polynomial.X + 1) ^ 2)
    (fun i c h => (of_decide_eq_true h).sound) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := MaxCutInstance) x <;> simp [simpleMaxCutStronglyChordalDec, hx]
  · have hd : bitDecode (delimit x ++ w) = some (i, c) := by
      rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
        Option.bind_some, hx, Option.bind_some, hw, Option.map_some]
    exact Bool.eq_iff_iff.mpr ((hk hd).trans decide_eq_true_iff.symm)
  · obtain ⟨c, hc, hl⟩ := Accept.exists hx h.1 h.2
    exact ⟨c, decide_eq_true hc, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutStronglyChordal
