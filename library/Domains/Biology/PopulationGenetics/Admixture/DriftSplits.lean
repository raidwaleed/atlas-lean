/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Admixture.TreeFourPoint

/-!
# Private drift and the f2 matrix of a star

We express the star condition by the off-diagonal equations `f2 i j = s i + s j` with
nonnegative pendant lengths. Population labels need not exhaust the nodes of the graph:
`pop` locates each sampled population in a graph that may also contain ancestral nodes.
The two criteria and the quantitative obstruction are derived here.
-/

public section

open MeasureTheory Finset

namespace MathlibExt.Biology.PopulationGenetics.FStatistics.DriftModel

variable {Ω P V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [Fintype P] [DecidableEq V] [Fintype V]

/-- **Drift private to single populations gives a star.** On `n ≥ 2` populations, choose
for each positive-length edge `e` an exceptional population `a e` and a value `c e` shared
by every other population. For each population sum, over its assigned positive-length edges,
the squared deviation of its weight from that value times the drift length. These sums are
nonnegative and give the off-diagonal `f2` matrix by pairwise addition. The choices on
zero-length edges are immaterial. The calculation itself does not need the size bound. -/
theorem f2_of_private_drift {E : Type*} [Fintype E] (M : DriftModel μ E P)
    (_hn : 2 ≤ Fintype.card P) (a : E → P) (c : E → ℝ)
    (h : ∀ e, 0 < M.len e → ∀ i, i ≠ a e → M.weight i e = c e) :
    let s := fun i =>
      haveI := Classical.decEq P
      ∑ e with 0 < M.len e ∧ a e = i, (M.weight i e - c e) ^ 2 * M.len e
    (∀ i, 0 ≤ s i) ∧ ∀ i j, i ≠ j → f2 μ M.freq i j = s i + s j := by
  classical
  refine ⟨fun i => sum_nonneg fun e _ => mul_nonneg (sq_nonneg _) (M.len_nonneg e), ?_⟩
  intro i j hij
  dsimp only
  rw [M.f2_freq, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : 0 < M.len e
  · by_cases hi : a e = i
    · have hj := h e he j (by rw [hi]; exact hij.symm)
      simp [he, hi, hij, hj]
    · have hwi := h e he i (Ne.symm hi)
      by_cases hj : a e = j
      · simp [he, hj, hij.symm, hwi, sub_sq_comm (c e) (M.weight j e)]
      · simp [he, hi, hj, hwi, h e he j (Ne.symm hj)]
  · simp [le_antisymm (le_of_not_gt he) (M.len_nonneg e)]

/-- **Existence of pendant lengths.** If for each positive-length edge there is a population
outside which its weight is constant, then on `n ≥ 2` populations the off-diagonal `f2`
entries are sums of nonnegative pendant lengths. The formula for any choice of witnesses
is `f2_of_private_drift`. -/
theorem exists_pendant_lengths_of_private_drift {E : Type*} [Fintype E] (M : DriftModel μ E P)
    (hn : 2 ≤ Fintype.card P)
    (h : ∀ e, 0 < M.len e → ∃ a : P, ∃ c : ℝ, ∀ i, i ≠ a → M.weight i e = c) :
    ∃ s : P → ℝ, (∀ i, 0 ≤ s i) ∧ ∀ i j, i ≠ j → f2 μ M.freq i j = s i + s j := by
  have : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  choose! a c hac using h
  exact ⟨_, M.f2_of_private_drift hn a c hac⟩

/-- **Admixture graph with private paths.** Among `n ≥ 2` sampled populations, suppose each
positive-length edge occurs on root-ward paths from at most one population. Regardless of the
admixture proportions, the other populations have weight zero on that edge. The resulting
nonnegative pendant lengths give the off-diagonal `f2` matrix of a star. -/
theorem f2_of_private_paths (G : AdmixtureGraph V) (pop : P → V) (M : DriftModel μ G.Edge P)
    (hn : 2 ≤ Fintype.card P) (hw : ∀ i e, M.weight i e = G.weight (pop i) e)
    (h : ∀ e, 0 < M.len e →
      (univ.filter fun i => ∃ π ∈ G.paths (pop i), e.val ∈ π.zip π.tail).card ≤ 1) :
    ∃ a : G.Edge → P, (∀ e, 0 < M.len e → ∀ i, i ≠ a e → M.weight i e = 0) ∧
      let s := fun i =>
        haveI := Classical.decEq P
        ∑ e with 0 < M.len e ∧ a e = i, M.weight i e ^ 2 * M.len e
      (∀ i, 0 ≤ s i) ∧ ∀ i j, i ≠ j → f2 μ M.freq i j = s i + s j := by
  classical
  have : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  have hex (e : G.Edge) (he : 0 < M.len e) : ∃ a : P, ∀ i, i ≠ a → M.weight i e = 0 := by
    obtain ⟨a, ha⟩ := card_le_one_iff_subset_singleton.mp (h e he)
    refine ⟨a, fun i hi => ?_⟩
    rw [hw, G.weight_eq_sum_paths]
    refine sum_eq_zero fun π hπ => ite_eq_right fun heπ => ?_
    exact hi (mem_singleton.mp (ha (mem_filter.mpr ⟨mem_univ _, π, hπ, heπ⟩)))
  choose! a ha using hex
  refine ⟨a, ha, ?_⟩
  simpa only [sub_zero] using M.f2_of_private_drift hn a (fun _ => 0) ha

section Tree

variable (G : AdmixtureGraph V) (pop : P → V) (M : DriftModel μ G.Edge P)
  (hw : ∀ i e, M.weight i e = G.weight (pop i) e) (hG : G.IsTree)

include hw hG

/-- **A positive split gives a quantitative f4 obstruction.** In a rooted tree with the
sampled populations at `pop`, let `e` be a positive-length edge. For any `i, j` below `e`
and `k, l` outside it, `f4(i,k;j,l)` is at least the length of `e`, hence positive.
This applies in particular to every split with at least two populations on each side.
The bound does not require the population size hypothesis or distinctness within each side. -/
theorem len_le_f4_of_split (_hn : 2 ≤ Fintype.card P) (e : G.Edge) (he : 0 < M.len e)
    (i j k l : P)
    (hi : M.weight i e = 1) (hj : M.weight j e = 1)
    (hk : M.weight k e ≠ 1) (hl : M.weight l e ≠ 1) :
    M.len e ≤ f4 μ M.freq i k j l ∧ 0 < M.len e := by
  simp only [hw] at hi hj hk hl
  have hk₀ := (G.weight_eq_zero_or_one hG (pop k) e).resolve_right hk
  have hl₀ := (G.weight_eq_zero_or_one hG (pop l) e).resolve_right hl
  refine ⟨?_, he⟩
  rw [M.f4_freq]
  simp only [hw]
  have hn (f : G.Edge) :
      0 ≤ (G.weight (pop i) f - G.weight (pop k) f) *
        (G.weight (pop j) f - G.weight (pop l) f) * M.len f := by
    apply mul_nonneg _ (M.len_nonneg f)
    by_cases h : ∃ x, G.weight x e = 1 ∧ G.weight x f = 1
    · obtain ⟨x, hx, hy⟩ := h
      rcases G.weight_laminar_of_isTree hG hx hy with hsub | hsub
      · rw [hsub _ hi, hsub _ hj]
        exact mul_nonneg (sub_nonneg.mpr (G.weight_le_one ..))
          (sub_nonneg.mpr (G.weight_le_one ..))
      · rw [(G.weight_eq_zero_or_one hG (pop k) f).resolve_right (fun h => hk (hsub _ h)),
          (G.weight_eq_zero_or_one hG (pop l) f).resolve_right (fun h => hl (hsub _ h))]
        simpa using mul_nonneg (G.weight_nonneg (pop i) f) (G.weight_nonneg (pop j) f)
    · rw [(G.weight_eq_zero_or_one hG (pop i) f).resolve_right (fun h' => h ⟨_, hi, h'⟩),
        (G.weight_eq_zero_or_one hG (pop j) f).resolve_right (fun h' => h ⟨_, hj, h'⟩)]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (G.weight_nonneg ..))
        (sub_nonpos.mpr (G.weight_nonneg ..))
  simpa only [hi, hj, hk₀, hl₀, sub_zero, one_mul] using
    single_le_sum (fun f _ => hn f) (mem_univ e)

/-- **Rooted trees with the f2 matrix of a star.** For a drift model on `n ≥ 2` sampled
populations with the lineage weights of a rooted tree, there are nonnegative pendant lengths
whose pairwise sums give every off-diagonal `f2` if and only if every positive-length edge
has `0`, `1`, `n - 1` or `n` sampled populations below it. A population is below the edge
exactly when its lineage traverses that edge. -/
theorem exists_pendant_lengths_iff (hn : 2 ≤ Fintype.card P) :
    (∃ s : P → ℝ, (∀ i, 0 ≤ s i) ∧ ∀ i j, i ≠ j → f2 μ M.freq i j = s i + s j) ↔
      ∀ e, 0 < M.len e →
        let d := (univ.filter fun i => M.weight i e = 1).card
        d = 0 ∨ d = 1 ∨ d = Fintype.card P - 1 ∨ d = Fintype.card P := by
  classical
  let below (e : G.Edge) := univ.filter fun i => M.weight i e = 1
  have mem (e : G.Edge) (i : P) : i ∈ below e ↔ M.weight i e = 1 := by simp [below]
  constructor
  · rintro ⟨s, -, hs⟩ e he
    change (below e).card = 0 ∨ (below e).card = 1 ∨
      (below e).card = Fintype.card P - 1 ∨ (below e).card = Fintype.card P
    by_contra hbad
    have hsum := card_add_card_compl (below e)
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (show 1 < (below e).card by omega)
    obtain ⟨k, hk, l, hl, hkl⟩ := one_lt_card.mp (show 1 < (below e)ᶜ.card by omega)
    have hk' := mem_compl.mp hk
    have hl' := mem_compl.mp hl
    have hil : i ≠ l := fun h => hl' (h ▸ hi)
    have hkj : k ≠ j := fun h => hk' (h.symm ▸ hj)
    have hle := (M.len_le_f4_of_split G pop hw hG hn e he i j k l
      ((mem e i).mp hi) ((mem e j).mp hj) ((mem e k).not.mp hk') ((mem e l).not.mp hl')).1
    rw [f4_eq_f2 M.memLp_freq, hs i l hil, hs k j hkj, hs i j hij, hs k l hkl] at hle
    linarith
  · intro h
    have : Nonempty P := Fintype.card_pos_iff.mp (by omega)
    apply M.exists_pendant_lengths_of_private_drift hn
    intro e he
    have hd : (below e).card = 0 ∨ (below e).card = 1 ∨
        (below e).card = Fintype.card P - 1 ∨ (below e).card = Fintype.card P := h e he
    have hsum := card_add_card_compl (below e)
    by_cases hsmall : (below e).card ≤ 1
    · obtain ⟨a, ha⟩ := card_le_one_iff_subset_singleton.mp hsmall
      refine ⟨a, 0, fun i hi => ?_⟩
      have hbin : M.weight i e = 0 ∨ M.weight i e = 1 := by
        rw [hw]; exact G.weight_eq_zero_or_one hG _ _
      exact hbin.resolve_right fun hi' => hi (mem_singleton.mp (ha ((mem e i).mpr hi')))
    · obtain ⟨a, ha⟩ := card_le_one_iff_subset_singleton.mp (show (below e)ᶜ.card ≤ 1 by omega)
      refine ⟨a, 1, fun i hi => (mem e i).mp ?_⟩
      by_contra hi'
      exact hi (mem_singleton.mp (ha (mem_compl.mpr hi')))

end Tree

end MathlibExt.Biology.PopulationGenetics.FStatistics.DriftModel
