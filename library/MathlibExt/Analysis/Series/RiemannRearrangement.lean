/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace MathlibExt.Analysis.Series.RiemannRearrangementWanted

open BigOperators

/-- **Convergence of a series in order.** For a sequence $f : \mathbb{N} \to \mathbb{R}$ and
$a \in \mathbb{R}$, the series $\sum_n f(n)$ converges in order to $a$ when its partial sums
$\sum_{n=0}^{N-1} f(n)$ tend to $a$ as $N \to \infty$. -/
def OrderedHasSum (f : ℕ → ℝ) (a : ℝ) : Prop :=
  Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, f n) Filter.atTop (nhds a)

/-- **Convergence in order via partial sums.** For a sequence $f : \mathbb{N} \to \mathbb{R}$ and
$a \in \mathbb{R}$, the series $\sum_n f(n)$ converges in order to $a$ if and only if its partial
sums $\sum_{n=0}^{N-1} f(n)$ tend to $a$ as $N \to \infty$. -/
theorem orderedHasSum_iff (f : ℕ → ℝ) (a : ℝ) :
    OrderedHasSum f a ↔
      Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, f n) Filter.atTop (nhds a) :=
  Iff.rfl

/-- **Terms of a convergent series tend to zero.** If $f : \mathbb{N} \to \mathbb{R}$ and the
series $\sum_n f(n)$ converges in order to some $s \in \mathbb{R}$, then $f(n) \to 0$ as
$n \to \infty$. -/
theorem orderedHasSum_tendsto_zero (f : ℕ → ℝ) (s : ℝ) (h : OrderedHasSum f s) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  have hsucc' : Filter.Tendsto (fun N => N + 1) (Filter.atTop : Filter ℕ) Filter.atTop :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr Filter.tendsto_id
  have hsucc : Filter.Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), f n) Filter.atTop (nhds s) :=
    h.comp hsucc'
  have hdiff : Filter.Tendsto
      (fun N => (∑ n ∈ Finset.range (N + 1), f n) - (∑ n ∈ Finset.range N, f n))
      Filter.atTop (nhds (s - s)) := hsucc.sub h
  simp only [sub_self] at hdiff
  have heq : (fun N => (∑ n ∈ Finset.range (N + 1), f n) - (∑ n ∈ Finset.range N, f n)) = f := by
    funext N
    rw [Finset.sum_range_succ]
    ring
  rwa [heq] at hdiff

/-- Positive part diverges for a conditionally convergent series. -/
private theorem not_summable_pos_of (f : ℕ → ℝ) (s : ℝ) (hf : OrderedHasSum f s)
    (hfa : ¬ Summable (fun n => |f n|)) :
    ¬ Summable (fun n => max (f n) 0) := by
  intro hpos
  -- `|f n| = max (f n) 0 + (max (f n) 0 - f n)`, and both summands converge in order.
  have h := hpos.hasSum.tendsto_sum_nat.add (hpos.hasSum.tendsto_sum_nat.sub hf)
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib] at h
  refine hfa ((hasSum_iff_tendsto_nat_of_nonneg (fun n => abs_nonneg _) _).mpr
    (h.congr fun N => Finset.sum_congr rfl fun n _ => ?_)).summable
  linarith [max_zero_add_max_neg_zero_eq_abs_self (f n), max_zero_sub_eq_self (f n)]

/-- Nonnegative indices, enumerated in increasing order. Zeros are included here. -/
private noncomputable def posEnum (f : ℕ → ℝ) : ℕ → ℕ :=
  Nat.nth (fun n => 0 ≤ f n)

/-- Negative indices, enumerated in increasing order. -/
private noncomputable def negEnum (f : ℕ → ℝ) : ℕ → ℕ :=
  Nat.nth (fun n => f n < 0)

/-- For a decidable predicate `p` on `ℕ` that holds at infinitely many indices and a function
`g : ℕ → ℝ` that vanishes off `p`, the sum of `g (Nat.nth p i)` over `i < N` equals the sum of
`g n` over `n < Nat.nth p N`. -/
private theorem sum_nth_eq_sum_range_nth (p : ℕ → Prop) [DecidablePred p]
    (hp : (Set.ofPred p).Infinite) (g : ℕ → ℝ) (hg : ∀ n, ¬ p n → g n = 0) (N : ℕ) :
    ∑ i ∈ Finset.range N, g (Nat.nth p i) = ∑ n ∈ Finset.range (Nat.nth p N), g n := by
  rw [← Finset.sum_filter_of_ne fun n _ hgn => by_contra fun hpn => hgn (hg n hpn)]
  induction N with
  | zero =>
    have h0 : (Finset.range (Nat.nth p 0)).filter p = ∅ := by
      rw [← Finset.card_eq_zero, ← Nat.count_eq_card_filter_range, Nat.count_nth_of_infinite hp]
    simp [h0]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.filter_range_nth_eq_insert_of_infinite hp,
      Finset.sum_insert (by simp), add_comm]

/-- Let the series of `g : ℕ → ℝ` converge in order to `s : ℝ` while `n ↦ |g n|` is not summable,
and let `p` be a predicate on `ℕ` such that `0 ≤ g n` if `p n` holds and `g n ≤ 0` otherwise. Then
`p` holds at infinitely many indices, and the partial sums of `g` over these indices, taken in
increasing order, tend to `+∞`. -/
private theorem infinite_and_tendsto_sum_nth {g : ℕ → ℝ} {s : ℝ} (hg : OrderedHasSum g s)
    (hga : ¬ Summable (fun n => |g n|)) {p : ℕ → Prop} (hpos : ∀ n, p n → 0 ≤ g n)
    (hneg : ∀ n, ¬ p n → g n ≤ 0) :
    (Set.ofPred p).Infinite ∧
      Filter.Tendsto (fun N => ∑ i ∈ Finset.range N, g (Nat.nth p i))
        Filter.atTop Filter.atTop := by
  classical
  have hns := not_summable_pos_of g s hg hga
  have hzero : ∀ n, ¬ p n → max (g n) 0 = 0 := fun n hn => max_eq_right (hneg n hn)
  have hp : (Set.ofPred p).Infinite := fun hfin =>
    hns (summable_of_hasFiniteSupport (hfin.subset fun n hn => by_contra fun h => hn (hzero n h)))
  have htop := (not_summable_iff_tendsto_nat_atTop_of_nonneg fun n => le_max_right (g n) 0).mp hns
  refine ⟨hp, (htop.comp (Nat.nth_strictMono hp).tendsto_atTop).congr fun N => ?_⟩
  rw [Function.comp_apply, ← sum_nth_eq_sum_range_nth p hp _ hzero]
  exact Finset.sum_congr rfl fun i _ => max_eq_left (hpos _ (Nat.nth_mem_of_infinite hp i))

/-- One greedy step: take the next fresh nonnegative index if the partial sum is at
most `a`, otherwise the next fresh negative index. -/
private noncomputable def greedyStep (f : ℕ → ℝ) (a : ℝ) (t : ℕ × ℕ × ℝ) : ℕ × ℕ × ℝ :=
  if t.2.2 ≤ a then (t.1 + 1, t.2.1, t.2.2 + f (posEnum f t.1))
  else (t.1, t.2.1 + 1, t.2.2 + f (negEnum f t.2.1))

/-- Greedy state after `n` steps: consumed nonnegative count, consumed negative
count, and current partial sum. -/
private noncomputable def greedyState (f : ℕ → ℝ) (a : ℝ) : ℕ → ℕ × ℕ × ℝ
  | 0 => (0, 0, 0)
  | n + 1 => greedyStep f a (greedyState f a n)

/-- Number of nonnegative indices consumed after `n` steps. -/
private noncomputable def greedyPi (f : ℕ → ℝ) (a : ℝ) (n : ℕ) : ℕ :=
  (greedyState f a n).1

/-- Number of negative indices consumed after `n` steps. -/
private noncomputable def greedyQj (f : ℕ → ℝ) (a : ℝ) (n : ℕ) : ℕ :=
  (greedyState f a n).2.1

/-- Greedy partial sum after `n` steps. -/
private noncomputable def greedySum (f : ℕ → ℝ) (a : ℝ) (n : ℕ) : ℝ :=
  (greedyState f a n).2.2

/-- Index chosen at step `n`. -/
private noncomputable def greedyIdx (f : ℕ → ℝ) (a : ℝ) (n : ℕ) : ℕ :=
  if greedySum f a n ≤ a then posEnum f (greedyPi f a n)
  else negEnum f (greedyQj f a n)

private theorem greedyStep_pos (f : ℕ → ℝ) (a : ℝ) (t : ℕ × ℕ × ℝ) (h : t.2.2 ≤ a) :
    greedyStep f a t = (t.1 + 1, t.2.1, t.2.2 + f (posEnum f t.1)) := by
  unfold greedyStep
  rw [ite_eq_left h]

private theorem greedyStep_neg (f : ℕ → ℝ) (a : ℝ) (t : ℕ × ℕ × ℝ) (h : ¬ t.2.2 ≤ a) :
    greedyStep f a t = (t.1, t.2.1 + 1, t.2.2 + f (negEnum f t.2.1)) := by
  unfold greedyStep
  rw [ite_eq_right h]

private theorem greedyPi_succ_pos (f : ℕ → ℝ) (a : ℝ) (n : ℕ) (h : greedySum f a n ≤ a) :
    greedyPi f a (n + 1) = greedyPi f a n + 1 := by
  simp only [greedyPi, greedyState]
  rw [greedyStep_pos f a _ h]

private theorem greedyPi_succ_neg (f : ℕ → ℝ) (a : ℝ) (n : ℕ) (h : ¬ greedySum f a n ≤ a) :
    greedyPi f a (n + 1) = greedyPi f a n := by
  simp only [greedyPi, greedyState]
  rw [greedyStep_neg f a _ h]

private theorem greedyQj_succ_pos (f : ℕ → ℝ) (a : ℝ) (n : ℕ) (h : greedySum f a n ≤ a) :
    greedyQj f a (n + 1) = greedyQj f a n := by
  simp only [greedyQj, greedyState]
  rw [greedyStep_pos f a _ h]

private theorem greedyQj_succ_neg (f : ℕ → ℝ) (a : ℝ) (n : ℕ) (h : ¬ greedySum f a n ≤ a) :
    greedyQj f a (n + 1) = greedyQj f a n + 1 := by
  simp only [greedyQj, greedyState]
  rw [greedyStep_neg f a _ h]

private theorem greedySum_succ_pos (f : ℕ → ℝ) (a : ℝ) (n : ℕ) (h : greedySum f a n ≤ a) :
    greedySum f a (n + 1) = greedySum f a n + f (posEnum f (greedyPi f a n)) := by
  simp only [greedySum, greedyPi, greedyState]
  rw [greedyStep_pos f a _ h]

private theorem greedySum_succ_neg (f : ℕ → ℝ) (a : ℝ) (n : ℕ)
    (h : ¬ greedySum f a n ≤ a) :
    greedySum f a (n + 1) = greedySum f a n + f (negEnum f (greedyQj f a n)) := by
  simp only [greedySum, greedyQj, greedyState]
  rw [greedyStep_neg f a _ h]

/-- Let `p` be a predicate on `ℕ`. A counter `c : ℕ → ℕ` is monotone if `c (n + 1) = c n + 1` at
every step `n` satisfying `p n` and `c (n + 1) = c n` at every other step. -/
private theorem monotone_of_increments {c : ℕ → ℕ} {p : ℕ → Prop}
    (hinc : ∀ n, p n → c (n + 1) = c n + 1) (hconst : ∀ n, ¬ p n → c (n + 1) = c n) :
    Monotone c :=
  monotone_nat_of_le_succ fun n => by by_cases h : p n <;> simp [hinc, hconst, h]

private theorem greedyPi_monotone (f : ℕ → ℝ) (a : ℝ) : Monotone (greedyPi f a) :=
  monotone_of_increments (greedyPi_succ_pos f a) (greedyPi_succ_neg f a)

private theorem greedyQj_monotone (f : ℕ → ℝ) (a : ℝ) : Monotone (greedyQj f a) :=
  monotone_of_increments (greedyQj_succ_neg f a)
    fun n hn => greedyQj_succ_pos f a n (not_not.mp hn)

private theorem greedyIdx_pos (f : ℕ → ℝ) (a : ℝ) (n : ℕ) (h : greedySum f a n ≤ a) :
    greedyIdx f a n = posEnum f (greedyPi f a n) := by
  simp [greedyIdx, ite_eq_left h]

private theorem greedyIdx_neg (f : ℕ → ℝ) (a : ℝ) (n : ℕ) (h : ¬ greedySum f a n ≤ a) :
    greedyIdx f a n = negEnum f (greedyQj f a n) := by
  simp [greedyIdx, ite_eq_right h]

/-- The greedy partial sum equals the partial sum of the rearranged series. -/
private theorem greedy_sum_eq (f : ℕ → ℝ) (a : ℝ) (n : ℕ) :
    greedySum f a n = ∑ m ∈ Finset.range n, f (greedyIdx f a m) := by
  induction n with
  | zero => simp [greedySum, greedyState]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    by_cases h : greedySum f a n ≤ a
    · rw [greedyIdx_pos f a n h, greedySum_succ_pos f a n h]
    · rw [greedyIdx_neg f a n h, greedySum_succ_neg f a n h]

/-- Let `s g : ℕ → ℝ`, `c : ℕ → ℕ` and `T : ℕ` satisfy `c (m + 1) = c m + 1` and
`s (m + 1) = s m + g (c m)` for every `m ≥ T`. If the partial sums `∑ i < N, g i` tend to `+∞`
as `N → ∞`, then `s (T + k)` tends to `+∞` as `k → ∞`. -/
private theorem tendsto_counted_tail {s g : ℕ → ℝ} {c : ℕ → ℕ} {T : ℕ}
    (hc : ∀ m ≥ T, c (m + 1) = c m + 1) (hs : ∀ m ≥ T, s (m + 1) = s m + g (c m))
    (hg : Filter.Tendsto (fun N => ∑ i ∈ Finset.range N, g i) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun k => s (T + k)) Filter.atTop Filter.atTop := by
  have h : ∀ k, c (T + k) = k + c T ∧
      s (T + k) = s T - ∑ i ∈ Finset.range (c T), g i + ∑ i ∈ Finset.range (k + c T), g i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := Nat.le_add_right T k
      rw [← Nat.add_assoc, hc _ hk, hs _ hk, ih.1, ih.2, Nat.add_right_comm k 1,
        Finset.sum_range_succ]
      exact ⟨rfl, add_assoc _ _ _⟩
  simp only [(h _).2]
  exact Filter.tendsto_atTop_add_const_left _ _ (hg.comp (Filter.tendsto_add_atTop_nat (c T)))

/-- Positive steps occur arbitrarily far out: otherwise the tail would consist only of
negative steps and the partial sums would diverge to `-∞`, against the greedy rule. -/
private theorem greedy_posSteps_infinite (f : ℕ → ℝ) (a : ℝ)
    (hEneg : Filter.Tendsto (fun N => ∑ j ∈ Finset.range N, -f (negEnum f j))
      Filter.atTop Filter.atTop) :
    ∀ B : ℕ, ∃ n ≥ B, greedySum f a n ≤ a := by
  by_contra! hcon
  obtain ⟨B, hB⟩ := hcon
  have hlim := tendsto_counted_tail (s := fun m => -greedySum f a m)
    (fun m hm => greedyQj_succ_neg f a m (hB m hm).not_ge)
    (fun m hm => by rw [greedySum_succ_neg f a m (hB m hm).not_ge, neg_add]) hEneg
  obtain ⟨k, hk⟩ := (hlim.eventually (Filter.eventually_gt_atTop (-a))).exists
  linarith [hB (B + k) (by omega)]

/-- Negative steps occur arbitrarily far out: otherwise the tail would consist only of
nonnegative steps and the partial sums would diverge to `+∞`, against the greedy rule. -/
private theorem greedy_negSteps_infinite (f : ℕ → ℝ) (a : ℝ)
    (hEpos : Filter.Tendsto (fun N => ∑ i ∈ Finset.range N, f (posEnum f i))
      Filter.atTop Filter.atTop) :
    ∀ B : ℕ, ∃ n ≥ B, ¬ greedySum f a n ≤ a := by
  by_contra! hcon
  obtain ⟨B, hB⟩ := hcon
  have hlim := tendsto_counted_tail (fun m hm => greedyPi_succ_pos f a m (hB m hm))
    (fun m hm => greedySum_succ_pos f a m (hB m hm)) hEpos
  obtain ⟨k, hk⟩ := (hlim.eventually (Filter.eventually_gt_atTop a)).exists
  linarith [hB (B + k) (by omega)]

/-- A monotone counter `c : ℕ → ℕ` tends to `+∞` if, for every `B`, some step `n ≥ B`
satisfies `p n`, and every step `n` satisfying `p n` increments it: `c (n + 1) = c n + 1`. -/
private theorem tendsto_atTop_of_frequent_increments (c : ℕ → ℕ) (hc : Monotone c)
    (p : ℕ → Prop) (hsteps : ∀ B : ℕ, ∃ n ≥ B, p n)
    (hinc : ∀ n, p n → c (n + 1) = c n + 1) :
    Filter.Tendsto c Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_atTop_of_monotone hc fun K => ?_
  induction K with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ K ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨n, hnN, hpn⟩ := hsteps N
    have hmono := hc hnN
    refine ⟨n + 1, ?_⟩
    rw [hinc n hpn]
    omega

/-- The nonnegative counter is unbounded: positive steps occur infinitely often, and each
one increments the counter. -/
private theorem greedyPi_tendsto (f : ℕ → ℝ) (a : ℝ)
    (hsteps : ∀ B : ℕ, ∃ n ≥ B, greedySum f a n ≤ a) :
    Filter.Tendsto (greedyPi f a) Filter.atTop Filter.atTop :=
  tendsto_atTop_of_frequent_increments (greedyPi f a) (greedyPi_monotone f a)
    (fun n => greedySum f a n ≤ a) hsteps (greedyPi_succ_pos f a)

/-- The negative counter is unbounded. -/
private theorem greedyQj_tendsto (f : ℕ → ℝ) (a : ℝ)
    (hsteps : ∀ B : ℕ, ∃ n ≥ B, ¬ greedySum f a n ≤ a) :
    Filter.Tendsto (greedyQj f a) Filter.atTop Filter.atTop :=
  tendsto_atTop_of_frequent_increments (greedyQj f a) (greedyQj_monotone f a)
    (fun n => ¬ greedySum f a n ≤ a) hsteps (greedyQj_succ_neg f a)

/-- If a monotone counter `c : ℕ → ℕ` satisfies `c (m + 1) = c m + 1`, `c (n + 1) = c n + 1`
and `c m = c n`, then `m = n`. -/
private theorem eq_of_increments {c : ℕ → ℕ} (hc : Monotone c) {m n : ℕ}
    (hm : c (m + 1) = c m + 1) (hn : c (n + 1) = c n + 1) (h : c m = c n) : m = n := by
  rcases lt_trichotomy m n with hlt | heq | hgt
  · have := hc (show m + 1 ≤ n from hlt)
    omega
  · exact heq
  · have := hc (show n + 1 ≤ m from hgt)
    omega

/-- The greedy index selection is injective: same-sign steps reuse no index (counters
strictly increase between same-sign steps), and the two enumerations are disjoint. -/
private theorem greedyIdx_injective (f : ℕ → ℝ) (a : ℝ)
    (hP : (Set.ofPred fun n => 0 ≤ f n).Infinite)
    (hQ : (Set.ofPred fun n => f n < 0).Infinite) :
    Function.Injective (greedyIdx f a) := by
  have hp : StrictMono (posEnum f) := Nat.nth_strictMono hP
  have hq : StrictMono (negEnum f) := Nat.nth_strictMono hQ
  have hmemP : ∀ i : ℕ, 0 ≤ f (posEnum f i) :=
    fun i => Nat.nth_mem_of_infinite hP i
  have hmemQ : ∀ j : ℕ, f (negEnum f j) < 0 :=
    fun j => Nat.nth_mem_of_infinite hQ j
  intro m1 m2 h
  by_cases h1 : greedySum f a m1 ≤ a <;> by_cases h2 : greedySum f a m2 ≤ a
  · rw [greedyIdx_pos f a m1 h1, greedyIdx_pos f a m2 h2] at h
    exact eq_of_increments (greedyPi_monotone f a) (greedyPi_succ_pos f a m1 h1)
      (greedyPi_succ_pos f a m2 h2) (hp.injective h)
  · rw [greedyIdx_pos f a m1 h1, greedyIdx_neg f a m2 h2] at h
    have h1' := hmemP (greedyPi f a m1)
    have h2' := hmemQ (greedyQj f a m2)
    rw [h] at h1'
    linarith
  · rw [greedyIdx_neg f a m1 h1, greedyIdx_pos f a m2 h2] at h
    have h1' := hmemQ (greedyQj f a m1)
    have h2' := hmemP (greedyPi f a m2)
    rw [h] at h1'
    linarith
  · rw [greedyIdx_neg f a m1 h1, greedyIdx_neg f a m2 h2] at h
    exact eq_of_increments (greedyQj_monotone f a) (greedyQj_succ_neg f a m1 h1)
      (greedyQj_succ_neg f a m2 h2) (hq.injective h)

/-- Let `c : ℕ → ℕ` start at `c 0 = 0`, with `c (n + 1) = c n + 1` at every step `n` satisfying
`p n` and `c (n + 1) = c n` at every other step. If `c` tends to `+∞`, then for every `i` some
step `n` satisfies both `p n` and `c n = i`. -/
private theorem exists_increment_at {c : ℕ → ℕ} {p : ℕ → Prop} (h0 : c 0 = 0)
    (hinc : ∀ n, p n → c (n + 1) = c n + 1) (hconst : ∀ n, ¬ p n → c (n + 1) = c n)
    (hc : Filter.Tendsto c Filter.atTop Filter.atTop) (i : ℕ) : ∃ n, p n ∧ c n = i := by
  obtain ⟨n, hle, hlt⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun n => i < c n)
    (by simp [h0]) (hc.eventually (Filter.eventually_gt_atTop i)).exists
  by_cases hn : p n
  · have := hinc n hn
    exact ⟨n, hn, by omega⟩
  · exact absurd (hconst n hn ▸ hlt) hle

/-- The greedy index selection is surjective: every nonnegative index is eventually taken
at a positive step (the counter hits every value), and symmetrically for negatives. -/
private theorem greedyIdx_surjective (f : ℕ → ℝ) (a : ℝ)
    (hpi : Filter.Tendsto (greedyPi f a) Filter.atTop Filter.atTop)
    (hqj : Filter.Tendsto (greedyQj f a) Filter.atTop Filter.atTop) :
    Function.Surjective (greedyIdx f a) := by
  intro n
  by_cases hn : 0 ≤ f n
  · obtain ⟨m, hm, hi⟩ := exists_increment_at rfl (greedyPi_succ_pos f a)
      (greedyPi_succ_neg f a) hpi (Nat.count (fun k => 0 ≤ f k) n)
    exact ⟨m, by rw [greedyIdx_pos f a m hm, hi]; exact Nat.nth_count hn⟩
  · obtain ⟨m, hm, hj⟩ := exists_increment_at rfl (greedyQj_succ_neg f a)
      (fun m hm => greedyQj_succ_pos f a m (not_not.mp hm)) hqj (Nat.count (fun k => f k < 0) n)
    exact ⟨m, by rw [greedyIdx_neg f a m hm, hj]; exact Nat.nth_count (not_le.mp hn)⟩

/-- Once the greedy sum is within `ε` of `a` at a point past `T` (where every remaining
term is `< ε` in absolute value), it stays within `ε` thereafter: each step moves the
sum toward `a` by less than `ε`, and can only overshoot by less than `ε`. -/
private theorem greedy_stable (f : ℕ → ℝ) (a : ℝ) (T M : ℕ) (ε : ℝ) (I J : ℕ)
    (hmemP : ∀ i : ℕ, 0 ≤ f (posEnum f i))
    (hmemQ : ∀ j : ℕ, f (negEnum f j) < 0)
    (hsmallP : ∀ i : ℕ, I ≤ i → |f (posEnum f i)| < ε)
    (hsmallQ : ∀ j : ℕ, J ≤ j → |f (negEnum f j)| < ε)
    (hcnt : ∀ n ≥ T, I ≤ greedyPi f a n ∧ J ≤ greedyQj f a n)
    (hMT : T ≤ M)
    (hclose : |greedySum f a M - a| < ε) :
    ∀ k : ℕ, |greedySum f a (M + k) - a| < ε := by
  intro k
  induction k with
  | zero =>
    simp only [add_zero]
    exact hclose
  | succ k ih =>
    have hmT : T ≤ M + k := by omega
    obtain ⟨hcI, hcJ⟩ := hcnt _ hmT
    have hid : M + (k + 1) = (M + k) + 1 := by omega
    rw [hid]
    have ihlo := (abs_lt.mp ih).1
    have ihhi := (abs_lt.mp ih).2
    by_cases hSk : greedySum f a (M + k) ≤ a
    · have hSeq := greedySum_succ_pos f a _ hSk
      rw [hSeq]
      have ht0 := hmemP (greedyPi f a (M + k))
      have htε := (abs_lt.mp (hsmallP _ hcI)).2
      rw [abs_lt]
      constructor <;> linarith
    · have hgt := lt_of_not_ge hSk
      have hSeq := greedySum_succ_neg f a _ hSk
      rw [hSeq]
      have ht0 := hmemQ (greedyQj f a (M + k))
      have htlo := (abs_lt.mp (hsmallQ _ hcJ)).1
      rw [abs_lt]
      constructor <;> linarith

/-- The greedy partial sums converge to `a`. Given `ε`, once both counters exceed the
point where all remaining terms are `< ε`, the divergent tails force the sum to cross
to within `ε` of `a`, and from there it never leaves. -/
private theorem greedy_tendsto (f : ℕ → ℝ) (a : ℝ)
    (hP : (Set.ofPred fun n => 0 ≤ f n).Infinite)
    (hQ : (Set.ofPred fun n => f n < 0).Infinite)
    (hEpos : Filter.Tendsto (fun N => ∑ i ∈ Finset.range N, f (posEnum f i))
      Filter.atTop Filter.atTop)
    (hEneg : Filter.Tendsto (fun N => ∑ j ∈ Finset.range N, -f (negEnum f j))
      Filter.atTop Filter.atTop)
    (hf0p : Filter.Tendsto (fun i => f (posEnum f i)) Filter.atTop (nhds 0))
    (hf0q : Filter.Tendsto (fun j => f (negEnum f j)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (greedySum f a) Filter.atTop (nhds a) := by
  have hmemP : ∀ i : ℕ, 0 ≤ f (posEnum f i) :=
    fun i => Nat.nth_mem_of_infinite hP i
  have hmemQ : ∀ j : ℕ, f (negEnum f j) < 0 :=
    fun j => Nat.nth_mem_of_infinite hQ j
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨I, hI⟩ := Metric.tendsto_atTop.mp hf0p ε hε
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hf0q ε hε
  simp only [Real.dist_eq, sub_zero] at hI hJ
  have hposSteps := greedy_posSteps_infinite f a hEneg
  have hnegSteps := greedy_negSteps_infinite f a hEpos
  have hpi := greedyPi_tendsto f a hposSteps
  have hqj := greedyQj_tendsto f a hnegSteps
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    ((hpi.eventually_ge_atTop I).and (hqj.eventually_ge_atTop J))
  -- From a step past `T` where the sum is at most `a`, take the next upward crossing of `a`.
  obtain ⟨m, hm, hlow⟩ := hposSteps T
  obtain ⟨_, hmn, hhigh⟩ := hnegSteps m
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  obtain ⟨k, hle, hgt : a < greedySum f a (m + k + 1)⟩ :=
    Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun k => a < greedySum f a (m + k))
      hlow.not_gt ⟨d, not_le.mp hhigh⟩
  have hTk : T ≤ m + k := by omega
  have hclose : |greedySum f a (m + k + 1) - a| < ε := by
    rw [abs_of_pos (sub_pos.mpr hgt), greedySum_succ_pos f a _ (not_lt.mp hle)]
    linarith [(abs_lt.mp (hI _ (hT _ hTk).1)).2]
  refine ⟨m + k + 1, fun N hN => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hN
  exact greedy_stable f a T (m + k + 1) ε I J hmemP hmemQ hI hJ hT (by omega) hclose j

/--
**Riemann rearrangement theorem.** Let $f : \mathbb{N} \to \mathbb{R}$ be such that the series
$\sum_n f(n)$ converges in order to some real number, while the series $\sum_n |f(n)|$ is not
summable. Then for every $a \in \mathbb{R}$ there is a permutation $\sigma$ of $\mathbb{N}$ such
that the rearranged series $\sum_n f(\sigma(n))$ converges in order to $a$.

Source: B. Riemann, Über die Darstellbarkeit einer Function durch eine trigonometrische Reihe,
Habilitationsschrift (1854; published 1867).

Proves `Wanted` entry `riemann_rearrangement`.
-/
theorem riemann_rearrangement
    (f : ℕ → ℝ) (hf : ∃ s, OrderedHasSum f s)
    (hfa : ¬ Summable (fun n => |f n|)) (a : ℝ) :
    ∃ e : Equiv.Perm ℕ, OrderedHasSum (fun n => f (e n)) a := by
  obtain ⟨s, hfs⟩ := hf
  -- Terms vanish; both signed parts diverge to +∞. The greedy construction takes the
  -- next fresh nonnegative index while the partial sum is at most `a`, else the next
  -- fresh negative index. Both counters run to infinity, every index is taken exactly
  -- once, and the partial sums converge to `a`.
  have hz : Filter.Tendsto f Filter.atTop (nhds 0) :=
    orderedHasSum_tendsto_zero f s hfs
  obtain ⟨hP, hEpos⟩ := infinite_and_tendsto_sum_nth hfs hfa (p := fun n => 0 ≤ f n)
    (fun _ hn => hn) fun _ hn => (not_le.mp hn).le
  obtain ⟨hQ, hEneg⟩ := infinite_and_tendsto_sum_nth (g := fun n => -f n) (s := -s)
    (by simpa only [orderedHasSum_iff, Finset.sum_neg_distrib] using hfs.neg)
    (by simpa only [abs_neg] using hfa) (p := fun n => f n < 0)
    (fun _ hn => neg_nonneg.mpr hn.le) fun _ hn => neg_nonpos.mpr (not_lt.mp hn)
  have hf0p : Filter.Tendsto (fun i => f (posEnum f i)) Filter.atTop (nhds 0) :=
    hz.comp (Nat.nth_strictMono hP).tendsto_atTop
  have hf0q : Filter.Tendsto (fun j => f (negEnum f j)) Filter.atTop (nhds 0) :=
    hz.comp (Nat.nth_strictMono hQ).tendsto_atTop
  have hinj : Function.Injective (greedyIdx f a) := greedyIdx_injective f a hP hQ
  have hposSteps := greedy_posSteps_infinite f a hEneg
  have hnegSteps := greedy_negSteps_infinite f a hEpos
  have hpi := greedyPi_tendsto f a hposSteps
  have hqj := greedyQj_tendsto f a hnegSteps
  have hsurj : Function.Surjective (greedyIdx f a) :=
    greedyIdx_surjective f a hpi hqj
  have hbij : Function.Bijective (greedyIdx f a) := ⟨hinj, hsurj⟩
  refine ⟨Equiv.ofBijective (greedyIdx f a) hbij, ?_⟩
  have hS : Filter.Tendsto (greedySum f a) Filter.atTop (nhds a) :=
    greedy_tendsto f a hP hQ hEpos hEneg hf0p hf0q
  have hfun : (fun N => ∑ n ∈ Finset.range N,
        f ((Equiv.ofBijective (greedyIdx f a) hbij) n)) = greedySum f a := by
    funext N
    change (∑ n ∈ Finset.range N, f (greedyIdx f a n)) = greedySum f a N
    exact (greedy_sum_eq f a N).symm
  change Filter.Tendsto (fun N => ∑ n ∈ Finset.range N,
    f ((Equiv.ofBijective (greedyIdx f a) hbij) n)) Filter.atTop (nhds a)
  rw [hfun]
  exact hS

end MathlibExt.Analysis.Series.RiemannRearrangementWanted
