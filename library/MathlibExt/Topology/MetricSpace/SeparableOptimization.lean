/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Bases
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.EMetricSpace.Basic

/-!
# Maximizing continuous functions bounded above from evaluations on separable spaces

A strategy evaluates an unknown `f : X → ℝ` on a pseudometric space `X`, one point at a time,
each point chosen from the values seen so far, possibly at random, and after each evaluation
recommends a point. `separableSpace_tfae_maximization` shows that, for a nonempty `X`, separability
is equivalent to the existence of a fixed sequence, of a deterministic adaptive strategy, or of a
randomized one that finds `sup f` in the senses stated there. The weakest of these asks only that,
for every `1`-Lipschitz `f` with values in `[0, 1]` and every `ε > 0`, the probability that the
recommendation is not `ε`-optimal be less than `1` after some number of evaluations.

## Implementation notes

A strategy observes the list of values seen so far, so its queries and recommendations are maps
`List ℝ → X`; `observations q f t` is the list of the first `t` values. For a randomized strategy
these maps also depend on an outcome `ω` of a probability space, with no measurability in `ω`;
the probability of an event is its outer probability.

A space that is not separable contains uncountably many points whose closed balls of some radius
`0 < R ≤ 1` are pairwise disjoint. On the tent function of height `R` at such a point `a`, a run
that never enters the ball around `a` sees only zeros and fails. So for each `a` there are a number
`n` of steps and a measurable set of positive probability on which the run on the zero function
enters that ball. Each outcome enters at most `n + 1` balls in `n` steps, so the probabilities for
the points `a` with a given `n` have sum at most `n + 1`, and only countably many `a` share it.

## References

* [S. Bubeck, R. Munos and G. Stoltz, *Pure exploration in finitely-armed and continuous-armed
  bandits*, Theoretical Computer Science 412 (2011), arXiv:0802.2655v6, Theorem 4 (p. 22), Section
  6.4 (pp. 25–30) and Section 6.4.2 (pp. 28–30)][pure2011bubeck] (not read; unverified)
-/

@[expose] public section

universe u

namespace MathlibExt.SeparableOptimization

open Set Filter Topology Metric TopologicalSpace MeasureTheory Function
open scoped ENNReal

variable {X : Type*}

/-- **For a map $q$ from finite lists of reals to a set $X$, a function $f : X \to \mathbb R$ and a
number $t$ of evaluations, the list $v_t$ of values seen by the strategy that evaluates $f$ at
$q(v)$ after seeing the list $v$: $v_0$ is the empty list and $v_{t+1}$ is $v_t$ followed by
$f(q(v_t))$.**

Source: introduced here. -/
def observations (q : List ℝ → X) (f : X → ℝ) : ℕ → List ℝ
  | 0 => []
  | t + 1 => observations q f t ++ [f (q (observations q f t))]

-- The strategy that evaluates a fixed sequence sees the values along that sequence.
private theorem observations_seq (x : ℕ → X) (f : X → ℝ) (t : ℕ) :
    observations (fun v => x v.length) f t = (List.range t).map fun i => f (x i) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [observations, ih, List.range_succ]

-- A strategy whose queries all have value `0` sees only zeros.
private theorem observations_eq_replicate {q : List ℝ → X} {f : X → ℝ} {t : ℕ}
    (h : ∀ s < t, f (q (List.replicate s 0)) = 0) :
    observations q f t = List.replicate t 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [observations, ih fun s hs => h s (by omega), h t (by omega), List.replicate_succ']

-- A pseudometric space that is not separable contains an uncountable set whose closed balls of some
-- radius `0 < R ≤ 1` are pairwise disjoint.
private theorem exists_uncountable_pairwiseDisjoint_closedBall [PseudoMetricSpace X]
    (h : ¬ SeparableSpace X) : ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ ∃ A : Set X, ¬ A.Countable ∧
      A.PairwiseDisjoint fun a => closedBall a R := by
  by_contra! hc
  obtain ⟨t, -, htc, ht⟩ :=
    EMetric.subset_countable_closure_of_almost_dense_set (univ : Set X) fun ε hε => by
      obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
      have hR : 0 < min (δ / 4 : ℝ) 1 := lt_min (by simpa using hδ) one_pos
      obtain ⟨A, -, hA, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
        univ id (fun _ : X => min (δ / 4 : ℝ) 1) _ (fun _ _ => le_rfl) 4 (by norm_num)
      refine ⟨A, by_contra fun h => hc _ hR (min_le_right _ _) A h hA, fun x hx => ?_⟩
      obtain ⟨y, hy, hxy⟩ := hcov x hx
      refine mem_iUnion₂.2 ⟨y, hy, closedEBall_subset_closedEBall hδε.le ?_⟩
      rw [closedEBall_coe]
      exact closedBall_subset_closedBall (by linarith [min_le_left (δ / 4 : ℝ) 1])
        (hxy (mem_closedBall_self hR.le))
  exact h ⟨t, htc, fun x => ht (mem_univ x)⟩

/-- **Continuous functions bounded above on a nonempty pseudometric space can be maximized from
evaluations exactly when the space is separable.** Let
$X$ be a nonempty pseudometric space. A deterministic adaptive strategy consists of maps $q$ and
$\rho$ from finite lists of reals to $X$: on a function $f : X \to \mathbb R$ it observes $v_0$,
the empty list, and $v_{t+1} = v_t$ followed by $f(q(v_t))$, and after $n$ evaluations recommends
$\hat x_n = \rho(v_n)$. A randomized adaptive strategy has such maps $q_\omega$ and $\rho_\omega$
for each outcome $\omega$ of a probability space $(\Omega, P)$, with no measurability condition;
the probability of an event is its outer probability, the infimum of the probabilities of the
measurable sets that contain it. The following are equivalent:

1. $X$ is separable;
2. there is a sequence $(x_i)_{i \ge 0}$ in $X$ such that
   $\max_{i \le n} f(x_i) \to \sup f$ for every lower semicontinuous $f : X \to \mathbb R$ that is
   bounded above;
3. some deterministic adaptive strategy has $f(\hat x_n) \to \sup f$ for every lower semicontinuous
   $f : X \to \mathbb R$ that is bounded above;
4. some randomized adaptive strategy has $P(f(\hat x_n) \le \sup f - \varepsilon) \to 0$ for every
   $\varepsilon > 0$ and every $1$-Lipschitz $f : X \to [0, 1]$;
5. some randomized adaptive strategy has, for every $\varepsilon > 0$ and every $1$-Lipschitz
   $f : X \to [0, 1]$, some $n$ with $P(f(\hat x_n) \le \sup f - \varepsilon) < 1$.

Source: the characterization of separability by the existence of a strategy that finds the supremum,
items 1, 4 and 5, is [S. Bubeck, R. Munos and G. Stoltz, *Pure exploration in finitely-armed and
continuous-armed bandits*, Theoretical Computer Science 412 (2011), arXiv:0802.2655v6, Theorem 4 (p.
22), proof in Section 6.4 (pp. 25–30), the argument from item 5 to item 1 in Section 6.4.2 (pp.
28–30)][pure2011bubeck] (not read; unverified), there for continuous environments on a metric space.
The statement here is adapted: noise-free evaluations, a pseudometric space, outer probabilities,
$1$-Lipschitz functions with values in $[0, 1]$, and the weak form of item 5. Derived here: these
adaptations and items 2 and 3, with their proofs; the proof from item 5 to item 1 follows Section
6.4.2. -/
theorem separableSpace_tfae_maximization [PseudoMetricSpace X] [Nonempty X] :
    List.TFAE [SeparableSpace X,
      ∃ x : ℕ → X, ∀ f : X → ℝ, LowerSemicontinuous f → BddAbove (range f) →
        Tendsto (fun n => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          fun i => f (x i)) atTop (𝓝 (⨆ y, f y)),
      ∃ q ρ : List ℝ → X, ∀ f : X → ℝ, LowerSemicontinuous f → BddAbove (range f) →
        Tendsto (fun n => f (ρ (observations q f n))) atTop (𝓝 (⨆ y, f y)),
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (q ρ : Ω → List ℝ → X), ∀ f : X → ℝ, LipschitzWith 1 f → (∀ y, f y ∈ Icc (0 : ℝ) 1) →
          ∀ ε > 0, Tendsto (fun n => P {ω | f (ρ ω (observations (q ω) f n)) ≤ (⨆ y, f y) - ε})
            atTop (𝓝 0),
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (q ρ : Ω → List ℝ → X), ∀ f : X → ℝ, LipschitzWith 1 f → (∀ y, f y ∈ Icc (0 : ℝ) 1) →
          ∀ ε > 0, ∃ n, P {ω | f (ρ ω (observations (q ω) f n)) ≤ (⨆ y, f y) - ε} < 1] := by
  tfae_have 1 → 2 := by
    intro hX
    obtain ⟨x, hx⟩ := exists_dense_seq X
    refine ⟨x, fun f hf hb => tendsto_order.2 ⟨fun a ha => ?_, fun a ha =>
      Eventually.of_forall fun n => (Finset.sup'_le _ _ fun i _ => le_ciSup hb (x i)).trans_lt ha⟩⟩
    obtain ⟨y, hy⟩ := exists_lt_of_lt_ciSup ha
    obtain ⟨i, hi⟩ := hx.exists_mem_open (hf.isOpen_preimage a) ⟨y, hy⟩
    exact eventually_atTop.2 ⟨i, fun n hn => lt_of_lt_of_le hi
      (Finset.le_sup' (fun i => f (x i)) (Finset.mem_range.2 (by omega)))⟩
  tfae_have 2 → 3 := by
    rintro ⟨x, hx⟩
    -- recommend a point of the sequence with the largest value seen
    have hmax (v : List ℝ) : ∃ i, ∀ j < v.length, i < v.length ∧ v.getD j 0 ≤ v.getD i 0 := by
      rcases (Finset.range v.length).eq_empty_or_nonempty with hv | hv
      · exact ⟨0, by simp_all⟩
      · obtain ⟨i, hi, h⟩ := Finset.exists_max_image _ (fun i => v.getD i 0) hv
        exact ⟨i, fun j hj => ⟨Finset.mem_range.1 hi, h j (Finset.mem_range.2 hj)⟩⟩
    choose idx hidx using hmax
    refine ⟨fun v => x v.length, fun v => x (idx v), fun f hf hb => ?_⟩
    rw [← tendsto_add_atTop_iff_nat 1]
    refine (hx f hf hb).congr fun n => ?_
    have h := hidx (observations (fun v => x v.length) f (n + 1))
    rw [observations_seq] at h ⊢
    exact (Finset.sup'_le _ _ fun j _ => by grind [h j]).antisymm
      (Finset.le_sup' (fun i => f (x i)) (by grind [h 0]))
  tfae_have 3 → 4 := by
    rintro ⟨q, ρ, h⟩
    refine ⟨PUnit, ⊤, Measure.dirac PUnit.unit, inferInstance, fun _ => q, fun _ => ρ,
      fun f hf hf01 ε hε => ?_⟩
    have hb : BddAbove (range f) := ⟨1, by rintro _ ⟨y, rfl⟩; exact (hf01 y).2⟩
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [(tendsto_order.1 (h f hf.continuous.lowerSemicontinuous hb)).1 _
      (by linarith : (⨆ y, f y) - ε < ⨆ y, f y)] with n hn
    simp [not_le.2 hn]
  tfae_have 4 → 5 := by
    rintro ⟨Ω, _, P, _, q, ρ, h⟩
    exact ⟨Ω, _, P, inferInstance, q, ρ, fun f hf hf01 ε hε =>
      ((tendsto_order.1 (h f hf hf01 ε hε)).2 1 one_pos).exists⟩
  tfae_have 5 → 1 := by
    rintro ⟨Ω, _, P, _, q, ρ, h⟩
    by_contra hns
    obtain ⟨R, hR0, hR1, A, hAc, hA⟩ := exists_uncountable_pairwiseDisjoint_closedBall hns
    -- the points queried and recommended in `n` steps when every value seen is `0`
    let p : Ω → ℕ → ℕ → X := fun ω n t =>
      if t < n then q ω (List.replicate t 0) else ρ ω (List.replicate n 0)
    let H : X → ℕ → Set Ω := fun a n => {ω | ∃ t ∈ Finset.range (n + 1), p ω n t ∈ closedBall a R}
    -- a run that misses the ball around `a` fails on the tent function at `a`
    have key (a : X) : ∃ n, P (H a n)ᶜ < 1 := by
      let g : X → ℝ := fun y => max 0 (R - dist y a)
      have hg0 : ∀ y ∉ closedBall a R, g y = 0 := fun y hy =>
        max_eq_left (by rw [mem_closedBall] at hy; linarith)
      have hgR : ∀ y, g y ≤ R :=
        fun y => max_le hR0.le (by linarith [dist_nonneg (x := y) (y := a)])
      have hlip : LipschitzWith 1 g :=
        .const_max (.mk_one fun y z => by
          simpa [Real.dist_eq, abs_sub_comm] using dist_dist_dist_le_left y z a) 0
      have hsup : (⨆ y, g y) = R :=
        IsGreatest.csSup_eq ⟨⟨a, by simp [g, hR0.le]⟩, forall_mem_range.2 hgR⟩
      obtain ⟨n, hn⟩ := h g hlip (fun y => ⟨le_max_left _ _, (hgR y).trans hR1⟩) R hR0
      refine ⟨n, (measure_mono fun ω hω => ?_).trans_lt hn⟩
      have hp : ∀ t < n + 1, g (p ω n t) = 0 := fun t ht =>
        hg0 _ fun h => hω ⟨t, Finset.mem_range.2 ht, h⟩
      have hq : ∀ s < n, g (q ω (List.replicate s 0)) = 0 := fun s hs => by
        simpa [p, hs] using hp s (by omega)
      change g (ρ ω (observations (q ω) g n)) ≤ (⨆ y, g y) - R
      simpa [hsup, observations_eq_replicate hq, p] using (hp n (by omega)).le
    -- `A` is the union of the sets `S n`, so it is enough that each of them is countable
    let S : ℕ → Set X := fun n => {a | a ∈ A ∧ P (H a n)ᶜ < 1}
    suffices hS : ∀ n, (S n).Countable from hAc <| (countable_iUnion hS).mono fun a ha =>
      mem_iUnion.2 ((key a).imp fun n hn => (⟨ha, hn⟩ : a ∈ S n))
    intro n
    -- inside each `H a n`, a measurable set, of positive probability for `a ∈ S n`
    let K : X → Set Ω := fun a => (toMeasurable P (H a n)ᶜ)ᶜ
    have hKm : ∀ a, MeasurableSet (K a) := fun a => (measurableSet_toMeasurable _ _).compl
    have hKpos : ∀ a ∈ S n, P (K a) ≠ 0 := fun a ha => by
      rw [prob_compl_eq_one_sub (measurableSet_toMeasurable _ _), measure_toMeasurable]
      exact (tsub_pos_of_lt ha.2).ne'
    -- each outcome lies in at most `n + 1` of the sets `K a`, `a ∈ S n`
    have hsum : ∑' a : S n, P (K a) ≤ n + 1 := by
      refine CompleteLattice.summable.tsum_le_of_sum_le fun F => ?_
      simp_rw [← lintegral_indicator_one (hKm _)]
      rw [← lintegral_finsetSum F fun a _ => measurable_one.indicator (hKm a)]
      refine (lintegral_mono (g := fun _ => (n + 1 : ℝ≥0∞)) fun ω => ?_).trans (by simp)
      classical
      simp only [Set.indicator_apply, Pi.one_apply]
      rw [Finset.sum_boole]
      have hcard : (F.filter fun a => ω ∈ K a.1).card ≤ (Finset.range (n + 1)).card :=
        Finset.card_le_card_of_forall_subsingleton (fun (a : S n) t => p ω n t ∈ closedBall a.1 R)
          (fun a ha => compl_subset_comm.1 (subset_toMeasurable _ _) (Finset.mem_filter.1 ha).2)
          fun t _ a ha b hb => Subtype.ext (hA.elim_set a.2.1 b.2.1 _ ha.2 hb.2)
      rw [Finset.card_range] at hcard
      exact_mod_cast hcard
    have := Summable.countable_support_ennreal (hsum.trans_lt (by finiteness)).ne
    rwa [support_eq_univ fun a : S n => hKpos a a.2, countable_univ_iff] at this
  tfae_finish

end MathlibExt.SeparableOptimization
