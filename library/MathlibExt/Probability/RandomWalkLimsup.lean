/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RandomWalkTailMeasurability
public import Mathlib.MeasureTheory.MeasurableSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Data.EReal.Operations

/-!
# Limsup/liminf API for random-walk partial sums

For a sequence `X : ℕ → Ω → ℝ` of real random variables, write
`Sₙ(ω) = ∑_{i < n} Xᵢ(ω)` for the partial sums. This file collects the
`limsup`/`liminf` facts about `Sₙ` (as an `EReal`-valued sequence) that the
random-walk dichotomy needs:

* measurability of the partial sums and of their `limsup`/`liminf`;
* invariance of `limsup Sₙ` and `liminf Sₙ` under finitely supported
  permutations of the coordinates (on sequence space `(ℕ → ℝ)`);
* the one-step shift identities `limsup Sₙ = X₀ + limsup Sₙ ∘ shift` and
  the same for `liminf` (on sequence space);
* shift-invariance of the i.i.d. product measure `Measure.infinitePi`;
* the `0`/`1` criterion for an `EReal`-valued random variable to be
  almost surely constant, and the two conversions between
  `limsup Sₙ = ⊥` / `liminf Sₙ = ⊤` and convergence of `Sₙ` to `-∞` / `+∞`.

## Source

This formalizes the analytic preliminaries of the target "Theorem (Random
walk dichotomy)" (Lecture 23) in `v1/Atlas/TheoryOfProbability/targets.yaml`,
whose v1 formalization is
`v1/Atlas/TheoryOfProbability/code/RandomWalkDichotomyProof.lean`
(the covering lemma there is left unproved). The dichotomy itself is in
`MathlibExt.Probability.RandomWalkDichotomy`.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open MathlibExt.Probability.RandomWalkTailMeasurability (randomWalkPartialSum)

namespace MathlibExt.Probability.RandomWalkDichotomy

/-- **Limsup of a random walk.** For real-valued functions $X_0, X_1, \dots$ on a set $\Omega$ and
a point $\omega \in \Omega$, this is $\limsup_{n \to \infty} S_n(\omega)$, taken in the extended
reals $[-\infty, +\infty]$, where $S_n(\omega) = \sum_{i < n} X_i(\omega)$ is the $n$-th partial
sum. -/
noncomputable def randomWalkLimsup {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) : EReal :=
  Filter.limsup (fun n => ((randomWalkPartialSum X n ω : ℝ) : EReal)) Filter.atTop

/-- **Liminf of a random walk.** For real-valued functions $X_0, X_1, \dots$ on a set $\Omega$ and
a point $\omega \in \Omega$, this is $\liminf_{n \to \infty} S_n(\omega)$, taken in the extended
reals $[-\infty, +\infty]$, where $S_n(\omega) = \sum_{i < n} X_i(\omega)$ is the $n$-th partial
sum. -/
noncomputable def randomWalkLiminf {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) : EReal :=
  Filter.liminf (fun n => ((randomWalkPartialSum X n ω : ℝ) : EReal)) Filter.atTop

/-- **Shift of a real sequence.** The one-step shift sends a real sequence
$\omega = (\omega_0, \omega_1, \omega_2, \dots)$ to the sequence $(\omega_1, \omega_2, \dots)$
whose $i$-th term is $\omega_{i+1}$. -/
def shiftSeq (ω : ℕ → ℝ) : ℕ → ℝ := fun i => ω (i + 1)

/-- **Coordinate process on sequence space.** For $i \in \mathbb{N}$, the $i$-th coordinate is
the map $\mathbb{R}^{\mathbb{N}} \to \mathbb{R}$ sending a real sequence
$\omega = (\omega_0, \omega_1, \dots)$ to its $i$-th term $\omega_i$. -/
def coordSeq (i : ℕ) (ω : ℕ → ℝ) : ℝ := ω i

theorem partialSum_succ {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    randomWalkPartialSum X (n + 1) ω =
      randomWalkPartialSum X n ω + X n ω := by
  simp only [randomWalkPartialSum, Finset.sum_range_succ]

theorem partialSum_succ' {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    randomWalkPartialSum X (n + 1) ω =
      X 0 ω + randomWalkPartialSum (fun i ω' => X (i + 1) ω') n ω := by
  have h : randomWalkPartialSum X (n + 1) ω =
      (∑ i ∈ Finset.range n, X (i + 1) ω) + X 0 ω := by
    simp only [randomWalkPartialSum, Finset.sum_range_succ']
  rw [h]
  exact add_comm _ _

theorem measurable_partialSum {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable (fun ω => randomWalkPartialSum X n ω) :=
  Finset.measurable_sum (Finset.range n) (fun i _ => hX i)

theorem measurable_randomWalkLimsup {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) : Measurable (randomWalkLimsup X) := by
  apply Measurable.limsup
  intro n
  exact continuous_coe_real_ereal.measurable.comp (measurable_partialSum X hX n)

theorem measurable_randomWalkLiminf {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) : Measurable (randomWalkLiminf X) := by
  apply Measurable.liminf
  intro n
  exact continuous_coe_real_ereal.measurable.comp (measurable_partialSum X hX n)

/-- **Dropping the first term preserves the limsup.** For every sequence
$(u_n)_{n \in \mathbb{N}}$ of extended reals,
$\limsup_{n \to \infty} u_{n+1} = \limsup_{n \to \infty} u_n$. -/
theorem limsup_succ_eq {u : ℕ → EReal} :
    Filter.limsup (fun n => u (n + 1)) Filter.atTop = Filter.limsup u Filter.atTop :=
  Filter.limsup_nat_add u 1

/-- For every real $c$, translation $x \mapsto c + x$ is continuous on the extended reals
$[-\infty, +\infty]$. -/
private theorem continuous_coe_add (c : ℝ) : Continuous fun x : EReal => (c : EReal) + x :=
  continuous_iff_continuousAt.mpr fun x =>
    (EReal.continuousAt_add (p := ((c : EReal), x)) (Or.inl (EReal.coe_ne_top c))
      (Or.inl (EReal.coe_ne_bot c))).comp (continuousAt_const.prodMk continuousAt_id)

/-- **Limsup commutes with adding a constant.** For every real $c$ and every real sequence
$(u_n)$, with limits superior taken in the extended reals $[-\infty, +\infty]$,
$\limsup_{n \to \infty} (c + u_n) = c + \limsup_{n \to \infty} u_n$. -/
theorem limsup_add_const (c : ℝ) (u : ℕ → ℝ) :
    Filter.limsup (fun n => ((c + u n : ℝ) : EReal)) Filter.atTop =
      (c : EReal) + Filter.limsup (fun n => ((u n : ℝ) : EReal)) Filter.atTop := by
  have h := add_right_mono.map_limsup_of_continuousAt (F := Filter.atTop)
    (fun n => ((u n : ℝ) : EReal)) (continuous_coe_add c).continuousAt
  simpa only [Function.comp_def, EReal.coe_add] using h.symm

/-- **Liminf commutes with adding a constant.** For every real $c$ and every real sequence
$(u_n)$, with limits inferior taken in the extended reals $[-\infty, +\infty]$,
$\liminf_{n \to \infty} (c + u_n) = c + \liminf_{n \to \infty} u_n$. -/
theorem liminf_add_const (c : ℝ) (u : ℕ → ℝ) :
    Filter.liminf (fun n => ((c + u n : ℝ) : EReal)) Filter.atTop =
      (c : EReal) + Filter.liminf (fun n => ((u n : ℝ) : EReal)) Filter.atTop := by
  have h := add_right_mono.map_liminf_of_continuousAt (F := Filter.atTop)
    (fun n => ((u n : ℝ) : EReal)) (continuous_coe_add c).continuousAt
  simpa only [Function.comp_def, EReal.coe_add] using h.symm

/-- **One-step shift identity for the limsup of partial sums.** For a real sequence
$\omega = (\omega_0, \omega_1, \dots)$ write $S_n(\omega) = \sum_{i < n} \omega_i$, and let
$\theta\omega = (\omega_1, \omega_2, \dots)$ be the one-step shift. Then for every $\omega$,
$\limsup_{n \to \infty} S_n(\omega) = \omega_0 + \limsup_{n \to \infty} S_n(\theta\omega)$,
where both limits superior are taken in the extended reals $[-\infty, +\infty]$. -/
theorem limsup_shift (ω : ℕ → ℝ) :
    randomWalkLimsup coordSeq ω =
      (ω 0 : EReal) + randomWalkLimsup coordSeq (shiftSeq ω) := by
  rw [randomWalkLimsup, ← limsup_succ_eq]
  simp only [partialSum_succ' coordSeq _ ω]
  exact limsup_add_const (ω 0) fun n => randomWalkPartialSum coordSeq n (shiftSeq ω)

/-- **One-step shift identity for the liminf of the partial sums.** For a real sequence
$\omega = (\omega_0, \omega_1, \dots)$ write $S_n(\omega) = \sum_{i<n} \omega_i$, and let
$\omega'$ be its shift, $\omega'_i = \omega_{i+1}$. Then, with limits inferior taken in
$[-\infty, +\infty]$, we have
$\liminf_{n \to \infty} S_n(\omega) = \omega_0 + \liminf_{n \to \infty} S_n(\omega')$. -/
theorem liminf_shift (ω : ℕ → ℝ) :
    randomWalkLiminf coordSeq ω =
      (ω 0 : EReal) + randomWalkLiminf coordSeq (shiftSeq ω) := by
  rw [randomWalkLiminf, ← Filter.liminf_nat_add _ 1]
  simp only [partialSum_succ' coordSeq _ ω]
  exact liminf_add_const (ω 0) fun n => randomWalkPartialSum coordSeq n (shiftSeq ω)

/-- **Partial sums are unchanged by permuting the first coordinates.** Let $\sigma$ be a
permutation of $\mathbb{N}$ with $\sigma(m) = m$ for every $m \ge N$. Then for every real
sequence $(\omega_i)_{i \in \mathbb{N}}$ and every $n \ge N$,
$\sum_{i < n} \omega_{\sigma(i)} = \sum_{i < n} \omega_i$. -/
theorem partialSum_comp_perm_eq {σ : Equiv.Perm ℕ} {N : ℕ}
    (hσ : ∀ m, m ≥ N → σ m = m) {ω : ℕ → ℝ} {n : ℕ} (hn : n ≥ N) :
    randomWalkPartialSum coordSeq n (ω ∘ ⇑σ) =
      randomWalkPartialSum coordSeq n ω := by
  refine σ.sum_comp (Finset.range n) ω fun i hi => ?_
  exact Finset.mem_range.mpr (lt_of_not_ge fun h => hi (hσ i (hn.trans h)))

/-- A permutation $\sigma$ of $\mathbb{N}$ that moves only finitely many points fixes every point
from some $N$ on: there is $N$ with $\sigma(m) = m$ for all $m \ge N$. -/
private theorem exists_forall_ge_perm_fixed {σ : Equiv.Perm ℕ}
    (hσ : Set.Finite {n : ℕ | σ n ≠ n}) : ∃ N, ∀ m, m ≥ N → σ m = m :=
  Filter.eventually_atTop.mp (Nat.cofinite_eq_atTop ▸ Filter.eventually_cofinite.mpr hσ)

/-- **Finite permutations do not change the limsup of the partial sums.** Let $\sigma$ be a
permutation of $\mathbb{N}$ that moves only finitely many points. For every real sequence
$\omega = (\omega_0, \omega_1, \dots)$, the limit superior in $[-\infty, +\infty]$ of the partial
sums $\sum_{i<n} \omega_{\sigma(i)}$ equals the limit superior of the partial sums
$\sum_{i<n} \omega_i$. -/
theorem limsup_comp_perm {σ : Equiv.Perm ℕ} (hσ : Set.Finite {n : ℕ | σ n ≠ n})
    (ω : ℕ → ℝ) :
    randomWalkLimsup coordSeq (ω ∘ ⇑σ) = randomWalkLimsup coordSeq ω := by
  obtain ⟨N, hfix⟩ := exists_forall_ge_perm_fixed hσ
  apply Filter.limsup_congr
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  rw [partialSum_comp_perm_eq hfix hn]

/-- **Finite permutations do not change the liminf of the partial sums.** Let $\sigma$ be a
permutation of $\mathbb{N}$ that moves only finitely many points. For every real sequence
$\omega = (\omega_0, \omega_1, \dots)$, the limit inferior in $[-\infty, +\infty]$ of the partial
sums $\sum_{i<n} \omega_{\sigma(i)}$ equals the limit inferior of the partial sums
$\sum_{i<n} \omega_i$. -/
theorem liminf_comp_perm {σ : Equiv.Perm ℕ} (hσ : Set.Finite {n : ℕ | σ n ≠ n})
    (ω : ℕ → ℝ) :
    randomWalkLiminf coordSeq (ω ∘ ⇑σ) = randomWalkLiminf coordSeq ω := by
  obtain ⟨N, hfix⟩ := exists_forall_ge_perm_fixed hσ
  apply Filter.liminf_congr
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  rw [partialSum_comp_perm_eq hfix hn]

/-- **Shift invariance of the i.i.d. product measure.** Let $\rho$ be a probability measure on
$\mathbb{R}$, and let $\rho^{\otimes \mathbb{N}}$ be the product measure on the sequence space
$\mathbb{R}^{\mathbb{N}}$. The image of $\rho^{\otimes \mathbb{N}}$ under the one-step shift
$(\omega_0, \omega_1, \dots) \mapsto (\omega_1, \omega_2, \dots)$ is
$\rho^{\otimes \mathbb{N}}$. -/
theorem map_shiftSeq_infinitePi (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    (Measure.infinitePi (fun _ : ℕ => ρ)).map shiftSeq =
      Measure.infinitePi (fun _ : ℕ => ρ) := by
  -- Restrict to the positive indices, then reindex them by the naturals.
  let e := Equiv.ofInjective Nat.succ Nat.succ_injective
  let r := MeasurableEquiv.piCongrLeft (fun _ : Set.range Nat.succ => ℝ) e
  change (Measure.infinitePi (fun _ : ℕ => ρ)).map
    (r.symm ∘ (Set.range Nat.succ).domRestrict) = _
  rw [← Measure.map_map r.symm.measurable (Set.measurable_restrict _),
    Measure.infinitePi_map_restrict', MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq]
  exact (Measure.infinitePi_map_piCongrLeft (fun _ : Set.range Nat.succ => ρ) e).symm

/-- **Zero–one sublevel sets force an almost surely constant variable.** Let $\mu$ be a
probability measure on $\Omega$ and let $F : \Omega \to [-\infty, +\infty]$ be measurable. If
for every real $a$ the set $\{\omega : F(\omega) \le a\}$ has $\mu$-measure $0$ or $1$, then
there is $c \in [-\infty, +\infty]$ with $F = c$ $\mu$-almost everywhere. -/
theorem exists_ae_eq_const_of_forall_le_zero_or_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω → EReal}
    (hF : Measurable F)
    (h01 : ∀ a : ℝ, μ {ω | F ω ≤ (a : EReal)} = 0 ∨ μ {ω | F ω ≤ (a : EReal)} = 1) :
    ∃ c : EReal, ∀ᵐ ω ∂μ, F ω = c := by
  -- Rational sublevel sets separate points, including both infinite endpoints.
  let cuts := Set.range fun q : ℚ => Set.Iic ((q : ℝ) : EReal)
  have : HasCountableSeparatingOn EReal (· ∈ cuts) Set.univ := by
    refine ⟨⟨cuts, Set.countable_range _, fun _ h => h, fun x _ y _ h => ?_⟩⟩
    exact le_antisymm
      (EReal.le_of_forall_lt_ratCast_imp_le fun q hq => (h _ ⟨q, rfl⟩).mpr hq.le)
      (EReal.le_of_forall_lt_ratCast_imp_le fun q hq => (h _ ⟨q, rfl⟩).mp hq.le)
  refine exists_eventuallyEq_const_of_forall_separating (l := ae μ) (· ∈ cuts) ?_
  rintro _ ⟨q, rfl⟩
  rcases h01 (q : ℝ) with h | h
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.mp h)
  · exact Or.inl ((mem_ae_iff_prob_eq_one (hF measurableSet_Iic)).mpr h)

/-- **Limsup minus infinity forces divergence to minus infinity.** Let $(S_n)$ be a sequence of
real numbers. If $\limsup_{n \to \infty} S_n = -\infty$ in the extended reals, then
$S_n \to -\infty$ as $n \to \infty$. -/
theorem tendsto_atBot_of_limsup_eq_bot {S : ℕ → ℝ}
    (h : Filter.limsup (fun n => ((S n : ℝ) : EReal)) Filter.atTop = ⊥) :
    Tendsto S Filter.atTop Filter.atBot := by
  exact EReal.tendsto_coe_nhds_bot_iff.mp (tendsto_of_le_liminf_of_limsup_le bot_le h.le)

/-- **A sequence tending to $-\infty$ has limsup $-\infty$.** Let $(S_n)_{n \in \mathbb{N}}$
be a sequence of real numbers with $S_n \to -\infty$ as $n \to \infty$. Then the limit
superior of $(S_n)$, taken in the extended reals $[-\infty, +\infty]$, equals $-\infty$. -/
theorem limsup_eq_bot_of_tendsto_atBot {S : ℕ → ℝ}
    (h : Tendsto S Filter.atTop Filter.atBot) :
    Filter.limsup (fun n => ((S n : ℝ) : EReal)) Filter.atTop = ⊥ := by
  exact (EReal.tendsto_coe_nhds_bot_iff.mpr h).limsup_eq

/-- **Liminf plus infinity forces divergence to plus infinity.** Let $(S_n)$ be a sequence of real
numbers. If $\liminf_{n \to \infty} S_n = +\infty$ in the extended reals, then $S_n \to +\infty$ as
$n \to \infty$. -/
theorem tendsto_atTop_of_liminf_eq_top {S : ℕ → ℝ}
    (h : Filter.liminf (fun n => ((S n : ℝ) : EReal)) Filter.atTop = ⊤) :
    Tendsto S Filter.atTop Filter.atTop := by
  exact EReal.tendsto_coe_nhds_top_iff.mp (tendsto_of_le_liminf_of_limsup_le h.ge le_top)

/-- **A real sequence tending to $+\infty$ has liminf $+\infty$.** If a real sequence $(S_n)$
tends to $+\infty$, then its limit inferior in the extended reals $[-\infty, +\infty]$ is
$+\infty$. -/
theorem liminf_eq_top_of_tendsto_atTop {S : ℕ → ℝ}
    (h : Tendsto S Filter.atTop Filter.atTop) :
    Filter.liminf (fun n => ((S n : ℝ) : EReal)) Filter.atTop = ⊤ := by
  exact (EReal.tendsto_coe_nhds_top_iff.mpr h).liminf_eq

/-- **The event of drift to $+\infty$ on sequence space is measurable.** Equip
$\mathbb{R}^{\mathbb{N}}$ with its product σ-algebra and write
$S_n(\omega) = \sum_{i < n} \omega_i$. The set of $\omega \in \mathbb{R}^{\mathbb{N}}$ with
$S_n(\omega) \to +\infty$ as $n \to \infty$ is measurable. -/
theorem measurableSet_coord_driftsToTop :
    MeasurableSet {ω : ℕ → ℝ |
      Tendsto (fun n => randomWalkPartialSum coordSeq n ω) Filter.atTop Filter.atTop} :=
  measurableSet_tendsto Filter.atTop (fun n =>
    measurable_partialSum coordSeq (fun i => measurable_pi_apply i) n)

/-- **The event of drift to $-\infty$ on sequence space is measurable.** Equip
$\mathbb{R}^{\mathbb{N}}$ with its product σ-algebra and write
$S_n(\omega) = \sum_{i < n} \omega_i$. The set of $\omega \in \mathbb{R}^{\mathbb{N}}$ with
$S_n(\omega) \to -\infty$ as $n \to \infty$ is measurable. -/
theorem measurableSet_coord_driftsToBot :
    MeasurableSet {ω : ℕ → ℝ |
      Tendsto (fun n => randomWalkPartialSum coordSeq n ω) Filter.atTop Filter.atBot} :=
  measurableSet_tendsto Filter.atBot (fun n =>
    measurable_partialSum coordSeq (fun i => measurable_pi_apply i) n)

/-- **The oscillation event on sequence space is measurable.** Equip $\mathbb{R}^{\mathbb{N}}$ with
its product σ-algebra and write $S_n(\omega) = \sum_{i < n} \omega_i$. The set of
$\omega \in \mathbb{R}^{\mathbb{N}}$ with $\limsup_{n \to \infty} S_n(\omega) = +\infty$ and
$\liminf_{n \to \infty} S_n(\omega) = -\infty$ (limits taken in the extended reals) is
measurable. -/
theorem measurableSet_coord_oscillates :
    MeasurableSet {ω : ℕ → ℝ |
      randomWalkLimsup coordSeq ω = ⊤ ∧ randomWalkLiminf coordSeq ω = ⊥} := by
  rw [Set.ofPred_and]
  apply MeasurableSet.inter
  · exact (measurable_randomWalkLimsup coordSeq (fun i => measurable_pi_apply i))
      (measurableSet_singleton ⊤)
  · exact (measurable_randomWalkLiminf coordSeq (fun i => measurable_pi_apply i))
      (measurableSet_singleton ⊥)

/-- **The zero-sequence event is measurable.** In the sequence space $\mathbb{R}^{\mathbb{N}}$ with
its product σ-algebra, the set of sequences $\omega$ with $\omega_i = 0$ for every $i$ is
measurable. -/
theorem measurableSet_coord_forall_eq_zero :
    MeasurableSet {ω : ℕ → ℝ | ∀ i, ω i = 0} := by
  have : {ω : ℕ → ℝ | ∀ i, ω i = 0} = ⋂ i, (fun ω : ℕ → ℝ => ω i) ⁻¹' {0} := by
    ext ω
    simp
  rw [this]
  exact MeasurableSet.iInter fun i => measurable_pi_apply i (measurableSet_singleton 0)

/-- **Vanishing steps give a convergent random walk.** Let $\mu$ be a measure on $\Omega$ and
let $X_0, X_1, \dots$ be real-valued functions on $\Omega$, with partial sums
$S_n = \sum_{i<n} X_i$. If for $\mu$-almost every $\omega$ we have $X_i(\omega) = 0$ for all
$i$, then for $\mu$-almost every $\omega$ the sequence $S_n(\omega)$ converges to a finite real
limit. -/
theorem convergesFinite_of_ae_forall_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (h : ∀ᵐ ω ∂μ, ∀ i, X i ω = 0) :
    ∀ᵐ ω ∂μ, ∃ l : ℝ, Tendsto (fun n => randomWalkPartialSum X n ω) Filter.atTop
      (𝓝 l) := by
  filter_upwards [h] with ω hω
  refine ⟨0, ?_⟩
  have hsum : ∀ n, randomWalkPartialSum X n ω = 0 := by
    intro n
    simp only [randomWalkPartialSum]
    exact Finset.sum_eq_zero fun i _ => hω i
  simp only [hsum]
  exact tendsto_const_nhds

/-- **The convergence event on sequence space is measurable.** Equip $\mathbb{R}^{\mathbb{N}}$
with its product σ-algebra and write $S_n(\omega) = \sum_{i < n} \omega_i$. The set of
$\omega \in \mathbb{R}^{\mathbb{N}}$ for which $S_n(\omega)$ converges to a finite real limit as
$n \to \infty$ is measurable. -/
theorem measurableSet_coord_convergesFinite :
    MeasurableSet {ω : ℕ → ℝ | ∃ l : ℝ,
      Tendsto (fun n => randomWalkPartialSum coordSeq n ω) Filter.atTop (𝓝 l)} :=
  MeasureTheory.measurableSet_exists_tendsto (fun n =>
    measurable_partialSum coordSeq (fun i => measurable_pi_apply i) n)

end MathlibExt.Probability.RandomWalkDichotomy
