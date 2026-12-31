/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.StochasticApproximation.SampledQLearningNoise
public import CSLibExt.MachineLearning.StochasticApproximation.UndiscountedQMap
public import CSLibExt.MachineLearning.StochasticApproximation.ScaledIterate

/-!
# Undiscounted Q-learning on the nonterminal pairs

In a stochastic shortest path problem with a cost-free absorbing state $\bar s$ and finite
nonempty sets $U(s)$ of available actions, Q-learning updates every pair $i = (s, a)$ with
$a \in U(s)$ by
$$
Q_{t+1}(s, a) = Q_t(s, a) + \alpha_i(t)\Bigl(C_i(t) + \min_{a' \in U(Y_i(t))} Q_t(Y_i(t), a')
- Q_t(s, a)\Bigr),
$$
with a sampled cost $C_i(t)$ and next state $Y_i(t)$ independent of the past. This module reduces
the iteration to the pairs $(s, a)$ with $s \ne \bar s$.

* `minAvailable`: the minimum over the available actions.
* `isCenteredNoise_congr_ae`: centred noise does not depend on null sets.
* `undiscountedQ_reduction`: the pairs at $\bar s$ stay at $0$ almost surely, and on the other
  pairs the update is the asynchronous iteration of the map of `undiscountedQMap` with centred
  noise.
* `tendsto_of_tendsto_nonterminal`: convergence on all pairs from the nonterminal ones.

## Proof

At the pairs at $\bar s$ the cost is $0$ and the next state is $\bar s$ almost surely, so by
induction these pairs stay at $0$. On the other pairs the noise is almost surely the centred
sampled target of `isCenteredNoise_centredTarget`, with the summary of `minNonterminal`.

## References

* J. N. Tsitsiklis, *Asynchronous Stochastic Approximation and Q-Learning*, Machine Learning 16
  (1994), Section 7.
-/

@[expose] public section

open MeasureTheory Filter Topology Set ProbabilityTheory

open Cslib.MachineLearning.StochasticApproximation.AsyncIteration
open Cslib.MachineLearning.StochasticApproximation.NoiseAveraging
open Cslib.MachineLearning.StochasticApproximation.ScaledIterate
open Cslib.MachineLearning.StochasticApproximation.SampledNoise
open Cslib.Algorithms.Lean.MarkovDecision

namespace Cslib.MachineLearning.StochasticApproximation.QLearning

variable {S A : Type*}

/-- **Minimum over the available actions. For finite nonempty sets $U(s)$ of actions available
at each state $s$, a vector $q$ indexed by the pairs $(s, a)$ with $a \in U(s)$, and a state $s$:
$\min_{a \in U(s)} q(s, a)$.**

Source: introduced here, as notation. -/
noncomputable def minAvailable (U : S → Finset A) (hU : ∀ s, (U s).Nonempty)
    (q : {p : S × A // p.2 ∈ U p.1} → ℝ) (s : S) : ℝ :=
  (U s).attach.inf' (hU s).attach fun a ↦ q ⟨(s, a.1), a.2⟩

/-- **Centred noise is unchanged almost everywhere. If $w$ is centred noise given a
sub-σ-algebra $\mathcal G$ with envelope $B$ and $w' = w$ almost everywhere, then $w'$ is centred
noise given $\mathcal G$ with envelope $B$.**

Source: derived here. -/
theorem isCenteredNoise_congr_ae {Ω : Type*} {𝒢 m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {w w' B : Ω → ℝ} (hw : IsCenteredNoise 𝒢 μ w B) (h : w =ᵐ[μ] w') :
    IsCenteredNoise 𝒢 μ w' B := by
  have h2 : (fun ω ↦ ENNReal.ofReal (w ω ^ 2)) =ᵐ[μ] fun ω ↦ ENNReal.ofReal (w' ω ^ 2) :=
    h.mono fun ω hω ↦ by simp only [hω]
  have h1 : (fun ω ↦ ENNReal.ofReal (w ω)) =ᵐ[μ] fun ω ↦ ENNReal.ofReal (w' ω) :=
    h.mono fun ω hω ↦ by simp only [hω]
  have hn : (fun ω ↦ ENNReal.ofReal (-w ω)) =ᵐ[μ] fun ω ↦ ENNReal.ofReal (-w' ω) :=
    h.mono fun ω hω ↦ by simp only [hω]
  exact ⟨(condLExp_congr_ae h2).symm.le.trans hw.condLExp_sq_le,
    (condLExp_congr_ae h1).symm.trans (hw.condLExp_pos_eq_neg.trans (condLExp_congr_ae hn))⟩

variable [Fintype S] [DecidableEq S] {sbar : S} {U : S → Finset A}

omit [Fintype S] [DecidableEq S] in
-- the minimum over the available actions is measurable in the vector and the state
private theorem measurable_minAvailable [Finite {p : S × A // p.2 ∈ U p.1}] [Countable S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (hU : ∀ s, (U s).Nonempty) :
    Measurable fun x : ({p : S × A // p.2 ∈ U p.1} → ℝ) × S ↦ minAvailable U hU x.1 x.2 :=
  measurable_from_prod_countable_left fun s ↦ (Continuous.finset_inf'_apply (hU s).attach
    (f := fun (a : {x // x ∈ U s}) (q : {p : S × A // p.2 ∈ U p.1} → ℝ) ↦ q ⟨(s, a.1), a.2⟩)
    fun _ _ ↦ continuous_apply _).measurable

/-- **The undiscounted Q-learning iteration on the nonterminal pairs. Let $S$ be a finite set of
states with decidable equality, all of whose subsets are measurable, containing a state $\bar s$;
let each state $s$ have a finite nonempty set $U(s)$ of actions, and let $p(s, a, s')$ be transition
probabilities. For each pair $(s, a)$ with $a \in U(s)$ let $\kappa_{s,a}$ be a probability measure
on $\mathbb R \times S$, the joint law of the cost and the next state, whose cost has a finite
second moment and mean $\bar c(s, a)$ and whose next state has law $p(s, a, \cdot)$. The state
$\bar s$ is absorbing and cost-free: $p(\bar s, a, \bar s) = 1$ and the cost under
$\kappa_{\bar s, a}$ is $0$ almost surely, for every $a \in U(\bar s)$. On a probability space with
a filtration $(\mathcal F_t)$, let $Q_0$, indexed by the pairs $(s, a)$ with $a \in U(s)$, be
$\mathcal F_0$-measurable with $Q_0(\bar s, a) = 0$; for every time $t$ and pair $i$, let the step
$\alpha_i(t)$ be $\mathcal F_t$-measurable and the sample $(C_i(t), Y_i(t))$ be
$\mathcal F_{t+1}$-measurable with law $\kappa_i$ and independent of $\mathcal F_t$. Let
$Q_{t+1}(i) = Q_t(i) + \alpha_i(t)(C_i(t) + m_t(Y_i(t)) - Q_t(i))$, where
$m_t(s') = \min_{a' \in U(s')} Q_t(s', a')$. Then almost surely $Q_t(\bar s, a) = 0$ for every time
$t$ and every $a \in U(\bar s)$, and the restriction $x_t$ of $Q_t$ to the pairs $(s, a)$ with
$s \ne \bar s$ is adapted and follows the asynchronous iteration of the undiscounted Q-learning map
$H$, with the steps $\alpha$, no delays and a noise $w$, $\mathcal F_{t+1}$-measurable and centred
given $\mathcal F_t$ with envelope $A + 2 M_t^2$ for a constant $A$, where $M_t$ is the largest
$|x_u(j)|$ over all times $u \le t$ and pairs $j$.**

Source: derived here. -/
theorem undiscountedQ_reduction [MeasurableSpace S] [MeasurableSingletonClass S]
    (hU : ∀ s, (U s).Nonempty) {p : S → A → S → ℝ}
    {c : S → A → ℝ} {κ : S → A → Measure (ℝ × S)}
    (hκ : ∀ s a, a ∈ U s → IsProbabilityMeasure (κ s a))
    (hκ2 : ∀ s a, a ∈ U s → Integrable (fun z : ℝ × S ↦ z.1 ^ 2) (κ s a))
    (hκc : ∀ s a, a ∈ U s → ∫ z, z.1 ∂(κ s a) = c s a)
    (hκp : ∀ s a, a ∈ U s → ∀ s', (κ s a).real (univ ×ˢ {s'}) = p s a s')
    (habs : ∀ a ∈ U sbar, p sbar a sbar = 1) (hfree : ∀ a ∈ U sbar, ∀ᵐ z ∂(κ sbar a), z.1 = 0)
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {Q : ℕ → Ω → {p : S × A // p.2 ∈ U p.1} → ℝ}
    {α C : {p : S × A // p.2 ∈ U p.1} → ℕ → Ω → ℝ} {Y : {p : S × A // p.2 ∈ U p.1} → ℕ → Ω → S}
    (hQ0 : Measurable[ℱ 0] (Q 0)) (hQ0s : ∀ ω i, i.1.1 = sbar → Q 0 ω i = 0)
    (hα : ∀ i t, Measurable[ℱ t] (α i t))
    (hCY : ∀ i t, Measurable[ℱ (t + 1)] fun ω ↦ (C i t ω, Y i t ω))
    (hlaw : ∀ i t, μ.map (fun ω ↦ (C i t ω, Y i t ω)) = κ i.1.1 i.1.2)
    (hind : ∀ i t,
      Indep (ℱ t) (MeasurableSpace.comap (fun ω ↦ (C i t ω, Y i t ω)) inferInstance) μ)
    (hQ : ∀ t ω i, Q (t + 1) ω i =
      Q t ω i + α i t ω * (C i t ω + minAvailable U hU (Q t ω) (Y i t ω) - Q t ω i)) :
    (∀ᵐ ω ∂μ, ∀ t (i : {p : S × A // p.2 ∈ U p.1}), i.1.1 = sbar → Q t ω i = 0) ∧
    (∀ t, Measurable[ℱ t] fun ω (j : {i : {p : S × A // p.2 ∈ U p.1} // i.1.1 ≠ sbar}) ↦
      Q t ω j.1) ∧
    ∃ (w : {i : {p : S × A // p.2 ∈ U p.1} // i.1.1 ≠ sbar} → ℕ → Ω → ℝ) (Ae : ℝ),
      IsAsyncIteration (undiscountedQMap sbar U hU p c) (fun j ↦ α j.1) w (fun _ _ t _ ↦ t)
        (fun t ω j ↦ Q t ω j.1) ∧
      (∀ j t, StronglyMeasurable[ℱ (t + 1)] (w j t)) ∧
      ∀ j t, IsCenteredNoise (ℱ t) μ (w j t)
        fun ω ↦ Ae + 2 * runMax (fun _ ↦ 1)
          (fun u (j : {i : {p : S × A // p.2 ∈ U p.1} // i.1.1 ≠ sbar}) ↦ Q u ω j.1) t ^ 2 := by
  have : Finite {p : S × A // p.2 ∈ U p.1} :=
    Finite.of_injective (fun x ↦ (⟨x.1.1, ⟨x.1.2, x.2⟩⟩ : Σ s, U s)) fun x y h ↦ by
      simp only [Sigma.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      ext
      · exact h1
      · exact (Subtype.heq_iff_coe_eq (by simp [h1])).1 h2
  have := Fintype.ofFinite {p : S × A // p.2 ∈ U p.1}
  -- at the absorbing state the cost is `0` and the next state is `sbar`, almost surely
  have hCz : ∀ (i : {p : S × A // p.2 ∈ U p.1}), i.1.1 = sbar → ∀ t,
      ∀ᵐ ω ∂μ, C i t ω = 0 ∧ Y i t ω = sbar := by
    intro i hi t
    have hmeas : Measurable fun ω ↦ (C i t ω, Y i t ω) := (hCY i t).mono (ℱ.le _) le_rfl
    have ha : i.1.2 ∈ U sbar := hi ▸ i.2
    have := hκ sbar i.1.2 ha
    have h2 : ∀ᵐ z ∂(κ sbar i.1.2), z.2 = sbar := by
      have hone : κ sbar i.1.2 (univ ×ˢ {sbar}) = 1 := by
        have h := (hκp sbar _ ha sbar).trans (habs _ ha)
        rwa [measureReal_def, ENNReal.toReal_eq_one_iff] at h
      have h0 := (prob_compl_eq_zero_iff (MeasurableSet.univ.prod
        (measurableSet_singleton sbar))).2 hone
      rw [ae_iff]
      refine measure_mono_null (fun z hz ↦ ?_) h0
      simp only [mem_ofPred_eq] at hz
      simp [hz]
    have hk : ∀ᵐ z ∂(κ i.1.1 i.1.2), z.1 = 0 ∧ z.2 = sbar := by
      rw [hi]
      exact (hfree _ ha).and h2
    rw [← hlaw i t] at hk
    exact ae_of_ae_map hmeas.aemeasurable hk
  have hE : ∀ᵐ ω ∂μ, ∀ t (i : {p : S × A // p.2 ∈ U p.1}), i.1.1 = sbar →
      C i t ω = 0 ∧ Y i t ω = sbar := by
    rw [ae_all_iff]
    intro t
    rw [ae_all_iff]
    intro i
    by_cases hi : i.1.1 = sbar
    · filter_upwards [hCz i hi t] with ω hω _ using hω
    · exact Eventually.of_forall fun ω h ↦ absurd h hi
  -- so the pairs at the absorbing state stay at `0`
  have hzero : ∀ᵐ ω ∂μ, ∀ t (i : {p : S × A // p.2 ∈ U p.1}), i.1.1 = sbar → Q t ω i = 0 := by
    filter_upwards [hE] with ω hω
    intro t
    induction t with
    | zero => exact fun i hi ↦ hQ0s ω i hi
    | succ t ih =>
      intro i hi
      obtain ⟨hC0, hY0⟩ := hω t i hi
      have hm : minAvailable U hU (Q t ω) sbar = 0 := by
        unfold minAvailable
        obtain ⟨a, ha⟩ := (hU sbar).attach
        apply le_antisymm
        · exact (Finset.inf'_le _ ha).trans_eq (ih _ rfl)
        · exact Finset.le_inf' _ _ fun b _ ↦ (ih _ rfl).ge
      rw [hQ, ih i hi, hC0, hY0, hm]
      ring
  -- the iterates are adapted
  have hminm := measurable_minAvailable (S := S) (A := A) (U := U) hU
  have hQm : ∀ t, Measurable[ℱ t] (Q t) := by
    intro t
    induction t with
    | zero => exact hQ0
    | succ t ih =>
      have hle := ℱ.mono (Nat.le_succ t)
      refine @Measurable.of_eval _ _ _ (ℱ (t + 1)) _ _ fun i ↦ ?_
      simp_rw [hQ t _ i]
      have hQt : Measurable[ℱ (t + 1)] (Q t) := ih.mono hle le_rfl
      have hC : Measurable[ℱ (t + 1)] (C i t) := (hCY i t).fst
      have hY : Measurable[ℱ (t + 1)] (Y i t) := (hCY i t).snd
      have hmn : Measurable[ℱ (t + 1)] fun ω ↦ minAvailable U hU (Q t ω) (Y i t ω) :=
        hminm.comp (hQt.prodMk hY)
      exact (measurable_pi_apply i).comp hQt |>.add (((hα i t).mono hle le_rfl).mul
        ((hC.add hmn).sub ((measurable_pi_apply i).comp hQt)))
  -- the iteration on the nonterminal pairs
  set g := minNonterminal sbar U hU with hg
  set x : ℕ → Ω → {i : {p : S × A // p.2 ∈ U p.1} // i.1.1 ≠ sbar} → ℝ :=
    fun t ω j ↦ Q t ω j.1 with hxdef
  set F := undiscountedQMap sbar U hU p c with hFdef
  set w : {i : {p : S × A // p.2 ∈ U p.1} // i.1.1 ≠ sbar} → ℕ → Ω → ℝ :=
    fun j t ω ↦ C j.1 t ω + minAvailable U hU (Q t ω) (Y j.1 t ω) - F (x t ω) j with hwdef
  have hx : IsAsyncIteration F (fun j ↦ α j.1) w (fun _ _ t _ ↦ t) x := by
    intro t ω j
    have hd : delayedState x (fun _ _ t _ ↦ t) j t ω = x t ω := rfl
    rw [hd]
    simp only [hxdef, hwdef]
    rw [hQ]
    ring
  have hxm : ∀ t, Measurable[ℱ t] (x t) := fun t ↦
    @Measurable.of_eval _ _ _ (ℱ t) _ _ fun j ↦ (measurable_pi_apply j.1).comp (hQm t)
  have hgm := measurable_minNonterminal (S := S) (A := A) (sbar := sbar) (U := U) hU
  have hFj : ∀ j, Measurable fun q ↦ F q j := fun j ↦
    measurable_const.add (Finset.measurable_sum _ fun s' _ ↦ (hgm s').const_mul _)
  have hFm : Measurable F := measurable_pi_iff.2 hFj
  -- the minimum over the available actions at the next state is the summary, almost surely
  have hmin_eq : ∀ᵐ ω ∂μ, ∀ t (y : S), minAvailable U hU (Q t ω) y = g (x t ω) y := by
    filter_upwards [hzero] with ω hz t y
    by_cases hy : y = sbar
    · subst hy
      simp only [hg, minNonterminal, ↓reduceDIte]
      unfold minAvailable
      obtain ⟨a, ha⟩ := (hU y).attach
      apply le_antisymm
      · exact (Finset.inf'_le _ ha).trans_eq (hz t _ rfl)
      · exact Finset.le_inf' _ _ fun b _ ↦ (hz t _ rfl).ge
    · simp only [hg, minNonterminal, hy, ↓reduceDIte, minAvailable, hxdef]
  -- the noise is the centred sampled target, almost surely
  set Ae := ∑ j : {i : {p : S × A // p.2 ∈ U p.1} // i.1.1 ≠ sbar},
    2 * ∫ z, (z.1 - ∫ y, y.1 ∂(κ j.1.1.1 j.1.1.2)) ^ 2 ∂(κ j.1.1.1 j.1.1.2)
  have hwn : ∀ j t, IsCenteredNoise (ℱ t) μ (w j t)
      fun ω ↦ Ae + 2 * runMax (fun _ ↦ 1) (fun u ↦ x u ω) t ^ 2 := by
    intro j t
    have := hκ j.1.1.1 j.1.1.2 j.1.2
    have h := isCenteredNoise_centredTarget (ℱ.le t) (hxm t) ((hCY j.1 t).mono (ℱ.le _) le_rfl)
      (hlaw j.1 t) (hind j.1 t) (hκ2 _ _ j.1.2) zero_le_one le_rfl (g := g) hgm
      (abs_minNonterminal_le hU)
    have h' := isCenteredNoise_of_envelope_le h (B' := fun ω ↦
        Ae + 2 * runMax (fun _ ↦ 1) (fun u ↦ x u ω) t ^ 2) fun ω ↦ by
      have hσ : ∀ k : {i : {p : S × A // p.2 ∈ U p.1} // i.1.1 ≠ sbar},
          0 ≤ 2 * ∫ z, (z.1 - ∫ y, y.1 ∂(κ k.1.1.1 k.1.1.2)) ^ 2 ∂(κ k.1.1.1 k.1.1.2) :=
        fun k ↦ mul_nonneg zero_le_two (integral_nonneg fun z ↦ sq_nonneg _)
      have h1 := Finset.single_le_sum (fun k _ ↦ hσ k) (Finset.mem_univ j)
      have h2 : ‖x t ω‖ ≤ runMax (fun _ ↦ 1) (fun u ↦ x u ω) t := by
        rw [← weightedMaxNorm_one_eq_norm]
        exact weightedMaxNorm_le_runMax (fun _ ↦ 1) (fun u ↦ x u ω) (le_refl t)
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      linarith
    refine isCenteredNoise_congr_ae h' ?_
    filter_upwards [hmin_eq] with ω hω
    simp only [hwdef, centredTarget, hFdef, undiscountedQMap, hκc _ _ j.1.2, hκp _ _ j.1.2, hω t,
      one_mul]
    ring
  have hw_meas : ∀ j t, StronglyMeasurable[ℱ (t + 1)] (w j t) := by
    intro j t
    have hle := ℱ.mono (Nat.le_succ t)
    have hmn : Measurable[ℱ (t + 1)] fun ω ↦ minAvailable U hU (Q t ω) (Y j.1 t ω) :=
      hminm.comp (((hQm t).mono hle le_rfl).prodMk (hCY j.1 t).snd)
    exact (((hCY j.1 t).fst.add hmn).sub
      ((hFj j).comp ((hxm t).mono hle le_rfl))).stronglyMeasurable
  exact ⟨hzero, hxm, w, Ae, hx, hw_meas, hwn⟩

omit [Fintype S] [DecidableEq S] in
/-- **Convergence from the nonterminal pairs. For a set of states, a state $\bar s$, sets $U(s)$ of
actions, a sequence of vectors $Q_t$ indexed by the pairs $(s, a)$ with $a \in U(s)$, and a vector
$Q^*$ indexed by the same pairs: if $Q_t(\bar s, a) = 0$ and $Q^*(\bar s, a) = 0$ for every time and
every $a \in U(\bar s)$, and the restrictions of $Q_t$ to the pairs $(s, a)$ with $s \ne \bar s$
converge to that of $Q^*$, then $Q_t \to Q^*$.**

Source: derived here. -/
theorem tendsto_of_tendsto_nonterminal {Q : ℕ → {p : S × A // p.2 ∈ U p.1} → ℝ}
    {Qstar : {p : S × A // p.2 ∈ U p.1} → ℝ}
    (hz : ∀ t (i : {p : S × A // p.2 ∈ U p.1}), i.1.1 = sbar → Q t i = 0)
    (hz' : ∀ i : {p : S × A // p.2 ∈ U p.1}, i.1.1 = sbar → Qstar i = 0)
    (h : Tendsto (fun t (j : {i : {p : S × A // p.2 ∈ U p.1} // i.1.1 ≠ sbar}) ↦ Q t j.1) atTop
      (𝓝 fun j ↦ Qstar j.1)) :
    Tendsto Q atTop (𝓝 Qstar) := by
  refine tendsto_pi_nhds.2 fun i ↦ ?_
  by_cases hi : i.1.1 = sbar
  · simp only [hz _ i hi, hz' i hi]
    exact tendsto_const_nhds
  · exact tendsto_pi_nhds.1 h ⟨i, hi⟩

end Cslib.MachineLearning.StochasticApproximation.QLearning
