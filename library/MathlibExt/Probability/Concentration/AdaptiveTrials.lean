/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Adaptive trials along a trajectory

A process moves forever, its next point drawn from a kernel given its past. At some times, the
candidates, a trial of $H$ steps is worth starting: whatever the past, it succeeds with probability
at least $p$. If a trial is started at the first candidate time after the previous trial has
ended, how many trials can there be when at most $\zeta$ of them succeed? As for independent coins
of bias $p$, the number of trials exceeds about $(\zeta + \log(1/\delta))/p$ with probability at
most $\delta$, even though the trials are chosen adaptively.

**Setting.** $X_0, X_1, \dots$ are measurable spaces, $\kappa_t$ for every time $t$ a Markov kernel
from the histories $(x_0, \dots, x_t)$ to $X_{t+1}$, and $\mu_0$ a probability measure on $X_0$;
the law of the trajectory is the Ionescu–Tulcea measure $P$, and the law of its continuation after
a history $h$ up to time $t$ is the Ionescu–Tulcea kernel at $h$. A window length $H \ge 1$ is
fixed; $C_t$ is a measurable set of histories up to time $t$, the candidates, and $W_t$ a measurable
set of trajectories, the successes of a trial started at $t$, that depends only on the coordinates
up to time $t + H$. For every candidate history $h$ up to time $t$ the continuation after $h$ lies
in $W_t$ with probability at least $p \ge 0$.

* `MathlibExt.Probability.AdaptiveTrials.trialGap`,
  `MathlibExt.Probability.AdaptiveTrials.IsTrialStart`: the number of steps left in the trial that
  is open at a time, and the trial starts: the candidate times at which no trial is open. A trial
  started at $t$ is open at the times $t, \dots, t + H - 1$.
* `MathlibExt.Probability.AdaptiveTrials.add_le_of_isTrialStart`,
  `MathlibExt.Probability.AdaptiveTrials.exists_isTrialStart_of_mem`: two trial starts are at
  least $H$ apart, and every candidate time lies in the window of a trial start.
* `MathlibExt.Probability.AdaptiveTrials.lintegral_exp_trials_le_one`: with $N_T$ the number of
  trial starts before $T$, $S_T$ the number of those in $W$, $\lambda \ge 0$ and
  $a = (1 - e^{-\lambda}) p$, $\mathbb E[e^{-\lambda S_T + a N_T}] \le 1$.
* `MathlibExt.Probability.AdaptiveTrials.trajMeasure_trials_le`: with $N$ and $S$ the numbers of
  all trial starts and of the successful ones, for every $n$ and $\zeta \ge 0$ the trajectories
  with $N \ge n$ and $S \le \zeta$ have outer measure at most
  $e^{\lambda \zeta - (1 - e^{-\lambda}) p n}$.

**Reading.** With $\lambda = 1$ and $n \ge (\zeta + \log(1/\delta))/((1 - e^{-1}) p)$ the bound is
at most $\delta$. Since every candidate time lies in a trial window, there are at most $H N$
candidate times. The bound is that of a multiplicative Chernoff bound for $n$ independent coins of
bias $p$; here the trials are chosen by the process.

## References

* A. L. Strehl, L. Li and M. L. Littman, *Reinforcement Learning in Finite MDPs: PAC Analysis*,
  Journal of Machine Learning Research 10 (2009), 2413–2444, proof of Theorem 10.
* H. Chernoff, *A measure of asymptotic efficiency for tests of a hypothesis based on the sum of
  observations*, Annals of Mathematical Statistics 23 (1952), 493–507.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal

namespace MathlibExt.Probability.AdaptiveTrials

variable {X : ℕ → Type*}

section Trials

variable (C : ∀ t : ℕ, Set (Π i : Iic t, X i)) (H : ℕ)

open Classical in
/-- **The steps left in the open trial: for candidate sets $C_t$ of histories up to each time $t$, a
window length $H$ and a trajectory $x$ with histories $x_{\le t}$, the counter $G_t$ is defined by
$G_0 = 0$ and $G_{t+1} = H - 1$ if $G_t = 0$ and $x_{\le t} \in C_t$, and $G_{t+1} = G_t - 1$
(truncated at $0$) otherwise: a trial starts at $t$ when the history is a candidate and no trial is
open, and is then open for $H$ steps.**

Source: the trials of the proof of Theorem 10 of [A. L. Strehl, L. Li and M. L. Littman,
*Reinforcement Learning in Finite MDPs: PAC Analysis*, Journal of Machine Learning Research 10
(2009), 2413–2444]; written here as a counter. -/
noncomputable def trialGap (ω : Π n, X n) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if trialGap ω t = 0 ∧ frestrictLe t ω ∈ C t then H - 1 else trialGap ω t - 1

/-- **Trial start: for candidate sets $C_t$ of histories up to each time $t$, a window length $H$, a
time $t$ and a trajectory $x$ with histories $x_{\le t}$ and counter $G_t$ of the steps left in the
open trial, $t$ is a trial start when $G_t = 0$ and $x_{\le t} \in C_t$.**

Source: the trials of the proof of Theorem 10 of [A. L. Strehl, L. Li and M. L. Littman,
*Reinforcement Learning in Finite MDPs: PAC Analysis*, Journal of Machine Learning Research 10
(2009), 2413–2444], each started at the first candidate time after the previous trial. -/
def IsTrialStart (t : ℕ) (ω : Π n, X n) : Prop :=
  trialGap C H ω t = 0 ∧ frestrictLe t ω ∈ C t

variable {C H}

-- The counter after a trial start.
private theorem trialGap_succ_of_isTrialStart {t : ℕ} {ω : Π n, X n}
    (h : IsTrialStart C H t ω) : trialGap C H ω (t + 1) = H - 1 := by
  classical
  simp only [trialGap]
  exact ite_eq_left h

-- The counter after a time that is not a trial start.
private theorem trialGap_succ_of_not_isTrialStart {t : ℕ} {ω : Π n, X n}
    (h : ¬ IsTrialStart C H t ω) : trialGap C H ω (t + 1) = trialGap C H ω t - 1 := by
  classical
  simp only [trialGap]
  exact ite_eq_right h

-- During the window of a trial start the counter goes down by one at each step.
private theorem trialGap_add_of_isTrialStart {s : ℕ} {ω : Π n, X n}
    (h : IsTrialStart C H s ω) {k : ℕ} (hk1 : 1 ≤ k) (hkH : k ≤ H) :
    trialGap C H ω (s + k) = H - k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using trialGap_succ_of_isTrialStart h
    · have hgap := ih hk (by omega)
      have hns : ¬ IsTrialStart C H (s + k) ω := fun h' => by
        have := h'.1
        omega
      rw [← add_assoc, trialGap_succ_of_not_isTrialStart hns, hgap]
      omega

/-- **Trial starts are at least a window apart: for candidate sets of histories, a window length $H$
and a trajectory, if $s < t$ are both trial starts then $s + H \le t$.**

Source: derived here. -/
theorem add_le_of_isTrialStart {s t : ℕ} {ω : Π n, X n} (hs : IsTrialStart C H s ω)
    (ht : IsTrialStart C H t ω) (hst : s < t) : s + H ≤ t := by
  by_contra hlt
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hst
  have h := trialGap_add_of_isTrialStart hs (k := k + 1) (by omega) (by omega)
  rw [show s + k + 1 = s + (k + 1) by ring] at ht
  have := ht.1
  omega

-- While a trial is open, it was started before and its window ends where the counter says.
private theorem exists_isTrialStart_of_trialGap_pos (ω : Π n, X n) :
    ∀ t, 0 < trialGap C H ω t → ∃ s < t, IsTrialStart C H s ω ∧ t + trialGap C H ω t = s + H
  | 0, h => by simp [trialGap] at h
  | t + 1, h => by
    by_cases hs : IsTrialStart C H t ω
    · rw [trialGap_succ_of_isTrialStart hs] at h ⊢
      exact ⟨t, by omega, hs, by omega⟩
    · rw [trialGap_succ_of_not_isTrialStart hs] at h ⊢
      obtain ⟨s, hst, hs', he⟩ := exists_isTrialStart_of_trialGap_pos ω t (by omega)
      exact ⟨s, by omega, hs', by omega⟩

/-- **Every candidate time lies in a trial window: for candidate sets $C_t$ of histories, a window
length $H \ge 1$, a trajectory and a time $t$ whose history is a candidate, some trial start
$s \le t$ has $t < s + H$.**

Source: derived here. -/
theorem exists_isTrialStart_of_mem (hH : 1 ≤ H) {t : ℕ} {ω : Π n, X n}
    (ht : frestrictLe t ω ∈ C t) : ∃ s ≤ t, t < s + H ∧ IsTrialStart C H s ω := by
  rcases Nat.eq_zero_or_pos (trialGap C H ω t) with h0 | hpos
  · exact ⟨t, le_rfl, by omega, h0, ht⟩
  · obtain ⟨s, hst, hs, he⟩ := exists_isTrialStart_of_trialGap_pos ω t hpos
    exact ⟨s, hst.le, by omega, hs⟩

-- The counter and the trial starts up to time `t` depend only on the history up to `t`.
private theorem trialGap_eq_of_frestrictLe_eq {t : ℕ} {ω ω' : Π n, X n}
    (h : frestrictLe t ω = frestrictLe t ω') :
    ∀ s ≤ t, trialGap C H ω s = trialGap C H ω' s ∧
      (IsTrialStart C H s ω ↔ IsTrialStart C H s ω') := by
  have hr : ∀ s ≤ t, frestrictLe s ω = frestrictLe s ω' := fun s hs => by
    rw [← frestrictLe₂_comp_frestrictLe hs, Function.comp_apply, h, Function.comp_apply]
  intro s hs
  induction s with
  | zero =>
    refine ⟨rfl, ?_⟩
    simp only [IsTrialStart, hr 0 hs, trialGap]
  | succ s ih =>
    obtain ⟨hg, hi⟩ := ih (by omega)
    have hg' : trialGap C H ω (s + 1) = trialGap C H ω' (s + 1) := by
      by_cases hst : IsTrialStart C H s ω
      · rw [trialGap_succ_of_isTrialStart hst, trialGap_succ_of_isTrialStart (hi.1 hst)]
      · rw [trialGap_succ_of_not_isTrialStart hst,
          trialGap_succ_of_not_isTrialStart (fun h' => hst (hi.2 h')), hg]
    refine ⟨hg', ?_⟩
    simp only [IsTrialStart, hg', hr (s + 1) hs]

variable [∀ n, MeasurableSpace (X n)]

-- The counter at a time is a measurable function of the trajectory.
private theorem measurable_trialGap (hC : ∀ t, MeasurableSet (C t)) :
    ∀ t, Measurable fun ω : Π n, X n => trialGap C H ω t
  | 0 => by simp only [trialGap]; exact measurable_const
  | t + 1 => by
    classical
    have hm := measurable_trialGap hC t
    have hS : MeasurableSet {ω : Π n, X n | trialGap C H ω t = 0 ∧ frestrictLe t ω ∈ C t} :=
      (hm (measurableSet_singleton 0)).inter ((measurable_frestrictLe t) (hC t))
    simp only [trialGap]
    exact Measurable.ite hS measurable_const
      ((measurable_from_top (f := fun n : ℕ => n - 1)).comp hm)

-- The trial starts at a time form a measurable set of trajectories.
private theorem measurableSet_isTrialStart (hC : ∀ t, MeasurableSet (C t)) (t : ℕ) :
    MeasurableSet {ω : Π n, X n | IsTrialStart C H t ω} :=
  ((measurable_trialGap hC t) (measurableSet_singleton 0)).inter
    ((measurable_frestrictLe t) (hC t))

end Trials

section Counts

variable (C : ∀ t : ℕ, Set (Π i : Iic t, X i)) (H : ℕ) (W : ℕ → Set (Π n, X n))

open Classical in
/-- **The number of trials before a time: for candidate sets of histories, a window length $H$, a
time $T$ and a trajectory $x$, $N_T(x) = \#\{t < T : t \text{ is a trial start of } x\}$.**

Source: introduced here as notation. -/
noncomputable def trialCount (T : ℕ) (ω : Π n, X n) : ℕ :=
  #{t ∈ range T | IsTrialStart C H t ω}

open Classical in
/-- **The number of successful trials before a time: for candidate sets of histories, a window
length $H$, sets $W_t$ of trajectories, a time $T$ and a trajectory $x$,
$S_T(x) = \#\{t < T : t \text{ is a trial start of } x \text{ and } x \in W_t\}$.**

Source: introduced here as notation. -/
noncomputable def successCount (T : ℕ) (ω : Π n, X n) : ℕ :=
  #{t ∈ range T | IsTrialStart C H t ω ∧ ω ∈ W t}

variable {C H W}

open Classical in
-- One more time adds the trial start at `T`, and a success if it succeeds.
private theorem trialCount_succ (T : ℕ) (ω : Π n, X n) :
    (trialCount C H (T + 1) ω : ℝ) =
      trialCount C H T ω + if IsTrialStart C H T ω then 1 else 0 := by
  classical
  simp only [trialCount, range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (fun h' => by simp at h')]
    push_cast
    ring
  · simp

open Classical in
private theorem successCount_succ (T : ℕ) (ω : Π n, X n) :
    (successCount C H W (T + 1) ω : ℝ) =
      successCount C H W T ω + if IsTrialStart C H T ω ∧ ω ∈ W T then 1 else 0 := by
  classical
  simp only [successCount, range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (fun h' => by simp at h')]
    push_cast
    ring
  · simp

variable [∀ n, MeasurableSpace (X n)] in
-- The counts are measurable functions of the trajectory.
private theorem measurable_counts (hC : ∀ t, MeasurableSet (C t))
    (hW : ∀ t, MeasurableSet (W t)) (T : ℕ) :
    Measurable (fun ω => (trialCount C H T ω : ℝ)) ∧
      Measurable (fun ω => (successCount C H W T ω : ℝ)) := by
  classical
  induction T with
  | zero => simp [trialCount, successCount, measurable_const]
  | succ T ih =>
    simp_rw [trialCount_succ, successCount_succ]
    exact ⟨ih.1.add (Measurable.ite (measurableSet_isTrialStart hC T) measurable_const
      measurable_const), ih.2.add (Measurable.ite ((measurableSet_isTrialStart hC T).inter
      (hW T)) measurable_const measurable_const)⟩

-- If `T` is a trial start, the counts before `T` depend only on the history up to `T`.
private theorem counts_eq_of_isTrialStart
    (hWdep : ∀ t ω ω', frestrictLe (t + H) ω = frestrictLe (t + H) ω' → (ω ∈ W t ↔ ω' ∈ W t))
    {T : ℕ} {ω ω' : Π n, X n} (h : frestrictLe T ω = frestrictLe T ω')
    (hT : IsTrialStart C H T ω) :
    trialCount C H T ω = trialCount C H T ω' ∧
      successCount C H W T ω = successCount C H W T ω' := by
  classical
  have hst := trialGap_eq_of_frestrictLe_eq (C := C) (H := H) h
  refine ⟨?_, ?_⟩
  · simp only [trialCount]
    congr 1
    refine Finset.filter_congr fun t ht => (hst t (by simp at ht; omega)).2
  · simp only [successCount]
    congr 1
    refine Finset.filter_congr fun t ht => ?_
    have htT : t < T := by simpa using ht
    have hsi := (hst t htT.le).2
    constructor
    · rintro ⟨hs, hw⟩
      have hle := add_le_of_isTrialStart hs hT htT
      refine ⟨hsi.1 hs, (hWdep t ω ω' ?_).1 hw⟩
      rw [← frestrictLe₂_comp_frestrictLe hle, Function.comp_apply, h, Function.comp_apply]
    · rintro ⟨hs, hw⟩
      have hs' := hsi.2 hs
      have hle := add_le_of_isTrialStart hs' hT htT
      refine ⟨hs', (hWdep t ω ω' ?_).2 hw⟩
      rw [← frestrictLe₂_comp_frestrictLe hle, Function.comp_apply, h, Function.comp_apply]

end Counts

section Bound

variable [∀ n, MeasurableSpace (X n)] {κ : (n : ℕ) → Kernel (Π i : Iic n, X i) (X (n + 1))}
  [∀ n, IsMarkovKernel (κ n)] {μ₀ : Measure (X 0)} [IsProbabilityMeasure μ₀]

omit [IsProbabilityMeasure μ₀] in
-- The trajectory measure is the continuation kernel at time `T` integrated against the law of the
-- history up to `T`.
private theorem trajMeasure_eq_comp (T : ℕ) :
    Kernel.trajMeasure μ₀ κ = Kernel.traj κ T ∘ₘ (Kernel.trajMeasure μ₀ κ).map (frestrictLe T) := by
  rw [Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe T),
    Kernel.traj_map_frestrictLe, Measure.comp_assoc, Kernel.traj_comp_partialTraj (Nat.zero_le T)]

-- A function that depends only on the history up to `T` is constant under the continuation kernel
-- at a history up to `T`, so it comes out of the integral.
private theorem lintegral_mul_of_frestrictLe {T : ℕ} (h : Π i : Iic T, X i)
    {f e : (Π n, X n) → ℝ≥0∞} (hf : Measurable f) (he : Measurable e)
    (hdep : ∀ ω ω', frestrictLe T ω = frestrictLe T ω' → f ω = f ω') (ω₀ : Π n, X n) :
    ∫⁻ ω, f ω * e ω ∂Kernel.traj κ T h =
      f (Function.updateFinset ω₀ _ h) * ∫⁻ ω, e ω ∂Kernel.traj κ T h := by
  classical
  rw [Kernel.lintegral_traj h (f := fun ω => f ω * e ω) (hf.mul he),
    Kernel.lintegral_traj h he]
  have hc : ∀ ω, f (Function.updateFinset ω _ h) = f (Function.updateFinset ω₀ _ h) := fun ω =>
    hdep _ _ (by rw [frestrictLe_updateFinset, frestrictLe_updateFinset])
  simp_rw [hc]
  have he' : Measurable fun ω : Π n, X n => e (Function.updateFinset ω _ h) :=
    he.comp measurable_updateFinset_left
  rw [lintegral_const_mul _ he']

-- One trial from a candidate history: the mean of `exp (a - λ 1_W)` is at most `1`.
private theorem lintegral_exp_trial_le_one {T : ℕ} {h : Π i : Iic T, X i} {W : Set (Π n, X n)}
    (hW : MeasurableSet W) {p l : ℝ} (hl : 0 ≤ l) (hp : ENNReal.ofReal p ≤ Kernel.traj κ T h W) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp ((1 - Real.exp (-l)) * p - l * W.indicator 1 ω))
      ∂Kernel.traj κ T h ≤ 1 := by
  set μ := Kernel.traj κ T h
  set a := (1 - Real.exp (-l)) * p
  set q := μ.real W
  have hq1 : q ≤ 1 := measureReal_le_one
  have hpq : p ≤ q := by
    rw [← ENNReal.ofReal_le_ofReal_iff measureReal_nonneg, ofReal_measureReal]
    exact hp
  have hfun : (fun ω => ENNReal.ofReal (Real.exp (a - l * W.indicator 1 ω))) =
      fun ω => W.indicator (fun _ => ENNReal.ofReal (Real.exp (a - l))) ω +
        Wᶜ.indicator (fun _ => ENNReal.ofReal (Real.exp a)) ω := by
    funext ω
    by_cases hω : ω ∈ W
    · simp [hω]
    · simp [hω]
  rw [hfun, lintegral_add_left (measurable_const.indicator hW),
    lintegral_indicator_const hW, lintegral_indicator_const hW.compl, measure_compl hW
      (measure_ne_top _ _), measure_univ, ← ofReal_measureReal, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ measureReal_nonneg, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg (Real.exp_pos _).le (by linarith))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hel : Real.exp (a - l) = Real.exp a * Real.exp (-l) := by
    rw [← Real.exp_add]; ring_nf
  rw [hel]
  have hx : 0 ≤ 1 - Real.exp (-l) := by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 hl)
    linarith
  have hkey : Real.exp a * (1 - (1 - Real.exp (-l)) * p) ≤ 1 := by
    have := Real.add_one_le_exp (-((1 - Real.exp (-l)) * p))
    calc Real.exp a * (1 - (1 - Real.exp (-l)) * p)
        ≤ Real.exp a * Real.exp (-((1 - Real.exp (-l)) * p)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp [a]
  calc Real.exp a * Real.exp (-l) * q + Real.exp a * (1 - q)
      = Real.exp a * (1 - (1 - Real.exp (-l)) * q) := by ring
    _ ≤ Real.exp a * (1 - (1 - Real.exp (-l)) * p) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        nlinarith
    _ ≤ 1 := hkey

variable {C : ∀ t : ℕ, Set (Π i : Iic t, X i)} {H : ℕ} {W : ℕ → Set (Π n, X n)}

/-- **Exponential moment of the trial counts: let $\kappa_t$ be Markov kernels from the histories up
to time $t$ to the next coordinate, $\mu_0$ a probability measure on the first coordinate, and $P$
the law of the trajectory. Let $C_t$ be measurable sets of histories up to time $t$, $H$ a window
length, $W_t$ measurable sets of trajectories that depend only on the coordinates up to time
$t + H$, and $p$ a real number with probability at least $p$ of $W_t$ under the continuation after
every history in $C_t$. Then for every $\lambda \ge 0$ and every time $T$, with $N_T$ the number of
trial starts before $T$ and $S_T$ the number of those $t$ with the trajectory in $W_t$,
$$\mathbb E_P\bigl[e^{-\lambda S_T + (1 - e^{-\lambda}) p N_T}\bigr] \le 1.$$
**

Source: in substance, the exponential moment behind the multiplicative Chernoff bound (H.
Chernoff, *A measure of asymptotic efficiency for tests of a hypothesis based on the sum of
observations*, Annals of Mathematical Statistics 23 (1952), 493–507), for the trials of the proof of
Theorem 10 of A. L. Strehl, L. Li and M. L. Littman, *Reinforcement Learning in Finite MDPs: PAC
Analysis*, Journal of Machine Learning Research 10 (2009), 2413–2444. Derived here: the form for
adaptively started trials along an Ionescu–Tulcea trajectory. -/
theorem lintegral_exp_trials_le_one (hC : ∀ t, MeasurableSet (C t))
    (hW : ∀ t, MeasurableSet (W t))
    (hWdep : ∀ t ω ω', frestrictLe (t + H) ω = frestrictLe (t + H) ω' → (ω ∈ W t ↔ ω' ∈ W t))
    {p : ℝ} (hp : ∀ t, ∀ h ∈ C t, ENNReal.ofReal p ≤ Kernel.traj κ t h (W t))
    {l : ℝ} (hl : 0 ≤ l) (T : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-l * successCount C H W T ω +
      (1 - Real.exp (-l)) * p * trialCount C H T ω)) ∂Kernel.trajMeasure μ₀ κ ≤ 1 := by
  classical
  set a := (1 - Real.exp (-l)) * p
  set E : ℕ → (Π n, X n) → ℝ≥0∞ := fun T ω => ENNReal.ofReal (Real.exp
    (-l * successCount C H W T ω + a * trialCount C H T ω)) with hE
  have hmE : ∀ T, Measurable (E T) := fun T =>
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (((measurable_counts hC hW T).2.const_mul _).add ((measurable_counts hC hW T).1.const_mul _)))
  induction T with
  | zero => simp [successCount, trialCount]
  | succ T ih =>
    set B := {ω : Π n, X n | IsTrialStart C H T ω}
    have hB : MeasurableSet B := measurableSet_isTrialStart hC T
    set e : (Π n, X n) → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (a - l * (W T).indicator 1 ω))
    have hme : Measurable e := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.sub ((measurable_const.indicator (hW T)).const_mul _)))
    have hsplit : E (T + 1) = B.indicator (fun ω => E T ω * e ω) + Bᶜ.indicator (E T) := by
      funext ω
      simp only [hE, e, Pi.add_apply]
      rw [successCount_succ, trialCount_succ]
      by_cases hω : ω ∈ B
      · have hω' : IsTrialStart C H T ω := hω
        rw [Set.indicator_of_mem hω, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hω), add_zero,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        by_cases hw : ω ∈ W T
        · simp [hω', hw]; ring
        · simp [hω', hw]; ring
      · have hω' : ¬ IsTrialStart C H T ω := hω
        rw [Set.indicator_of_notMem hω, Set.indicator_of_mem (show ω ∈ Bᶜ from hω), zero_add]
        simp [hω']
    -- The trial at `T`, given the history up to `T`.
    have htrial : ∫⁻ ω, B.indicator (fun ω => E T ω * e ω) ω ∂Kernel.trajMeasure μ₀ κ ≤
        ∫⁻ ω, B.indicator (E T) ω ∂Kernel.trajMeasure μ₀ κ := by
      have hf : Measurable (B.indicator (E T)) := (hmE T).indicator hB
      have hfe : (fun ω => B.indicator (fun ω => E T ω * e ω) ω) =
          fun ω => B.indicator (E T) ω * e ω := by
        funext ω
        by_cases hω : ω ∈ B <;> simp [hω]
      have hdep : ∀ ω ω', frestrictLe T ω = frestrictLe T ω' →
          B.indicator (E T) ω = B.indicator (E T) ω' := by
        intro ω ω' h
        have hst := (trialGap_eq_of_frestrictLe_eq (C := C) (H := H) h T le_rfl).2
        by_cases hω : ω ∈ B
        · have hω' : ω' ∈ B := hst.1 hω
          obtain ⟨h1, h2⟩ := counts_eq_of_isTrialStart (W := W) hWdep h hω
          rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω']
          simp only [hE, h1, h2]
        · have hω' : ω' ∉ B := fun h' => hω (hst.2 h')
          rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω']
      rw [hfe, trajMeasure_eq_comp T, Measure.lintegral_bind
        (f := fun ω => B.indicator (E T) ω * e ω) (Kernel.aemeasurable _)
        (hf.mul hme).aemeasurable, Measure.lintegral_bind (Kernel.aemeasurable _)
        hf.aemeasurable]
      refine lintegral_mono fun h => ?_
      obtain ⟨ω₀⟩ : Nonempty (Π n, X n) := by
        by_contra hne
        have h1 := measure_univ (μ := Kernel.traj κ T h)
        rw [Set.univ_eq_empty_iff.2 (not_nonempty_iff.1 hne), measure_empty] at h1
        exact zero_ne_one h1
      have hR : ∫⁻ ω, B.indicator (E T) ω ∂Kernel.traj κ T h =
          B.indicator (E T) (Function.updateFinset ω₀ _ h) := by
        have h1 := lintegral_mul_of_frestrictLe (κ := κ) (e := fun _ => 1) h hf measurable_const
          hdep ω₀
        simpa using h1
      rw [lintegral_mul_of_frestrictLe h hf hme hdep ω₀, hR]
      by_cases hz : B.indicator (E T) (Function.updateFinset ω₀ _ h) = 0
      · rw [hz, zero_mul]
      · have hmem : Function.updateFinset ω₀ _ h ∈ B := by
          by_contra hn
          exact hz (Set.indicator_of_notMem hn _)
        have hC' : h ∈ C T := by
          have := hmem.2
          rwa [frestrictLe_updateFinset] at this
        calc B.indicator (E T) (Function.updateFinset ω₀ _ h) * ∫⁻ ω, e ω ∂Kernel.traj κ T h
            ≤ B.indicator (E T) (Function.updateFinset ω₀ _ h) * 1 :=
              mul_le_mul' le_rfl (lintegral_exp_trial_le_one (hW T) hl (hp T h hC'))
          _ = _ := mul_one _
    calc ∫⁻ ω, E (T + 1) ω ∂Kernel.trajMeasure μ₀ κ
        = ∫⁻ ω, B.indicator (fun ω => E T ω * e ω) ω ∂Kernel.trajMeasure μ₀ κ +
            ∫⁻ ω, Bᶜ.indicator (E T) ω ∂Kernel.trajMeasure μ₀ κ := by
          rw [hsplit]
          exact lintegral_add_left (((hmE T).mul hme).indicator hB) _
      _ ≤ ∫⁻ ω, B.indicator (E T) ω ∂Kernel.trajMeasure μ₀ κ +
            ∫⁻ ω, Bᶜ.indicator (E T) ω ∂Kernel.trajMeasure μ₀ κ := add_le_add htrial le_rfl
      _ = ∫⁻ ω, E T ω ∂Kernel.trajMeasure μ₀ κ := by
          rw [← lintegral_add_left ((hmE T).indicator hB)]
          congr 1
          funext ω
          exact Set.indicator_self_add_compl_apply B (E T) ω
      _ ≤ 1 := ih

open Classical in
/-- **Few successes leave few trials: let $\kappa_t$ be Markov kernels from the histories up to time
$t$ to the next coordinate, $\mu_0$ a probability measure on the first coordinate, and $P$ the law
of the trajectory. Let $C_t$ be measurable sets of histories up to time $t$, $H$ a window length,
$W_t$ measurable sets of trajectories that depend only on the coordinates up to time $t + H$, and
$p \ge 0$ with probability at least $p$ of $W_t$ under the continuation after every history in
$C_t$. Let $N$ be the number of trial starts and $S$ the number of those $t$ with the trajectory in
$W_t$, each a natural number or $\infty$. Then for every $\lambda \ge 0$, every natural number $n$
and every $\zeta \ge 0$, the trajectories with $N \ge n$ and $S \le \zeta$ have outer measure at
most $e^{\lambda \zeta - (1 - e^{-\lambda}) p n}$ under $P$.**

Source: in substance, the multiplicative Chernoff bound (H. Chernoff, *A measure of asymptotic
efficiency for tests of a hypothesis based on the sum of observations*, Annals of Mathematical
Statistics 23 (1952), 493–507), for the trials of the proof of Theorem 10 of A. L. Strehl, L. Li
and M. L. Littman, *Reinforcement Learning in Finite MDPs: PAC Analysis*, Journal of Machine
Learning Research 10 (2009), 2413–2444, where the source applies a bound for independent coins
(their Lemma 8). Derived here: the form for adaptively started trials along an Ionescu–Tulcea
trajectory. -/
theorem trajMeasure_trials_le (hC : ∀ t, MeasurableSet (C t)) (hW : ∀ t, MeasurableSet (W t))
    (hWdep : ∀ t ω ω', frestrictLe (t + H) ω = frestrictLe (t + H) ω' → (ω ∈ W t ↔ ω' ∈ W t))
    {p : ℝ} (hp0 : 0 ≤ p) (hp : ∀ t, ∀ h ∈ C t, ENNReal.ofReal p ≤ Kernel.traj κ t h (W t))
    {l : ℝ} (hl : 0 ≤ l) (n : ℕ) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    Kernel.trajMeasure μ₀ κ {ω | (n : ℕ∞) ≤ {t | IsTrialStart C H t ω}.encard ∧
      (({t | IsTrialStart C H t ω ∧ ω ∈ W t}.encard : ℕ∞) : ℝ≥0∞) ≤ ENNReal.ofReal ζ} ≤
      ENNReal.ofReal (Real.exp (l * ζ - (1 - Real.exp (-l)) * p * n)) := by
  set P := Kernel.trajMeasure μ₀ κ
  set a := (1 - Real.exp (-l)) * p
  have ha : 0 ≤ a := mul_nonneg (by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 hl)
    linarith) hp0
  set A : ℕ → Set (Π n, X n) := fun T => {ω | n ≤ trialCount C H T ω ∧
    (({t | IsTrialStart C H t ω ∧ ω ∈ W t}.encard : ℕ∞) : ℝ≥0∞) ≤ ENNReal.ofReal ζ}
  have hsub : {ω | (n : ℕ∞) ≤ {t | IsTrialStart C H t ω}.encard ∧
      (({t | IsTrialStart C H t ω ∧ ω ∈ W t}.encard : ℕ∞) : ℝ≥0∞) ≤ ENNReal.ofReal ζ} ⊆
      ⋃ T, A T := by
    rintro ω ⟨hn, hS⟩
    -- Some time `T` has at least `n` trial starts before it.
    obtain ⟨F, hF, hFn⟩ := Set.exists_subset_encard_eq hn
    have hFfin : F.Finite := Set.finite_of_encard_eq_coe hFn
    obtain ⟨T, hT⟩ := hFfin.bddAbove
    refine Set.mem_iUnion.2 ⟨T + 1, ?_, hS⟩
    have hsub : hFfin.toFinset ⊆ {t ∈ range (T + 1) | IsTrialStart C H t ω} := by
      intro t ht
      rw [Set.Finite.mem_toFinset] at ht
      simp only [mem_filter, mem_range]
      exact ⟨Nat.lt_succ_of_le (hT ht), hF ht⟩
    have hcard := card_le_card hsub
    rw [hFfin.encard_eq_coe_toFinset_card, Nat.cast_inj] at hFn
    simp only [trialCount]
    omega
  have hmono : Monotone A := by
    intro T T' hTT' ω hω
    refine ⟨hω.1.trans ?_, hω.2⟩
    classical
    simp only [trialCount]
    exact card_le_card (filter_subset_filter _ (range_subset_range.2 hTT'))
  refine (measure_mono hsub).trans ?_
  rw [hmono.measure_iUnion]
  refine iSup_le fun T => ?_
  -- Markov's inequality at time `T`.
  set c := ENNReal.ofReal (Real.exp (-l * ζ + a * n))
  have hc0 : c ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 (Real.exp_pos _)
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hAsub : A T ⊆ {ω | c ≤ ENNReal.ofReal (Real.exp (-l * successCount C H W T ω +
      a * trialCount C H T ω))} := by
    intro ω hω
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have hST : (successCount C H W T ω : ℝ) ≤ ζ := by
      classical
      have h1 : ((successCount C H W T ω : ℕ∞) : ℝ≥0∞) ≤ ENNReal.ofReal ζ := by
        refine le_trans ?_ hω.2
        refine ENat.toENNReal_le.2 ?_
        rw [successCount, ← Set.encard_coe_eq_coe_finsetCard]
        refine Set.encard_le_encard fun t ht => ?_
        simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at ht
        exact ht.2
      rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast] at h1
      exact (ENNReal.ofReal_le_ofReal_iff hζ).1 h1
    have hNT : (n : ℝ) ≤ trialCount C H T ω := by exact_mod_cast hω.1
    nlinarith
  have hmeas : Measurable fun ω => ENNReal.ofReal (Real.exp (-l * successCount C H W T ω +
      a * trialCount C H T ω)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (((measurable_counts (H := H) hC hW T).2.const_mul (-l)).add
        ((measurable_counts (H := H) hC hW T).1.const_mul a)))
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := P) hmeas.aemeasurable c
  have hle := hmarkov.trans (lintegral_exp_trials_le_one hC hW hWdep hp hl T)
  calc P (A T) ≤ P {ω | c ≤ ENNReal.ofReal (Real.exp (-l * successCount C H W T ω +
        a * trialCount C H T ω))} := measure_mono hAsub
    _ ≤ c⁻¹ := by
        rw [ENNReal.le_inv_iff_mul_le, mul_comm]
        exact hle
    _ = ENNReal.ofReal (Real.exp (l * ζ - a * n)) := by
        rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
        congr 2
        ring

end Bound

end MathlibExt.Probability.AdaptiveTrials
