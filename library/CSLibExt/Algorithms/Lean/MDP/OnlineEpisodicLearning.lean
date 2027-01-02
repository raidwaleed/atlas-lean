/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicy
public import CSLibExt.Algorithms.Lean.MDP.OptimalPolicySets
import MathlibExt.Probability.FiniteProbability
public import MathlibExt.Probability.ProbabilityMassFunction.EventProbability
import Mathlib.Tactic

/-!
# Online learning in episodic decision processes

An online algorithm learns an episodic decision process only by playing it: in each of $n$
episodes it starts in a fixed state $s_1$ and chooses $H$ actions, each from a law that may depend
on everything it has observed, the states, its actions, the rewards and the next states; after the
$n$ episodes it outputs a policy, drawn from any probability law given all its observations. The
process has finitely many states and actions, transition probabilities that are the same at all
stages, and rewards that may depend on the stage.

* `nextStateLaw`, `currentState`, `transcriptLaw`: the law of the observations
  $(s_t, a_t, r_t, s'_t)$ of the first $t$ steps, the steps of one episode being consecutive.
* `StagePolicy`, `OnlineAlgorithm`: the policies with the $\sigma$-algebra of their first $H$
  stages, and the action laws and the output law of an algorithm.
* `optimalValue`, `optimalQ`, `policyValue`: the optimal values $V^\ast_h$ and $Q^\ast_h$ of the
  stages $h = 0, \dots, H - 1$, by the Bellman optimality recursion, and the value of a
  history-dependent randomized policy, the expected sum of its $H$ rewards.
* `optimalValue_eq_sup`: $V^\ast_h(s) = \max_a Q^\ast_h(s, a)$ for $h < H$.
* `policyValue_le_sum_optimalQ`: for $H \ge 1$ the value of a policy is at most the average of
  $Q^\ast_0(s_1, a)$ over its first action, so at most $V^\ast_0(s_1)$.
* `measurable_policyValue`: the value of a policy is measurable for the $\sigma$-algebra of its
  first $H$ stages, so that the events about values of an output policy have probabilities.
* `tsum_transcriptLaw_mul_le`: if two processes give the same rewards and the same transitions
  except at bad steps, then the expectation of every function with values in $[0, 1]$ of the
  observations under the first is at most its expectation under the second plus the probability
  of a bad step under the second.
* `toOuterMeasure_exists_bad_le`: the probability of a bad step is at most the sum over the steps
  of the probability that this step is bad.
* `toOuterMeasure_state_mem_le`: if no transition enters a set $G$ of states from outside and
  every transition from inside stays in $G$ with probability at most $q$, the state of the step
  $t$ lies in $G$ with probability at most $q^{t \bmod H}$.

**Reading.** These are the steps of lower bounds for online learning that compare two processes
which differ only at steps that the algorithm rarely reaches: the laws of its observations, and so
of its output, differ by at most the probability of reaching such a step.

The stages are indexed from $0$: step $t$ is at the stage $t \bmod H$ of its episode, and the
state of a step at the stage $0$ is $s_1$. Every step records its next state, that of the last step
of an episode included, so the observations contain everything the process produces. For $H = 0$
an algorithm plays $n H = 0$ steps; the law of the observations is still defined, with
$t \bmod 0 = t$. Observations and actions have probability mass functions, which need no
measurability; the output law is a probability measure on the policies.
-/

@[expose] public section

open Finset
open scoped ENNReal

namespace Cslib.Algorithms.Lean.MarkovDecision.OnlineEpisodic

universe u

variable {S A : Type u}

section Law

variable [Fintype S]

/-- **The law of the next state: for a stochastic decision process with finitely many states, a
state $s$ and an action $a$, the probability mass function $P(\cdot \mid s, a)$.**

Source: introduced here as notation. -/
noncomputable def nextStateLaw (P : MDP S A ℝ) (hP : P.Stochastic) (s : S) (a : A) : PMF S :=
  PMF.ofFintype (fun s' => ENNReal.ofReal (P.prob s a s')) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun s' _ => hP.1 s a s', hP.2 s a, ENNReal.ofReal_one])

/-- **The current state of a step: for a horizon $H$, an initial state $s_1$, a step $t$ and
observations $(s_i, a_i, r_i, s'_i)_{i < t}$ of the earlier steps, each with its next state
$s'_i$: the state $s_1$ if $t$ is a multiple of $H$, the first step of an episode, and the next
state $s'_{t-1}$ of the previous step otherwise.**

Source: introduced here as notation. -/
def currentState (H : ℕ) (s₁ : S) : (t : ℕ) → (Fin t → S × A × ℝ × S) → S
  | 0, _ => s₁
  | t + 1, hist => if (t + 1) % H = 0 then s₁ else (hist (Fin.last t)).2.2.2

/-- **The law of the observations of an online algorithm: for a stochastic decision process with
finitely many states, rewards $r_h(s, a)$ at the stages $h$, a horizon $H$, an initial state
$s_1$, action laws $\alpha_t(\cdot \mid o, s)$ given the observations $o$ of the first $t$ steps
and the current state $s$, and $t \in \mathbb{N}$: the law of the observations
$(s_i, a_i, r_i, s'_i)_{i < t}$, where $s_i$ is the current state of the step $i$, $a_i$ is drawn
from $\alpha_i(\cdot \mid (s_j, a_j, r_j, s'_j)_{j < i}, s_i)$, $r_i = r_{i \bmod H}(s_i, a_i)$
and $s'_i$ is drawn from $P(\cdot \mid s_i, a_i)$.** Every step records its next state, that of
the last step of an episode included, so the observations contain every state, action and reward
that the process produces.

Source: introduced here as notation. -/
noncomputable def transcriptLaw (P : MDP S A ℝ) (hP : P.Stochastic) (r : ℕ → S → A → ℝ) (H : ℕ)
    (s₁ : S) (act : (t : ℕ) → (Fin t → S × A × ℝ × S) → S → PMF A) :
    (t : ℕ) → PMF (Fin t → S × A × ℝ × S)
  | 0 => PMF.pure Fin.elim0
  | t + 1 => (transcriptLaw P hP r H s₁ act t).bind fun hist =>
      (act t hist (currentState H s₁ t hist)).bind fun a =>
        (nextStateLaw P hP (currentState H s₁ t hist) a).map fun s' =>
          Fin.snoc (α := fun _ => S × A × ℝ × S) hist (currentState H s₁ t hist, a,
            r (t % H) (currentState H s₁ t hist) a, s')

end Law

section LawLemmas

variable [Fintype S] {P : MDP S A ℝ} {hP : P.Stochastic} {r : ℕ → S → A → ℝ} {H : ℕ} {s₁ : S}
  {act : (t : ℕ) → (Fin t → S × A × ℝ × S) → S → PMF A}

omit [Fintype S] in
-- A transcript of `t + 1` steps is its first `t` steps followed by its last record.
private theorem eq_snoc_iff {t : ℕ} (x : Fin (t + 1) → S × A × ℝ × S)
    (hist : Fin t → S × A × ℝ × S) (o : S × A × ℝ × S) :
    x = Fin.snoc (α := fun _ => S × A × ℝ × S) hist o ↔ hist = Fin.init x ∧ o = x (Fin.last t) := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨rfl, rfl⟩
    simp

open Classical in
-- The mass of a transcript of `t + 1` steps: the mass of its first `t` steps, times the
-- probability of its last action and that of its last next state, if its last state is the
-- current state and its last reward is the reward.
private theorem transcriptLaw_succ_apply (t : ℕ) (x : Fin (t + 1) → S × A × ℝ × S) :
    transcriptLaw P hP r H s₁ act (t + 1) x = transcriptLaw P hP r H s₁ act t (Fin.init x) *
      (act t (Fin.init x) (currentState H s₁ t (Fin.init x)) (x (Fin.last t)).2.1 *
        if x (Fin.last t) = (currentState H s₁ t (Fin.init x), (x (Fin.last t)).2.1,
            r (t % H) (currentState H s₁ t (Fin.init x)) (x (Fin.last t)).2.1,
            (x (Fin.last t)).2.2.2)
        then nextStateLaw P hP (currentState H s₁ t (Fin.init x)) (x (Fin.last t)).2.1
          (x (Fin.last t)).2.2.2
        else 0) := by
  rw [transcriptLaw, PMF.bind_apply, tsum_eq_single (Fin.init x)]
  · congr 1
    rw [PMF.bind_apply, tsum_eq_single (x (Fin.last t)).2.1]
    · congr 1
      rw [PMF.map_apply, tsum_eq_single (x (Fin.last t)).2.2.2]
      · by_cases hx : x (Fin.last t) = (currentState H s₁ t (Fin.init x), (x (Fin.last t)).2.1,
            r (t % H) (currentState H s₁ t (Fin.init x)) (x (Fin.last t)).2.1,
            (x (Fin.last t)).2.2.2)
        · have hx' := (eq_snoc_iff x _ _).2 ⟨rfl, hx.symm⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hx'), ite_eq_left_of_eq_true _ _ (eq_true hx)]
        · have hx' : ¬ x = Fin.snoc (α := fun _ => S × A × ℝ × S) (Fin.init x)
              (currentState H s₁ t (Fin.init x), (x (Fin.last t)).2.1,
                r (t % H) (currentState H s₁ t (Fin.init x)) (x (Fin.last t)).2.1,
                (x (Fin.last t)).2.2.2) := fun h => hx ((eq_snoc_iff x _ _).1 h).2.symm
          rw [ite_eq_right_of_eq_false _ _ (eq_false hx'),
            ite_eq_right_of_eq_false _ _ (eq_false hx)]
      · intro s' hs'
        have hx' : ¬ x = Fin.snoc (α := fun _ => S × A × ℝ × S) (Fin.init x)
            (currentState H s₁ t (Fin.init x), (x (Fin.last t)).2.1,
              r (t % H) (currentState H s₁ t (Fin.init x)) (x (Fin.last t)).2.1, s') :=
          fun h => hs' (congrArg (fun o => o.2.2.2) ((eq_snoc_iff x _ _).1 h).2)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hx')]
    · intro a ha
      rw [PMF.map_apply]
      refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.2 fun s' => ?_)
      have hx' : ¬ x = Fin.snoc (α := fun _ => S × A × ℝ × S) (Fin.init x)
          (currentState H s₁ t (Fin.init x), a, r (t % H) (currentState H s₁ t (Fin.init x)) a,
            s') := fun h => ha (congrArg (fun o => o.2.1) ((eq_snoc_iff x _ _).1 h).2)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hx')]
  · intro hist hh
    refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.2 fun a => ?_)
    rw [PMF.map_apply]
    refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.2 fun s' => ?_)
    have hx' : ¬ x = Fin.snoc (α := fun _ => S × A × ℝ × S) hist
        (currentState H s₁ t hist, a, r (t % H) (currentState H s₁ t hist) a, s') :=
      fun h => hh ((eq_snoc_iff x _ _).1 h).1
    rw [ite_eq_right_of_eq_false _ _ (eq_false hx')]

-- Forgetting the last step of the transcripts of `t + 1` steps gives the law of `t` steps.
private theorem map_init_transcriptLaw (t : ℕ) :
    (transcriptLaw P hP r H s₁ act (t + 1)).map Fin.init = transcriptLaw P hP r H s₁ act t := by
  rw [transcriptLaw, PMF.map_bind]
  conv_rhs => rw [← PMF.bind_pure (transcriptLaw P hP r H s₁ act t)]
  congr 1
  funext hist
  rw [PMF.map_bind]
  have h : ∀ a, ((nextStateLaw P hP (currentState H s₁ t hist) a).map fun s' =>
      Fin.snoc (α := fun _ => S × A × ℝ × S) hist (currentState H s₁ t hist, a,
        r (t % H) (currentState H s₁ t hist) a, s')).map Fin.init = PMF.pure hist := fun a => by
    rw [PMF.map_comp]
    have hc : (Fin.init ∘ fun s' => Fin.snoc (α := fun _ => S × A × ℝ × S) hist
        (currentState H s₁ t hist, a, r (t % H) (currentState H s₁ t hist) a, s')) =
          Function.const S hist := by
      funext s'
      simp
    rw [hc, PMF.map_const]
  simp only [h]
  exact PMF.bind_const _ _

-- The state recorded at the last step of the transcripts of `t + 1` steps is the current state
-- of the step `t`.
private theorem map_last_state_transcriptLaw (t : ℕ) :
    (transcriptLaw P hP r H s₁ act (t + 1)).map (fun x => (x (Fin.last t)).1) =
      (transcriptLaw P hP r H s₁ act t).map (currentState H s₁ t) := by
  rw [transcriptLaw, PMF.map_bind, PMF.map]
  congr 1
  funext hist
  rw [PMF.map_bind]
  have h : ∀ a, ((nextStateLaw P hP (currentState H s₁ t hist) a).map fun s' =>
      Fin.snoc (α := fun _ => S × A × ℝ × S) hist (currentState H s₁ t hist, a,
        r (t % H) (currentState H s₁ t hist) a, s')).map (fun x => (x (Fin.last t)).1) =
          PMF.pure (currentState H s₁ t hist) := fun a => by
    rw [PMF.map_comp]
    have hc : ((fun x : Fin (t + 1) → S × A × ℝ × S => (x (Fin.last t)).1) ∘ fun s' =>
        Fin.snoc (α := fun _ => S × A × ℝ × S) hist (currentState H s₁ t hist, a,
          r (t % H) (currentState H s₁ t hist) a, s')) =
            Function.const S (currentState H s₁ t hist) := by
      funext s'
      simp
    rw [hc, PMF.map_const]
  simp only [h]
  exact PMF.bind_const _ _

-- The next state recorded at the last step of the transcripts of `t + 1` steps is drawn from the
-- transition of the current state and the action of the step `t`.
private theorem map_last_next_transcriptLaw (t : ℕ) :
    (transcriptLaw P hP r H s₁ act (t + 1)).map (fun x => (x (Fin.last t)).2.2.2) =
      (transcriptLaw P hP r H s₁ act t).bind fun hist =>
        (act t hist (currentState H s₁ t hist)).bind fun a =>
          nextStateLaw P hP (currentState H s₁ t hist) a := by
  rw [transcriptLaw, PMF.map_bind]
  congr 1
  funext hist
  rw [PMF.map_bind]
  congr 1
  funext a
  rw [PMF.map_comp]
  have hc : ((fun x : Fin (t + 1) → S × A × ℝ × S => (x (Fin.last t)).2.2.2) ∘ fun s' =>
      Fin.snoc (α := fun _ => S × A × ℝ × S) hist (currentState H s₁ t hist, a,
        r (t % H) (currentState H s₁ t hist) a, s')) = id := by
    funext s'
    simp
  rw [hc, PMF.map_id]

-- The probability of an event that concerns the step `i` is the same in the law of `T` steps,
-- for every `T > i`, as in the law of `i + 1` steps.
private theorem toOuterMeasure_step_eq (Q : S × A × ℝ × S → Prop) :
    ∀ (T i : ℕ) (hi : i < T), (transcriptLaw P hP r H s₁ act T).toOuterMeasure
      {x | Q (x ⟨i, hi⟩)} =
        (transcriptLaw P hP r H s₁ act (i + 1)).toOuterMeasure {x | Q (x (Fin.last i))}
  | 0, i, hi => absurd hi (Nat.not_lt_zero i)
  | T + 1, i, hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | heq
    · have hpre : {x : Fin (T + 1) → S × A × ℝ × S | Q (x ⟨i, hi⟩)} =
          Fin.init ⁻¹' {y : Fin T → S × A × ℝ × S | Q (y ⟨i, hlt⟩)} := by
        ext x
        simp [Fin.init, Fin.castSucc]
      rw [hpre, ← PMF.toOuterMeasure_map_apply, map_init_transcriptLaw]
      exact toOuterMeasure_step_eq Q T i hlt
    · subst heq
      rfl

-- The law of the next state has the masses `P(s' | s, a)`.
private theorem nextStateLaw_apply (Q : MDP S A ℝ) (hQ : Q.Stochastic) (s : S) (a : A) (s' : S) :
    nextStateLaw Q hQ s a s' = ENNReal.ofReal (Q.prob s a s') := by
  rw [nextStateLaw, PMF.ofFintype_apply]

-- Two processes that agree away from the bad steps give the same mass to every transcript
-- without a bad step.
private theorem transcriptLaw_eq_of_good {P' : MDP S A ℝ} {hP' : P'.Stochastic}
    {r' : ℕ → S → A → ℝ} (bad : ℕ → S → A → Prop)
    (hr : ∀ t s a, ¬ bad t s a → r (t % H) s a = r' (t % H) s a)
    (hp : ∀ t s a, ¬ bad t s a → P.prob s a = P'.prob s a) :
    ∀ (T : ℕ) (x : Fin T → S × A × ℝ × S), (∀ i : Fin T, ¬ bad i (x i).1 (x i).2.1) →
      transcriptLaw P hP r H s₁ act T x = transcriptLaw P' hP' r' H s₁ act T x
  | 0, x, _ => rfl
  | T + 1, x, hx => by
    rw [transcriptLaw_succ_apply, transcriptLaw_succ_apply]
    have hinit : ∀ i : Fin T, ¬ bad i (Fin.init x i).1 (Fin.init x i).2.1 := fun i => by
      simpa [Fin.init] using hx i.castSucc
    have hlast := hx (Fin.last T)
    simp only [Fin.val_last] at hlast
    rw [transcriptLaw_eq_of_good (hP' := hP') bad hr hp T (Fin.init x) hinit]
    congr 2
    by_cases hs : (x (Fin.last T)).1 = currentState H s₁ T (Fin.init x)
    · rw [← hs, hr T _ _ hlast]
      congr 1
      rw [nextStateLaw_apply, nextStateLaw_apply, hp T _ _ hlast]
    · have h1 : ¬ x (Fin.last T) = (currentState H s₁ T (Fin.init x), (x (Fin.last T)).2.1,
          r (T % H) (currentState H s₁ T (Fin.init x)) (x (Fin.last T)).2.1,
          (x (Fin.last T)).2.2.2) := fun h => hs (congrArg Prod.fst h)
      have h2 : ¬ x (Fin.last T) = (currentState H s₁ T (Fin.init x), (x (Fin.last T)).2.1,
          r' (T % H) (currentState H s₁ T (Fin.init x)) (x (Fin.last T)).2.1,
          (x (Fin.last T)).2.2.2) := fun h => hs (congrArg Prod.fst h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]

end LawLemmas

section Comparison

variable [Fintype S] {P P' : MDP S A ℝ} {hP : P.Stochastic} {hP' : P'.Stochastic}
  {r r' : ℕ → S → A → ℝ} {H : ℕ} {s₁ : S} {act : (t : ℕ) → (Fin t → S × A × ℝ × S) → S → PMF A}

/-- **Identical until a bad step: for two stochastic decision processes $P, P'$ with finitely many
states, rewards $r, r'$ at the stages, a horizon $H$, an initial state $s_1$, action laws
$\alpha$, a set of bad steps given by their index $t$, state $s$ and action $a$, such that at
every step $(t, s, a)$ that is not bad $r_{t \bmod H}(s, a) = r'_{t \bmod H}(s, a)$ and
$P(\cdot \mid s, a) = P'(\cdot \mid s, a)$; for $T \in \mathbb{N}$
and a function $g$ with values in $[0, 1]$ of the observations of $T$ steps: the expectation of
$g$ under the law of the observations in $P$ is at most its expectation in $P'$ plus the
probability in $P'$ that some step is bad.**

Source: derived here. -/
theorem tsum_transcriptLaw_mul_le (bad : ℕ → S → A → Prop)
    (hr : ∀ t s a, ¬ bad t s a → r (t % H) s a = r' (t % H) s a)
    (hp : ∀ t s a, ¬ bad t s a → P.prob s a = P'.prob s a) (T : ℕ)
    (g : (Fin T → S × A × ℝ × S) → ℝ≥0∞) (hg : ∀ x, g x ≤ 1) :
    ∑' x, transcriptLaw P hP r H s₁ act T x * g x ≤
      ∑' x, transcriptLaw P' hP' r' H s₁ act T x * g x +
        (transcriptLaw P' hP' r' H s₁ act T).toOuterMeasure
          {x | ∃ i : Fin T, bad i (x i).1 (x i).2.1} := by
  classical
  set B : Set (Fin T → S × A × ℝ × S) := {x | ∃ i : Fin T, bad i (x i).1 (x i).2.1} with hB
  set μ := transcriptLaw P hP r H s₁ act T
  set μ' := transcriptLaw P' hP' r' H s₁ act T
  have hgood : ∀ x, x ∉ B → μ x = μ' x := fun x hx =>
    transcriptLaw_eq_of_good bad hr hp T x fun i hi => hx ⟨i, hi⟩
  -- the bad transcripts have the same probability in both laws
  have hcompl : Bᶜ.indicator μ = Bᶜ.indicator μ' := by
    funext x
    by_cases hx : x ∈ B
    · simp [hx]
    · simp [hx, hgood x hx]
  have htot : ∀ ν : PMF (Fin T → S × A × ℝ × S),
      ν.toOuterMeasure B + ∑' x, Bᶜ.indicator ν x = 1 := fun ν => by
    rw [PMF.toOuterMeasure_apply, ← tsum_add, ← PMF.tsum_coe ν]
    refine tsum_congr fun x => ?_
    exact congrFun (Set.indicator_self_add_compl B ν) x
  have hBeq : μ.toOuterMeasure B = μ'.toOuterMeasure B := by
    have h1 := htot μ
    have h2 := htot μ'
    rw [hcompl] at h1
    have hne : ∑' x, Bᶜ.indicator μ' x ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      rw [← h2]
      exact le_add_self
    exact (ENNReal.add_left_inj hne).1 (h1.trans h2.symm)
  -- split the expectation over the good and the bad transcripts
  have hsplit : ∀ ν : PMF (Fin T → S × A × ℝ × S), ∑' x, ν x * g x =
      ∑' x, Bᶜ.indicator (fun y => ν y * g y) x + ∑' x, B.indicator (fun y => ν y * g y) x :=
    fun ν => by
      rw [← tsum_add]
      refine tsum_congr fun x => ?_
      rw [add_comm]
      exact (congrFun (Set.indicator_self_add_compl B fun y => ν y * g y) x).symm
  rw [hsplit μ]
  have hgoodsum : ∑' x, Bᶜ.indicator (fun y => μ y * g y) x ≤ ∑' x, μ' x * g x := by
    refine tsum_le_tsum fun x => ?_
    by_cases hx : x ∈ B
    · simp [hx]
    · simp only [Set.indicator_of_mem (Set.mem_compl hx), hgood x hx, le_rfl]
  have hbadsum : ∑' x, B.indicator (fun y => μ y * g y) x ≤ μ.toOuterMeasure B := by
    rw [PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun x => ?_
    by_cases hx : x ∈ B
    · simp only [Set.indicator_of_mem hx]
      calc μ x * g x ≤ μ x * 1 := by gcongr; exact hg x
        _ = μ x := mul_one _
    · simp [hx]
  calc _ ≤ ∑' x, μ' x * g x + μ.toOuterMeasure B := add_le_add hgoodsum hbadsum
    _ = _ := by rw [hBeq]

/-- **The probability of a bad step: for a stochastic decision process with finitely many states,
rewards at the stages, a horizon $H$, an initial state $s_1$, action laws, a set of bad steps given
by their index, state and action, and $T \in \mathbb{N}$: the probability that some of the first
$T$ steps is bad is at most the sum over $i < T$ of the probability that the step $i$ is bad.**

Source: derived here. -/
theorem toOuterMeasure_exists_bad_le (bad : ℕ → S → A → Prop) (T : ℕ) :
    (transcriptLaw P hP r H s₁ act T).toOuterMeasure {x | ∃ i : Fin T, bad i (x i).1 (x i).2.1} ≤
      ∑ i ∈ range T, (transcriptLaw P hP r H s₁ act (i + 1)).toOuterMeasure
        {x | bad i (x (Fin.last i)).1 (x (Fin.last i)).2.1} := by
  have hU : {x : Fin T → S × A × ℝ × S | ∃ i : Fin T, bad i (x i).1 (x i).2.1} =
      ⋃ i : Fin T, {x | bad i (x i).1 (x i).2.1} := by
    ext x
    simp
  rw [hU]
  refine (MeasureTheory.measure_iUnion_le _).trans (le_of_eq ?_)
  rw [tsum_fintype]
  rw [← Fin.sum_univ_eq_sum_range (fun i => (transcriptLaw P hP r H s₁ act (i + 1)).toOuterMeasure
    {x | bad i (x (Fin.last i)).1 (x (Fin.last i)).2.1}) T]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact toOuterMeasure_step_eq (fun o => bad i o.1 o.2.1) T i i.isLt

/-- **Leaving a set of states: for a stochastic decision process with finitely many states, rewards
at the stages, a horizon $H$, an initial state $s_1$, action laws, a set $G$ of states and
$q \in [0, \infty]$ such that from a state outside $G$ no transition enters $G$ and from a state
in $G$ every action enters $G$ with probability at most $q$: for every step $t$, the probability
that the state of the step $t$ lies in $G$ is at most $q^{t \bmod H}$.**

Source: derived here. -/
theorem toOuterMeasure_state_mem_le (G : Set S) (q : ℝ≥0∞)
    (hout : ∀ s, s ∉ G → ∀ a, (nextStateLaw P hP s a).toOuterMeasure G = 0)
    (hin : ∀ s, s ∈ G → ∀ a, (nextStateLaw P hP s a).toOuterMeasure G ≤ q) (t : ℕ) :
    (transcriptLaw P hP r H s₁ act (t + 1)).toOuterMeasure {x | (x (Fin.last t)).1 ∈ G} ≤
      q ^ (t % H) := by
  classical
  have hpre : ∀ t, {x : Fin (t + 1) → S × A × ℝ × S | (x (Fin.last t)).1 ∈ G} =
      (fun x => (x (Fin.last t)).1) ⁻¹' G := fun t => rfl
  rw [hpre, ← PMF.toOuterMeasure_map_apply, map_last_state_transcriptLaw,
    PMF.toOuterMeasure_map_apply]
  induction t with
  | zero => exact (PMF.toOuterMeasure_le_one _ _ _).trans (by simp)
  | succ t ih =>
    by_cases hw : (t + 1) % H = 0
    · rw [hw, pow_zero]
      exact PMF.toOuterMeasure_le_one _ _ _
    · have hmod : (t + 1) % H = t % H + 1 := by
        rcases Nat.eq_zero_or_pos H with h0 | hpos
        · subst h0
          simp
        · have hlt := Nat.mod_lt t hpos
          rw [Nat.add_mod] at hw ⊢
          rcases Nat.lt_or_ge H 2 with h2 | h2
          · exfalso
            apply hw
            have hH1 : H = 1 := by omega
            subst hH1
            simp [Nat.mod_one]
          · rw [Nat.mod_eq_of_lt (by omega : 1 < H)] at hw ⊢
            rcases Nat.lt_or_ge (t % H + 1) H with h3 | h3
            · exact Nat.mod_eq_of_lt h3
            · exfalso
              apply hw
              rw [show t % H + 1 = H by omega, Nat.mod_self]
      rw [hmod, pow_succ, mul_comm]
      -- the current state of the step `t + 1` is the next state of the step `t`
      have hcur : currentState H s₁ (t + 1) ⁻¹' G =
          (fun x : Fin (t + 1) → S × A × ℝ × S => (x (Fin.last t)).2.2.2) ⁻¹' G := by
        ext x
        simp only [Set.mem_preimage, currentState, hw, ↓reduceIte]
      rw [hcur, ← PMF.toOuterMeasure_map_apply, map_last_next_transcriptLaw,
        PMF.toOuterMeasure_bind_apply]
      have hstep : ∀ hist : Fin t → S × A × ℝ × S,
          ((act t hist (currentState H s₁ t hist)).bind fun a =>
            nextStateLaw P hP (currentState H s₁ t hist) a).toOuterMeasure G ≤
            q * (currentState H s₁ t ⁻¹' G).indicator 1 hist := fun hist => by
        rw [PMF.toOuterMeasure_bind_apply]
        by_cases hG : currentState H s₁ t hist ∈ G
        · rw [Set.indicator_of_mem (show hist ∈ currentState H s₁ t ⁻¹' G from hG),
            Pi.one_apply, mul_one]
          calc ∑' a, act t hist (currentState H s₁ t hist) a *
                (nextStateLaw P hP (currentState H s₁ t hist) a).toOuterMeasure G
              ≤ ∑' a, act t hist (currentState H s₁ t hist) a * q :=
                tsum_le_tsum fun a => by gcongr; exact hin _ hG a
            _ = q := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        · rw [Set.indicator_of_notMem (show hist ∉ currentState H s₁ t ⁻¹' G from hG), mul_zero]
          refine le_of_eq (tsum_eq_zero_iff.2 fun a => ?_)
          rw [hout _ hG a, mul_zero]
      calc ∑' hist, transcriptLaw P hP r H s₁ act t hist *
            ((act t hist (currentState H s₁ t hist)).bind fun a =>
              nextStateLaw P hP (currentState H s₁ t hist) a).toOuterMeasure G
          ≤ ∑' hist, transcriptLaw P hP r H s₁ act t hist *
            (q * (currentState H s₁ t ⁻¹' G).indicator 1 hist) :=
            tsum_le_tsum fun hist => by gcongr; exact hstep hist
        _ = q * (transcriptLaw P hP r H s₁ act t).toOuterMeasure (currentState H s₁ t ⁻¹' G) := by
            rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
            refine tsum_congr fun x => ?_
            simp only [Set.indicator_apply, Pi.one_apply]
            split_ifs <;> ring
        _ ≤ q * q ^ (t % H) := by gcongr

end Comparison

/-- **Policies measured on their first $H$ stages: for types $S$ of states and $A$ of actions and
a horizon $H$, the history-dependent randomized policies over all actions, to be measured with the
$\sigma$-algebra generated by the probabilities $\pi_t(a \mid h)$ of the actions at the stages
$t < H$.**

Source: introduced here as notation. -/
structure StagePolicy (S A : Type u) (H : ℕ) where
  /-- The policy. -/
  toPolicy : HistoryPolicy (fun _ : S => (Set.univ : Set A))

/-- **The $\sigma$-algebra of the first $H$ stages: on the history-dependent randomized policies
over all actions, for a horizon $H$, the coarsest $\sigma$-algebra for which every probability
$\pi_t(a \mid h)$ of an action at a stage $t < H$ is measurable.**

Source: introduced here as notation. -/
instance (H : ℕ) : MeasurableSpace (StagePolicy S A H) :=
  ⨆ (t : ℕ) (_ : t < H) (h : History S A t) (a : A),
    MeasurableSpace.comap (fun π : StagePolicy S A H => π.toPolicy.actionLaw t h a) inferInstance

/-- **Online algorithms: for types $S$ of states and $A$ of actions and integers $n$ and $H$, the
action laws $\alpha_t(\cdot \mid o, s)$ given the observations $o$ of the first $t$ steps and the
current state $s$, and, for the observations of the $n H$ steps of $n$ episodes of horizon $H$, a
probability measure on the history-dependent randomized policies, measured on their first $H$
stages: the law of the output.** The observations of a step are its state, its action, its reward
and its next state, so that the algorithm sees everything the process produces, the next state of
the last step of each episode included.

Source: introduced here as notation. -/
structure OnlineAlgorithm (S A : Type u) (n H : ℕ) where
  /-- The law of the action of a step, given the observations of the earlier steps and the
  current state. -/
  act : (t : ℕ) → (Fin t → S × A × ℝ × S) → S → PMF A
  /-- The law of the output policy, given all the observations. -/
  out : (Fin (n * H) → S × A × ℝ × S) → MeasureTheory.Measure (StagePolicy S A H)
  /-- The law of the output policy is a probability measure. -/
  isProbabilityMeasure_out : ∀ x, MeasureTheory.IsProbabilityMeasure (out x)

section Values

variable [Fintype S] [Fintype A] [Nonempty A]

/-- **The optimal values to go: for a decision process with finitely many states and actions
(nonempty), rewards $r_h(s, a)$ at the stages $h$, a horizon $H$ and $k \in \mathbb{N}$, the
function $W_k$ on the states with $W_0 = 0$ and
$W_{k+1}(s) = \max_a (r_{\max(H-k-1, 0)}(s, a) + \sum_{s'} P(s' \mid s, a) W_k(s'))$.**

Source: introduced here as notation. -/
noncomputable def optimalValueToGo (P : MDP S A ℝ) (r : ℕ → S → A → ℝ) (H : ℕ) : ℕ → S → ℝ
  | 0 => fun _ => 0
  | k + 1 => bellman (OptimalPolicySets.withReward P (r (H - (k + 1)))) 1
      (optimalValueToGo P r H k)

/-- **The optimal values of an episodic process: for a decision process with finitely many states
and actions (nonempty), rewards $r_h(s, a)$ at the stages $h$, a horizon $H$ and a stage
$h \le H$, the function $V^\ast_h = W_{H - h}$, so that $V^\ast_H = 0$ and
$V^\ast_h(s) = \max_a (r_h(s, a) + \sum_{s'} P(s' \mid s, a) V^\ast_{h+1}(s'))$ for $h < H$.** For
$h > H$ it is $0$.

Source: introduced here as notation. -/
noncomputable def optimalValue (P : MDP S A ℝ) (r : ℕ → S → A → ℝ) (H h : ℕ) : S → ℝ :=
  optimalValueToGo P r H (H - h)

/-- **The optimal action values of an episodic process: for a decision process with finitely many
states and actions (nonempty), rewards $r_h(s, a)$ at the stages $h$, a horizon $H$, a stage $h$,
a state $s$ and an action $a$, the number
$Q^\ast_h(s, a) = r_h(s, a) + \sum_{s'} P(s' \mid s, a) V^\ast_{h+1}(s')$.**

Source: introduced here as notation. -/
noncomputable def optimalQ (P : MDP S A ℝ) (r : ℕ → S → A → ℝ) (H h : ℕ) (s : S) (a : A) : ℝ :=
  qValue (OptimalPolicySets.withReward P (r h)) 1 (optimalValue P r H (h + 1)) s a

/-- **The value of a policy in an episodic process: for a stochastic decision process with
finitely many states (decidable equality) and actions (nonempty), rewards $r_h(s, a)$ at the
stages $h$, a horizon $H$, an initial state $s_1$ and a history-dependent randomized policy $\pi$,
the sum over $t < H$ of the expected reward $r_t(s_t, a_t)$ under the law of the histories of
$\pi$ from $s_1$ with $t + 1$ transitions.**

Source: introduced here as notation. -/
noncomputable def policyValue [DecidableEq S] (P : MDP S A ℝ) (hP : P.Stochastic)
    (r : ℕ → S → A → ℝ) (H : ℕ) (s₁ : S)
    (π : HistoryPolicy (fun _ : S => (Set.univ : Set A))) : ℝ :=
  ∑ t ∈ range H, ∑ p : History S A t × (A × S),
    (HistoryPolicy.law P hP π s₁ (t + 1) p).toReal * r t (History.last t p.1) p.2.1

/-- **The optimal value is the maximum of the optimal action values: for a decision process with
finitely many states and actions (nonempty), rewards $r_h(s, a)$ at the stages $h$, a horizon $H$, a
stage $h < H$ and a state $s$: $V^\ast_h(s) = \max_a Q^\ast_h(s, a)$.**

Source: derived here. -/
theorem optimalValue_eq_sup (P : MDP S A ℝ) (r : ℕ → S → A → ℝ) {H h : ℕ} (hh : h < H)
    (s : S) : optimalValue P r H h s = univ.sup' univ_nonempty (optimalQ P r H h s) := by
  have hk : H - h = (H - (h + 1)) + 1 := by omega
  have hk' : H - (H - (h + 1) + 1) = h := by omega
  rw [optimalValue, hk, optimalValueToGo, bellman, hk']
  rfl

variable [DecidableEq S]

omit [Nonempty A] in
-- One step of the law of the histories: a function of the history, the action and the next
-- state, averaged over the histories of `t + 1` transitions.
private theorem sum_law_succ (P : MDP S A ℝ) (hP : P.Stochastic)
    (π : HistoryPolicy (fun _ : S => (Set.univ : Set A))) (s₁ : S) (t : ℕ)
    (f : History S A t → A → S → ℝ) :
    ∑ p : History S A (t + 1), (HistoryPolicy.law P hP π s₁ (t + 1) p).toReal * f p.1 p.2.1 p.2.2 =
      ∑ h : History S A t, (HistoryPolicy.law P hP π s₁ t h).toReal *
        ∑ a, (π.actionLaw t h a).toReal * ∑ s', P.prob (History.last t h) a s' * f h a s' := by
  change ∑ p : History S A t × (A × S), _ = _
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun h _ => ?_
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun s' _ => ?_
  rw [HistoryPolicy.law_toReal_apply_succ]
  ring

/-- **The value of a policy is at most the average optimal action value of its first action: for a
stochastic decision process with finitely many states (decidable equality) and actions (nonempty),
rewards $r_h(s, a)$ at the stages $h$, a horizon $H \ge 1$, an initial state $s_1$ and a
history-dependent randomized policy $\pi$, whose first action has the law $\pi_0(\cdot \mid s_1)$:
the value of $\pi$ is at most $\sum_a \pi_0(a \mid s_1) Q^\ast_0(s_1, a)$.**

Source: derived here. -/
theorem policyValue_le_sum_optimalQ (P : MDP S A ℝ) (hP : P.Stochastic) (r : ℕ → S → A → ℝ)
    {H : ℕ} (hH : 1 ≤ H) (s₁ : S) (π : HistoryPolicy (fun _ : S => (Set.univ : Set A))) :
    policyValue P hP r H s₁ π ≤
      ∑ a, (π.actionLaw 0 s₁ a).toReal * optimalQ P r H 0 s₁ a := by
  set L := fun t => HistoryPolicy.law P hP π s₁ t with hL
  set ER := fun t => ∑ p : History S A t × (A × S),
    (HistoryPolicy.law P hP π s₁ (t + 1) p).toReal * r t (History.last t p.1) p.2.1 with hER
  -- one stage: the expected reward plus the average optimal value of the next stage
  have hstep : ∀ k, ER k + ∑ h' : History S A (k + 1), (L (k + 1) h').toReal *
      optimalValue P r H (k + 1) (History.last (k + 1) h') =
      ∑ h : History S A k, (L k h).toReal *
        ∑ a, (π.actionLaw k h a).toReal * optimalQ P r H k (History.last k h) a := by
    intro k
    have h1 : ER k = ∑ h : History S A k, (L k h).toReal *
        ∑ a, (π.actionLaw k h a).toReal * ∑ s', P.prob (History.last k h) a s' *
          r k (History.last k h) a := by
      exact sum_law_succ P hP π s₁ k fun h a _ => r k (History.last k h) a
    have h2 := sum_law_succ P hP π s₁ k fun _ _ s' => optimalValue P r H (k + 1) s'
    simp only [hL] at h2 ⊢
    change _ + ∑ p : History S A (k + 1), _ * optimalValue P r H (k + 1) p.2.2 = _
    rw [h1, h2, ← sum_add_distrib]
    refine sum_congr rfl fun h _ => ?_
    rw [← mul_add, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_add]
    congr 1
    have hrow := hP.2 (History.last k h) a
    simp only [optimalQ, qValue, OptimalPolicySets.withReward, one_mul]
    rw [← sum_mul, hrow, one_mul]
  -- the average of the action values is at most the optimal value
  have havg : ∀ k, k < H → ∀ h : History S A k,
      ∑ a, (π.actionLaw k h a).toReal * optimalQ P r H k (History.last k h) a ≤
        optimalValue P r H k (History.last k h) := by
    intro k hk h
    rw [optimalValue_eq_sup P r hk]
    calc ∑ a, (π.actionLaw k h a).toReal * optimalQ P r H k (History.last k h) a
        ≤ ∑ a, (π.actionLaw k h a).toReal *
          univ.sup' univ_nonempty (optimalQ P r H k (History.last k h)) :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            (le_sup' (optimalQ P r H k (History.last k h)) (mem_univ a)) ENNReal.toReal_nonneg
      _ = _ := by
          rw [← sum_mul, MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one, one_mul]
  -- backward induction: the rewards from the stage `k` on are at most the average optimal value
  have hback : ∀ j k, k + j = H → ∑ t ∈ Ico k H, ER t ≤
      ∑ h : History S A k, (L k h).toReal * optimalValue P r H k (History.last k h) := by
    intro j
    induction j with
    | zero =>
      intro k hk
      subst hk
      simp [optimalValue, optimalValueToGo]
    | succ j ih =>
      intro k hk
      have hkH : k < H := by omega
      rw [sum_eq_sum_Ico_succ_bot hkH]
      calc ER k + ∑ t ∈ Ico (k + 1) H, ER t
          ≤ ER k + ∑ h' : History S A (k + 1), (L (k + 1) h').toReal *
            optimalValue P r H (k + 1) (History.last (k + 1) h') :=
            by gcongr; exact ih (k + 1) (by omega)
        _ = _ := hstep k
        _ ≤ _ := sum_le_sum fun h _ =>
            mul_le_mul_of_nonneg_left (havg k hkH h) ENNReal.toReal_nonneg
  -- the first stage
  have hfirst : policyValue P hP r H s₁ π = ER 0 + ∑ t ∈ Ico 1 H, ER t := by
    rw [policyValue, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < H)]
  have hL0 : ∀ h : History S A 0, (L 0 h).toReal = if h = s₁ then 1 else 0 := fun h => by
    change (HistoryPolicy.law P hP π s₁ 0 h).toReal = _
    rw [HistoryPolicy.law_toReal_apply]
    by_cases hh : h = s₁ <;> simp [HistoryPolicy.weight, HistoryPolicy.factors, History.origin, hh]
  rw [hfirst]
  calc ER 0 + ∑ t ∈ Ico 1 H, ER t
      ≤ ER 0 + ∑ h' : History S A 1, (L 1 h').toReal *
        optimalValue P r H 1 (History.last 1 h') :=
        by gcongr; exact hback (H - 1) 1 (by omega)
    _ = ∑ h : History S A 0, (L 0 h).toReal *
        ∑ a, (π.actionLaw 0 h a).toReal * optimalQ P r H 0 (History.last 0 h) a := hstep 0
    _ = _ := by
        change ∑ h : S, (L 0 h).toReal * _ = _
        simp only [hL0, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
        rfl

omit [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S] in
-- The probability of an action at a stage `t < H` is a measurable function of the policy.
private theorem measurable_actionLaw {H t : ℕ} (ht : t < H) (h : History S A t) (a : A) :
    Measurable (fun π : StagePolicy S A H => π.toPolicy.actionLaw t h a) :=
  Measurable.of_comap_le (le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le h
    (le_iSup_of_le a le_rfl))))

omit [Nonempty A] in
-- The probability of a history with at most `H` transitions is a measurable function of the
-- policy.
private theorem measurable_law_toReal (P : MDP S A ℝ) (hP : P.Stochastic) (s₁ : S) {H : ℕ} :
    ∀ t, t ≤ H → ∀ h : History S A t,
      Measurable (fun π : StagePolicy S A H => (HistoryPolicy.law P hP π.toPolicy s₁ t h).toReal)
  | 0, _, h => by
    have hc : ∀ π : StagePolicy S A H, (HistoryPolicy.law P hP π.toPolicy s₁ 0 h).toReal =
        if h = s₁ then 1 else 0 := fun π => by
      rw [HistoryPolicy.law_toReal_apply]
      by_cases hh : h = s₁ <;>
        simp [HistoryPolicy.weight, HistoryPolicy.factors, History.origin, hh]
    simp only [hc]
    exact measurable_const
  | t + 1, ht, p => by
    have hc : ∀ π : StagePolicy S A H, (HistoryPolicy.law P hP π.toPolicy s₁ (t + 1) p).toReal =
        (HistoryPolicy.law P hP π.toPolicy s₁ t p.1).toReal *
          (π.toPolicy.actionLaw t p.1 p.2.1).toReal * P.prob (History.last t p.1) p.2.1 p.2.2 :=
      fun π => HistoryPolicy.law_toReal_apply_succ P hP π.toPolicy s₁ t p.1 p.2.1 p.2.2
    simp only [hc]
    exact (((measurable_law_toReal P hP s₁ t (by omega) p.1).mul
      (measurable_actionLaw (by omega) p.1 p.2.1).ennreal_toReal)).mul_const _

omit [Nonempty A] in
/-- **The value of a policy is measurable: for a stochastic decision process with finitely many
states (decidable equality) and actions, rewards at the stages, a horizon $H$ and an initial state
$s_1$, the value of a history-dependent randomized policy is a measurable function of the policy,
for the $\sigma$-algebra generated by the probabilities of the actions at the stages $t < H$.**

Source: derived here. -/
theorem measurable_policyValue (P : MDP S A ℝ) (hP : P.Stochastic) (r : ℕ → S → A → ℝ) (H : ℕ)
    (s₁ : S) : Measurable (fun π : StagePolicy S A H => policyValue P hP r H s₁ π.toPolicy) := by
  refine Finset.measurable_sum _ fun t ht => Finset.measurable_sum _ fun p _ => ?_
  exact (measurable_law_toReal P hP s₁ (t + 1) (Nat.succ_le_of_lt (mem_range.1 ht)) p).mul_const _


end Values

end Cslib.Algorithms.Lean.MarkovDecision.OnlineEpisodic
