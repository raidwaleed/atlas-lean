/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.CommunicatingHistory
public import CSLibExt.Algorithms.Lean.MDP.Diameter

/-!
# Communicating Markov decision processes: histories and finite diameter

A Markov decision process with finitely many states, a nonempty finite set of actions and stochastic
transitions is communicating in the sense of `CommunicatingHistory`, where every state $s'$ is
reached from every state $s$, $s' = s$ included, with positive probability at some time $t \ge 2$
under some randomized history-dependent policy, exactly when its diameter $D(M)$ in the sense of
`Diameter` is finite:

$$\text{communicating by histories} \iff D(M) < \infty.$$

Both conditions say that every state is reached from every other state through a path of transitions
of positive probability, a transition from $x$ to $y$ being one with $p(y \mid x, a) > 0$ for some
action $a$.

**Proof.** A history of positive mass moves along transitions of positive probability, and a policy
that plays the actions of a path in turn gives the end of the path positive probability. A finite
diameter gives, for $s \ne s'$, a stationary deterministic policy that reaches $s'$ almost surely,
hence a path. Conversely, given paths to $s'$ from every state, the stationary deterministic policy
that moves from each state to a state closer to $s'$ avoids $s'$ during $N$ transitions with
probability at most some $c < 1$, and during $N k$ transitions with probability at most $c^k$, so it
reaches $s'$ almost surely and `MDP.communicating_iff` applies. A return to $s$ uses a path to
another state and back, or any action when there is a single state.

* `MDP.HasTransition`: the transitions of positive probability.
* `isCommunicatingByHistories_iff_transGen`, `communicating_iff_transGen`: both conditions as
  conditions on paths.
* `isCommunicatingByHistories_iff_communicating`: the equivalence.

## References

* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020), Section
  38.1, in substance.
* T. Jaksch, R. Ortner and P. Auer, *Near-optimal Regret Bounds for Reinforcement Learning*,
  J. Mach. Learn. Res. 11 (2010), 1563–1600, Section 1, the discussion after Definition 1, in
  substance.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace Cslib.Algorithms.Lean.MarkovDecision

universe u

variable {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S]

/-- **A transition of positive probability: in a Markov decision process with transition
probabilities $p(y \mid x, a)$, there is a transition from the state $x$ to the state $y$ when
$p(y \mid x, a) > 0$ for some action $a$.**

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
Section 38.1, in substance. Introduced here, as notation: this definition. -/
def MDP.HasTransition (M : MDP S A ℝ) (x y : S) : Prop := ∃ a, 0 < M.prob x a y

namespace HistoryPolicy

-- The policy that plays the action `f t` at time `t`, whatever the history.
private noncomputable def ofTimes (f : ℕ → A) :
    HistoryPolicy (fun _ : S => (Set.univ : Set A)) where
  actionLaw t _ := PMF.pure (f t)
  available_mass _ _ _ ha := (ha (Set.mem_univ _)).elim

end HistoryPolicy

open HistoryPolicy

variable {M : MDP S A ℝ} {hM : M.Stochastic}

-- The mass of a history of positive length splits into that of its prefix and the last transition.
private lemma law_succ_ne_zero {π : HistoryPolicy (fun _ : S => (Set.univ : Set A))} {s : S}
    {n : ℕ} {h : History S A n} {a : A} {y : S}
    (hne : HistoryPolicy.law M hM π s (n + 1) (h, a, y) ≠ 0) :
    HistoryPolicy.law M hM π s n h ≠ 0 ∧ 0 < M.prob (History.last n h) a y := by
  have h1 := HistoryPolicy.law_toReal_apply_succ M hM π s n h a y
  have h2 : (HistoryPolicy.law M hM π s (n + 1) (h, a, y)).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨hne, PMF.apply_ne_top _ _⟩
  rw [h1] at h2
  refine ⟨fun h0 => h2 (by rw [h0]; simp), lt_of_le_of_ne (hM.1 _ _ _) fun h0 => h2 ?_⟩
  rw [← h0, mul_zero]

-- A history of positive mass from `s` ends at a state reachable from `s`.
private lemma reflTransGen_of_law_ne_zero (π : HistoryPolicy (fun _ : S => (Set.univ : Set A)))
    (s : S) : ∀ (n : ℕ) (h : History S A n), HistoryPolicy.law M hM π s n h ≠ 0 →
      Relation.ReflTransGen M.HasTransition s (History.last n h)
  | 0, h, hne => by
    have h1 := HistoryPolicy.law_toReal_apply M hM π s 0 h
    have h2 : (HistoryPolicy.law M hM π s 0 h).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.2 ⟨hne, PMF.apply_ne_top _ _⟩
    rw [h1] at h2
    have hs : h = s := by
      by_contra hhs
      exact h2 (by simp [HistoryPolicy.weight, HistoryPolicy.factors, History.origin, hhs])
    rw [show History.last 0 h = h from rfl, hs]
  | n + 1, h, hne => by
    obtain ⟨hpre, hprob⟩ := law_succ_ne_zero (h := h.1) (a := h.2.1) (y := h.2.2) hne
    exact (reflTransGen_of_law_ne_zero π s n h.1 hpre).tail ⟨h.2.1, hprob⟩

-- A history of positive mass from `s` that visits `s'` after some transition shows that `s'` is
-- reachable from `s` in at least one transition.
private lemma transGen_of_law_ne_zero_of_visits
    (π : HistoryPolicy (fun _ : S => (Set.univ : Set A))) (s s' : S) :
    ∀ (n : ℕ) (h : History S A n), HistoryPolicy.law M hM π s n h ≠ 0 →
      History.Visits s' n h → Relation.TransGen M.HasTransition s s'
  | 0, _, _, hv => hv.elim
  | n + 1, h, hne, hv => by
    obtain ⟨hpre, hprob⟩ := law_succ_ne_zero (h := h.1) (a := h.2.1) (y := h.2.2) hne
    rcases hv with hv | hv
    · exact transGen_of_law_ne_zero_of_visits π s s' n h.1 hpre hv
    · rw [← hv]
      exact Relation.TransGen.tail' (reflTransGen_of_law_ne_zero π s n h.1 hpre) ⟨h.2.1, hprob⟩

-- The law of a history of `n` transitions under `ofTimes f` depends only on the actions
-- `f 0, …, f (n - 1)`.
private lemma law_ofTimes_congr (s : S) {f g : ℕ → A} : ∀ (n : ℕ), (∀ k < n, f k = g k) →
    ∀ h : History S A n, HistoryPolicy.law M hM (ofTimes f) s n h =
      HistoryPolicy.law M hM (ofTimes g) s n h
  | 0, _, h => by
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (HistoryPolicy.law M hM (ofTimes f) s 0) h),
      ← ENNReal.ofReal_toReal (PMF.apply_ne_top (HistoryPolicy.law M hM (ofTimes g) s 0) h),
      HistoryPolicy.law_toReal_apply, HistoryPolicy.law_toReal_apply]
    simp [HistoryPolicy.weight, HistoryPolicy.factors]
  | n + 1, hfg, h => by
    have hlaw : ∀ φ : ℕ → A, HistoryPolicy.law M hM (ofTimes φ) s (n + 1) h =
        ENNReal.ofReal ((HistoryPolicy.law M hM (ofTimes φ) s n h.1).toReal *
          ((PMF.pure (φ n)) h.2.1).toReal * M.prob (History.last n h.1) h.2.1 h.2.2) := by
      intro φ
      have e := HistoryPolicy.law_toReal_apply_succ M hM (ofTimes φ) s n h.1 h.2.1 h.2.2
      change _ = ENNReal.ofReal ((HistoryPolicy.law M hM (ofTimes φ) s n h.1).toReal *
        (((ofTimes φ).actionLaw n h.1) h.2.1).toReal * M.prob (History.last n h.1) h.2.1 h.2.2)
      rw [← e, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    rw [hlaw f, hlaw g, law_ofTimes_congr s n (fun k hk => hfg k (by omega)) h.1,
      hfg n (by omega)]

-- A state reachable from `s` in at least one transition is the last state of a history of positive
-- mass, of positive length, under a policy that plays one action at each time.
private lemma exists_law_ne_zero_of_transGen (s : S) {s' : S}
    (hr : Relation.TransGen M.HasTransition s s') :
    ∃ (f : ℕ → A) (n : ℕ) (h : History S A (n + 1)), History.last (n + 1) h = s' ∧
      HistoryPolicy.law M hM (ofTimes f) s (n + 1) h ≠ 0 := by
  induction hr with
  | @single c hst =>
    obtain ⟨a, ha⟩ := hst
    refine ⟨fun _ => a, 0, ((s : History S A 0), a, c), rfl, ?_⟩
    intro h0
    have h1 := HistoryPolicy.law_toReal_apply_succ M hM (ofTimes fun _ => a) s 0 s a c
    rw [h0, ENNReal.toReal_zero, HistoryPolicy.law_toReal_apply] at h1
    simp [HistoryPolicy.weight, HistoryPolicy.factors, History.origin, ofTimes, History.last]
      at h1
    exact ha.ne' h1.symm
  | @tail b c _ hbc ih =>
    obtain ⟨f, n, h, hlast, hne⟩ := ih
    obtain ⟨a, ha⟩ := hbc
    set g : ℕ → A := fun k => if k = n + 1 then a else f k with hg
    have hcongr := law_ofTimes_congr (hM := hM) s (f := g) (g := f) (n + 1)
      (fun k hk => by simp [hg, show k ≠ n + 1 by omega]) h
    refine ⟨g, n + 1, (h, a, c), rfl, fun h0 => ?_⟩
    have h1 := HistoryPolicy.law_toReal_apply_succ M hM (ofTimes g) s (n + 1) h a c
    rw [h0, ENNReal.toReal_zero, hcongr, hlast] at h1
    have h2 : (HistoryPolicy.law M hM (ofTimes f) s (n + 1) h).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.2 ⟨hne, PMF.apply_ne_top _ _⟩
    have hact : ((PMF.pure (g (n + 1))) a).toReal = 1 := by simp [hg]
    change 0 = (HistoryPolicy.law M hM (ofTimes f) s (n + 1) h).toReal *
      ((PMF.pure (g (n + 1))) a).toReal * M.prob b a c at h1
    rw [hact, mul_one] at h1
    rcases mul_eq_zero.1 h1.symm with h1 | h1
    · exact h2 h1
    · exact ha.ne' h1

variable (M hM) in
/-- **A stochastic Markov decision process with finitely many states and actions is communicating by
histories exactly when every state $s'$ is reached from every state $s$, $s' = s$ included, through
a path of transitions of positive probability.** Let $M$ be a Markov decision process with a finite
set of states $S$, a finite set of actions $A$ and transition probabilities $p(y \mid x, a)$ that
are nonnegative and sum to $1$ over $y$. There is a transition from $x$ to $y$ when
$p(y \mid x, a) > 0$ for some action $a$, and a path from $s$ to $s'$ is a sequence of one or more
such transitions. The process is communicating by histories when for all states $s, s'$ some
randomized history-dependent policy $\pi$ and some time $t \ge 2$ give
$\mathbb{P}^\pi_{s,t}(S_t = s') > 0$.

Source: derived here. -/
theorem isCommunicatingByHistories_iff_transGen :
    IsCommunicatingByHistories M hM ↔ ∀ s s', Relation.TransGen M.HasTransition s s' := by
  constructor
  · intro hc s s'
    obtain ⟨π, t, ht, hpos⟩ := hc s s'
    obtain ⟨m, rfl⟩ : ∃ m, t = m + 2 := ⟨t - 2, by omega⟩
    obtain ⟨h, hlast, hne⟩ := (reachProb_pos_iff π s s' (m + 2)).1 hpos
    change History S A (m + 1) at h
    obtain ⟨hpre, hprob⟩ := law_succ_ne_zero (h := h.1) (a := h.2.1) (y := h.2.2) hne
    rw [← hlast]
    exact Relation.TransGen.tail' (reflTransGen_of_law_ne_zero π s m h.1 hpre) ⟨h.2.1, hprob⟩
  · intro hr s s'
    obtain ⟨f, n, h, hlast, hne⟩ := exists_law_ne_zero_of_transGen (hM := hM) s (hr s s')
    exact ⟨ofTimes f, n + 2, by omega, (reachProb_pos_iff _ s s' (n + 2)).2 ⟨h, hlast, hne⟩⟩

-- If `s'` is reached almost surely from `s ≠ s'` under some stationary deterministic policy, it is
-- reachable from `s`.
private lemma transGen_of_tendsto {π : S → A} {s s' : S}
    (hπ : Tendsto (MDP.hittingTimeTail M hM π s s') atTop (𝓝 0)) :
    Relation.TransGen M.HasTransition s s' := by
  obtain ⟨t, ht⟩ := (hπ.eventually (gt_mem_nhds (zero_lt_one' ℝ≥0∞))).exists
  by_contra hno
  apply ht.ne
  rw [MDP.hittingTimeTail, PMF.toOuterMeasure_apply_eq_one_iff]
  intro h hh hv
  exact hno (transGen_of_law_ne_zero_of_visits _ s s' t h ((PMF.mem_support_iff _ _).1 hh) hv)

-- `x` reaches `s'` in at most `n` transitions of positive probability.
private def ReachWithin (M : MDP S A ℝ) (s' : S) : ℕ → S → Prop
  | 0, x => x = s'
  | n + 1, x => x = s' ∨ ∃ a y, 0 < M.prob x a y ∧ ReachWithin M s' n y

omit [Fintype S] [Fintype A] [DecidableEq S] in
-- A state from which `s'` is reachable reaches it in at most some number of transitions.
private lemma exists_reachWithin {s' x : S} (h : Relation.ReflTransGen M.HasTransition x s') :
    ∃ n, ReachWithin M s' n x := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | head hxy _ ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨a, ha⟩ := hxy
    exact ⟨n + 1, Or.inr ⟨a, _, ha, hn⟩⟩

-- If `s'` is reachable from every state, a stationary deterministic policy that moves to a state
-- closer to `s'` reaches `s'` almost surely from every other state: from every state other than
-- `s'` it avoids `s'` during `N` transitions with probability at most `c < 1`, so the probability
-- of avoiding `s'` during `N k` transitions is at most `c ^ k`.
private lemma exists_tendsto_of_reach [Nonempty A] (s' : S)
    (hreach : ∀ x, Relation.ReflTransGen M.HasTransition x s') :
    ∃ π : S → A, ∀ s, s ≠ s' → Tendsto (MDP.hittingTimeTail M hM π s s') atTop (𝓝 0) := by
  classical
  have hex : ∀ x, ∃ n, ReachWithin M s' n x := fun x => exists_reachWithin (hreach x)
  set d : S → ℕ := fun x => Nat.find (hex x) with hddef
  have hd : ∀ x, ReachWithin M s' (d x) x := fun x => Nat.find_spec (hex x)
  have hdmin : ∀ x n, ReachWithin M s' n x → d x ≤ n := fun x n h => Nat.find_min' (hex x) h
  have hstep : ∀ x, x ≠ s' → ∃ a y, 0 < M.prob x a y ∧ d y < d x := by
    intro x hx
    have hdx := hd x
    obtain ⟨m, hm⟩ : ∃ m, d x = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
      rw [h0] at hdx
      exact hx hdx
    rw [hm] at hdx
    rcases hdx with h | ⟨a, y, ha, hy⟩
    · exact absurd h hx
    · exact ⟨a, y, ha, by have := hdmin y m hy; omega⟩
  set π : S → A := fun x =>
    if hx : x = s' then Classical.arbitrary A else Classical.choose (hstep x hx) with hπdef
  set nxt : S → S := fun x =>
    if hx : x = s' then s' else Classical.choose (Classical.choose_spec (hstep x hx)) with hnxt
  have hπ : ∀ x, x ≠ s' → 0 < M.prob x (π x) (nxt x) ∧ d (nxt x) < d x := by
    intro x hx
    simp only [hπdef, hnxt, hx, dite_false]
    exact Classical.choose_spec (Classical.choose_spec (hstep x hx))
  refine ⟨π, fun s hs => ?_⟩
  -- the tails as real numbers
  set v : ℕ → S → ℝ := fun t x => (MDP.hittingTimeTail M hM π x s' t).toReal with hv
  have hle1 : ∀ t x, MDP.hittingTimeTail M hM π x s' t ≤ 1 := fun t x =>
    (MDP.antitone_hittingTimeTail M hM π x s' (Nat.zero_le t)).trans
      (MDP.hittingTimeTail_zero M hM π x s').le
  have hntop : ∀ t x, MDP.hittingTimeTail M hM π x s' t ≠ ⊤ := fun t x =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (hle1 t x)
  have hv0 : ∀ t x, 0 ≤ v t x := fun t x => ENNReal.toReal_nonneg
  have hv1 : ∀ t x, v t x ≤ 1 := fun t x => by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hle1 t x)
  have hvzero : ∀ x, v 0 x = 1 := fun x => by simp [hv, MDP.hittingTimeTail_zero]
  have hvsucc : ∀ t x, v (t + 1) x = ∑ y with y ≠ s', M.prob x (π x) y * v t y := by
    intro t x
    simp only [hv]
    rw [MDP.hittingTimeTail_succ, ENNReal.toReal_sum fun y _ =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hntop t y)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hM.1 _ _ _)]
  have hvanti : ∀ x, Antitone fun t => v t x := fun x t m htm =>
    ENNReal.toReal_mono (hntop t x) (MDP.antitone_hittingTimeTail M hM π x s' htm)
  have hsum1 : ∀ x a, ∑ y with y ≠ s', M.prob x a y ≤ 1 := fun x a =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun y _ _ => hM.1 x a y).trans (hM.2 x a).le
  -- the chosen transitions have probability at least `ε > 0`
  obtain ⟨ε, hε0, hε1, hεle⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ x, x ≠ s' → ε ≤ M.prob x (π x) (nxt x) := by
    set g : S → ℝ := fun x => if x = s' then 1 else M.prob x (π x) (nxt x) with hg
    obtain ⟨x₀, -, hx₀⟩ := Finset.exists_min_image Finset.univ g ⟨s', Finset.mem_univ _⟩
    refine ⟨g x₀, ?_, ?_, fun x hx => ?_⟩
    · by_cases h : x₀ = s'
      · simp [hg, h]
      · simpa [hg, h] using (hπ x₀ h).1
    · simpa [hg] using hx₀ s' (Finset.mem_univ _)
    · simpa [hg, hx] using hx₀ x (Finset.mem_univ _)
  -- avoiding `s'` during `m + 1` transitions from a state at distance at most `m + 1`
  have hF : ∀ x a, ∑ y with y ≠ s', M.prob x a y = 1 - M.prob x a s' := by
    intro x a
    rw [Finset.filter_ne' Finset.univ s', Finset.sum_erase_eq_sub (Finset.mem_univ _), hM.2 x a]
  -- avoiding `s'` during `m + 1` transitions from a state at distance at most `m + 1`
  have hbound : ∀ m x, x ≠ s' → d x ≤ m + 1 → v (m + 1) x ≤ 1 - ε ^ (m + 1) := by
    intro m
    induction m with
    | zero =>
      intro x hx hdx
      have hnx : nxt x = s' := by
        have h0 : d (nxt x) = 0 := by have := (hπ x hx).2; omega
        have := hd (nxt x)
        rw [h0] at this
        exact this
      rw [hvsucc]
      calc ∑ y with y ≠ s', M.prob x (π x) y * v 0 y = ∑ y with y ≠ s', M.prob x (π x) y :=
            Finset.sum_congr rfl fun y _ => by rw [hvzero, mul_one]
        _ = 1 - M.prob x (π x) s' := hF x (π x)
        _ ≤ 1 - ε ^ (0 + 1) := by
            have := hεle x hx
            rw [hnx] at this
            simp only [zero_add, pow_one]
            linarith
    | succ k ih =>
      intro x hx hdx
      set y₀ := nxt x with hy₀
      have hp₀ : ε ≤ M.prob x (π x) y₀ := hεle x hx
      have hdlt : d y₀ < d x := (hπ x hx).2
      rw [hvsucc]
      by_cases hys : y₀ = s'
      · calc ∑ y with y ≠ s', M.prob x (π x) y * v (k + 1) y ≤ ∑ y with y ≠ s', M.prob x (π x) y :=
              Finset.sum_le_sum fun y _ =>
                mul_le_of_le_one_right (hM.1 _ _ _) (hv1 _ _)
          _ = 1 - M.prob x (π x) s' := hF x (π x)
          _ ≤ 1 - ε ^ (k + 1 + 1) := by
              rw [hys] at hp₀
              have : ε ^ (k + 1 + 1) ≤ ε := pow_le_of_le_one hε0.le hε1 (by omega)
              linarith
      · have hmem : y₀ ∈ Finset.univ.filter (fun y => y ≠ s') := by simp [hys]
        have hdy : d y₀ ≤ k + 1 := by omega
        have hih := ih y₀ hys hdy
        rw [← Finset.add_sum_erase _ _ hmem]
        have hrest : ∑ y ∈ (Finset.univ.filter (fun y => y ≠ s')).erase y₀,
            M.prob x (π x) y * v (k + 1) y ≤
              ∑ y ∈ (Finset.univ.filter (fun y => y ≠ s')).erase y₀, M.prob x (π x) y :=
          Finset.sum_le_sum fun y _ => mul_le_of_le_one_right (hM.1 _ _ _) (hv1 _ _)
        have htot := Finset.add_sum_erase _ (fun y => M.prob x (π x) y) hmem
        have h1 := hsum1 x (π x)
        have hpow0 : 0 ≤ ε ^ (k + 1) := pow_nonneg hε0.le _
        have hprob0 := hM.1 x (π x) y₀
        rw [pow_succ]
        nlinarith
  -- a number `N` of transitions after which `s'` is avoided with probability at most `c < 1`
  set N := Finset.univ.sup d + 1 with hN
  set c := 1 - ε ^ N with hc
  have hc0 : 0 ≤ c := by
    have : ε ^ N ≤ 1 := pow_le_one₀ hε0.le hε1
    linarith
  have hc1 : c < 1 := by
    have : 0 < ε ^ N := pow_pos hε0 N
    linarith
  have hvN : ∀ x, x ≠ s' → v N x ≤ c := fun x hx =>
    hbound _ x hx (by have := Finset.le_sup (f := d) (Finset.mem_univ x); omega)
  -- the probability of avoiding `s'` multiplies along consecutive blocks of transitions
  have hmul : ∀ t (B : ℝ), (∀ y, y ≠ s' → v t y ≤ B) → ∀ n x, x ≠ s' → v (n + t) x ≤ v n x * B := by
    intro t B hB n
    induction n with
    | zero => intro x hx; rw [zero_add, hvzero, one_mul]; exact hB x hx
    | succ n ih =>
      intro x hx
      rw [show n + 1 + t = n + t + 1 by omega, hvsucc, hvsucc, Finset.sum_mul]
      refine Finset.sum_le_sum fun y hy => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih y (Finset.mem_filter.1 hy).2) (hM.1 _ _ _)
  have hgeom : ∀ k x, x ≠ s' → v (N * k) x ≤ c ^ k := by
    intro k
    induction k with
    | zero => intro x _; simp [hvzero]
    | succ k ih =>
      intro x hx
      rw [show N * (k + 1) = N + N * k by ring]
      calc v (N + N * k) x ≤ v N x * c ^ k := hmul (N * k) (c ^ k) ih N x hx
        _ ≤ c * c ^ k := mul_le_mul_of_nonneg_right (hvN x hx) (pow_nonneg hc0 k)
        _ = c ^ (k + 1) := by ring
  -- hence the tails tend to `0`
  have hNpos : N ≠ 0 := by omega
  have hreal : Tendsto (fun t => v t s) atTop (𝓝 0) := by
    refine squeeze_zero (fun t => hv0 t s) (fun t => ?_)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).comp (Nat.tendsto_div_const_atTop hNpos))
    exact (hvanti s (Nat.mul_div_le t N)).trans (hgeom (t / N) s hs)
  have h := ENNReal.tendsto_ofReal hreal
  rw [ENNReal.ofReal_zero] at h
  refine h.congr fun t => ?_
  exact ENNReal.ofReal_toReal (hntop t s)

variable (M hM) in
/-- **A stochastic Markov decision process with finitely many states and actions has finite diameter
exactly when every state $s'$ is reached from every other state $s$ through a path of transitions of
positive probability.** Let $M$ be a Markov decision process with a finite set of states $S$, a
finite set of actions $A$ and transition probabilities $p(y \mid x, a)$ that are nonnegative and sum
to $1$ over $y$. There is a transition from $x$ to $y$ when $p(y \mid x, a) > 0$ for some action
$a$, and a path from $s$ to $s'$ is a sequence of one or more such transitions. The diameter is
$D(M) = \sup_{s \ne s'} \inf_\pi \mathbb{E}[T(s' \mid M, \pi, s)]$, the infimum over the stationary
deterministic policies $\pi$ of the expected first time $t \ge 1$ at which the state is $s'$ when
$\pi$ is run from $s$.

Source: derived here. -/
theorem communicating_iff_transGen :
    MDP.Communicating M hM ↔ ∀ s s', s ≠ s' → Relation.TransGen M.HasTransition s s' := by
  rw [MDP.communicating_iff]
  constructor
  · intro h s s' hss'
    obtain ⟨π, hπ⟩ := h s s' hss'
    exact transGen_of_tendsto hπ
  · intro h s s' hss'
    have : Nonempty A := by
      rcases h s s' hss' with ⟨a, _⟩ | ⟨_, ⟨a, _⟩⟩
      · exact ⟨a⟩
      · exact ⟨a⟩
    have hreach : ∀ x, Relation.ReflTransGen M.HasTransition x s' := fun x => by
      by_cases hx : x = s'
      · rw [hx]
      · exact (h x s' hx).to_reflTransGen
    obtain ⟨π, hπ⟩ := exists_tendsto_of_reach (hM := hM) s' hreach
    exact ⟨π, hπ s hss'⟩

variable (M hM) in
/-- **A stochastic Markov decision process with finitely many states and a nonempty finite set of
actions is communicating by histories exactly when its diameter is finite.** Let $M$ be a Markov
decision process with a finite set of states $S$, a finite set of actions $A$ and transition
probabilities $p(y \mid x, a)$ that are nonnegative and sum to $1$ over $y$. The process is
communicating by histories when for all states $s, s'$ some randomized history-dependent policy
$\pi$ and some time $t \ge 2$ give $\mathbb{P}^\pi_{s,t}(S_t = s') > 0$. The diameter is
$D(M) = \sup_{s \ne s'} \inf_\pi \mathbb{E}[T(s' \mid M, \pi, s)]$, the infimum over the stationary
deterministic policies $\pi$ of the expected first time $t \ge 1$ at which the state is $s'$ when
$\pi$ is run from $s$.

Source: T. Jaksch, R. Ortner and P. Auer, *Near-optimal Regret Bounds for Reinforcement Learning*,
J. Mach. Learn. Res. 11 (2010), 1563–1600, Section 1, the discussion after Definition 1, which calls
processes with finite diameter communicating, and T. Lattimore and Cs. Szepesvári, *Bandit
Algorithms*, Cambridge University Press (2020), Section 38.1, in substance. Derived here: the
equivalence of the two definitions. -/
theorem isCommunicatingByHistories_iff_communicating [Nonempty A] :
    IsCommunicatingByHistories M hM ↔ MDP.Communicating M hM := by
  rw [isCommunicatingByHistories_iff_transGen, communicating_iff_transGen]
  refine ⟨fun h s s' _ => h s s', fun h s s' => ?_⟩
  by_cases hss' : s = s'
  · subst hss'
    by_cases hone : ∃ y, y ≠ s
    · obtain ⟨y, hy⟩ := hone
      exact (h s y (Ne.symm hy)).trans (h y s hy)
    · push Not at hone
      obtain ⟨a⟩ := (inferInstance : Nonempty A)
      refine Relation.TransGen.single ⟨a, ?_⟩
      have hsum := hM.2 s a
      rw [Finset.sum_eq_single s (fun y _ hy => absurd (hone y) hy)
        (fun hs => absurd (Finset.mem_univ s) hs)] at hsum
      rw [hsum]
      exact one_pos
  · exact h s s' hss'

end Cslib.Algorithms.Lean.MarkovDecision
