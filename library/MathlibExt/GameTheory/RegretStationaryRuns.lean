/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.RegretBlumMansour
public import MathlibExt.GameTheory.RegretModificationRules
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Swap and internal regret by stationary plays

For a finite set of at least two actions, two constructions build a play from the recommendations
of learners. The swap regret of every play of the first is at most the sum of the external regrets
of its learners on the losses that they are fed. The internal regret of every play of the second,
over the ordered pairs of distinct actions, is the external regret of its learner on the losses
that it is fed. In each round, both play a fixed point of a linear map, given by the
recommendations, that takes distributions over the actions to distributions over the actions.

* Blum and Mansour run one learner for each action. The recommendations are the rows of a
  row-stochastic matrix, the play is a stationary distribution of this matrix, and the learner of
  the action `a` is fed the losses multiplied by the probability that the play gives to `a`.
* Stoltz and Lugosi run a single learner on the ordered pairs of distinct actions. The pair `(a, b)`
  is the expert that plays the distribution of the play with the mass of `a` moved to `b`. The
  learner is fed the losses of these experts, and the play is, in each round, a fixed point of the
  mixture of their distributions under the recommended weights.

## Main definitions

* `IsBlumMansourRun`: the plays of the first construction.
* `ActionSwitch`, `moveMass`, `switchLoss`, `IsPairExpertRun`: the ordered pairs of distinct
  actions, weights with the mass of one action moved to another, the losses of the pair experts
  and the plays of the second construction.
* `switchRegret`: for at least two actions, internal regret over the ordered pairs of distinct
  actions.

## Main results

* `swapRegret_and_switchRegret_of_runs`: for a finite set of at least two actions, all learners and
  every finite sequence of real losses, both constructions have a play. Every play of the first
  has swap regret at most the sum of the external regrets of its learners on the losses they are
  fed. Every play of the second has internal regret, over the ordered pairs of distinct actions,
  equal to the external regret of its learner on the losses it is fed.

## Implementation notes

A learner is a function from the list of the loss vectors of the earlier rounds, oldest first, to a
point of the standard simplex, as the learners of `treeSwap` are for a fixed seed;
`recommendedPlay` gives its recommendation in each round.
The recommendations of a round depend only on the losses and the
play of the earlier rounds, so the plays can be chosen round after round (`exists_run`). The fixed
points exist because each of the linear maps is given by a row-stochastic matrix
(`exists_isStationaryPlay`). They need not be unique, and the results hold for every choice.

`internalRegret` is the regret against the switches from `a` to `b` for all pairs `(a, b)`, those
with `a = b` included, so it is never negative. `switchRegret` leaves out the pairs with `a = b`,
which needs at least two actions, and can be negative; `internalRegret_eq_max_switchRegret`:
`internalRegret` is the larger of `switchRegret` and `0`.

## References

* A. Blum and Y. Mansour, "From External to Internal Regret", *Journal of Machine Learning
  Research* 8 (2007), Sections 1.1 and 3 (not read; unverified).
* G. Stoltz and G. Lugosi, "Internal regret in on-line portfolio selection", *Machine Learning* 59
  (2005) (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.GameTheory.Regret

open Finset

/-! ### Learners and runs -/

-- The recommendation in round `t` of the learner `A` when it is fed the losses `loss`: the
-- distribution that `A` gives for the loss vectors of the rounds before `t`, oldest first.
@[nolint docBlame]
def recommendedPlay {E : Type*} {T : ℕ} (A : List (E → ℝ) → Convexity.StdSimplex ℝ E)
    (loss : Fin T → E → ℝ) (t : Fin T) : E → ℝ :=
  (A (List.ofFn fun s : Fin t => loss (s.castLE t.2.le))).weights

-- The sequence of length `T` whose term `n` is given by `f` from the terms before `n`.
private noncomputable def runOf {X : Type*} {T : ℕ} (f : (t : Fin T) → (Fin t → X) → X) :
    (n : ℕ) → n < T → X
  | n, hn => f ⟨n, hn⟩ fun s => runOf f s.1 (s.2.trans hn)
termination_by n => n
decreasing_by exact s.2

-- If every past can be continued by a good term, some sequence has only good terms.
private theorem exists_run {X : Type*} {T : ℕ} (Good : (t : Fin T) → (Fin t → X) → X → Prop)
    (h : ∀ t past, ∃ x, Good t past x) :
    ∃ x : Fin T → X, ∀ t, Good t (fun s => x (s.castLE t.2.le)) (x t) := by
  choose f hf using h
  refine ⟨fun t => runOf f t.1 t.2, fun t => ?_⟩
  have e : runOf f t.1 t.2 = f t fun s => runOf f s.1 (s.2.trans t.2) := by rw [runOf]
  change Good t (fun s => runOf f s.1 (s.2.trans t.2)) (runOf f t.1 t.2)
  rw [e]
  exact hf t _

section

variable {K : Type*} [Fintype K] [DecidableEq K] {T : ℕ}

/-! ### One learner for each action -/

-- `x` is a play of the Blum–Mansour construction for the learners `A a`: in each round, it is a
-- stationary distribution of the matrix whose row `a` is the recommendation of `A a`, where `A a`
-- is fed the losses `x t a * loss t`.
@[nolint docBlame]
def IsBlumMansourRun (A : K → List (K → ℝ) → Convexity.StdSimplex ℝ K)
    (loss x : Fin T → K → ℝ) : Prop :=
  IsStationaryPlay (fun t a => recommendedPlay (A a) (scaledLoss x loss a) t) x

omit [DecidableEq K] in
-- For a nonempty set of actions, the Blum–Mansour construction has a play for all learners and all
-- losses.
theorem exists_isBlumMansourRun [Nonempty K]
    (A : K → List (K → ℝ) → Convexity.StdSimplex ℝ K) (loss : Fin T → K → ℝ) :
    ∃ x, IsBlumMansourRun A loss x := by
  obtain ⟨x, hx⟩ := exists_run (T := T) (X := K → ℝ)
    (fun t past y => IsSimplex y ∧ ∀ i, y i = ∑ j, y j *
      (A j (List.ofFn fun s : Fin t => fun a =>
        past s j * loss (s.castLE t.2.le) a)).weights i)
    (fun t past => by
      obtain ⟨p, -, hp, hst⟩ := exists_isStationaryPlay (T := 1)
        (fun _ j => (A j (List.ofFn fun s : Fin t => fun a =>
          past s j * loss (s.castLE t.2.le) a)).weights)
        (fun _ j => isSimplex_weights _)
      exact ⟨p 0, hp 0, hst 0⟩)
  exact ⟨x, fun t a => isSimplex_weights _, fun t => (hx t).1, fun t i => (hx t).2 i⟩

/-! ### One learner on the pairs of distinct actions -/

-- The ordered pairs `(a, b)` of distinct actions.
@[nolint docBlame]
abbrev ActionSwitch (K : Type*) : Type _ := {e : K × K // e.1 ≠ e.2}

instance instNonemptyActionSwitch [Nontrivial K] : Nonempty (ActionSwitch K) := by
  obtain ⟨a, b, h⟩ := exists_pair_ne K
  exact ⟨⟨(a, b), h⟩⟩

-- The weights `p` with the mass of `a` moved to `b`; for `a = b`, the weights `p`.
@[nolint docBlame]
def moveMass (a b : K) (p : K → ℝ) (c : K) : ℝ :=
  p c + p a * ((if c = b then 1 else 0) - if c = a then 1 else 0)

omit [Fintype K] in
-- For `a ≠ b`, nothing is left on `a`, `b` has its own mass and that of `a`, and the other actions
-- keep their mass.
theorem moveMass_eq {a b : K} (hab : a ≠ b) (p : K → ℝ) (c : K) :
    moveMass a b p c = if c = a then 0 else if c = b then p b + p a else p c := by
  unfold moveMass
  by_cases h1 : c = a
  · subst h1; simp [hab]
  · by_cases h2 : c = b
    · subst h2; simp [h1]
    · simp [h1, h2]

-- Moving the mass of `a` to `b` pushes the weights forward along the rule that sends `a` to `b` and
-- fixes every other action.
theorem sum_mul_ite_update (a b : K) (p : K → ℝ) (c : K) :
    ∑ i, p i * (if Function.update id a b i = c then 1 else 0) = moveMass a b p c := by
  have h : ∀ i, p i * (if Function.update id a b i = c then (1 : ℝ) else 0) =
      (if i = c then p i else 0) +
        if i = a then p i * ((if c = b then 1 else 0) - if c = a then 1 else 0) else 0 := by
    intro i
    by_cases hi : i = a
    · subst hi
      by_cases h1 : i = c
      · subst h1
        by_cases h2 : i = b
        · simp [h2]
        · simp [h2, Ne.symm h2]
      · by_cases h2 : c = b
        · subst h2; simp [h1, Ne.symm h1]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    · simp [hi]
  simp only [h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, moveMass]

-- The weighted loss after moving the mass of `a` to `b` is the weighted loss minus
-- `p a * (ℓ a - ℓ b)`.
theorem sum_moveMass_mul (a b : K) (p ℓ : K → ℝ) :
    ∑ c, moveMass a b p c * ℓ c = ∑ c, p c * ℓ c - p a * (ℓ a - ℓ b) := by
  have h : ∀ c, moveMass a b p c * ℓ c =
      p c * ℓ c + ((if c = b then p a * ℓ c else 0) - if c = a then p a * ℓ c else 0) := by
    intro c
    unfold moveMass
    split_ifs <;> ring
  simp only [h, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
  ring

-- The loss in round `t` of the pair expert `(a, b)`, which plays `x t` with the mass of `a` moved
-- to `b`.
@[nolint docBlame]
def switchLoss (x loss : Fin T → K → ℝ) (t : Fin T) (e : ActionSwitch K) : ℝ :=
  ∑ c, moveMass e.1.1 e.1.2 (x t) c * loss t c

-- For at least two actions, internal regret over the ordered pairs of distinct actions: the regret
-- against the rules that send one action `a` to an action `b ≠ a` and fix every other action.
@[nolint docBlame]
def switchRegret [Nontrivial K] (x loss : Fin T → K → ℝ) : ℝ :=
  modificationRegret (fun e : ActionSwitch K => Function.update id e.1.1 e.1.2) x loss

-- For at least two actions, `switchRegret` is the maximum, over the ordered pairs `(a, b)` of
-- distinct actions, of the sum over the rounds `t` of `x t a * (loss t a - loss t b)`.
theorem switchRegret_eq_sup' [Nontrivial K] (x loss : Fin T → K → ℝ) :
    switchRegret x loss = univ.sup' univ_nonempty fun e : ActionSwitch K =>
      ∑ t, x t e.1.1 * (loss t e.1.1 - loss t e.1.2) := by
  rw [switchRegret, modificationRegret]
  exact sup'_congr _ rfl fun e _ => sum_congr rfl fun t _ => sum_mul_sub_update _ _ _ _

-- For at least two actions, `internalRegret`, whose switches include those from `a` to `a`, is the
-- larger of `switchRegret` and `0`.
theorem internalRegret_eq_max_switchRegret [Nontrivial K] (x loss : Fin T → K → ℝ) :
    internalRegret x loss = max (switchRegret x loss) 0 := by
  rw [internalRegret_eq_sup', switchRegret_eq_sup']
  refine le_antisymm (sup'_le _ _ fun ab _ => ?_) (max_le (sup'_le _ _ fun e _ => ?_) ?_)
  · by_cases h : ab.1 = ab.2
    · simp [h]
    · exact le_max_of_le_left (le_sup' (fun e : ActionSwitch K =>
        ∑ t, x t e.1.1 * (loss t e.1.1 - loss t e.1.2)) (mem_univ ⟨ab, h⟩))
  · exact le_sup' (fun ab : K × K => ∑ t, x t ab.1 * (loss t ab.1 - loss t ab.2)) (mem_univ e.1)
  · rw [← internalRegret_eq_sup']
    exact internalRegret_nonneg x loss

-- `x` is a play of the pair-expert construction for the learner `A`: in each round, it is a
-- distribution equal to the mixture, under the weights that `A` recommends, of the distributions
-- that the pair experts play, where `A` is fed the losses of the pair experts.
@[nolint docBlame]
def IsPairExpertRun (A : List (ActionSwitch K → ℝ) → Convexity.StdSimplex ℝ (ActionSwitch K))
    (loss x : Fin T → K → ℝ) : Prop :=
  ∀ t, IsSimplex (x t) ∧
    ∀ c, x t c = ∑ e, recommendedPlay A (switchLoss x loss) t e * moveMass e.1.1 e.1.2 (x t) c

-- For a distribution `w` on the pairs, the mixture has a fixed point among the distributions: a
-- stationary distribution of the matrix whose entry `(i, c)` is the weight of the pairs whose
-- switch sends `i` to `c`.
private theorem exists_fixedPoint_mixture [Nonempty K] (w : ActionSwitch K → ℝ)
    (hw : IsSimplex w) :
    ∃ p : K → ℝ, IsSimplex p ∧ ∀ c, p c = ∑ e, w e * moveMass e.1.1 e.1.2 p c := by
  obtain ⟨hw0, hw1⟩ := (isSimplex_iff w).1 hw
  obtain ⟨p, -, hp, hst⟩ := exists_isStationaryPlay (T := 1) (fun _ (i c : K) =>
      ∑ e, w e * if Function.update id e.1.1 e.1.2 i = c then 1 else 0) (fun _ i => by
    refine (isSimplex_iff _).2 ⟨fun c => sum_nonneg fun e _ => mul_nonneg (hw0 e) ?_, ?_⟩
    · split_ifs <;> norm_num
    · rw [sum_comm]
      simp only [← mul_sum, sum_ite_eq, mem_univ, ite_true, mul_one, hw1])
  refine ⟨p 0, hp 0, fun c => (hst 0 c).trans ?_⟩
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_mul_ite_update, mul_sum]
  exact sum_congr rfl fun i _ => by ring

-- For a nonempty set of actions, the pair-expert construction has a play for every learner and all
-- losses.
theorem exists_isPairExpertRun [Nonempty K]
    (A : List (ActionSwitch K → ℝ) → Convexity.StdSimplex ℝ (ActionSwitch K))
    (loss : Fin T → K → ℝ) : ∃ x, IsPairExpertRun A loss x := by
  obtain ⟨x, hx⟩ := exists_run (T := T) (X := K → ℝ)
    (fun t past y => IsSimplex y ∧ ∀ c, y c = ∑ e,
      (A (List.ofFn fun s : Fin t => fun e : ActionSwitch K =>
        ∑ c, moveMass e.1.1 e.1.2 (past s) c * loss (s.castLE t.2.le) c)).weights e *
          moveMass e.1.1 e.1.2 y c)
    (fun t past => exists_fixedPoint_mixture _ (isSimplex_weights _))
  exact ⟨x, fun t => hx t⟩

-- For a nonempty finite family `g`, `c - min_j g j = max_j (c - g j)`, by the order-reversing
-- equivalence `x ↦ c - x`.
private theorem sub_inf'_eq_sup'_sub {ι : Type*} [Fintype ι] [Nonempty ι] (c : ℝ) (g : ι → ℝ) :
    c - univ.inf' univ_nonempty g = univ.sup' univ_nonempty fun j => c - g j := by
  have h := congrArg OrderDual.ofDual (map_finset_inf' (OrderIso.subLeft c) univ_nonempty g)
  rw [OrderIso.subLeft_apply, OrderDual.ofDual_toDual, Finset.ofDual_inf'] at h
  exact h

-- For at least two actions, the regret of a play of the pair-expert construction over the ordered
-- pairs of distinct actions is the external regret of its learner on the losses that it is fed.
-- By the fixed point, the expected loss of the learner is
-- that of the play, and the loss of a pair expert is that of the play minus the gain of the switch.
theorem switchRegret_eq_externalRegret [Nontrivial K]
    {A : List (ActionSwitch K → ℝ) → Convexity.StdSimplex ℝ (ActionSwitch K)}
    {loss x : Fin T → K → ℝ} (hx : IsPairExpertRun A loss x) :
    switchRegret x loss =
      externalRegret (recommendedPlay A (switchLoss x loss)) (switchLoss x loss) := by
  have hE : expectedLoss (recommendedPlay A (switchLoss x loss)) (switchLoss x loss) =
      expectedLoss x loss := by
    refine sum_congr rfl fun t _ => ?_
    calc ∑ e, recommendedPlay A (switchLoss x loss) t e * switchLoss x loss t e
        = ∑ e, ∑ c, recommendedPlay A (switchLoss x loss) t e * moveMass e.1.1 e.1.2 (x t) c *
            loss t c := sum_congr rfl fun e _ => by
          rw [switchLoss, mul_sum]
          exact sum_congr rfl fun c _ => by ring
      _ = ∑ c, x t c * loss t c := by
          rw [sum_comm]
          refine sum_congr rfl fun c _ => ?_
          rw [← sum_mul, ← (hx t).2 c]
  rw [switchRegret_eq_sup', externalRegret, sub_inf'_eq_sup'_sub, hE]
  refine sup'_congr _ rfl fun e _ => ?_
  simp only [cumulativeLoss, switchLoss, sum_moveMass_mul, sum_sub_distrib, expectedLoss]
  ring

/-! ### The two constructions -/

/-- **Swap and internal regret by stationary plays.** Let $K$ be a finite set of at least two
actions and $\ell^t \in \mathbb{R}^K$ the losses of the rounds $t < T$; they may be any real
numbers, not only numbers in $[0, 1]$. For weights $x^t \in \mathbb{R}^K$, the *swap regret* is

$$\max_{\phi : K \to K} \sum_{t < T} \sum_{a \in K}
x^t(a) \bigl(\ell^t(a) - \ell^t(\phi(a))\bigr),$$

and the *internal regret* is the maximum of the same sum over the maps $\phi$ that move a single
action $a$ to an action $b \ne a$ and fix all others, which is

$$\max_{a \ne b} \sum_{t < T} x^t(a) \bigl(\ell^t(a) - \ell^t(b)\bigr).$$

A *learner* on a nonempty finite set $E$ gives, for each finite list of vectors in $\mathbb{R}^E$,
a probability distribution on $E$. Fed the losses $m^t \in \mathbb{R}^E$, $t < T$, it recommends in
round $t$ the distribution $q^t$ that it gives for the list $m^0, \dots, m^{t-1}$, and its *external
regret* is $\sum_{t < T} \sum_{e \in E} q^t(e)\, m^t(e) - \min_{e \in E} \sum_{t < T} m^t(e)$.

* *One learner for each action* (Blum and Mansour). Take learners $\mathcal{A}_a$ on $K$, one for
  each $a \in K$. A play of the construction is a sequence of probability distributions $x^t$ on
  $K$ such that, when each $\mathcal{A}_a$ is fed the losses $x^t(a)\, \ell^t$ and recommends
  $q_a^t$, the distribution $x^t$ is stationary for the row-stochastic matrix $Q^t$ with the rows
  $q_a^t$: $x^t = x^t Q^t$, that is, $x^t(b) = \sum_a x^t(a)\, q_a^t(b)$ for every action $b$, in
  every round $t$. Such a play exists, and the swap regret of every such play is at most the sum
  over $a \in K$ of the external regrets of the learners $\mathcal{A}_a$ on the losses that they
  are fed.
* *One learner on the pairs of distinct actions* (Stoltz and Lugosi). For a distribution $x$ on
  $K$ and actions $a \ne b$, let $x^{a \to b}$ be $x$ with the mass of $a$ moved to $b$, which is
  what the expert $a \to b$ plays. Take one learner $\mathcal{A}$ on the set of the ordered pairs
  $(a, b)$ with $a \ne b$. A play of the construction is a sequence of probability distributions
  $x^t$ on $K$ such that, when $\mathcal{A}$ is fed the losses
  $\sum_c (x^t)^{a \to b}(c)\, \ell^t(c)$ of the pairs $(a, b)$ and recommends $w^t$, the
  distribution $x^t$ is a fixed point of the mixture:
  $x^t = \sum_{a \ne b} w^t(a, b)\, (x^t)^{a \to b}$, in every round $t$. Such a play exists, and
  the internal regret of every such play equals the external regret of $\mathcal{A}$ on the losses
  that it is fed.

Source: introduced here, for the constructions of A. Blum and Y. Mansour, "From External to Internal
Regret", *Journal of Machine Learning Research* 8 (2007), Sections 1.1 and 3 (not read; unverified),
and of G. Stoltz and G. Lugosi, "Internal regret in on-line portfolio selection", *Machine Learning*
59 (2005) (not read; unverified). -/
theorem swapRegret_and_switchRegret_of_runs [Nontrivial K] (loss : Fin T → K → ℝ) :
    (∀ x : Fin T → K → ℝ, swapRegret x loss = univ.sup' univ_nonempty fun φ : K → K =>
      ∑ t, ∑ a, x t a * (loss t a - loss t (φ a))) ∧
    (∀ x : Fin T → K → ℝ, switchRegret x loss = univ.sup' univ_nonempty fun e : ActionSwitch K =>
      ∑ t, x t e.1.1 * (loss t e.1.1 - loss t e.1.2)) ∧
    (∀ A : K → List (K → ℝ) → Convexity.StdSimplex ℝ K,
      (∃ x, IsBlumMansourRun A loss x) ∧ ∀ x, IsBlumMansourRun A loss x →
        swapRegret x loss ≤ ∑ a,
          externalRegret (recommendedPlay (A a) (scaledLoss x loss a)) (scaledLoss x loss a)) ∧
    ∀ A : List (ActionSwitch K → ℝ) → Convexity.StdSimplex ℝ (ActionSwitch K),
      (∃ x, IsPairExpertRun A loss x) ∧ ∀ x, IsPairExpertRun A loss x →
        switchRegret x loss =
          externalRegret (recommendedPlay A (switchLoss x loss)) (switchLoss x loss) :=
  ⟨fun x => (modificationRegret_id_eq_swapRegret x loss).symm,
    fun x => switchRegret_eq_sup' x loss,
    fun A => ⟨exists_isBlumMansourRun A loss, fun x hx =>
      swapRegret_le_sum_externalRegret_scaled _ x loss hx⟩,
    fun A => ⟨exists_isPairExpertRun A loss, fun _ hx => switchRegret_eq_externalRegret hx⟩⟩

end

end MathlibExt.GameTheory.Regret
