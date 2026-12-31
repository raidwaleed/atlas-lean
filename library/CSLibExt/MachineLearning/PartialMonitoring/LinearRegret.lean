/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PartialMonitoring.IncidentActions
public import CSLibExt.MachineLearning.PartialMonitoring.InvisibleDirection
import CSLibExt.MachineLearning.GraphicalModels.BayesianNetwork
import MathlibExt.Probability.FiniteConditioning
import MathlibExt.Probability.ProbabilityMassFunction.ExpectationBind

/-!
# Minimax regret at least εn without global observability

In a partial-monitoring game, the signals may never reveal which of two neighbouring actions is
better: some change of the law of the outcomes moves the difference of their losses and leaves the
law of every signal unchanged. Can a learner still have regret that grows more slowly than the
horizon?

* `Game.exists_mem_inter_forall_pos`: for neighbours $a, b$, the common part $C_a \cap C_b$ of their
  cells contains an outcome law with positive entries.
* `Game.exists_pos_mul_le_minimaxRegret_of_pair`: for $k, d \ge 1$ and a finite signal alphabet with
  decidable equality, if a pair of neighbours is not globally observable,
  $R_n^*(G) \ge \varepsilon n$ for some $\varepsilon > 0$ and every horizon $n$.
* `Game.exists_pos_mul_le_minimaxRegret`: under the same assumptions on $k$, $d$ and the alphabet, a
  game without global observability has minimax regret at least $\varepsilon n$ at every horizon
  $n$, for some $\varepsilon > 0$.

**Reading.** The maximal regret over the sequences of outcomes is at least its average under
outcomes drawn independently from a law. Two laws $u \pm \eta q$ with $\sum_i q_i = 0$ and
$S_c q = 0$ for every action give every action the same law of signals, so a policy chooses its
actions with the same law against both. At the point $u$ of $C_a \cap C_b$ the actions $a$ and
$b$ are best, and since $\langle \ell_a - \ell_b, q \rangle = 1$, in each round the expected
regret of every action against $b$ under $u + \eta q$ and its expected regret against $a$ under
$u - \eta q$ add up to at least $\eta$.

## Conventions

Actions, outcomes and rounds are counted from $0$. An outcome law is a vector of $\mathbb R^d$ with
nonnegative entries summing to $1$; under independent outcomes from $u$ a sequence $i_{1:n}$ has
weight $\prod_t u_{i_t}$.

## References

* [T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.3, Theorem 37.11; §37.4,
  Theorem 37.13; §37.11, Exercise 37.9)][lattimore2020banditonline], authors’ free online edition.
-/

@[expose] public section

namespace Cslib.MachineLearning.PartialMonitoring

open Finset Matrix Cslib.MachineLearning.Bandit.Adversarial
  MathlibExt.Analysis.Convex.ConstrainedOptimization MathlibExt.Probability.FiniteConditioning

namespace Game

variable {k d : ℕ} {Sig : Type}

-- The weight of a sequence of `n + 1` outcomes is that of its first `n` outcomes times the last.
private theorem prod_snoc (u : Fin d → ℝ) {n : ℕ} (i' : Fin n → Fin d) (j : Fin d) :
    ∏ t, u ((Fin.snoc i' j : Fin (n + 1) → Fin d) t) = (∏ t, u (i' t)) * u j := by
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

-- The signals of the first `n` rounds of a sequence of `n + 1` outcomes.
private theorem init_signals_snoc (G : Game k d Sig) {n : ℕ} (i' : Fin n → Fin d) (j : Fin d) :
    Fin.init (G.signals (Fin.snoc i' j : Fin (n + 1) → Fin d)) = G.signals i' := by
  funext t a
  simp [Fin.init, signals]

-- The history of `n + 1` rounds is that of the first `n` rounds followed by the last action and
-- its signal.
private theorem history_signals_snoc (G : Game k d Sig) {n : ℕ} (i' : Fin n → Fin d) (j : Fin d)
    (A : Fin n → Fin k) (a : Fin k) :
    history (G.signals (Fin.snoc i' j : Fin (n + 1) → Fin d)) (Fin.snoc A a : Fin (n + 1) → Fin k)
      = Fin.snoc (history (G.signals i') A) (a, G.feedback a j) := by
  funext t
  refine Fin.lastCases ?_ (fun s ↦ ?_) t
  · simp [history, signals]
  · simp [history, signals]

-- Averaged over the outcome of the last round, the expected value of a function of the history of
-- `n + 1` rounds is that of the first `n` rounds, with the last action drawn from the policy and
-- its signal averaged over the outcome.
private theorem sum_expect_history_succ (G : Game k d Sig) (π : Policy k Sig) (u : Fin d → ℝ)
    {n : ℕ} (g : (Fin (n + 1) → Fin k × Sig) → ℝ) :
    ∑ i : Fin (n + 1) → Fin d, (∏ t, u (i t)) *
        (actionLaw π (G.signals i)).expect (fun A ↦ g (history (G.signals i) A)) =
      ∑ i' : Fin n → Fin d, (∏ t, u (i' t)) *
        (actionLaw π (G.signals i')).expect (fun A ↦ (π n (history (G.signals i') A)).expect
          fun a ↦ ∑ j, u j * g (Fin.snoc (history (G.signals i') A) (a, G.feedback a j))) := by
  rw [GraphicalModels.sum_snoc]
  refine sum_congr rfl fun i' _ ↦ ?_
  simp_rw [prod_snoc, expect_actionLaw_succ, init_signals_snoc, history_signals_snoc]
  simp only [PMF.expect_sum, PMF.expect_const_mul, mul_sum]
  exact sum_congr rfl fun j _ ↦ by ring

-- Two laws of the outcome that give every action the same law of its signal give the same
-- expected value to every function of the history.
private theorem sum_expect_history_eq [Finite Sig] [DecidableEq Sig] (G : Game k d Sig)
    (π : Policy k Sig) {u₁ u₂ : Fin d → ℝ}
    (hS : ∀ a, cellMass u₁ (G.feedback a) = cellMass u₂ (G.feedback a)) :
    ∀ (n : ℕ) (g : (Fin n → Fin k × Sig) → ℝ),
      ∑ i : Fin n → Fin d, (∏ t, u₁ (i t)) *
          (actionLaw π (G.signals i)).expect (fun A ↦ g (history (G.signals i) A)) =
        ∑ i : Fin n → Fin d, (∏ t, u₂ (i t)) *
          (actionLaw π (G.signals i)).expect (fun A ↦ g (history (G.signals i) A))
  | 0, g => by simp
  | n + 1, g => by
    have := Fintype.ofFinite Sig
    have hsig : ∀ (h : Fin n → Fin k × Sig) (a : Fin k),
        ∑ j, u₁ j * g (Fin.snoc h (a, G.feedback a j)) =
          ∑ j, u₂ j * g (Fin.snoc h (a, G.feedback a j)) := by
      intro h a
      rw [sum_mul_comp_eq_sum_cellMass_mul u₁ (G.feedback a) fun σ ↦ g (Fin.snoc h (a, σ)),
        sum_mul_comp_eq_sum_cellMass_mul u₂ (G.feedback a) fun σ ↦ g (Fin.snoc h (a, σ)), hS a]
    rw [sum_expect_history_succ, sum_expect_history_succ]
    simp_rw [hsig]
    exact sum_expect_history_eq G π hS n
      (fun h ↦ (π n h).expect fun a ↦ ∑ j, u₂ j * g (Fin.snoc h (a, G.feedback a j)))

-- With outcomes drawn independently from `u`, the expected total of `Δ` at the actions and the
-- outcomes is the expected total of its means over the outcome, since each action is chosen
-- before the outcome of its round is revealed.
private theorem sum_expect_loss_eq (G : Game k d Sig) (π : Policy k Sig) {u : Fin d → ℝ}
    (hu : ∑ j, u j = 1) (Δ : Fin k → Fin d → ℝ) :
    ∀ n : ℕ, ∑ i : Fin n → Fin d, (∏ t, u (i t)) *
        (actionLaw π (G.signals i)).expect (fun A ↦ ∑ t, Δ (A t) (i t)) =
      ∑ i : Fin n → Fin d, (∏ t, u (i t)) *
        (actionLaw π (G.signals i)).expect (fun A ↦ ∑ t, ∑ j, u j * Δ (A t) j)
  | 0 => by simp
  | n + 1 => by
    rw [GraphicalModels.sum_snoc, GraphicalModels.sum_snoc]
    -- The expected total of a loss table `D` splits into the first `n` rounds and the last.
    have hS : ∀ (D : Fin k → Fin d → ℝ) (i' : Fin n → Fin d) (j : Fin d),
        (actionLaw π (G.signals (Fin.snoc i' j : Fin (n + 1) → Fin d))).expect
            (fun A ↦ ∑ t, D (A t) ((Fin.snoc i' j : Fin (n + 1) → Fin d) t)) =
          (actionLaw π (G.signals i')).expect (fun A ↦ ∑ t, D (A t) (i' t)) +
            (actionLaw π (G.signals i')).expect
              (fun A ↦ (π n (history (G.signals i') A)).expect fun a ↦ D a j) := by
      intro D i' j
      rw [expect_actionLaw_succ, init_signals_snoc]
      simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, PMF.expect_const_add]
      exact PMF.expect_add
    have hR := hS fun a _ ↦ ∑ j', u j' * Δ a j'
    beta_reduce at hR
    have hY : ∀ i' : Fin n → Fin d, ∑ j, u j * (actionLaw π (G.signals i')).expect
        (fun A ↦ (π n (history (G.signals i') A)).expect fun a ↦ Δ a j) =
          (actionLaw π (G.signals i')).expect
            (fun A ↦ (π n (history (G.signals i') A)).expect fun a ↦ ∑ j', u j' * Δ a j') := by
      intro i'
      simp only [PMF.expect_sum, PMF.expect_const_mul]
    have ih := sum_expect_loss_eq G π hu Δ n
    simp_rw [prod_snoc, hS Δ, hR]
    have hsplit : ∀ (P X : ℝ) (Y : Fin d → ℝ),
        ∑ j, P * u j * (X + Y j) = P * X + P * ∑ j, u j * Y j := fun P X Y ↦ by
      simp_rw [mul_add, sum_add_distrib, ← sum_mul, ← mul_sum, hu]
      rw [mul_sum]
      ring_nf
    have hconst : ∀ Z : ℝ, ∑ j, u j * Z = Z := fun Z ↦ by rw [← sum_mul, hu, one_mul]
    simp_rw [hsplit, hY, hconst, sum_add_distrib]
    rw [ih]

/-- **Let $a, b$ be neighbours in a partial-monitoring game with $d$ outcomes, with cells $C_a$ and
$C_b$ meeting in a nonempty set of affine dimension $d - 2$. Then $C_a \cap C_b$ contains an outcome
law $u$ with $u_i > 0$ for every outcome $i$.** Otherwise some coordinate $u_i$ vanishes on
$C_a \cap C_b$, so the $i$-th unit vector is a multiple $\beta (\ell_a - \ell_b)$; at a point of
$C_a$, or of $C_b$, where one action is strictly better, the coordinate $u_i$ would be negative.
The average of points of $C_a \cap C_b$ with $u_i > 0$, one for each $i$, is the outcome law.

Source: derived here. -/
theorem exists_mem_inter_forall_pos (G : Game k d Sig) {a b : Fin k}
    (hab : G.AreNeighbours a b) : ∃ u ∈ G.cell a ∩ G.cell b, ∀ i, 0 < u i := by
  classical
  have hcoord : ∀ i, ∃ u ∈ G.cell a ∩ G.cell b, 0 < u i := by
    intro i
    by_contra hcon
    simp only [not_exists, not_and, not_lt] at hcon
    have hzero : ∀ u ∈ G.cell a ∩ G.cell b, (Pi.single i 1 : Fin d → ℝ) ⬝ᵥ u = 0 :=
      fun u hu ↦ by
        rw [single_dotProduct, one_mul]
        exact le_antisymm (hcon u hu) (hu.1.1.1 i)
    obtain ⟨β, hβt⟩ := G.eq_smul_add_of_dotProduct_eq_on_inter hab hzero
    rw [zero_smul, add_zero] at hβt
    obtain ⟨⟨ua, hua, hva⟩, ⟨ub, hub, hvb⟩⟩ := G.exists_dotProduct_neg_and_pos hab
    have hcoordu : ∀ u : Fin d → ℝ, u i = β * ((G.loss a - G.loss b) ⬝ᵥ u) := fun u ↦ by
      have h := congrArg (· ⬝ᵥ u) hβt
      simpa [single_dotProduct, smul_dotProduct] using h
    have hβ0 : β ≠ 0 := by
      intro h
      have h' := congrFun hβt i
      simp [h] at h'
    have h0a := hua.1.1 i
    have h0b := hub.1.1 i
    rw [hcoordu ua] at h0a
    rw [hcoordu ub] at h0b
    rcases lt_or_gt_of_ne hβ0 with hβ | hβ
    · nlinarith
    · nlinarith
  choose w hw hwpos using hcoord
  have hd : (0 : ℝ) < d := by
    have h := hab.2.2.2
    have : 2 ≤ d := by omega
    exact_mod_cast (by omega : 0 < d)
  set u : Fin d → ℝ := (d : ℝ)⁻¹ • ∑ i, w i with hu
  have hmem : ∀ e, e = a ∨ e = b → u ∈ G.cell e := by
    intro e he
    have hwe : ∀ i, w i ∈ G.cell e := fun i ↦ by
      rcases he with rfl | rfl
      · exact (hw i).1
      · exact (hw i).2
    refine ⟨⟨fun j ↦ ?_, ?_⟩, fun e' ↦ ?_⟩
    · simp only [hu, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 hd.le) (sum_nonneg fun i _ ↦ (hwe i).1.1 j)
    · have h : (fun _ ↦ (1 : ℝ)) ⬝ᵥ ((d : ℝ)⁻¹ • ∑ i, w i) =
          (d : ℝ)⁻¹ * ∑ i, (fun _ ↦ (1 : ℝ)) ⬝ᵥ w i := by
        rw [dotProduct_smul, dotProduct_sum, smul_eq_mul]
      have hs : ∀ i, (fun _ ↦ (1 : ℝ)) ⬝ᵥ w i = 1 := fun i ↦ by
        simpa [dotProduct] using (hwe i).1.2
      simp only [hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
      rw [inv_mul_cancel₀ hd.ne'] at h
      simpa [dotProduct, hu] using h
    · rw [hu, dotProduct_smul, dotProduct_smul, dotProduct_sum, dotProduct_sum, smul_eq_mul,
        smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ (hwe i).2 e')
        (inv_nonneg.2 hd.le)
  refine ⟨u, ⟨hmem a (Or.inl rfl), hmem b (Or.inr rfl)⟩, fun j ↦ ?_⟩
  simp only [hu, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  refine mul_pos (inv_pos.2 hd) (lt_of_lt_of_le (hwpos j) ?_)
  exact single_le_sum (f := fun i ↦ w i j) (fun i _ ↦ (hw i).1.1.1 j) (mem_univ j)

/-- **Let $a, b$ be neighbours in a partial-monitoring game with $k \ge 1$ actions, $d \ge 1$
outcomes and a finite signal alphabet with decidable equality, with cells $C_a$ and $C_b$ meeting
in a nonempty set of affine dimension $d - 2$, and suppose that the pair is not globally observable,
$\ell_a - \ell_b \notin V_{[k]}$. Then there is $\varepsilon > 0$ with
$R_n^*(G) \ge \varepsilon n$ at every horizon $n$.** Take a point $u$ of $C_a \cap C_b$ with
positive entries and a direction $q$ with $\sum_i q_i = 0$, $S_c q = 0$ for every action $c$ and
$\langle \ell_a - \ell_b, q \rangle = 1$. Against outcomes drawn independently from $u + \eta q$ or
from $u - \eta q$, every action receives signals with the same law, so a policy plays the same way
against both; but in each round the expected regrets of every action against $b$ under the first
law and against $a$ under the second add up to at least $\eta$.

Source: [T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.4, Theorem 37.13;
§37.11, Exercise 37.9)][lattimore2020banditonline], in substance. -/
theorem exists_pos_mul_le_minimaxRegret_of_pair [NeZero k] [NeZero d] [Finite Sig]
    [DecidableEq Sig] (G : Game k d Sig) {a b : Fin k} (hab : G.AreNeighbours a b)
    (hg : ¬ G.IsGloballyObservablePair a b) :
    ∃ ε > 0, ∀ n : ℕ, ε * n ≤ G.minimaxRegret n := by
  classical
  have := Fintype.ofFinite Sig
  obtain ⟨q, hq0, hqS, hq1⟩ :=
    G.exists_dotProduct_eq_one_of_notMem_signalSpan (Set.mem_univ a) hg
  obtain ⟨u, hu, hupos⟩ := G.exists_mem_inter_forall_pos hab
  -- A step `η` that keeps `u ± η q` in the simplex.
  set η := univ.inf' univ_nonempty (fun i ↦ u i / (|q i| + 1)) with hη
  have hηpos : 0 < η := by
    rw [hη, lt_inf'_iff]
    exact fun i _ ↦ div_pos (hupos i) (by positivity)
  have hηle : ∀ i, η * |q i| ≤ u i := fun i ↦ by
    have h := inf'_le (fun i ↦ u i / (|q i| + 1)) (mem_univ i)
    rw [← hη, le_div_iff₀ (by positivity)] at h
    nlinarith [abs_nonneg (q i)]
  set u₁ : Fin d → ℝ := u + η • q with hu₁def
  set u₂ : Fin d → ℝ := u - η • q with hu₂def
  have hsum : ∑ j, u j = 1 := hu.1.1.2
  have hu₁ : ∑ j, u₁ j = 1 := by
    simp [hu₁def, sum_add_distrib, ← mul_sum, hsum, hq0]
  have hu₂ : ∑ j, u₂ j = 1 := by
    simp [hu₂def, sum_sub_distrib, ← mul_sum, hsum, hq0]
  have hu₁nn : ∀ j, 0 ≤ u₁ j := fun j ↦ by
    simp only [hu₁def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hηle j, neg_abs_le (q j), le_abs_self (q j)]
  have hu₂nn : ∀ j, 0 ≤ u₂ j := fun j ↦ by
    simp only [hu₂def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hηle j, neg_abs_le (q j), le_abs_self (q j)]
  -- Both laws give every action the same law of its signal.
  have hS : ∀ c, cellMass u₁ (G.feedback c) = cellMass u₂ (G.feedback c) := by
    intro c
    funext σ
    simp only [cellMass, sum_filter]
    have h := congrFun (hqS c (Set.mem_univ c)) σ
    simp only [mulVec, dotProduct, signalMatrix, ite_mul, one_mul, zero_mul,
      Pi.zero_apply] at h
    have hj : ∀ j, (if G.feedback c j = σ then u₁ j else 0) =
        (if G.feedback c j = σ then u₂ j else 0) +
          2 * η * (if G.feedback c j = σ then q j else 0) := fun j ↦ by
      split_ifs
      · simp only [hu₁def, hu₂def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · simp
    rw [sum_congr rfl fun j _ ↦ hj j, sum_add_distrib, ← mul_sum, h, mul_zero, add_zero]
  -- Every action has expected regrets against `b` under `u₁` and against `a` under `u₂` adding
  -- to at least `η`.
  have hδ : ∀ c, η ≤ ∑ j, u₁ j * (G.loss c j - G.loss b j) +
      ∑ j, u₂ j * (G.loss c j - G.loss a j) := by
    intro c
    have hca := hu.1.2 c
    have hcb := hu.2.2 c
    have hexp : ∑ j, u₁ j * (G.loss c j - G.loss b j) + ∑ j, u₂ j * (G.loss c j - G.loss a j) =
        (G.loss c ⬝ᵥ u - G.loss b ⬝ᵥ u) + (G.loss c ⬝ᵥ u - G.loss a ⬝ᵥ u) +
          η * ((G.loss a - G.loss b) ⬝ᵥ q) := by
      simp only [hu₁def, hu₂def, dotProduct, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun j _ ↦ by ring
    rw [hexp, hq1]
    linarith
  refine ⟨η / 2, by positivity, fun n ↦ ?_⟩
  have : Nonempty (Policy k Sig) := ⟨fun _ _ ↦ PMF.pure 0⟩
  unfold minimaxRegret
  refine le_ciInf fun π ↦ ?_
  set M := univ.sup' univ_nonempty fun i : Fin n → Fin d ↦ G.regret π i with hM
  -- The maximal regret is at least its average under independent outcomes.
  have havg : ∀ w : Fin d → ℝ, (∀ j, 0 ≤ w j) → ∑ j, w j = 1 → ∀ e : Fin k,
      ∑ i : Fin n → Fin d, (∏ t, w (i t)) * (actionLaw π (G.signals i)).expect
        (fun A ↦ ∑ t, (G.loss (A t) (i t) - G.loss e (i t))) ≤ M := by
    intro w hw hw1 e
    calc _ ≤ ∑ i : Fin n → Fin d, (∏ t, w (i t)) * M :=
          sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            ((le_sup' (fun e ↦ (actionLaw π (G.signals i)).expect
              fun A ↦ ∑ t, (G.loss (A t) (i t) - G.loss e (i t))) (mem_univ e)).trans
                (le_sup' (fun i ↦ G.regret π i) (mem_univ i)))
            (prod_nonneg fun t _ ↦ hw _)
      _ = M := by rw [← sum_mul, ← Fintype.sum_pow, hw1, one_pow, one_mul]
  have h1 := havg u₁ hu₁nn hu₁ b
  have h2 := havg u₂ hu₂nn hu₂ a
  have e1 := sum_expect_loss_eq G π hu₁ (fun c j ↦ G.loss c j - G.loss b j) n
  have e2 := sum_expect_loss_eq G π hu₂ (fun c j ↦ G.loss c j - G.loss a j) n
  rw [e1] at h1
  rw [e2] at h2
  have e3 := sum_expect_history_eq G π hS n
    (fun h ↦ ∑ t, ∑ j, u₂ j * (G.loss (h t).1 j - G.loss a j))
  simp only [history_apply] at e3
  rw [← e3] at h2
  have hlow : η * n ≤ ∑ i : Fin n → Fin d, (∏ t, u₁ (i t)) *
      ((actionLaw π (G.signals i)).expect (fun A ↦ ∑ t, ∑ j, u₁ j * (G.loss (A t) j - G.loss b j))
        + (actionLaw π (G.signals i)).expect
          (fun A ↦ ∑ t, ∑ j, u₂ j * (G.loss (A t) j - G.loss a j))) := by
    calc η * n = ∑ i : Fin n → Fin d, (∏ t, u₁ (i t)) * (η * n) := by
          rw [← sum_mul, ← Fintype.sum_pow, hu₁, one_pow, one_mul]
      _ ≤ _ := sum_le_sum fun i _ ↦ by
          refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun t _ ↦ hu₁nn _)
          rw [← PMF.expect_add]
          calc η * n = (actionLaw π (G.signals i)).expect (fun _ ↦ η * n) :=
                (PMF.expect_const _ _).symm
            _ ≤ _ := PMF.expect_le_expect fun A ↦ by
                rw [Pi.add_apply, ← sum_add_distrib]
                calc η * n = ∑ _t : Fin n, η := by simp [mul_comm]
                  _ ≤ _ := sum_le_sum fun t _ ↦ hδ (A t)
  simp only [mul_add, sum_add_distrib] at hlow
  linarith

/-- **A partial-monitoring game with $k \ge 1$ actions, $d \ge 1$ outcomes and a finite signal
alphabet with decidable equality, without global observability, so that some pair of neighbours
$a, b$ has $\ell_a - \ell_b \notin V_{[k]}$, has minimax regret at least $\varepsilon n$: there is
$\varepsilon > 0$ with $R_n^*(G) \ge \varepsilon n$ at every horizon $n$.** Here $V_{[k]}$ is the
span of the rows of the signal matrices of all actions.

Source: [T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.3, Theorem 37.11; §37.4,
Theorem 37.13)][lattimore2020banditonline], in substance. -/
theorem exists_pos_mul_le_minimaxRegret [NeZero k] [NeZero d] [Finite Sig] [DecidableEq Sig]
    (G : Game k d Sig) (h : ¬ G.IsGloballyObservable) :
    ∃ ε > 0, ∀ n : ℕ, ε * n ≤ G.minimaxRegret n := by
  simp only [IsGloballyObservable, not_forall] at h
  obtain ⟨a, b, hab, hg⟩ := h
  exact G.exists_pos_mul_le_minimaxRegret_of_pair hab hg

end Game

end Cslib.MachineLearning.PartialMonitoring
