/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.BayesianPersuasion.Signals
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic

/-!
# Signals and distributions of posteriors

In Bayesian persuasion a signal splits the prior into posteriors. Does the value of a signal
depend only on its posteriors and their probabilities, and does every distribution of posteriors
whose mean is the prior come from a signal? For a prior that gives every state positive
probability, both hold. The results are stated with finitely many beliefs and positive weights,
the support and the masses of a distribution of posteriors.

* `sum_eq_one_of_mean`: weights on finitely many beliefs whose mean is the prior sum to $1$.
* `exists_weights_of_signal`: for every prior, the posteriors of a signal, weighted by the
  probabilities of their realizations, have the prior as mean, and the mean of the Sender's
  expected utility under these weights is the value of the signal.
* `exists_signal_of_weights`: for a prior that gives every state positive probability, finitely
  many beliefs with positive weights and the prior as mean are the posteriors of a signal with one
  realization of positive probability for each belief, and the value of this signal is the mean
  of the Sender's expected utility.
* `exists_posteriorDistribution`: positive weights that sum to $1$ on a finite set of beliefs form
  a distribution of posteriors with that support and these masses.
* `posteriorMass_pos`: a distribution of posteriors gives positive mass to every belief of its
  support.
* `exists_value_iff`: for a prior that gives every state positive probability, a real number is
  the value of some signal if and only if it is the mean of the Sender's expected utility under
  some Bayes-plausible distribution of posteriors.

**Reading.** The signal built from beliefs $b$ with weights $w(b)$ sends the realization of $b$ in
state $\omega$ with probability $w(b)\, b(\omega) / \mu_0(\omega)$, and Bayes' rule returns $b$.

Nothing is claimed about straightforward signals or about the concave closure.

## References

* E. Kamenica and M. Gentzkow, Bayesian persuasion, American Economic Review 101 (2011).
-/

@[expose] public section

namespace Domains.Economics.BayesianPersuasion

open Finset WantedExt.Economics.BayesianPersuasionWithSignalsWanted

variable {Ω A : Type*} [Fintype Ω] {μ₀ : Belief Ω} {u v : A → Ω → ℝ}
  (P : BayesianPersuasionWithSignals Ω A μ₀ u v)

omit [Fintype Ω] in
/-- **For finitely many states, weights $w$ on a finite set $S$ of beliefs with
$\sum_{\mu \in S} w(\mu)\, \mu(\omega) = \mu_0(\omega)$ for every state $\omega$ have
$\sum_{\mu \in S} w(\mu) = 1$.**

Source: derived here. -/
theorem sum_eq_one_of_mean [Finite Ω] {S : Finset (Belief Ω)} {w : Belief Ω → ℝ}
    (hmean : ∀ ω, ∑ μ ∈ S, w μ * μ.weights ω = μ₀.weights ω) : ∑ μ ∈ S, w μ = 1 := by
  have := Fintype.ofFinite Ω
  have h := congrArg (fun f : Ω → ℝ => ∑ ω, f ω) (funext hmean)
  rw [Finset.sum_comm] at h
  simpa only [← Finset.mul_sum, Convexity.StdSimplex.total_of_fintype, mul_one] using h

/-- **In a Bayesian persuasion model with finitely many states and a prior that gives every state
positive probability, finitely many beliefs with positive weights whose mean is the prior are the
posteriors of a signal, and the value of that signal is the mean of $\hat v$.** Let $S$ be a finite
set of beliefs with weights $w(\mu) > 0$ and $\sum_{\mu \in S} w(\mu)\, \mu(\omega) = \mu_0(\omega)$
for every state $\omega$. Then some signal has realizations $s$ that correspond one to one to
beliefs $b(s)$ of $S$, each realization has positive probability and posterior $b(s)$, and the value
of the signal is $\sum_{\mu \in S} w(\mu)\, \hat v(\mu)$.

Source: in substance, E. Kamenica and M. Gentzkow, Bayesian persuasion, American Economic Review 101
(2011). -/
theorem exists_signal_of_weights (hμ₀ : ∀ ω, 0 < μ₀.weights ω) (S : Finset (Belief Ω))
    (w : Belief Ω → ℝ) (hpos : ∀ μ ∈ S, 0 < w μ)
    (hmean : ∀ ω, ∑ μ ∈ S, w μ * μ.weights ω = μ₀.weights ω) :
    ∃ π : Signal Ω, ∃ b : Fin π.n → Belief Ω, Function.Injective b ∧ (∀ s, b s ∈ S) ∧
      (∀ s, 0 < signalProbability Ω μ₀ π s ∧ P.posterior π s = b s) ∧
      (∀ s, signalProbability Ω μ₀ π s = w (b s)) ∧ (∀ μ ∈ S, ∃ s, b s = μ) ∧
      P.value π = ∑ μ ∈ S, w μ * P.hatV μ := by
  classical
  let e := S.equivFin
  let b : Fin S.card → Belief Ω := fun s => (e.symm s).val
  have hb : ∀ s, b s ∈ S := fun s => (e.symm s).2
  have hsumS : ∀ f : Belief Ω → ℝ, ∑ s, f (b s) = ∑ μ ∈ S, f μ := fun f => by
    rw [show ∑ s, f (b s) = ∑ x : S, f x.val from e.symm.sum_comp (fun x => f x.val)]
    exact Finset.sum_coe_sort S f
  have hnonneg : ∀ ω s, 0 ≤ w (b s) * (b s).weights ω / μ₀.weights ω := fun ω s =>
    div_nonneg (mul_nonneg (hpos _ (hb s)).le ((b s).nonneg ω)) (hμ₀ ω).le
  have hsum : ∀ ω, ∑ s, w (b s) * (b s).weights ω / μ₀.weights ω = 1 := fun ω => by
    rw [← Finset.sum_div, hsumS (fun μ => w μ * μ.weights ω), hmean, div_self (hμ₀ ω).ne']
  let π : Signal Ω := ⟨S.card, fun ω => Convexity.StdSimplex.ofWeights
    (fun s => w (b s) * (b s).weights ω / μ₀.weights ω) (hnonneg ω) (hsum ω)⟩
  have hlaw : ∀ ω (s : Fin π.n),
      (π.law ω).weights s = w (b s) * (b s).weights ω / μ₀.weights ω := fun ω s =>
    Convexity.StdSimplex.ofWeights_weights _ (hnonneg ω) (hsum ω) s
  have hq : ∀ s : Fin π.n, signalProbability Ω μ₀ π s = w (b s) := fun s => by
    unfold signalProbability
    simp_rw [hlaw]
    have : ∀ ω, w (b s) * (b s).weights ω / μ₀.weights ω * μ₀.weights ω =
        w (b s) * (b s).weights ω := fun ω => div_mul_cancel₀ _ (hμ₀ ω).ne'
    simp_rw [this, ← Finset.mul_sum, Convexity.StdSimplex.total_of_fintype, mul_one]
  have hpost : ∀ s : Fin π.n, P.posterior π s = b s := fun s => by
    have hqs : 0 < signalProbability Ω μ₀ π s := (hq s).symm ▸ hpos _ (hb s)
    ext ω
    rw [P.posterior_eq π s hqs ω, hlaw, hq, div_mul_cancel₀ _ (hμ₀ ω).ne',
      mul_div_cancel_left₀ _ (hpos _ (hb s)).ne']
  refine ⟨π, b, fun s t h => e.symm.injective (Subtype.ext h), hb,
    fun s => ⟨(hq s).symm ▸ hpos _ (hb s), hpost s⟩, hq, fun μ hμ => ⟨e ⟨μ, hμ⟩, by simp [b]⟩, ?_⟩
  rw [P.value_eq, ← hsumS (fun μ => w μ * P.hatV μ)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hpost, P.hatV_eq, expectedUtility, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [hlaw, div_mul_cancel₀ _ (hμ₀ ω).ne']
  ring

/-- **In a Bayesian persuasion model with finitely many states, for every signal, finitely many
beliefs with positive weights have the prior as mean and the value of the signal as mean of
$\hat v$:** some finite set $S$ of beliefs with weights $w(\mu) > 0$ has
$\sum_{\mu \in S} w(\mu)\, \mu(\omega) = \mu_0(\omega)$ for every state $\omega$ and
$\sum_{\mu \in S} w(\mu)\, \hat v(\mu)$ equal to the value of the signal. The prior need not give
every state positive probability.

Source: in substance, E. Kamenica and M. Gentzkow, Bayesian persuasion, American Economic Review 101
(2011). -/
theorem exists_weights_of_signal (π : Signal Ω) :
    ∃ S : Finset (Belief Ω), ∃ w : Belief Ω → ℝ, (∀ μ ∈ S, 0 < w μ) ∧
      (∀ ω, ∑ μ ∈ S, w μ * μ.weights ω = μ₀.weights ω) ∧
      ∑ μ ∈ S, w μ * P.hatV μ = P.value π := by
  classical
  set q := signalProbability Ω μ₀ π with hq_def
  set T := univ.filter fun s => 0 < q s
  set S := T.image (P.posterior π)
  set w : Belief Ω → ℝ := fun μ => ∑ s ∈ T with P.posterior π s = μ, q s
  have hmaps : ∀ s ∈ T, P.posterior π s ∈ S := fun s hs => mem_image_of_mem _ hs
  have key : ∀ f : Belief Ω → ℝ, ∑ μ ∈ S, w μ * f μ = ∑ s ∈ T, q s * f (P.posterior π s) := by
    intro f
    simp only [w, Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun s hs => ?_
    rw [(Finset.mem_filter.1 hs).2]
  -- the terms of a realization of probability zero vanish
  have hnull : ∀ s ∉ T, ∀ ω, (π.law ω).weights s * μ₀.weights ω = 0 := by
    intro s hs ω
    have hq0 : q s ≤ 0 := by simpa [T] using hs
    have hnn : ∀ ω ∈ (univ : Finset Ω), 0 ≤ (π.law ω).weights s * μ₀.weights ω :=
      fun ω _ => mul_nonneg ((π.law ω).nonneg s) (μ₀.nonneg ω)
    have hq0' : q s = 0 := le_antisymm hq0 (Finset.sum_nonneg hnn)
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hq0' ω (mem_univ ω)
  have hT : ∀ s ∈ T, ∀ ω,
      q s * (P.posterior π s).weights ω = (π.law ω).weights s * μ₀.weights ω := by
    intro s hs ω
    have hqs : 0 < q s := (Finset.mem_filter.1 hs).2
    rw [P.posterior_eq π s hqs ω, mul_div_cancel₀ _ hqs.ne']
  -- sums over all realizations reduce to those of positive probability
  have hsplit : ∀ g : Fin π.n → ℝ, (∀ s ∉ T, g s = 0) → ∑ s, g s = ∑ s ∈ T, g s := by
    intro g hg
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun s => 0 < q s)]
    rw [Finset.sum_eq_zero (s := univ.filter fun s => ¬0 < q s) fun s hs => hg s (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      simpa [T] using hs), add_zero]
  refine ⟨S, w, fun μ hμ => ?_, fun ω => ?_, ?_⟩
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hμ
    have hqs : 0 < q s := (Finset.mem_filter.1 hs).2
    refine lt_of_lt_of_le hqs (Finset.single_le_sum (f := q) (fun t ht => ?_) ?_)
    · exact (Finset.mem_filter.1 (Finset.mem_filter.1 ht).1).2.le
    · exact Finset.mem_filter.2 ⟨hs, rfl⟩
  · rw [key (fun μ => μ.weights ω), Finset.sum_congr rfl fun s hs => hT s hs ω,
      ← hsplit (fun s => (π.law ω).weights s * μ₀.weights ω) fun s hs => hnull s hs ω,
      ← Finset.sum_mul, Convexity.StdSimplex.total_of_fintype, one_mul]
  · rw [key P.hatV, P.value_eq,
      hsplit (fun s => ∑ ω, (π.law ω).weights s * μ₀.weights ω * v (P.aHat (P.posterior π s)) ω)
        fun s hs => Finset.sum_eq_zero fun ω _ => by rw [hnull s hs ω, zero_mul]]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [P.hatV_eq, expectedUtility, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← hT s hs ω]
    ring

omit [Fintype Ω] in
/-- **For finitely many states, positive weights that sum to $1$ on a finite set of beliefs form a
distribution of posteriors with that support and these masses.**

Source: derived here. -/
theorem exists_posteriorDistribution (S : Finset (Belief Ω)) (w : Belief Ω → ℝ)
    (hpos : ∀ μ ∈ S, 0 < w μ) (hsum : ∑ μ ∈ S, w μ = 1) :
    ∃ τ : PosteriorDistribution Ω, τ.property.toFinset = S ∧
      ∀ μ ∈ S, posteriorMass Ω τ μ = w μ := by
  classical
  let f : Belief Ω → ENNReal := fun μ => if μ ∈ S then ENNReal.ofReal (w μ) else 0
  have hf1 : ∑ μ ∈ S, f μ = 1 := by
    rw [Finset.sum_congr rfl fun μ hμ => ite_eq_left hμ, ← ENNReal.ofReal_sum_of_nonneg
      fun μ hμ => (hpos μ hμ).le, hsum, ENNReal.ofReal_one]
  have hf0 : ∀ μ ∉ S, f μ = 0 := fun μ hμ => ite_eq_right hμ
  let p : PMF (Belief Ω) := PMF.ofFinset f S hf1 hf0
  have hsupp : p.support = S := by
    rw [PMF.support_ofFinset]
    ext μ
    simp only [Set.mem_inter_iff, Finset.mem_coe, Function.mem_support, f]
    constructor
    · exact fun h => h.1
    · intro hμ
      refine ⟨hμ, ?_⟩
      rw [ite_eq_left hμ]
      exact (ENNReal.ofReal_pos.2 (hpos μ hμ)).ne'
  have hfin : p.support.Finite := hsupp ▸ S.finite_toSet
  refine ⟨⟨p, hfin⟩, ?_, fun μ hμ => ?_⟩
  · ext μ
    rw [Set.Finite.mem_toFinset, hsupp, Finset.mem_coe]
  · change (p μ).toReal = w μ
    rw [PMF.ofFinset_apply]
    simp only [f, ite_eq_left hμ]
    exact ENNReal.toReal_ofReal (hpos μ hμ).le

omit [Fintype Ω] in
/-- **For finitely many states, a distribution of posteriors gives positive mass to every belief of
its support.**

Source: derived here. -/
theorem posteriorMass_pos (τ : PosteriorDistribution Ω) {μ : Belief Ω}
    (hμ : μ ∈ τ.property.toFinset) : 0 < posteriorMass Ω τ μ := by
  rw [Set.Finite.mem_toFinset, PMF.mem_support_iff] at hμ
  exact ENNReal.toReal_pos hμ (PMF.apply_ne_top _ _)

/-- **In a Bayesian persuasion model with finitely many states and a prior that gives every state
positive probability, a real number is the value of some signal if and only if it is
$\sum_\mu \tau(\mu)\, \hat v(\mu)$, the sum over the support of $\tau$, for some Bayes-plausible
distribution of posteriors $\tau$.** The direction from signals to distributions does not use the
positivity of the prior.

Source: in substance, E. Kamenica and M. Gentzkow, Bayesian persuasion, American Economic Review 101
(2011). -/
theorem exists_value_iff (hμ₀ : ∀ ω, 0 < μ₀.weights ω) (vstar : ℝ) :
    (∃ π : Signal Ω, P.value π = vstar) ↔
      ∃ τ : PosteriorDistribution Ω, P.IsBayesPlausible τ ∧
        ∑ μ ∈ τ.property.toFinset, posteriorMass Ω τ μ * P.hatV μ = vstar := by
  constructor
  · rintro ⟨π, rfl⟩
    obtain ⟨S, w, hpos, hmean, hval⟩ := exists_weights_of_signal P π
    obtain ⟨τ, hτS, hτw⟩ := exists_posteriorDistribution S w hpos (sum_eq_one_of_mean hmean)
    refine ⟨τ, (P.bayesPlausible_iff τ).2 fun ω => ?_, ?_⟩
    · change τ.property.toFinset.sum (fun μ => posteriorMass Ω τ μ * μ.weights ω) = _
      rw [hτS, ← hmean ω]
      exact Finset.sum_congr rfl fun μ hμ => by rw [hτw μ hμ]
    · rw [hτS, ← hval]
      exact Finset.sum_congr rfl fun μ hμ => by rw [hτw μ hμ]
  · rintro ⟨τ, hτ, rfl⟩
    obtain ⟨π, -, -, -, -, -, -, hval⟩ := exists_signal_of_weights P hμ₀ τ.property.toFinset
      (posteriorMass Ω τ) (fun μ hμ => posteriorMass_pos τ hμ)
      (fun ω => (P.bayesPlausible_iff τ).1 hτ ω)
    exact ⟨π, hval⟩

end Domains.Economics.BayesianPersuasion
