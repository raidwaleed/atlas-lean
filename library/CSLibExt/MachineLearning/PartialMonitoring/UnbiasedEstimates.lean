/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PartialMonitoring.Observability

/-!
# Unbiased estimates of loss differences from signals

A learner in a partial-monitoring game sees the signal of the action it plays, which need not
reveal its loss. Can it still estimate the difference of the losses of two actions without bias,
and from which actions must the signals come?

* `Game.mem_signalSpan_iff`: with a finite signal alphabet with decidable equality, a vector $v$
  lies in the signal span $V_D$ of a set $D$ of actions exactly when
  $v_i = \sum_c f(c, \Phi_{c i})$ for every outcome $i$, for some function $f$ of an action and a
  signal that vanishes off $D$.
* `Game.expect_div_eq_iff_sum_eq`: for every law $p$ of the action with $p_c > 0$ for every action,
  the importance-weighted estimate $f(A, \Phi_{A i}) / p_A$ has expectation $L_{a i} - L_{b i}$ at
  every outcome $i$ exactly when $\sum_c f(c, \Phi_{c i}) = L_{a i} - L_{b i}$ at every outcome.
* `Game.exists_sum_eq_iff_isGloballyObservablePair`,
  `Game.exists_sum_eq_iff_isLocallyObservablePair`: with a finite signal alphabet with decidable
  equality, such an $f$ exists exactly when the pair is globally observable, and such an $f$
  vanishing off the actions $N_{ab}$ incident to the pair exactly when the pair is locally
  observable.

**Reading.** The estimate at outcome $i$ averages to $\sum_c f(c, \Phi_{c i})$, for every $p$ of
full support; the sum is a linear combination of the rows of the signal matrices evaluated at $i$,
so unbiased estimates exist exactly for loss differences in the signal span.

## Conventions

Actions and outcomes are counted from $0$. A law of the action is a probability mass function on
the actions. The support restriction is on $f$, not on $p$.

## References

* [T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.2.2, §37.4)][lattimore2020banditonline],
  authors’ free online edition.
* [T. Lattimore and C. Szepesvári, *Cleaning up the neighborhood: A full classification for
  adversarial partial monitoring* (§2, Appendix C)][lattimore2019cleaning], ALT 2019.
-/

@[expose] public section

namespace Cslib.MachineLearning.PartialMonitoring

open Finset

namespace Game

variable {k d : ℕ} {Sig : Type} [DecidableEq Sig]

/-- **In a partial-monitoring game with $d$ outcomes, feedback table $\Phi$ and a finite signal
alphabet with decidable equality, a vector $v \in \mathbb R^d$ lies in the signal span $V_D$ of a
set $D$ of actions if and only if there is a function $f$ of an action and a signal, with
$f(c, \sigma) = 0$ for every action $c \notin D$ and every signal $\sigma$, such that
$v_i = \sum_c f(c, \Phi_{c i})$ for every outcome $i$.** The values $f(c, \sigma)$ are the
coefficients of the rows $(S_c)_{\sigma, \cdot}$ of the signal matrices.

Source: [T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.4, equivalence following
(37.6))][lattimore2020banditonline], in substance. -/
theorem mem_signalSpan_iff [Finite Sig] (G : Game k d Sig) (D : Set (Fin k))
    (v : Fin d → ℝ) : v ∈ G.signalSpan D ↔
      ∃ f : Fin k → Sig → ℝ, (∀ c ∉ D, ∀ σ, f c σ = 0) ∧ ∀ i, ∑ c, f c (G.feedback c i) = v i := by
  classical
  have := Fintype.ofFinite Sig
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc, σ, rfl⟩ := hx
      refine ⟨fun c' σ' ↦ if c' = c ∧ σ' = σ then 1 else 0, fun c' hc' σ' ↦ ?_, fun i ↦ ?_⟩
      · rw [ite_eq_right_iff]
        rintro ⟨rfl, -⟩
        exact absurd hc hc'
      · rw [sum_eq_single c]
        · simp [signalMatrix]
        · intro c' _ hc'
          simp [hc']
        · simp
    | zero => exact ⟨fun _ _ ↦ 0, fun _ _ _ ↦ rfl, fun i ↦ by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨f, hf, hfx⟩ := hx
      obtain ⟨g, hg, hgy⟩ := hy
      refine ⟨f + g, fun c hc σ ↦ by simp [hf c hc σ, hg c hc σ], fun i ↦ ?_⟩
      simp [sum_add_distrib, hfx i, hgy i]
    | smul r x _ hx =>
      obtain ⟨f, hf, hfx⟩ := hx
      refine ⟨r • f, fun c hc σ ↦ by simp [hf c hc σ], fun i ↦ ?_⟩
      simp [← mul_sum, hfx i]
  · rintro ⟨f, hf, hfv⟩
    have hv : v = ∑ c, ∑ σ, f c σ • (G.signalMatrix c σ : Fin d → ℝ) := by
      funext i
      rw [← hfv i, Finset.sum_apply i univ fun c ↦ ∑ σ, f c σ • G.signalMatrix c σ]
      refine sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_apply i univ fun σ ↦ f c σ • G.signalMatrix c σ,
        sum_eq_single (G.feedback c i)]
      · simp [signalMatrix]
      · intro σ _ hσ
        simp [signalMatrix, Ne.symm hσ]
      · simp
    rw [hv]
    refine Submodule.sum_mem _ fun c _ ↦ Submodule.sum_mem _ fun σ _ ↦ ?_
    by_cases hc : c ∈ D
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, hc, σ, rfl⟩)
    · rw [hf c hc σ, zero_smul]
      exact Submodule.zero_mem _

omit [DecidableEq Sig] in
/-- **In a partial-monitoring game with $k$ actions, loss table $L$ and feedback table $\Phi$, let
$a, b$ be actions and $p$ a law of the action with $p_c > 0$ for every action $c$. For every
function $f$ of an action and a signal, the estimate $f(A, \Phi_{A i}) / p_A$, with $A$ drawn from
$p$, has expectation $L_{a i} - L_{b i}$ at every outcome $i$ if and only if
$\sum_c f(c, \Phi_{c i}) = L_{a i} - L_{b i}$ at every outcome $i$.** At each outcome the
expectation is $\sum_c f(c, \Phi_{c i})$, for every $p$ of full support.

Source: [T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.2.2)][lattimore2020banditonline].
-/
theorem expect_div_eq_iff_sum_eq (G : Game k d Sig) (a b : Fin k) (p : PMF (Fin k))
    (hp : ∀ c, p c ≠ 0) (f : Fin k → Sig → ℝ) :
    (∀ i, p.expect (fun c ↦ f c (G.feedback c i) / (p c).toReal) = G.loss a i - G.loss b i) ↔
      ∀ i, ∑ c, f c (G.feedback c i) = G.loss a i - G.loss b i := by
  have hexp : ∀ i, p.expect (fun c ↦ f c (G.feedback c i) / (p c).toReal) =
      ∑ c, f c (G.feedback c i) := fun i ↦ by
    rw [PMF.expect_eq_sum]
    refine sum_congr rfl fun c _ ↦ ?_
    have hc : (p c).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hp c, PMF.apply_ne_top p c⟩
    field_simp
  simp_rw [hexp]

/-- **In a partial-monitoring game with a finite signal alphabet with decidable equality, actions
$a$ and $b$ form a globally observable pair, $\ell_a - \ell_b \in V_{[k]}$, if and only if there is
a function $f$ of an action and a signal with $\sum_c f(c, \Phi_{c i}) = L_{a i} - L_{b i}$ at every
outcome $i$.** For every law $p$ of the action that charges every action, these are the functions
whose importance-weighted estimates under $p$ are unbiased for $L_{a i} - L_{b i}$.

Source: [T. Lattimore and C. Szepesvári, *Bandit Algorithms*
(§37.2.2, §37.4)][lattimore2020banditonline]. -/
theorem exists_sum_eq_iff_isGloballyObservablePair [Finite Sig] (G : Game k d Sig)
    (a b : Fin k) :
    (∃ f : Fin k → Sig → ℝ, ∀ i, ∑ c, f c (G.feedback c i) = G.loss a i - G.loss b i) ↔
      G.IsGloballyObservablePair a b := by
  rw [IsGloballyObservablePair, mem_signalSpan_iff]
  simp

/-- **In a partial-monitoring game with a finite signal alphabet with decidable equality, actions
$a$ and $b$ form a locally observable pair, $\ell_a - \ell_b \in V_{N_{ab}}$, if and only if there
is a function $f$ of an action and a signal with $f(c, \sigma) = 0$ for every action
$c \notin N_{ab}$ and every signal $\sigma$ and with $\sum_c f(c, \Phi_{c i}) = L_{a i} - L_{b i}$
at every outcome $i$, where $N_{ab}$ is the set of actions whose cell contains $C_a \cap C_b$.** The
support restriction is on $f$, not on the law of the action.

Source: [T. Lattimore and C. Szepesvári, *Bandit Algorithms*
(§37.2.2, §37.4)][lattimore2020banditonline]. -/
theorem exists_sum_eq_iff_isLocallyObservablePair [Finite Sig] (G : Game k d Sig)
    (a b : Fin k) :
    (∃ f : Fin k → Sig → ℝ, (∀ c ∉ G.incident a b, ∀ σ, f c σ = 0) ∧
        ∀ i, ∑ c, f c (G.feedback c i) = G.loss a i - G.loss b i) ↔
      G.IsLocallyObservablePair a b := by
  rw [IsLocallyObservablePair, mem_signalSpan_iff]
  simp

end Game

end Cslib.MachineLearning.PartialMonitoring
