/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.LinearPEVICovering
import Mathlib.Tactic

/-!
# Covering numbers of clipped value functions with attained maxima

The clipped pessimistic values of `LinearPEVICovering` take the supremum over the actions. When the
maximum over the actions is attained at every state, the function is a maximum
$x \mapsto \max_a \max\{0, \min\{\phi(x, a)^\top w - b \|\phi(x, a)\|_{M^{-1}}, c\}\}$, and every
set of such functions with admissible parameters is a subset of the class with suprema. A cover of
the larger class covers it, so its uniform covering number $N$ satisfies the same bound
$\log N \le d \log(1 + 4R/\varepsilon) + d^2 \log(1 + 8 \sqrt{d} B^2 / (\lambda \varepsilon^2))$,
for features of norm at most $1$, and it is the size of a smallest finite cover.

* `log_uniformCoveringNumber_le_of_attained`: for a real cap $c$, real $B$, $R \ge 0$,
  $\lambda > 0$, $\varepsilon > 0$ and features of norm at most $1$, every set of functions given by
  attained maxima with admissible parameters has a finite cover of size its covering number $N$, and
  $N$ satisfies the bound.

**Reading.** The bound of the class with suprema holds for every family of value functions with
attained maxima, such as the class with the cap $H - h + 1$ at stage $h$.

## References

* Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline RL?*, ICML 2021, PMLR
  139, supplement, §E.2, (E.9) and Lemma E.3.
-/

@[expose] public section

open Matrix Set
open scoped InnerProductSpace

namespace Cslib.Algorithms.Lean.MarkovDecision.LinearPEVI

variable {S A ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Let $S$ and $A$ be sets, $\iota$ a finite set with $d$ elements and
$\phi : S \times A \to \mathbb{R}^d$ a feature map with $\|\phi(x, a)\|_2 \le 1$ everywhere. For
every real cap $c$ and real $B$, every $R \ge 0$, $\lambda > 0$ and $\varepsilon > 0$, every set $F$
of functions on $S$, each of the form $x \mapsto \max_{a \in A} \max\{0, \min\{q(x, a), c\}\}$ with
the maximum attained at every state, where
$q(x, a) = \phi(x, a)^\top w - b \sqrt{\phi(x, a)^\top M^{-1} \phi(x, a)}$ with $\|w\|_2 \le R$,
$0 \le b \le B$, $M$ real symmetric and $M - \lambda I$ positive semidefinite, has a finite cover at
scale $\varepsilon$ of size its uniform covering number $N$, and
$\log N \le d \log(1 + 4R/\varepsilon) + d^2 \log(1 + 8 \sqrt{d} B^2 / (\lambda \varepsilon^2))$.**
Here $\log$ is the natural logarithm, with $\log 0 = 0$. The parameters $w$, $b$ and $M$ may differ
from one function to another.

Source: in substance, Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline
RL?*, ICML 2021, PMLR 139, supplement, §E.2, (E.9) and Lemma E.3; C. Jin, Z. Yang, Z. Wang and M. I.
Jordan, *Provably Efficient Reinforcement Learning with Linear Function Approximation*, Conference
on Learning Theory (COLT 2020), PMLR 125; arXiv:1907.05388v2, Lemmas D.5 and D.6, p. 28. -/
theorem log_uniformCoveringNumber_le_of_attained {φ : S × A → EuclideanSpace ℝ ι}
    (hφ : ∀ xa, ‖φ xa‖ ≤ 1) (c : ℝ) {R B lam ε : ℝ} (hR : 0 ≤ R) (hlam : 0 < lam)
    (hε : 0 < ε) (F : Set (S → ℝ))
    (hF : ∀ V ∈ F, ∃ (w : EuclideanSpace ℝ ι) (b : ℝ) (M : Matrix ι ι ℝ),
      ‖w‖ ≤ R ∧ b ∈ Icc 0 B ∧ M.IsHermitian ∧ (M - lam • 1).PosSemidef ∧
      ∀ s, IsGreatest (Set.range fun a : A => max 0 (min (⟪φ (s, a), w⟫_ℝ -
        b * √((φ (s, a) : ι → ℝ) ⬝ᵥ (M⁻¹ *ᵥ (φ (s, a) : ι → ℝ)))) c)) (V s)) :
    (∃ C : Finset (S → ℝ), C.card = uniformCoveringNumber F ε ∧
      ∀ V ∈ F, ∃ W ∈ C, ∀ s, |V s - W s| ≤ ε) ∧
    Real.log (uniformCoveringNumber F ε) ≤
      Fintype.card ι * Real.log (1 + 4 * R / ε) +
        Fintype.card ι ^ 2 * Real.log (1 + 8 * √(Fintype.card ι) * B ^ 2 / (lam * ε ^ 2)) := by
  have hs : F ⊆ clippedClass φ c R B lam := by
    intro V hV
    obtain ⟨w, b, M, hw, hb, hM, hML, ha⟩ := hF V hV
    exact ⟨w, b, M, hw, hb, hM, hML, funext fun s => (ha s).csSup_eq.symm⟩
  obtain ⟨⟨C, hC, hc⟩, hlog⟩ :=
    log_uniformCoveringNumber_clippedClass_le (B := B) hφ c hR hlam hε
  have hm : ∃ D : Finset (S → ℝ), D.card = C.card ∧
      ∀ V ∈ F, ∃ W ∈ D, ∀ s, |V s - W s| ≤ ε := ⟨C, rfl, fun V hV => hc V (hs hV)⟩
  have hn : {n | ∃ D : Finset (S → ℝ), D.card = n ∧
      ∀ V ∈ F, ∃ W ∈ D, ∀ s, |V s - W s| ≤ ε}.Nonempty := ⟨_, hm⟩
  have hle : uniformCoveringNumber F ε ≤ C.card := Nat.sInf_le hm
  refine ⟨Nat.sInf_mem hn, ?_⟩
  rw [← hC] at hlog
  refine le_trans ?_ hlog
  rcases Nat.eq_zero_or_pos (uniformCoveringNumber F ε) with hz | hp
  · rw [hz, Nat.cast_zero, Real.log_zero]
    rcases Nat.eq_zero_or_pos C.card with h0 | h1
    · rw [h0, Nat.cast_zero, Real.log_zero]
    · have h1' : 1 ≤ C.card := h1
      exact Real.log_nonneg (by exact_mod_cast h1')
  · exact Real.log_le_log (Nat.cast_pos.2 hp) (Nat.cast_le.2 hle)

end Cslib.Algorithms.Lean.MarkovDecision.LinearPEVI
