/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PartialMonitoring.Observability

/-!
# A loss-separating direction invisible to incident actions

When two actions of a partial-monitoring game are not locally observable, the signals of the
actions incident to the pair cannot reveal the difference of their losses. Is there a change of
the outcome law that this difference sees and these signals do not?

* `Game.exists_dotProduct_eq_one_of_notMem_signalSpan`: a vector $v$ outside the signal span
  $V_D$ of a set $D$ that contains an action has a direction $q$ with
  $\sum_i q_i = 0$, $S_c q = 0$ for every $c \in D$ and $\langle v, q \rangle = 1$.
* `Game.exists_invisible_direction`: for a pair of actions $a, b$ not locally observable
  there is $q$ with $\sum_i q_i = 0$, $S_c q = 0$ for every action $c \in N_{ab}$ and
  $\langle \ell_a - \ell_b, q \rangle = 1$.

**Reading.** The rows of the signal matrices of the actions of $D$ span $V_D$, which contains the
vector of ones. A linear form $f$ that vanishes on $V_D$ and not at $v$, divided by $f(v)$, is the
dot product with such a $q$; and $u + q$ keeps the total mass of $u$, since $\sum_i q_i = 0$.

## Conventions

Vectors of $\mathbb R^d$ are indexed by the outcomes $0, \dots, d - 1$, and
$\langle \cdot, \cdot \rangle$ is the dot product; $S_c q$ is the product of the signal matrix
$S_c$, with a row for each signal, by the column vector $q$. No global observability is
assumed; the signal alphabet has decidable equality and may be infinite.

## References

* [T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.4, proof of Theorem 37.12, Step 1;
  §37.9, Note 3)][lattimore2020banditonline], authors’ free online edition.
* [T. Lattimore and C. Szepesvári, *Cleaning up the neighborhood: A full classification for
  adversarial partial monitoring* (Appendix C)][lattimore2019cleaning], ALT 2019.
-/

@[expose] public section

namespace Cslib.MachineLearning.PartialMonitoring

open Matrix

namespace Game

variable {k d : ℕ} {Sig : Type} [DecidableEq Sig]

/-- **In a partial-monitoring game with $d$ outcomes and a signal alphabet with decidable equality,
let $D$ be a set of actions that contains an action, and $v \in \mathbb R^d$ a vector outside the
signal span $V_D$, the span of the rows of the signal matrices $S_c$, $c \in D$. Then there is
$q \in \mathbb R^d$ with $\sum_i q_i = 0$, $S_c q = 0$ for every action $c \in D$, and
$\langle v, q \rangle = 1$.** The vector of ones lies in $V_D$, so a direction orthogonal to $V_D$
sums to $0$. The alphabet may be infinite.

Source: [T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.4, proof of Theorem 37.12,
Step 1)][lattimore2020banditonline], in substance. -/
theorem exists_dotProduct_eq_one_of_notMem_signalSpan (G : Game k d Sig)
    {D : Set (Fin k)} {c₀ : Fin k} (hc₀ : c₀ ∈ D) {v : Fin d → ℝ} (hv : v ∉ G.signalSpan D) :
    ∃ q : Fin d → ℝ, ∑ i, q i = 0 ∧ (∀ c ∈ D, G.signalMatrix c *ᵥ q = 0) ∧ v ⬝ᵥ q = 1 := by
  classical
  obtain ⟨f, hfv, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
  have hzero : ∀ w ∈ G.signalSpan D, f w = 0 := fun w hw ↦ by
    have : f w ∈ (G.signalSpan D).map f := Submodule.mem_map_of_mem hw
    rwa [hf, Submodule.mem_bot] at this
  set q : Fin d → ℝ := fun i ↦ (f v)⁻¹ * f (Pi.single i 1) with hq
  have hdot : ∀ w, w ⬝ᵥ q = (f v)⁻¹ * f w := fun w ↦ by
    have hw : w = ∑ i, w i • (Pi.single i 1 : Fin d → ℝ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, dotProduct, hq]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine ⟨q, ?_, fun c hc ↦ ?_, ?_⟩
  · have h1 := hdot fun _ ↦ 1
    rw [hzero _ (G.one_mem_signalSpan hc₀), mul_zero] at h1
    simpa [dotProduct] using h1
  · funext σ
    have h := hdot (G.signalMatrix c σ)
    rw [hzero _ (Submodule.subset_span ⟨c, hc, σ, rfl⟩), mul_zero] at h
    simpa [mulVec] using h
  · rw [hdot, inv_mul_cancel₀ hfv]

/-- **In a partial-monitoring game with $d$ outcomes and a signal alphabet with decidable equality,
let $a, b$ be actions whose pair is not locally observable, $\ell_a - \ell_b \notin V_{N_{ab}}$,
where $N_{ab}$ is the set of actions whose cell contains $C_a \cap C_b$ and $V_{N_{ab}}$ the span of
the rows of their signal matrices. Then there is $q \in \mathbb R^d$ with $\sum_i q_i = 0$,
$S_c q = 0$ for every action $c \in N_{ab}$, and $\langle \ell_a - \ell_b, q \rangle = 1$.** The
constraint $S_c q = 0$ covers every action incident to the pair, not only $a$ and $b$. Neighbours
that are not locally observable are such a pair; no global observability is assumed, and the
alphabet may be infinite.

Source: [T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.4, proof of Theorem 37.12,
Step 1)][lattimore2020banditonline]. -/
theorem exists_invisible_direction (G : Game k d Sig) {a b : Fin k}
    (h : ¬ G.IsLocallyObservablePair a b) :
    ∃ q : Fin d → ℝ, ∑ i, q i = 0 ∧ (∀ c ∈ G.incident a b, G.signalMatrix c *ᵥ q = 0) ∧
      (G.loss a - G.loss b) ⬝ᵥ q = 1 :=
  G.exists_dotProduct_eq_one_of_notMem_signalSpan (G.left_mem_incident a b) h

end Game

end Cslib.MachineLearning.PartialMonitoring
