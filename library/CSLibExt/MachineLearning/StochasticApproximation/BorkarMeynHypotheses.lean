/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.Process.Adapted

/-!
# Borkar–Meyn hypotheses for synchronous stochastic approximation

On a probability space, iterates $X_n$ and noise terms $M_{n+1}$ with values in a real normed
space $E$ (a finite-dimensional inner product space in the theorems) follow the recursion
$$
X_{n+1} = X_n + a_n\bigl(h(X_n) + M_{n+1}\bigr)
$$
with a drift $h : E \to E$ and deterministic steps $a_n > 0$. For $r > 0$ write
$h_r(x) = h(rx)/r$. Borkar and Meyn prove that the iterates stay bounded, and converge to the
equilibrium of $\dot x = h(x)$ when it is globally asymptotically stable, under the following
hypotheses.

* `scaledField`: the scaled fields $h_r$.
* `Drift` (A1): $h$ is Lipschitz, $h_r(x) \to h_\infty(x)$ as $r \to \infty$ for every $x$,
  and the origin is Lyapunov stable for $\dot x = h_\infty(x)$ and attracts every forward
  solution that starts close enough to it.
* `historyFiltration`: the σ-algebras $\mathcal F_n = \sigma(X_0, \dots, X_n, M_1, \dots, M_n)$.
* `Noise` (A2), relative to a filtration $\mathcal F$: the noise terms are integrable,
  $\mathbb E[M_{n+1} \mid \mathcal F_n] = 0$ and
  $\mathbb E[\|M_{n+1}\|^2 \mid \mathcal F_n] \le C_0(1 + \|X_n\|^2)$ for a constant
  $C_0 \ge 0$, and the iterates and the noise are adapted. With `historyFiltration` this is the
  condition of the source.
* `TaperingSteps` (TS): $0 < a_n \le 1$, $\sum_n a_n = \infty$ and $\sum_n a_n^2 < \infty$.
* `BoundedSteps` (BS): $\alpha_- \le a_n \le \alpha_+$ for constants $0 < \alpha_- < \alpha_+ < 1$.
* `IsRecursion`: the recursion above.
* `noise_historyFiltration_iff`: with the history filtration, (A2) is the condition of the
  source; `noise_zero`: zero noise satisfies (A2).

The second moment of the noise is a conditional Lebesgue expectation (`MeasureTheory.condLExp`)
of $\|M_{n+1}\|^2$ with values in $[0, \infty]$, so the condition does not assume that the noise
is square integrable. Forward solutions (`MathlibExt.Analysis.ODE.IsForwardSolution`) are defined
for all times $t \ge 0$, and Lyapunov stability is
`MathlibExt.Analysis.ODE.IsLyapunovStable`.

## References

* V. S. Borkar and S. P. Meyn, *The O.D.E. method for convergence of stochastic approximation
  and reinforcement learning*, SIAM Journal on Control and Optimization 38 (2000), 447–469,
  equations (1.1)–(1.5) and §2.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Cslib.MachineLearning.StochasticApproximation.BorkarMeyn

open MathlibExt.Analysis.ODE (IsForwardSolution IsLyapunovStable)

section Fields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Scaled field. For a map $h : E \to E$ on a real normed space and a real $r$, the map
$h_r(x) = h(rx)/r$.**

Source: V. S. Borkar and S. P. Meyn, *The O.D.E. method for convergence of stochastic
approximation and reinforcement learning*, SIAM Journal on Control and Optimization 38 (2000),
447–469, equations (1.1)–(1.5), in substance; introduced here as notation. -/
noncomputable def scaledField (h : E → E) (r : ℝ) (x : E) : E :=
  r⁻¹ • h (r • x)

/-- **Drift condition (A1). For maps $h, h_\infty : E \to E$ on a real normed space: $h$
is Lipschitz; for every $x$, $h_r(x) \to h_\infty(x)$ as $r \to \infty$; the origin is Lyapunov
stable for $\dot x = h_\infty(x)$; and for some $\delta > 0$ every forward solution of
$\dot x = h_\infty(x)$ with $\|x(0)\| < \delta$ tends to the origin.**

Source: V. S. Borkar and S. P. Meyn, *The O.D.E. method for convergence of stochastic
approximation and reinforcement learning*, SIAM Journal on Control and Optimization 38 (2000),
447–469, §2, (A1), in substance; introduced here as notation. -/
structure Drift (h hinf : E → E) : Prop where
  lipschitz : ∃ L, LipschitzWith L h
  tendsto : ∀ x, Tendsto (fun r : ℝ ↦ scaledField h r x) atTop (𝓝 (hinf x))
  stable : IsLyapunovStable hinf 0
  attracts : ∃ δ > 0, ∀ x : ℝ → E, IsForwardSolution hinf x → ‖x 0‖ < δ →
    Tendsto x atTop (𝓝 0)

end Fields

section History

variable {E Ω : Type*} [NormedAddCommGroup E] [m0 : MeasurableSpace Ω] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

/-- **History process. For random vectors $X_n$ and $M_n$ in a normed group $E$: the pairs
$(X_n, M_n)$ for $n \ge 1$ and $(X_0, 0)$, so that the vector $M_0$ is not used.**

Source: introduced here as notation. -/
def historyProcess (X M : ℕ → Ω → E) (n : ℕ) (ω : Ω) : E × E :=
  (X n ω, if n = 0 then 0 else M n ω)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- **The history process is strongly measurable. For strongly measurable random vectors $X_n$
and $M_n$ in a normed group $E$: each pair of the history process is strongly measurable.**

Source: derived here. -/
theorem stronglyMeasurable_historyProcess {X M : ℕ → Ω → E}
    (hX : ∀ n, StronglyMeasurable (X n)) (hM : ∀ n, StronglyMeasurable (M n)) (n : ℕ) :
    StronglyMeasurable (historyProcess X M n) := by
  refine (hX n).prodMk ?_
  split_ifs
  exacts [stronglyMeasurable_const, hM n]

/-- **History filtration. For strongly measurable random vectors $X_n$ and $M_n$ in a normed
group $E$ with its Borel σ-algebra and a countable base: the σ-algebras
$\mathcal F_n = \sigma(X_0, \dots, X_n, M_1, \dots, M_n)$.**

Source: V. S. Borkar and S. P. Meyn, *The O.D.E. method for convergence of stochastic
approximation and reinforcement learning*, SIAM Journal on Control and Optimization 38 (2000),
447–469, §2, in substance; introduced here as notation. -/
noncomputable def historyFiltration (X M : ℕ → Ω → E) (hX : ∀ n, StronglyMeasurable (X n))
    (hM : ∀ n, StronglyMeasurable (M n)) : Filtration ℕ m0 :=
  Filtration.natural (historyProcess X M) (stronglyMeasurable_historyProcess hX hM)

/-- **The iterates are adapted to the history filtration. For strongly measurable random vectors
$X_n$ and $M_n$ in a normed group $E$ with its Borel σ-algebra and a countable base, and a time
$n$: $X_n$ is strongly measurable for $\mathcal F_n$.**

Source: derived here. -/
theorem stronglyMeasurable_historyFiltration_iterate {X M : ℕ → Ω → E}
    (hX : ∀ n, StronglyMeasurable (X n)) (hM : ∀ n, StronglyMeasurable (M n)) (n : ℕ) :
    StronglyMeasurable[historyFiltration X M hX hM n] (X n) :=
  continuous_fst.comp_stronglyMeasurable
    (Filtration.stronglyAdapted_natural (stronglyMeasurable_historyProcess hX hM) n)

/-- **The noise is adapted to the history filtration. For strongly measurable random vectors
$X_n$ and $M_n$ in a normed group $E$ with its Borel σ-algebra and a countable base, and a time
$n$: $M_{n+1}$ is strongly measurable for $\mathcal F_{n+1}$.**

Source: derived here. -/
theorem stronglyMeasurable_historyFiltration_noise {X M : ℕ → Ω → E}
    (hX : ∀ n, StronglyMeasurable (X n)) (hM : ∀ n, StronglyMeasurable (M n)) (n : ℕ) :
    StronglyMeasurable[historyFiltration X M hX hM (n + 1)] (M (n + 1)) :=
  continuous_snd.comp_stronglyMeasurable
    (Filtration.stronglyAdapted_natural (stronglyMeasurable_historyProcess hX hM) (n + 1))

end History

section Conditions

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m0 : MeasurableSpace Ω}

/-- **Noise condition (A2). For a complete real normed space $E$, a filtration $\mathcal F$ and
a measure $\mu$ on $\Omega$, random vectors $X_n$ and $M_n$ in $E$ and a real $C_0$:
$C_0 \ge 0$; each $X_n$ is $\mathcal F_n$-measurable; each $M_{n+1}$ is
$\mathcal F_{n+1}$-measurable and integrable; and almost surely
$\mathbb E[M_{n+1} \mid \mathcal F_n] = 0$ and
$\mathbb E[\|M_{n+1}\|^2 \mid \mathcal F_n] \le C_0(1 + \|X_n\|^2)$, the second expectation in
$[0, \infty]$.**

Source: V. S. Borkar and S. P. Meyn, *The O.D.E. method for convergence of stochastic
approximation and reinforcement learning*, SIAM Journal on Control and Optimization 38 (2000),
447–469, §2, (A2), in substance, there with the history filtration; introduced here as
notation. -/
structure Noise [CompleteSpace E] (ℱ : Filtration ℕ m0) (μ : Measure Ω) (X M : ℕ → Ω → E)
    (C₀ : ℝ) : Prop where
  nonneg : 0 ≤ C₀
  adapted : ∀ n, StronglyMeasurable[ℱ n] (X n)
  measurable_noise : ∀ n, StronglyMeasurable[ℱ (n + 1)] (M (n + 1))
  integrable : ∀ n, Integrable (M (n + 1)) μ
  condExp_eq_zero : ∀ n, μ[M (n + 1) | ℱ n] =ᵐ[μ] 0
  condLExp_le : ∀ n, μ⁻[fun ω ↦ ‖M (n + 1) ω‖ₑ ^ 2 | ℱ n] ≤ᵐ[μ]
    fun ω ↦ ENNReal.ofReal (C₀ * (1 + ‖X n ω‖ ^ 2))

/-- **Tapering steps (TS). For real steps $a_n$: $0 < a_n \le 1$ for every $n$, the partial
sums of $a_n$ tend to infinity, and the squares $a_n^2$ are summable.**

Source: V. S. Borkar and S. P. Meyn, *The O.D.E. method for convergence of stochastic
approximation and reinforcement learning*, SIAM Journal on Control and Optimization 38 (2000),
447–469, §2, (TS), in substance; introduced here as notation. -/
structure TaperingSteps (a : ℕ → ℝ) : Prop where
  pos : ∀ n, 0 < a n
  le_one : ∀ n, a n ≤ 1
  tendsto_sum : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, a i) atTop atTop
  summable_sq : Summable fun n ↦ a n ^ 2

/-- **Bounded steps (BS). For real steps $a_n$: there are constants
$0 < \alpha_- < \alpha_+ < 1$ with $\alpha_- \le a_n \le \alpha_+$ for every $n$.**

Source: V. S. Borkar and S. P. Meyn, *The O.D.E. method for convergence of stochastic
approximation and reinforcement learning*, SIAM Journal on Control and Optimization 38 (2000),
447–469, §2, (BS), in substance; introduced here as notation. -/
def BoundedSteps (a : ℕ → ℝ) : Prop :=
  ∃ α₁ α₂ : ℝ, 0 < α₁ ∧ α₁ < α₂ ∧ α₂ < 1 ∧ ∀ n, α₁ ≤ a n ∧ a n ≤ α₂

/-- **The Borkar–Meyn recursion. For a real normed space $E$, random vectors $X_n$ and
$M_n$ in $E$, a map $h : E \to E$ and real steps $a_n$: on every sample,
$X_{n+1} = X_n + a_n(h(X_n) + M_{n+1})$ for every $n$.**

Source: V. S. Borkar and S. P. Meyn, *The O.D.E. method for convergence of stochastic
approximation and reinforcement learning*, SIAM Journal on Control and Optimization 38 (2000),
447–469, equation (1.1), in substance; introduced here as notation. -/
def IsRecursion (X M : ℕ → Ω → E) (h : E → E) (a : ℕ → ℝ) : Prop :=
  ∀ n ω, X (n + 1) ω = X n ω + a n • (h (X n ω) + M (n + 1) ω)

/-- **Zero noise. For a complete real normed space $E$, a filtration $\mathcal F$, a measure
$\mu$, random vectors $X_n$ in $E$ adapted to $\mathcal F$ and a real $C_0 \ge 0$: the noise
$M_n = 0$ satisfies the noise condition (A2) with constant $C_0$.**

Source: derived here. -/
theorem noise_zero [CompleteSpace E] {ℱ : Filtration ℕ m0} {μ : Measure Ω} {X : ℕ → Ω → E}
    (hX : ∀ n, StronglyMeasurable[ℱ n] (X n)) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    Noise ℱ μ X (fun _ _ ↦ 0) C₀ := by
  have h0 : (fun _ : Ω ↦ ‖(0 : E)‖ₑ ^ 2) = 0 := by
    funext
    simp
  refine ⟨hC₀, hX, fun n ↦ stronglyMeasurable_const, fun n ↦ integrable_zero _ _ _,
    fun n ↦ ae_of_all _ fun ω ↦ by simp, fun n ↦ ae_of_all _ fun ω ↦ ?_⟩
  rw [h0, condLExp_zero]
  exact zero_le

/-- **(A2) for the history filtration. For a complete real normed space $E$ with its Borel
σ-algebra and a countable base, a measure $\mu$ on $\Omega$, strongly measurable random vectors
$X_n$ and $M_n$ in $E$ and a real $C_0$: the noise condition for the history filtration
$\mathcal F_n = \sigma(X_0, \dots, X_n, M_1, \dots, M_n)$ holds if and only if $C_0 \ge 0$ and,
for every $n$, $M_{n+1}$ is integrable, $\mathbb E[M_{n+1} \mid \mathcal F_n] = 0$ and
$\mathbb E[\|M_{n+1}\|^2 \mid \mathcal F_n] \le C_0(1 + \|X_n\|^2)$ almost surely.**

Source: derived here. -/
theorem noise_historyFiltration_iff [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ : Measure Ω} {X M : ℕ → Ω → E}
    (hX : ∀ n, StronglyMeasurable (X n)) (hM : ∀ n, StronglyMeasurable (M n)) {C₀ : ℝ} :
    Noise (historyFiltration X M hX hM) μ X M C₀ ↔ 0 ≤ C₀ ∧ ∀ n, Integrable (M (n + 1)) μ ∧
      μ[M (n + 1) | historyFiltration X M hX hM n] =ᵐ[μ] 0 ∧
      μ⁻[fun ω ↦ ‖M (n + 1) ω‖ₑ ^ 2 | historyFiltration X M hX hM n] ≤ᵐ[μ]
        fun ω ↦ ENNReal.ofReal (C₀ * (1 + ‖X n ω‖ ^ 2)) := by
  constructor
  · intro h
    exact ⟨h.nonneg, fun n ↦ ⟨h.integrable n, h.condExp_eq_zero n, h.condLExp_le n⟩⟩
  · rintro ⟨h0, h⟩
    exact ⟨h0, stronglyMeasurable_historyFiltration_iterate hX hM,
      stronglyMeasurable_historyFiltration_noise hX hM, fun n ↦ (h n).1, fun n ↦ (h n).2.1,
      fun n ↦ (h n).2.2⟩

end Conditions

end Cslib.MachineLearning.StochasticApproximation.BorkarMeyn
