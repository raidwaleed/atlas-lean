/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Kernel.Composition.CompNotation
public import Mathlib.Topology.Algebra.Support
public import MathlibExt.Analysis.PDE.SemilinearFlow.Interface
public import MathlibExt.Probability.ItoIntegral

@[expose] public section

namespace WantedExt.Biology.StochasticCellLineageWanted

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ProbabilityTheory

/-- **Two-stage lineage drift.** At levels $(x,y)$, put $r=a/(1+ky)$. The drift is
$((2r-1)px,2(1-r)px-\mu y)$, with $r=0$ at a zero denominator by convention. -/
noncomputable def lineageDrift (a p k μ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let r := a / (1 + k * z.2)
  ((2 * r - 1) * p * z.1, 2 * (1 - r) * p * z.1 - μ * z.2)

/-- **Solution of the stochastic lineage equations.** For the given measure, filtration and
drivers, the process is progressive and almost surely has a continuous path starting at `x`
that avoids the pole $1+kX_2=0$. At each time the two noise integrands are Itô-approximable
and, almost surely, the process equals `x` plus the integrated drift and the two Itô integrals
with integrands $\alpha_i X_i$ against $W_i$. -/
def IsLineageSolution {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (W₁ W₂ : ℝ≥0 → Ω → ℝ) (a p k μ α₁ α₂ : ℝ)
    (x : ℝ × ℝ) (X : ℝ≥0 → Ω → ℝ × ℝ) : Prop :=
  let H₁ := fun t ω ↦ α₁ * (X t ω).1
  let H₂ := fun t ω ↦ α₂ * (X t ω).2
  IsProgressive F X ∧
    (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) ∧ X 0 ω = x ∧ ∀ t, 1 + k * (X t ω).2 ≠ 0) ∧
    ∀ t, IsItoApproximable P F H₁ t ∧ IsItoApproximable P F H₂ t ∧
      ∀ᵐ ω ∂P, X t ω = x + (∫ s in (0 : ℝ)..t, lineageDrift a p k μ (X s.toNNReal ω)) +
        (itoIntegral P F W₁ H₁ t ω, itoIntegral P F W₂ H₂ t ω)

/-- **Lineage operator on test functions.** At $z=(x,y)$, apply the first Fréchet derivative
of $\varphi$ to the drift, then add half the sum of the two diagonal second derivatives
weighted respectively by $(\alpha_1x)^2$ and $(\alpha_2y)^2$. Each Fréchet derivative is
taken to be zero where the corresponding derivative does not exist. -/
noncomputable def lineageTestOperator (a p k μ α₁ α₂ : ℝ) (φ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  let d₂ := fderiv ℝ (fderiv ℝ φ) z
  fderiv ℝ φ z (lineageDrift a p k μ z) +
    ((α₁ * z.1) ^ 2 * d₂ (1, 0) (1, 0) + (α₂ * z.2) ^ 2 * d₂ (0, 1) (0, 1)) / 2

/-- **Stability and extinction in a two-stage cell lineage.** Let $0 \le a \le 1$ and
$p,k,\mu,\alpha_1,\alpha_2 > 0$. On a filtered probability space let $W_1,W_2$ be
independent adapted Brownian motions with joint increments independent of the past.
For stem and mature cell levels $(x,y)$ put $r=a/(1+ky)$. Consider the Itô equations
$dx=(2r-1)px\,dt+\alpha_1 x\,dW_1$ and $dy=(2(1-r)px-\mu y)\,dt+\alpha_2 y\,dW_2$.
From every point of $D=(0,\infty)^2$ there is a solution, unique up to indistinguishability,
and it stays in $D$ almost surely. Solutions are progressive, almost surely continuous,
avoid the pole $1+ky=0$, and use the $L^2$ Itô integral on each finite time interval.

The transition laws induce a strongly continuous Markov semigroup $T$ on $L^1(D)$ for
Lebesgue measure. Starting from any probability density $u$ (nonnegative with integral one),
the law at time $t$ has density $T(t)u$. It satisfies the weak Fokker–Planck equation:
for each compactly supported $C^2$ test function $\varphi$ in $D$, the change in its mean
is the time integral of the mean of
$b\cdot\nabla\varphi+((\alpha_1 x)^2\partial_{xx}\varphi+(\alpha_2 y)^2\partial_{yy}\varphi)/2$,
where $b$ is the drift in the two equations.

If $(2a-1)p-\alpha_1^2/2>0$, there is a unique stationary probability density $u_*$ and
$\|T(t)u-u_*\|_1$ tends to zero for every probability density $u$. If $(2a-1)p-\alpha_1^2/2<0$,
both cell levels tend to zero almost surely. Neither limit is asserted at equality.

Source: [P. R. Paździorek, *Mathematical model of stem cell differentiation and tissue
regeneration with stochastic noise* (assumption (4), equations (7)–(8), Proposition 1,
the following remark and Appendix, Theorems 11–12) (not read; unverified)][pazdziorek2014stem]. -/
theorem_wanted cellLineage_stability {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hW₁ : IsBrownianReal W₁ P) (hW₂ : IsBrownianReal W₂ P)
    (hInd : IndepFun (fun ω t ↦ W₁ t ω) (fun ω t ↦ W₂ t ω) P)
    (hF₁ : Adapted F W₁) (hF₂ : Adapted F W₂)
    (hPast : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω ↦ (W₁ t ω - W₁ s ω, W₂ t ω - W₂ s ω)) inferInstance) (F s) P)
    {a p k μ α₁ α₂ : ℝ} (ha : a ∈ Set.Icc 0 1) (hp : 0 < p) (hk : 0 < k)
    (hμ : 0 < μ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    let D : Set (ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.Ioi 0
    let ν := (volume : Measure (ℝ × ℝ)).comap (Subtype.val : D → ℝ × ℝ)
    let law := fun u : Lp ℝ 1 ν ↦ ν.withDensity (fun z ↦ ENNReal.ofReal (u z))
    let densities := {u : Lp ℝ 1 ν | 0 ≤ u ∧ IsProbabilityMeasure (law u)}
    let solves := IsLineageSolution P F W₁ W₂ a p k μ α₁ α₂
    let rate := (2 * a - 1) * p - α₁ ^ 2 / 2
    ∃ (K : ℝ≥0 → Kernel D D) (T : ℝ≥0 → Lp ℝ 1 ν →L[ℝ] Lp ℝ 1 ν),
      (∀ t, IsMarkovKernel (K t)) ∧
      (∀ x : D, ∃ X, solves x X ∧
        (∀ Y, solves x Y → ∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω) ∧
        (∀ᵐ ω ∂P, ∀ t, X t ω ∈ D) ∧
        (∀ t, HasLaw (X t) ((K t x).map Subtype.val) P) ∧
        (rate < 0 → ∀ᵐ ω ∂P, Tendsto (fun t ↦ X t ω) atTop (𝓝 0))) ∧
      MathlibExt.Analysis.PDE.SemilinearFlow.IsC0Semigroup T ∧
      (∀ u ∈ densities, ∀ t, T t u ∈ densities ∧ law (T t u) = K t ∘ₘ law u ∧
        ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ D →
          (∫ z, φ z.val ∂law (T t u)) - (∫ z, φ z.val ∂law u) =
            ∫ s in (0 : ℝ)..t, ∫ z, lineageTestOperator a p k μ α₁ α₂ φ z.val
              ∂law (T s.toNNReal u)) ∧
      (0 < rate → ∃ v ∈ densities, (∀ t, T t v = v) ∧
        (∀ w ∈ densities, (∀ t, T t w = w) → w = v) ∧
        ∀ u ∈ densities, Tendsto (fun t ↦ ‖T t u - v‖) atTop (𝓝 0))

end WantedExt.Biology.StochasticCellLineageWanted
