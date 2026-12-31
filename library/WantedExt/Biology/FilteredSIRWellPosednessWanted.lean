/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib

@[expose] public section

namespace WantedExt.Biology.FilteredSIRWellPosednessWanted

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

local notation "FilterLaw" => ProbabilityMeasure (Set.Icc (0 : ℝ) 1)
local notation "SIRState" => ((ℝ≥0 × ℝ≥0) × FilterLaw)

/-- **Well-posedness of the filtered SIR model.** Let $\alpha$ be a Markov–Feller
signal on $[0,1]$ whose transition laws converge in total variation from every
point to its unique invariant law. On a probability space, observe
$y(t)=\int_0^t g(\alpha(r))\,dr+W(t)$, with $g$ continuous. The three standard
Brownian motions $B_1,B_2,W$ are mutually independent and independent of the
signal. Condition on the observation history through $t$ and on $\alpha(0)$.

Suppose $a_1,b_1,b_2>0$, $\sigma_1,\sigma_2\ne0$, and the nonnegative
transmission functions $f,h$ are jointly Lipschitz, vanish at zero susceptible
density, and are nondecreasing in susceptible density at zero infected density.
There is a version $\Pi$ of the conditional law of the signal such that, for
each deterministic $(s_0,i_0)\in[0,\infty)^2$, the filtered Itô equations have
a continuous, nonnegative, pathwise unique solution on the given probability
space, adapted to the observations, the initial signal, and $B_1,B_2$.
For a drift $b$ and noise coefficient $\sigma X$, the equation is written as
$X(t)=E(t)(X(0)+\int_0^t b(r)/E(r)\,dr)$, where
$E(t)=\exp(\sigma B(t)-\sigma^2t/2)$.

The triple $(S,I,\Pi)$ is strong Markov in its natural filtration with a common
Feller transition semigroup, using the weak topology on probability laws. If
$i_0>0$, then almost surely both densities are positive at every $t>0$, even
when $s_0=0$.

Source: Nguyen Du, Alexandru Hening, Nhu Nguyen and George Yin, “Hybrid
stochastic epidemic SIR models with hidden states”, Nonlinear Analysis: Hybrid
Systems 49 (2023), 101368, §2 (Assumptions 2.1–2.2), §3 (Propositions 3.1–3.2)
and §4 (Theorems 4.1–4.2). -/
theorem_wanted filteredSIR_wellPosed
    (K : ℝ≥0 → Kernel (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)) (μstar : FilterLaw)
    (g : Set.Icc (0 : ℝ) 1 → ℝ) (_hg : Continuous g)
    (a₁ b₁ b₂ σ₁ σ₂ : ℝ)
    (_hrates : 0 < a₁ ∧ 0 < b₁ ∧ 0 < b₂)
    (_hnoise : σ₁ ≠ 0 ∧ σ₂ ≠ 0)
    (f h : Set.Icc (0 : ℝ) 1 × ℝ≥0 × ℝ≥0 → ℝ≥0)
    (_hlip : ∃ L : ℝ≥0, LipschitzWith L f ∧ LipschitzWith L h)
    (_hzero : ∀ (x : Set.Icc (0 : ℝ) 1) (i : ℝ≥0),
      f (x, 0, i) = 0 ∧ h (x, 0, i) = 0)
    (_hmono : ∀ x : Set.Icc (0 : ℝ) 1,
      Monotone (fun s : ℝ≥0 => f (x, s, 0)) ∧
      Monotone (fun s : ℝ≥0 => h (x, s, 0))) :
    letI : MeasurableSpace FilterLaw := borel FilterLaw
    let feller {E : Type} [_m : MeasurableSpace E] [_top : TopologicalSpace E]
        (L : ℝ≥0 → Kernel E E) : Prop :=
      (∀ t, IsMarkovKernel (L t)) ∧
      (∀ x, L 0 x = Measure.dirac x) ∧
      (∀ t u x (D : Set E), MeasurableSet D →
        L (t + u) x D = ∫⁻ v, L u v D ∂(L t x)) ∧
      (∀ t (φ : BoundedContinuousFunction E ℝ),
        Continuous (fun x => ∫ v, φ v ∂(L t x))) ∧
      (∀ x (φ : BoundedContinuousFunction E ℝ),
        Tendsto (fun t : ℝ≥0 => ∫ v, φ v ∂(L t x)) (𝓝 0) (𝓝 (φ x)))
    let stationary (ν : FilterLaw) : Prop :=
      ∀ t (D : Set (Set.Icc (0 : ℝ) 1)), MeasurableSet D →
        (ν : Measure (Set.Icc (0 : ℝ) 1)) D =
          ∫⁻ x, K t x D ∂(ν : Measure (Set.Icc (0 : ℝ) 1))
    let mixes : Prop :=
      ∀ x : Set.Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ t : ℝ≥0 in atTop, ∀ D : Set (Set.Icc (0 : ℝ) 1), MeasurableSet D →
          |(K t x D).toReal - ((μstar : Measure (Set.Icc (0 : ℝ) 1)) D).toReal| < ε
    let drift (ν : FilterLaw) (z : ℝ≥0 × ℝ≥0) : ℝ × ℝ :=
      let c : ℝ :=
        (∫ x : Set.Icc (0 : ℝ) 1, (f (x, z.1, z.2) : ℝ) ∂(ν : Measure (Set.Icc (0 : ℝ) 1))) +
        (∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) * (h (x, z.1, z.2) : ℝ)
          ∂(ν : Measure (Set.Icc (0 : ℝ) 1)))
      (a₁ - b₁ * (z.1 : ℝ) - (z.2 : ℝ) * c,
       -b₂ * (z.2 : ℝ) + (z.2 : ℝ) * c)
    feller K → stationary μstar → (∀ ν, stationary ν → ν = μstar) → mixes →
    ∃ Q : ℝ≥0 → Kernel SIRState SIRState, feller Q ∧
      ∀ (Ω : Type*) [_mΩ : MeasurableSpace Ω] (P : Measure Ω)
        [_hP : IsProbabilityMeasure P]
        (α : ℝ≥0 → Ω → Set.Icc (0 : ℝ) 1) (B : ℝ≥0 → Ω → Fin 3 → ℝ)
        (_hαm : Measurable (Function.uncurry α))
        (_hBm : Measurable (Function.uncurry B))
        (_hind : IndepFun (fun ω t => α t ω) (fun ω t => B t ω) P),
        let past {V : Type} [m : MeasurableSpace V]
            (U : ℝ≥0 → Ω → V) (t : ℝ≥0) : Set (Set Ω) :=
          {A : Set Ω | MeasurableSet[(⨆ (r : ℝ≥0) (_ : r ≤ t),
            MeasurableSpace.comap (U r) m)] A}
        let signalMarkov : Prop :=
          ∀ t u (A : Set Ω), A ∈ past α t →
            ∀ D : Set (Set.Icc (0 : ℝ) 1), MeasurableSet D →
              P (A ∩ {ω | α (t + u) ω ∈ D}) =
                ∫⁻ ω in A, K u (α t ω) D ∂P
        let brownian : Prop :=
          (∀ᵐ ω ∂P, B 0 ω = 0 ∧ Continuous (fun t => B t ω)) ∧
          ∀ t u (A : Set Ω), A ∈ past B t →
            ∀ D : Set (Fin 3 → ℝ), MeasurableSet D →
              P (A ∩ {ω | B (t + u) ω - B t ω ∈ D}) =
                P A * (Measure.pi (fun _ : Fin 3 => gaussianReal 0 u)) D
        let y (t : ℝ≥0) (ω : Ω) : ℝ :=
          (∫ r in (0 : ℝ)..(t : ℝ), g (α r.toNNReal ω)) + B t ω 2
        let Fy (t : ℝ≥0) : Set (Set Ω) :=
          {A : Set Ω | MeasurableSet[MeasurableSpace.generateFrom (past y t) ⊔
            MeasurableSpace.comap (α 0) inferInstance] A}
        let drivers (t : ℝ≥0) : Set (Set Ω) :=
          {A : Set Ω | MeasurableSet[MeasurableSpace.generateFrom (Fy t) ⊔
            MeasurableSpace.generateFrom
              (past (fun r ω => (B r ω 0, B r ω 1)) t)] A}
        let isFilter (ρ : ℝ≥0 → Ω → FilterLaw) : Prop :=
          Measurable (Function.uncurry ρ) ∧
          (∀ t, Measurable[MeasurableSpace.generateFrom (Fy t), borel FilterLaw] (ρ t)) ∧
          ∀ t (A : Set Ω), A ∈ Fy t →
            ∀ D : Set (Set.Icc (0 : ℝ) 1), MeasurableSet D →
              P (A ∩ {ω | α t ω ∈ D}) =
                ∫⁻ ω in A, (ρ t ω : Measure (Set.Icc (0 : ℝ) 1)) D ∂P
        let factor (j : Fin 3) (σ : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
          Real.exp (σ * B t ω j - σ ^ 2 * (t : ℝ) / 2)
        signalMarkov → brownian →
        ∃ π : ℝ≥0 → Ω → FilterLaw, isFilter π ∧ ∀ s₀ i₀ : ℝ≥0,
          let solves (ρ : ℝ≥0 → Ω → FilterLaw)
              (X : ℝ≥0 → Ω → ℝ≥0 × ℝ≥0) : Prop :=
            Measurable (Function.uncurry X) ∧
            (∀ t, Measurable[MeasurableSpace.generateFrom (drivers t), inferInstance] (X t)) ∧
            ∀ᵐ ω ∂P, Continuous (fun t => X t ω) ∧ ∀ t : ℝ≥0,
              ((X t ω).1 : ℝ) = factor 0 σ₁ t ω * ((s₀ : ℝ) +
                ∫ r in (0 : ℝ)..(t : ℝ),
                  (drift (ρ r.toNNReal ω) (X r.toNNReal ω)).1 /
                    factor 0 σ₁ r.toNNReal ω) ∧
              ((X t ω).2 : ℝ) = factor 1 σ₂ t ω * ((i₀ : ℝ) +
                ∫ r in (0 : ℝ)..(t : ℝ),
                  (drift (ρ r.toNNReal ω) (X r.toNNReal ω)).2 /
                    factor 1 σ₂ r.toNNReal ω)
          ∃ X : ℝ≥0 → Ω → ℝ≥0 × ℝ≥0, solves π X ∧
            (∀ ρ X', isFilter ρ → solves ρ X' →
              ∀ᵐ ω ∂P, ∀ t, X' t ω = X t ω) ∧
            (0 < i₀ → ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t →
              0 < (X t ω).1 ∧ 0 < (X t ω).2) ∧
            let Z (t : ℝ≥0) (ω : Ω) : SIRState := (X t ω, π t ω)
            ∀ τ : Ω → ℝ≥0,
              (∀ t, {ω | τ ω ≤ t} ∈ past Z t) →
              ∀ (u : ℝ≥0) (A : Set Ω),
                (∀ t, A ∩ {ω | τ ω ≤ t} ∈ past Z t) →
                ∀ D : Set SIRState, MeasurableSet D →
                  P (A ∩ {ω | Z (τ ω + u) ω ∈ D}) =
                    ∫⁻ ω in A, Q u (Z (τ ω) ω) D ∂P

end WantedExt.Biology.FilteredSIRWellPosednessWanted
