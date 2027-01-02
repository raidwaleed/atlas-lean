/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Composition.Prod
public import MathlibExt.Analysis.Numerical.StormerVerlet

/-!
# Hamiltonian Monte Carlo and the leapfrog transition kernel

Hamiltonian Monte Carlo lifts a target density $\pi(q) \propto e^{-U(q)}$ on $\mathbb{R}^d$ to
phase space with Gaussian momentum, integrates Hamilton's equations for the separable
Hamiltonian $H(q, p) = U(q) + \frac{1}{2} p^\top M^{-1} p$ by leapfrog steps, and optionally
applies a Metropolis accept-reject correction. The leapfrog step is the momentum Störmer–Verlet step
`MathlibExt.Analysis.Numerical.stormerVerletMomentum`, applied to the gradient of $U$. Phase
space $\mathbb{R}^d \times \mathbb{R}^d$ is encoded as `(ι → ℝ) × (ι → ℝ)` for a finite index
type `ι` with $d$ elements, and $\nabla U$ is taken in coordinates: $(\nabla U(q))_i = DU(q)\, e_i$.

## Main definitions

* `MathlibExt.Probability.HamiltonianMonteCarlo.separableHamiltonian`: the separable Hamiltonian.
* `MathlibExt.Probability.HamiltonianMonteCarlo.targetDensity`: the normalized target density.
* `MathlibExt.Probability.HamiltonianMonteCarlo.gibbsMeasure`: the canonical Gibbs measure.
* `MathlibExt.Probability.HamiltonianMonteCarlo.momentumFlip`: the momentum-flip involution.
* `MathlibExt.Probability.HamiltonianMonteCarlo.acceptanceProbability`: the Metropolis acceptance
  probability.
* `MathlibExt.Probability.HamiltonianMonteCarlo.metropolisAdjustedHMC`: one transition of
  Metropolis-adjusted HMC.
* `MathlibExt.Probability.HamiltonianMonteCarlo.unadjustedHMC`: one transition of unadjusted
  HMC.
* `MathlibExt.Probability.HamiltonianMonteCarlo.HamiltonianFlow`: an exact Hamiltonian flow.
* `MathlibExt.Probability.HamiltonianMonteCarlo.idealHMC`: one transition of ideal HMC.

## References

* [R. M. Neal, *MCMC using Hamiltonian dynamics* (Chapter 5, §5.2–§5.3)][neal2011mcmc]
  (not read; unverified)
* [N. Bou-Rabee and J. M. Sanz-Serna, *Geometric integrators and the Hamiltonian Monte Carlo
  method* (§2.1–§2.3)][bourabee2018geometric] (not read; unverified)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix MathlibExt.Analysis.Numerical

namespace MathlibExt.Probability.HamiltonianMonteCarlo

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Separable Hamiltonian.** For a potential $U : \mathbb{R}^d \to \mathbb{R}$ and a
symmetric positive-definite mass matrix $M \in \mathbb{R}^{d \times d}$, the separable
Hamiltonian on phase space $(q, p) \in \mathbb{R}^d \times \mathbb{R}^d$ is

$$
H(q, p) = U(q) + \frac{1}{2} p^\top M^{-1} p.
$$

The hypothesis that $M$ is symmetric positive-definite is the page's assumption; the formula
does not use it. Allowing any potential is introduced here; a $C^1$ potential with a finite
normalizing constant is the intended one.

Source: as defined on the repository page
`graph/roadmap/Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/`
`wasserstein-curvature-and-mcmc-couplings/hamiltonian-monte-carlo-and-leapfrog-kernel.md`, which
credits [R. M. Neal, *MCMC using Hamiltonian dynamics* (Chapter 5, §5.2–§5.3)][neal2011mcmc]
(not read; unverified) and [N. Bou-Rabee and J. M. Sanz-Serna, *Geometric integrators and the
Hamiltonian Monte Carlo method* (§2.1–§2.3)][bourabee2018geometric] (not read; unverified). -/
@[nolint unusedArguments]
noncomputable def separableHamiltonian (U : (ι → ℝ) → ℝ) (M : Matrix ι ι ℝ) (_hM : M.PosDef)
    (z : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  U z.1 + 1 / 2 * (z.2 ⬝ᵥ (M⁻¹ *ᵥ z.2))

/-- **Target density.** For a potential $U : \mathbb{R}^d \to \mathbb{R}$ with finite
normalizing constant $Z = \int_{\mathbb{R}^d} e^{-U(q)} \, dq \in (0, \infty)$, the target
density is

$$
\pi(q) = Z^{-1} e^{-U(q)}.
$$

Allowing any potential is introduced here; a $C^1$ potential with $Z \in (0, \infty)$ is the
intended one.

Source: as defined on the repository page
`graph/roadmap/Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/`
`wasserstein-curvature-and-mcmc-couplings/hamiltonian-monte-carlo-and-leapfrog-kernel.md`, which
credits [R. M. Neal, *MCMC using Hamiltonian dynamics* (Chapter 5, §5.2–§5.3)][neal2011mcmc]
(not read; unverified) and [N. Bou-Rabee and J. M. Sanz-Serna, *Geometric integrators and the
Hamiltonian Monte Carlo method* (§2.1–§2.3)][bourabee2018geometric] (not read; unverified). -/
noncomputable def targetDensity (U : (ι → ℝ) → ℝ) (q : ι → ℝ) : ℝ :=
  (∫ x, Real.exp (-U x))⁻¹ * Real.exp (-U q)

/-- **Canonical Gibbs measure.** For a potential $U$ and a mass matrix $M$, the canonical Gibbs
measure on phase space is the probability measure

$$
\mu(dq, dp) \propto e^{-H(q, p)} \, dq \, dp,
$$

where $H(q, p) = U(q) + \frac{1}{2} p^\top M^{-1} p$ is the separable Hamiltonian: the
measure with density $e^{-H}$ with respect to Lebesgue measure, divided by its total mass.

The hypothesis that $M$ is symmetric positive-definite is the page's assumption; the formula
does not use it. Allowing any potential is introduced here; a $C^1$ potential with a finite
normalizing constant is the intended one.

Source: as defined on the repository page
`graph/roadmap/Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/`
`wasserstein-curvature-and-mcmc-couplings/hamiltonian-monte-carlo-and-leapfrog-kernel.md`, which
credits [R. M. Neal, *MCMC using Hamiltonian dynamics* (Chapter 5, §5.2–§5.3)][neal2011mcmc]
(not read; unverified) and [N. Bou-Rabee and J. M. Sanz-Serna, *Geometric integrators and the
Hamiltonian Monte Carlo method* (§2.1–§2.3)][bourabee2018geometric] (not read; unverified). -/
noncomputable def gibbsMeasure (U : (ι → ℝ) → ℝ) (M : Matrix ι ι ℝ) (_hM : M.PosDef) :
    Measure ((ι → ℝ) × (ι → ℝ)) :=
  let ν := volume.withDensity fun z ↦
    ENNReal.ofReal (Real.exp (-separableHamiltonian U M _hM z))
  (ν Set.univ)⁻¹ • ν

/-- **Momentum flip.** The momentum-flip involution on phase space is $F(q, p) = (q, -p)$.

Source: as defined on the repository page
`graph/roadmap/Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/`
`wasserstein-curvature-and-mcmc-couplings/hamiltonian-monte-carlo-and-leapfrog-kernel.md`, which
credits [R. M. Neal, *MCMC using Hamiltonian dynamics* (Chapter 5, §5.2–§5.3)][neal2011mcmc]
(not read; unverified) and [N. Bou-Rabee and J. M. Sanz-Serna, *Geometric integrators and the
Hamiltonian Monte Carlo method* (§2.1–§2.3)][bourabee2018geometric] (not read; unverified). -/
def momentumFlip (z : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) :=
  (z.1, -z.2)

/-- **Metropolis acceptance probability.** Fix a potential $U$, a mass matrix $M$, a step size
$h > 0$ and $L \ge 1$ leapfrog steps. Let $H(q, p) = U(q) + \frac{1}{2} p^\top M^{-1} p$, and
let the leapfrog step $\Phi_h : (q, p) \mapsto (q', p')$ be

$$
p_{1/2} = p - \frac{h}{2} \nabla U(q), \qquad q' = q + h M^{-1} p_{1/2}, \qquad
p' = p_{1/2} - \frac{h}{2} \nabla U(q'),
$$

with $\nabla U$ taken in coordinates. For $(q^*, p^*) = \Phi_h^L(q, p)$, the acceptance
probability of Metropolis-adjusted HMC is

$$
\alpha(q, p) = \min\bigl(1, \exp(H(q, p) - H(q^*, p^*))\bigr).
$$

The hypotheses that $M$ is symmetric positive-definite, $h > 0$ and $L \ge 1$ are the page's
assumptions; the formula does not use them. Allowing any potential is introduced here; a $C^1$
potential with a finite normalizing constant is the intended one.

Source: as defined on the repository page
`graph/roadmap/Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/`
`wasserstein-curvature-and-mcmc-couplings/hamiltonian-monte-carlo-and-leapfrog-kernel.md`, which
credits [R. M. Neal, *MCMC using Hamiltonian dynamics* (Chapter 5, §5.2–§5.3)][neal2011mcmc]
(not read; unverified) and [N. Bou-Rabee and J. M. Sanz-Serna, *Geometric integrators and the
Hamiltonian Monte Carlo method* (§2.1–§2.3)][bourabee2018geometric] (not read; unverified). -/
@[nolint unusedArguments]
noncomputable def acceptanceProbability (U : (ι → ℝ) → ℝ) (M : Matrix ι ι ℝ) (_hM : M.PosDef)
    (h : ℝ) (_hh : 0 < h) (L : ℕ) (_hL : 1 ≤ L) (q p : ι → ℝ) : ℝ :=
  min 1 (Real.exp (separableHamiltonian U M _hM (q, p) - separableHamiltonian U M _hM
    ((stormerVerletMomentum M (fun q i ↦ fderiv ℝ U q (Pi.single i 1)) h)^[L] (q, p))))

/-- **Metropolis-adjusted HMC.** Fix a potential $U$, a mass matrix $M$, a step size $h > 0$
and $L \ge 1$ leapfrog steps. Let $H(q, p) = U(q) + \frac{1}{2} p^\top M^{-1} p$, and let the
leapfrog step $\Phi_h : (q, p) \mapsto (q', p')$ be

$$
p_{1/2} = p - \frac{h}{2} \nabla U(q), \qquad q' = q + h M^{-1} p_{1/2}, \qquad
p' = p_{1/2} - \frac{h}{2} \nabla U(q'),
$$

with $\nabla U$ taken in coordinates. One transition of Metropolis-adjusted HMC from $q$ draws
$p \sim \mathcal{N}(0, M)$, sets $(q^*, p^*) = \Phi_h^L(q, p)$, proposes
$(q^*, -p^*) = (F \circ \Phi_h^L)(q, p)$, where $F(q, p) = (q, -p)$, and accepts $q^*$ with
probability

$$
\alpha(q, p) = \min\bigl(1, \exp(H(q, p) - H(q^*, p^*))\bigr),
$$

remaining at $q$ upon rejection. Here the acceptance is decided by an independent uniform draw
$u \in [0, 1]$: the chain moves to $q^*$ when $u \le \alpha(q, p)$.

The hypotheses that $M$ is symmetric positive-definite, $h > 0$ and $L \ge 1$ are the page's
assumptions; the formula does not use them. Allowing any potential is introduced here; a $C^1$
potential with a finite normalizing constant is the intended one.

Source: as defined on the repository page
`graph/roadmap/Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/`
`wasserstein-curvature-and-mcmc-couplings/hamiltonian-monte-carlo-and-leapfrog-kernel.md`, which
credits [R. M. Neal, *MCMC using Hamiltonian dynamics* (Chapter 5, §5.2–§5.3)][neal2011mcmc]
(not read; unverified) and [N. Bou-Rabee and J. M. Sanz-Serna, *Geometric integrators and the
Hamiltonian Monte Carlo method* (§2.1–§2.3)][bourabee2018geometric] (not read; unverified). -/
noncomputable def metropolisAdjustedHMC (U : (ι → ℝ) → ℝ) (M : Matrix ι ι ℝ) (_hM : M.PosDef)
    (h : ℝ) (_hh : 0 < h) (L : ℕ) (_hL : 1 ≤ L) : Kernel (ι → ℝ) (ι → ℝ) :=
  (Kernel.id ×ₖ Kernel.const (ι → ℝ)
      (((multivariateGaussian 0 M).map WithLp.ofLp).prod
        (volume.restrict (Set.Icc (0 : ℝ) 1)))).map fun x ↦
    let z := (stormerVerletMomentum M (fun q i ↦ fderiv ℝ U q (Pi.single i 1)) h)^[L] (x.1, x.2.1)
    if x.2.2 ≤ acceptanceProbability U M _hM h _hh L _hL x.1 x.2.1 then (momentumFlip z).1
    else x.1

/-- **Unadjusted HMC.** Fix a potential $U$, a mass matrix $M$, a step size $h > 0$ and
$L \ge 1$ leapfrog steps, and let the leapfrog step $\Phi_h : (q, p) \mapsto (q', p')$ for the
Hamiltonian $H(q, p) = U(q) + \frac{1}{2} p^\top M^{-1} p$ be

$$
p_{1/2} = p - \frac{h}{2} \nabla U(q), \qquad q' = q + h M^{-1} p_{1/2}, \qquad
p' = p_{1/2} - \frac{h}{2} \nabla U(q'),
$$

with $\nabla U$ taken in coordinates. One transition of unadjusted HMC from $q$ draws
$p \sim \mathcal{N}(0, M)$, sets $(q^*, p^*) = \Phi_h^L(q, p)$ and accepts $q^*$ unconditionally.

The hypotheses that $M$ is symmetric positive-definite, $h > 0$ and $L \ge 1$ are the page's
assumptions; the formula does not use them. Allowing any potential is introduced here; a $C^1$
potential with a finite normalizing constant is the intended one.

Source: as defined on the repository page
`graph/roadmap/Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/`
`wasserstein-curvature-and-mcmc-couplings/hamiltonian-monte-carlo-and-leapfrog-kernel.md`, which
credits [R. M. Neal, *MCMC using Hamiltonian dynamics* (Chapter 5, §5.2–§5.3)][neal2011mcmc]
(not read; unverified) and [N. Bou-Rabee and J. M. Sanz-Serna, *Geometric integrators and the
Hamiltonian Monte Carlo method* (§2.1–§2.3)][bourabee2018geometric] (not read; unverified). -/
@[nolint unusedArguments]
noncomputable def unadjustedHMC (U : (ι → ℝ) → ℝ) (M : Matrix ι ι ℝ) (_hM : M.PosDef) (h : ℝ)
    (_hh : 0 < h) (L : ℕ) (_hL : 1 ≤ L) : Kernel (ι → ℝ) (ι → ℝ) :=
  (Kernel.id ×ₖ Kernel.const (ι → ℝ) ((multivariateGaussian 0 M).map WithLp.ofLp)).map fun z ↦
    ((stormerVerletMomentum M (fun q i ↦ fderiv ℝ U q (Pi.single i 1)) h)^[L] z).1

/-- **Exact Hamiltonian flow.** For a potential $U$ and a mass matrix $M$, an exact Hamiltonian
flow is a family of maps $\varphi_t$ of phase space, $t \in \mathbb{R}$, with $\varphi_0$ the
identity, such that every trajectory $t \mapsto (q_t, p_t) = \varphi_t(q, p)$ solves Hamilton's
equations

$$
\dot q_t = M^{-1} p_t, \qquad \dot p_t = -\nabla U(q_t),
$$

and every map $\varphi_t$ is measurable.

The hypothesis that $M$ is symmetric positive-definite is the page's assumption; the definition
does not use it. Allowing any potential, and taking the exact flow as data with these
properties, is introduced here; a potential with a globally Lipschitz gradient, for which the
repository page notes that the flow exists globally for all times, is the intended one.

Source: as defined on the repository page
`graph/roadmap/Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/`
`wasserstein-curvature-and-mcmc-couplings/hamiltonian-monte-carlo-and-leapfrog-kernel.md`, which
credits [R. M. Neal, *MCMC using Hamiltonian dynamics* (Chapter 5, §5.2–§5.3)][neal2011mcmc]
(not read; unverified) and [N. Bou-Rabee and J. M. Sanz-Serna, *Geometric integrators and the
Hamiltonian Monte Carlo method* (§2.1–§2.3)][bourabee2018geometric] (not read; unverified). -/
structure HamiltonianFlow (U : (ι → ℝ) → ℝ) (M : Matrix ι ι ℝ) (_hM : M.PosDef) where
  /-- The flow map at time `t`. -/
  toFun : ℝ → (ι → ℝ) × (ι → ℝ) → (ι → ℝ) × (ι → ℝ)
  /-- The flow at time `0` is the identity. -/
  map_zero : ∀ z, toFun 0 z = z
  /-- Every trajectory solves Hamilton's equations. -/
  hasDerivAt : ∀ z t, HasDerivAt (fun s ↦ toFun s z)
    (M⁻¹ *ᵥ (toFun t z).2, -fun i ↦ fderiv ℝ U (toFun t z).1 (Pi.single i 1)) t
  /-- Every flow map is measurable. -/
  measurable : ∀ t, Measurable (toFun t)

/-- **Ideal HMC.** Fix a potential $U$, a mass matrix $M$, a duration $T > 0$ and an exact
Hamiltonian flow: measurable maps $\varphi_t$ of phase space with $\varphi_0$ the identity whose
trajectories $t \mapsto (q_t, p_t) = \varphi_t(q, p)$ solve $\dot q_t = M^{-1} p_t$ and
$\dot p_t = -\nabla U(q_t)$. One transition of ideal HMC from $q$ draws $p \sim \mathcal{N}(0, M)$,
sets $(q^*, p^*) = \varphi_T(q, p)$ and accepts $q^*$ unconditionally: it is unadjusted HMC with
$\Phi_h^L$ replaced by the exact Hamiltonian flow $\varphi_T$ for duration $T$.

The hypotheses that $M$ is symmetric positive-definite and $T > 0$ are the page's assumptions;
the formula does not use them. Allowing any potential is introduced here; a potential with a
globally Lipschitz gradient and a finite normalizing constant is the intended one.

Source: as defined on the repository page
`graph/roadmap/Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/`
`wasserstein-curvature-and-mcmc-couplings/hamiltonian-monte-carlo-and-leapfrog-kernel.md`, which
credits [R. M. Neal, *MCMC using Hamiltonian dynamics* (Chapter 5, §5.2–§5.3)][neal2011mcmc]
(not read; unverified) and [N. Bou-Rabee and J. M. Sanz-Serna, *Geometric integrators and the
Hamiltonian Monte Carlo method* (§2.1–§2.3)][bourabee2018geometric] (not read; unverified). -/
@[nolint unusedArguments]
noncomputable def idealHMC (U : (ι → ℝ) → ℝ) (M : Matrix ι ι ℝ) (_hM : M.PosDef)
    (φ : HamiltonianFlow U M _hM) (T : ℝ) (_hT : 0 < T) : Kernel (ι → ℝ) (ι → ℝ) :=
  (Kernel.id ×ₖ Kernel.const (ι → ℝ) ((multivariateGaussian 0 M).map WithLp.ofLp)).map fun z ↦
    (φ.toFun T z).1

end MathlibExt.Probability.HamiltonianMonteCarlo
