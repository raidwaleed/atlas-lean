/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biophysics.IntegrateAndFire.PopulationFokkerPlanck
public import MathlibExt.Probability.Process.PoissonProcess
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Probability.Independence.Basic

/-!
# Brunel's sparse excitatory–inhibitory network and its delayed mean-field system

Model A of Brunel's network is a sparse random network of identical excitatory and inhibitory
leaky integrate-and-fire neurons with one transmission delay (`ModelAParams`, `Neuron`,
`Connectivity`, `inhibitoryRatio`, `thresholdRate`): each neuron receives synapses from randomly
chosen excitatory and inhibitory neurons and from external excitatory synapses driven by
independent Poisson processes (`IsModelANetwork`), and its depolarization follows the
leaky integrate-and-fire dynamics with threshold, reset and refractory period
(`filteredInput`, `IsModelATrajectory`). In the diffusion approximation the population is
described by a Fokker–Planck equation whose drift $\mu(t)$ and noise $\sigma^2(t)$ are fed back
from the population rate one delay earlier (`PopulationRate`, `meanInput`, `inputVariance`,
`refractoryFraction`, `IsMeanFieldSolution`); a solution is asynchronous when its rate is constant
in time and synchronous otherwise (`IsAsynchronousSolution`, `IsSynchronousSolution`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal

namespace Domains.Biology.Neuroscience.BrunelNetworkMeanField

/-- **Parameters of model A.** Integers $N_E, N_I \geq 1$; a connection fraction
$0 < \epsilon \leq 1$ with $C_E = \epsilon N_E$ and $C_I = \epsilon N_I$ positive integers; a
membrane time constant $\tau > 0$, a threshold $\theta > 0$ and a reset potential $V_r < \theta$,
a refractory period $\tau_{rp} \geq 0$, a transmission delay $D > 0$, an efficacy $J > 0$, a
relative inhibitory strength $g \geq 0$ and an external rate $\nu_{\mathrm{ext}} \geq 0$.

Source: as defined on the repository page `graph/roadmap/Biology/mathematical-neuroscience/`
`neural-fields-rate-networks-and-oscillators/neural-circuits-dynamics-and-computation/`
`balanced-excitation-inhibition/brunel-network-mean-field-fokker-planck-system.md`, which credits
[N. Brunel, *Dynamics of sparsely connected networks of excitatory and inhibitory spiking neurons*
(Sec. 2 (the network, Eqs. (1)–(2)) and
Sec. 3 (the mean-field system, Eqs. (3)–(12)))][brunel2000sparse] (not read; unverified). -/
structure ModelAParams where
  /-- The number $N_E$ of excitatory neurons. -/
  NE : ℕ
  /-- The number $N_I$ of inhibitory neurons. -/
  NI : ℕ
  /-- The number $C_E = \epsilon N_E$ of excitatory synapses each neuron receives. -/
  CE : ℕ
  /-- The number $C_I = \epsilon N_I$ of inhibitory synapses each neuron receives. -/
  CI : ℕ
  /-- The connection fraction $\epsilon$. -/
  ε : ℝ
  /-- The membrane time constant $\tau$. -/
  τ : ℝ
  /-- The threshold $\theta$. -/
  θ : ℝ
  /-- The reset potential $V_r$. -/
  Vr : ℝ
  /-- The refractory period $\tau_{rp}$. -/
  τrp : ℝ
  /-- The transmission delay $D$. -/
  D : ℝ
  /-- The efficacy $J$ of an excitatory synapse. -/
  J : ℝ
  /-- The relative inhibitory strength $g$: an inhibitory synapse has efficacy $-gJ$. -/
  g : ℝ
  /-- The rate $\nu_{\mathrm{ext}}$ of the Poisson process driving each external synapse. -/
  νext : ℝ
  NE_pos : 0 < NE
  NI_pos : 0 < NI
  ε_pos : 0 < ε
  ε_le_one : ε ≤ 1
  CE_eq : (CE : ℝ) = ε * NE
  CI_eq : (CI : ℝ) = ε * NI
  CE_pos : 0 < CE
  CI_pos : 0 < CI
  τ_pos : 0 < τ
  θ_pos : 0 < θ
  Vr_lt_θ : Vr < θ
  τrp_nonneg : 0 ≤ τrp
  D_pos : 0 < D
  J_pos : 0 < J
  g_nonneg : 0 ≤ g
  νext_nonneg : 0 ≤ νext

/-- **Neurons of model A.** The $N = N_E + N_I$ neurons of the network: its $N_E$ excitatory
neurons and its $N_I$ inhibitory ones.

Source: as defined on the repository page `graph/roadmap/Biology/mathematical-neuroscience/`
`neural-fields-rate-networks-and-oscillators/neural-circuits-dynamics-and-computation/`
`balanced-excitation-inhibition/brunel-network-mean-field-fokker-planck-system.md`, which credits
[N. Brunel, *Dynamics of sparsely connected networks of excitatory and inhibitory spiking neurons*
(Sec. 2 (the network, Eqs. (1)–(2)) and
Sec. 3 (the mean-field system, Eqs. (3)–(12)))][brunel2000sparse] (not read; unverified). -/
abbrev Neuron (p : ModelAParams) : Type := Fin p.NE ⊕ Fin p.NI

/-- **Connectivity of model A.** For each neuron, the excitatory neuron behind each of the $C_E$
excitatory synapses it receives and the inhibitory neuron behind each of the $C_I$ inhibitory
ones. Allowing several synapses from one neuron, and synapses of a neuron onto itself, which the
page does not exclude, is introduced here.

Source: as defined on the repository page `graph/roadmap/Biology/mathematical-neuroscience/`
`neural-fields-rate-networks-and-oscillators/neural-circuits-dynamics-and-computation/`
`balanced-excitation-inhibition/brunel-network-mean-field-fokker-planck-system.md`, which credits
[N. Brunel, *Dynamics of sparsely connected networks of excitatory and inhibitory spiking neurons*
(Sec. 2 (the network, Eqs. (1)–(2)) and
Sec. 3 (the mean-field system, Eqs. (3)–(12)))][brunel2000sparse] (not read; unverified). -/
abbrev Connectivity (p : ModelAParams) : Type :=
  Neuron p → (Fin p.CE → Fin p.NE) × (Fin p.CI → Fin p.NI)

/-- **Ratio of inhibitory to excitatory synapses.** $\gamma = C_I / C_E$.

Source: as defined on the repository page `graph/roadmap/Biology/mathematical-neuroscience/`
`neural-fields-rate-networks-and-oscillators/neural-circuits-dynamics-and-computation/`
`balanced-excitation-inhibition/brunel-network-mean-field-fokker-planck-system.md`, which credits
[N. Brunel, *Dynamics of sparsely connected networks of excitatory and inhibitory spiking neurons*
(Sec. 2 (the network, Eqs. (1)–(2)) and
Sec. 3 (the mean-field system, Eqs. (3)–(12)))][brunel2000sparse] (not read; unverified). -/
noncomputable def inhibitoryRatio (p : ModelAParams) : ℝ := (p.CI : ℝ) / p.CE

/-- **Threshold rate.** $\nu_{\mathrm{thr}} = \theta / (C_E J \tau)$, the external rate at which
the mean input alone reaches the threshold, against which the external rate is measured.

Source: as defined on the repository page `graph/roadmap/Biology/mathematical-neuroscience/`
`neural-fields-rate-networks-and-oscillators/neural-circuits-dynamics-and-computation/`
`balanced-excitation-inhibition/brunel-network-mean-field-fokker-planck-system.md`, which credits
[N. Brunel, *Dynamics of sparsely connected networks of excitatory and inhibitory spiking neurons*
(Sec. 2 (the network, Eqs. (1)–(2)) and
Sec. 3 (the mean-field system, Eqs. (3)–(12)))][brunel2000sparse] (not read; unverified). -/
noncomputable def thresholdRate (p : ModelAParams) : ℝ := p.θ / (p.CE * p.J * p.τ)

/-- **Leak-filtered synaptic input of model A.** For a connectivity, the event times $E_{i,k}$ of
the $C_E$ external synapses of each neuron $i$ and the spike times $S_j$ of the neurons, the
input that neuron $i$ receives in $(a, u]$, each arrival filtered by the leak up to time $u$: the
sum of $J_{ij} e^{-(u - r)/\tau}$ over the arrivals $r = t + D \in (a, u]$ of the spikes $t$
behind its synapses $j$, with $J_{ij} = J$ for excitatory (recurrent or external) synapses and
$J_{ij} = -gJ$ for inhibitory ones. It is the change of the depolarization over $(a, u]$ that the
input term $\tau \sum_j J_{ij} \sum_k \delta(t - t^k_j - D)$ of model A causes. The sum over the
arrivals of one synapse is taken to be $0$ when infinitely many arrivals lie in $(a, u]$ (the
convention of a finite sum over a possibly infinite set); the dynamics of model A
(`IsModelATrajectory`) require finitely many spikes and external events in bounded times, so
there every such sum is over finitely many arrivals.

Source: as defined on the repository page `graph/roadmap/Biology/mathematical-neuroscience/`
`neural-fields-rate-networks-and-oscillators/neural-circuits-dynamics-and-computation/`
`balanced-excitation-inhibition/brunel-network-mean-field-fokker-planck-system.md`, which credits
[N. Brunel, *Dynamics of sparsely connected networks of excitatory and inhibitory spiking neurons*
(Sec. 2 (the network, Eqs. (1)–(2)) and
Sec. 3 (the mean-field system, Eqs. (3)–(12)))][brunel2000sparse] (not read; unverified). -/
noncomputable def filteredInput (p : ModelAParams) (c : Connectivity p)
    (E : Neuron p → Fin p.CE → Set ℝ) (S : Neuron p → Set ℝ) (i : Neuron p) (a u : ℝ) : ℝ :=
  (∑ k : Fin p.CE, ∑ᶠ t ∈ S (Sum.inl ((c i).1 k)) ∩ Ioc (a - p.D) (u - p.D),
      (p.J * Real.exp (-(u - (t + p.D)) / p.τ))) +
    (∑ k : Fin p.CI, ∑ᶠ t ∈ S (Sum.inr ((c i).2 k)) ∩ Ioc (a - p.D) (u - p.D),
      (-(p.g * p.J) * Real.exp (-(u - (t + p.D)) / p.τ))) +
    ∑ k : Fin p.CE, ∑ᶠ t ∈ E i k ∩ Ioc (a - p.D) (u - p.D),
      (p.J * Real.exp (-(u - (t + p.D)) / p.τ))

/-- **Dynamics of model A.** For a connectivity, the event times $E_{i,k}$ of the external
synapses, the spike times $S_i$ and the depolarizations $V_i$ of the neurons: the depolarization
obeys $\tau \dot V_i = -V_i + \tau \sum_j J_{ij} \sum_k \delta(t - t^k_j - D)$, where $t^k_j$ is
the $k$-th spike behind synapse $j$; when $V_i$ reaches $\theta$ the neuron emits a spike, and
$V_i$ is reset to $V_r$ after the refractory period $\tau_{rp}$, during which the neuron ignores
its input. So the spikes of a neuron are at least $\tau_{rp}$ apart, and from each release time,
$a = 0$ with value $x = V_i(0)$ or $a = s + \tau_{rp}$ after a spike $s$ with value $x = V_r$,
until the next spike (the first spike, or the first after $s$) the depolarization is
$x e^{-(u - a)/\tau}$ plus the leak-filtered input received in $(a, u]$, and the next spike is the
first time this reaches $\theta$. Starting at
time $0$ with depolarizations below $\theta$; reading the equation through its solution from each
release time, with a spike when the depolarization reaches or exceeds $\theta$; leaving the
depolarization during the refractory period unconstrained and ignoring an input that arrives
exactly when the period ends; and requiring finitely many spikes and external events in bounded
times, with spikes at times $t \geq 0$ and external events at times $t > 0$, are introduced here.

Source: as defined on the repository page `graph/roadmap/Biology/mathematical-neuroscience/`
`neural-fields-rate-networks-and-oscillators/neural-circuits-dynamics-and-computation/`
`balanced-excitation-inhibition/brunel-network-mean-field-fokker-planck-system.md`, which credits
[N. Brunel, *Dynamics of sparsely connected networks of excitatory and inhibitory spiking neurons*
(Sec. 2 (the network, Eqs. (1)–(2)) and
Sec. 3 (the mean-field system, Eqs. (3)–(12)))][brunel2000sparse] (not read; unverified). -/
structure IsModelATrajectory (p : ModelAParams) (c : Connectivity p)
    (E : Neuron p → Fin p.CE → Set ℝ) (S : Neuron p → Set ℝ) (V : Neuron p → ℝ → ℝ) : Prop where
  initial_lt : ∀ i, V i 0 < p.θ
  spikes_nonneg : ∀ i, S i ⊆ Ici 0
  spikes_finite : ∀ i T, (S i ∩ Iic T).Finite
  events_pos : ∀ i k, E i k ⊆ Ioi 0
  events_finite : ∀ i k T, (E i k ∩ Iic T).Finite
  refractory : ∀ i, ∀ s ∈ S i, ∀ s' ∈ S i, s < s' → s + p.τrp ≤ s'
  first_segment : ∀ i,
    (∀ u, 0 ≤ u → (∀ s ∈ S i, u < s) →
      V i 0 * Real.exp (-u / p.τ) + filteredInput p c E S i 0 u < p.θ ∧
        V i u = V i 0 * Real.exp (-u / p.τ) + filteredInput p c E S i 0 u) ∧
    ∀ s ∈ S i, (∀ s' ∈ S i, s ≤ s') →
      p.θ ≤ V i 0 * Real.exp (-s / p.τ) + filteredInput p c E S i 0 s
  reset_segment : ∀ i, ∀ s ∈ S i,
    (∀ u, s + p.τrp ≤ u → (∀ s' ∈ S i, s < s' → u < s') →
      p.Vr * Real.exp (-(u - (s + p.τrp)) / p.τ) + filteredInput p c E S i (s + p.τrp) u < p.θ ∧
        V i u = p.Vr * Real.exp (-(u - (s + p.τrp)) / p.τ) +
          filteredInput p c E S i (s + p.τrp) u) ∧
    ∀ s' ∈ S i, s < s' → (∀ s'' ∈ S i, s < s'' → s' ≤ s'') →
      p.θ ≤ p.Vr * Real.exp (-(s' - (s + p.τrp)) / p.τ) + filteredInput p c E S i (s + p.τrp) s'

/-- **Brunel's network, model A.** On a probability space: a random connectivity, the event times
of the external synapses, and the spike times and depolarizations of the neurons, such that each
external synapse of each neuron is driven by a Poisson process of rate $\nu_{\mathrm{ext}}$ (its
events counted in $(0, t]$), these processes are independent, and almost surely the neurons
follow the dynamics of model A. Allowing any law for the random connectivity, whose law the page
does not specify, counting the external events from time $0$, reading the independence as mutual
independence of the external processes, and asking for the dynamics almost surely, are introduced
here.

Source: as defined on the repository page `graph/roadmap/Biology/mathematical-neuroscience/`
`neural-fields-rate-networks-and-oscillators/neural-circuits-dynamics-and-computation/`
`balanced-excitation-inhibition/brunel-network-mean-field-fokker-planck-system.md`, which credits
[N. Brunel, *Dynamics of sparsely connected networks of excitatory and inhibitory spiking neurons*
(Sec. 2 (the network, Eqs. (1)–(2)) and
Sec. 3 (the mean-field system, Eqs. (3)–(12)))][brunel2000sparse] (not read; unverified). -/
structure IsModelANetwork (p : ModelAParams) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (c : Ω → Connectivity p) (E : Ω → Neuron p → Fin p.CE → Set ℝ) (S : Ω → Neuron p → Set ℝ)
    (V : Ω → Neuron p → ℝ → ℝ) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  measurable_connectivity : Measurable c
  poisson : ∀ i k, IsPoissonProcess (fun (t : ℝ≥0) ω => (E ω i k ∩ Ioc 0 (t : ℝ)).ncard)
    ⟨p.νext, p.νext_nonneg⟩ P
  indep : iIndepFun (fun (ik : Neuron p × Fin p.CE) ω (t : ℝ≥0) =>
    (E ω ik.1 ik.2 ∩ Ioc 0 (t : ℝ)).ncard) P
  trajectory : ∀ᵐ ω ∂P, IsModelATrajectory p (c ω) (E ω) (S ω) (V ω)

/-- **Population rate.** A locally integrable rate $\nu : \mathbb{R} \to [0, \infty)$, from which
the mean-field system of model A feeds back its drift and noise.

Source: as defined on the repository page `graph/roadmap/Biology/mathematical-neuroscience/`
`neural-fields-rate-networks-and-oscillators/neural-circuits-dynamics-and-computation/`
`balanced-excitation-inhibition/brunel-network-mean-field-fokker-planck-system.md`, which credits
[N. Brunel, *Dynamics of sparsely connected networks of excitatory and inhibitory spiking neurons*
(Sec. 2 (the network, Eqs. (1)–(2)) and
Sec. 3 (the mean-field system, Eqs. (3)–(12)))][brunel2000sparse] (not read; unverified). -/
structure PopulationRate where
  /-- The rate $\nu(t)$ at time $t$. -/
  toFun : ℝ → ℝ
  nonneg : ∀ t, 0 ≤ toFun t
  locallyIntegrable : LocallyIntegrable toFun

/-- **Mean input of the mean-field system.** For a population rate $\nu$,
$\mu(t) = C_E J \tau [(1 - \gamma g)\, \nu(t - D) + \nu_{\mathrm{ext}}]$.

Source: as defined on the repository page `graph/roadmap/Biology/mathematical-neuroscience/`
`neural-fields-rate-networks-and-oscillators/neural-circuits-dynamics-and-computation/`
`balanced-excitation-inhibition/brunel-network-mean-field-fokker-planck-system.md`, which credits
[N. Brunel, *Dynamics of sparsely connected networks of excitatory and inhibitory spiking neurons*
(Sec. 2 (the network, Eqs. (1)–(2)) and
Sec. 3 (the mean-field system, Eqs. (3)–(12)))][brunel2000sparse] (not read; unverified). -/
noncomputable def meanInput (p : ModelAParams) (ν : PopulationRate) (t : ℝ) : ℝ :=
  p.CE * p.J * p.τ * ((1 - inhibitoryRatio p * p.g) * ν.toFun (t - p.D) + p.νext)

/-- **Input variance of the mean-field system.** For a population rate $\nu$,
$\sigma^2(t) = C_E J^2 \tau [(1 + \gamma g^2)\, \nu(t - D) + \nu_{\mathrm{ext}}]$.

Source: as defined on the repository page `graph/roadmap/Biology/mathematical-neuroscience/`
`neural-fields-rate-networks-and-oscillators/neural-circuits-dynamics-and-computation/`
`balanced-excitation-inhibition/brunel-network-mean-field-fokker-planck-system.md`, which credits
[N. Brunel, *Dynamics of sparsely connected networks of excitatory and inhibitory spiking neurons*
(Sec. 2 (the network, Eqs. (1)–(2)) and
Sec. 3 (the mean-field system, Eqs. (3)–(12)))][brunel2000sparse] (not read; unverified). -/
noncomputable def inputVariance (p : ModelAParams) (ν : PopulationRate) (t : ℝ) : ℝ :=
  p.CE * p.J ^ 2 * p.τ * ((1 + inhibitoryRatio p * p.g ^ 2) * ν.toFun (t - p.D) + p.νext)

/-- **Fraction of refractory neurons.** For a population rate $\nu$,
$p_r(t) = \int_{t - \tau_{rp}}^{t} \nu(u)\, du$.

Source: as defined on the repository page `graph/roadmap/Biology/mathematical-neuroscience/`
`neural-fields-rate-networks-and-oscillators/neural-circuits-dynamics-and-computation/`
`balanced-excitation-inhibition/brunel-network-mean-field-fokker-planck-system.md`, which credits
[N. Brunel, *Dynamics of sparsely connected networks of excitatory and inhibitory spiking neurons*
(Sec. 2 (the network, Eqs. (1)–(2)) and
Sec. 3 (the mean-field system, Eqs. (3)–(12)))][brunel2000sparse] (not read; unverified). -/
noncomputable def refractoryFraction (p : ModelAParams) (ν : PopulationRate) (t : ℝ) : ℝ :=
  ∫ u in (t - p.τrp)..t, ν.toFun u

/-- **Delayed mean-field Fokker–Planck system of model A.** For a population rate $\nu$, with mean
input $\mu(t)$ and input variance $\sigma^2(t)$ as defined above (`meanInput`, `inputVariance`)
and $\sigma^2(t) > 0$ for every $t$, and a density $P \geq 0$ on
$(-\infty, \theta] \times \mathbb{R}$ that is continuous, continuously differentiable in $t$ and
twice continuously differentiable in $V$ on $\{V < \theta,\ V \neq V_r\}$, with one-sided
$V$-derivatives at $V = V_r$ and a left $V$-derivative at $V = \theta$: the problem, posed at every
time $t \in \mathbb{R}$, of (1) the Fokker–Planck equation
$\tau \partial_t P = \frac{\sigma^2(t)}{2} \partial^2_V P + \partial_V [(V - \mu(t)) P]$ on
$V < V_r$ and on $V_r < V < \theta$; (2) $P(\theta, t) = 0$ and $\nu(t) = S(\theta, t)$ for the
probability current
$S = -\frac{\sigma^2(t)}{2 \tau} \partial_V P - \frac{V - \mu(t)}{\tau} P$, taken at $\theta$
with the left derivative, which is main's population flux `populationFlux` with leak potential
$0$ and noise $\sigma(t) = \sqrt{\sigma^2(t)}$; (3) at the reset,
$\partial_V P(V_r^+, t) - \partial_V P(V_r^-, t) = -2 \nu(t - \tau_{rp}) \tau / \sigma^2(t)$,
with $P$ continuous there; (4) $P(V, t) \to 0$ and $V P(V, t) \to 0$ as $V \to -\infty$; and (5)
$\int_{-\infty}^{\theta} P(V, t)\, dV + p_r(t) = 1$. Taking $P$ as a function on
$\mathbb{R} \times \mathbb{R}$ of which only the values with $V \leq \theta$ enter, reading the
regularity in $t$ and in $V$ separately, and requiring $P(\cdot, t)$ to be integrable on
$(-\infty, \theta]$, as the normalization presupposes, are introduced here.

Source: as defined on the repository page `graph/roadmap/Biology/mathematical-neuroscience/`
`neural-fields-rate-networks-and-oscillators/neural-circuits-dynamics-and-computation/`
`balanced-excitation-inhibition/brunel-network-mean-field-fokker-planck-system.md`, which credits
[N. Brunel, *Dynamics of sparsely connected networks of excitatory and inhibitory spiking neurons*
(Sec. 2 (the network, Eqs. (1)–(2)) and
Sec. 3 (the mean-field system, Eqs. (3)–(12)))][brunel2000sparse] (not read; unverified). -/
structure IsMeanFieldSolution (p : ModelAParams) (ν : PopulationRate) (P : ℝ → ℝ → ℝ) : Prop
    where
  variance_pos : ∀ t, 0 < inputVariance p ν t
  nonneg : ∀ V t, V ≤ p.θ → 0 ≤ P V t
  continuousOn : ContinuousOn (Function.uncurry P) (Iic p.θ ×ˢ univ)
  contDiff_time : ∀ V, V < p.θ → V ≠ p.Vr → ContDiff ℝ 1 (fun t => P V t)
  contDiffOn_space : ∀ t, ContDiffOn ℝ 2 (fun V => P V t) (Iio p.θ \ {p.Vr})
  differentiableWithinAt_reset_left :
    ∀ t, DifferentiableWithinAt ℝ (fun V => P V t) (Iic p.Vr) p.Vr
  differentiableWithinAt_reset_right :
    ∀ t, DifferentiableWithinAt ℝ (fun V => P V t) (Ici p.Vr) p.Vr
  differentiableWithinAt_threshold :
    ∀ t, DifferentiableWithinAt ℝ (fun V => P V t) (Iic p.θ) p.θ
  fokkerPlanck : ∀ V t, V < p.θ → V ≠ p.Vr →
    p.τ * deriv (fun s => P V s) t =
      inputVariance p ν t / 2 * deriv (deriv (fun W => P W t)) V +
        deriv (fun W => (W - meanInput p ν t) * P W t) V
  threshold : ∀ t, P p.θ t = 0
  rate_eq_current : ∀ t, ν.toFun t =
    WantedExt.Biology.PopulationFokkerPlanckWanted.populationFlux p.τ 0 p.θ (meanInput p ν t)
      (Real.sqrt (inputVariance p ν t)) (fun V => P V t) p.θ
  reset_jump : ∀ t,
    derivWithin (fun V => P V t) (Ici p.Vr) p.Vr - derivWithin (fun V => P V t) (Iic p.Vr) p.Vr =
      -(2 * ν.toFun (t - p.τrp) * p.τ / inputVariance p ν t)
  tendsto_atBot : ∀ t, Tendsto (fun V => P V t) atBot (𝓝 0)
  tendsto_mul_atBot : ∀ t, Tendsto (fun V => V * P V t) atBot (𝓝 0)
  integrableOn : ∀ t, IntegrableOn (fun V => P V t) (Iic p.θ)
  normalization : ∀ t, (∫ V in Iic p.θ, P V t) + refractoryFraction p ν t = 1

/-- **Asynchronous solution.** A solution $(\nu, P)$ of the delayed mean-field Fokker–Planck
system of model A whose rate $\nu$ is constant in time.

Source: as defined on the repository page `graph/roadmap/Biology/mathematical-neuroscience/`
`neural-fields-rate-networks-and-oscillators/neural-circuits-dynamics-and-computation/`
`balanced-excitation-inhibition/brunel-network-mean-field-fokker-planck-system.md`, which credits
[N. Brunel, *Dynamics of sparsely connected networks of excitatory and inhibitory spiking neurons*
(Sec. 2 (the network, Eqs. (1)–(2)) and
Sec. 3 (the mean-field system, Eqs. (3)–(12)))][brunel2000sparse] (not read; unverified). -/
def IsAsynchronousSolution (p : ModelAParams) (ν : PopulationRate) (P : ℝ → ℝ → ℝ) : Prop :=
  IsMeanFieldSolution p ν P ∧ ∃ r, ∀ t, ν.toFun t = r

/-- **Synchronous solution.** A solution $(\nu, P)$ of the delayed mean-field Fokker–Planck
system of model A whose rate $\nu$ is not constant in time.

Source: as defined on the repository page `graph/roadmap/Biology/mathematical-neuroscience/`
`neural-fields-rate-networks-and-oscillators/neural-circuits-dynamics-and-computation/`
`balanced-excitation-inhibition/brunel-network-mean-field-fokker-planck-system.md`, which credits
[N. Brunel, *Dynamics of sparsely connected networks of excitatory and inhibitory spiking neurons*
(Sec. 2 (the network, Eqs. (1)–(2)) and
Sec. 3 (the mean-field system, Eqs. (3)–(12)))][brunel2000sparse] (not read; unverified). -/
def IsSynchronousSolution (p : ModelAParams) (ν : PopulationRate) (P : ℝ → ℝ → ℝ) : Prop :=
  IsMeanFieldSolution p ν P ∧ ¬ ∃ r, ∀ t, ν.toFun t = r

end Domains.Biology.Neuroscience.BrunelNetworkMeanField
