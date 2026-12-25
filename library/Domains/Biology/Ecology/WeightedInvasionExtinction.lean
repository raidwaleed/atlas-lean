/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Dynamics.Ergodic.ExtremeInvariant
import MathlibExt.Probability.Process.IteratedRandomMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Polish

/-!
# Extinction from negative weighted invasion rates

The stationary boundary probabilities form a compact set. Maximizing the mean log increment
there produces an extreme stationary law, whose path shift is ergodic. Deterministic averages
of transition laws then give uniform negative drift where the weighted density is small.

A finite-horizon crossing estimate converts this drift into a positive probability of
exponential decay. Accessibility and open return events give a uniform lower bound on this
probability, without assuming that the Lyapunov function is bounded on compact sets. A
finite-prefix approximation raises that bound to almost-sure decay.
-/

@[expose] public section

namespace WantedExt.Biology.WeightedInvasionExtinctionWanted

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

/-- Nonnegative densities and real auxiliary coordinates. -/
abbrev State (n k : ℕ) := (Fin n → ℝ≥0) × (Fin k → ℝ)

/-- Euclidean length of the density vector. -/
noncomputable def densityNorm {n k : ℕ} (z : State n k) : ℝ :=
  Real.sqrt (∑ i, (z.1 i : ℝ) ^ 2)

/-- Euclidean length of the full state vector. -/
noncomputable def stateNorm {n k : ℕ} (z : State n k) : ℝ :=
  Real.sqrt ((∑ i, (z.1 i : ℝ) ^ 2) + ∑ j, z.2 j ^ 2)

/-- Minimum density; the theorem assumes at least one species. -/
noncomputable def minDensity {n k : ℕ} (z : State n k) : ℝ≥0 :=
  sInf (Set.range z.1)

/-- One step of the ecological dynamics at state `z` and environment `ξ`, with fitnesses `F` and
auxiliary map `G`: species `i` moves from density $z.1\ i$ to $z.1\ i \cdot F\ z\ \xi\ i$, and the
auxiliary coordinates become $G\ z\ \xi$. -/
def update {n k : ℕ} {Ξ : Type*}
    (F : State n k → Ξ → Fin n → ℝ≥0) (G : State n k → Ξ → Fin k → ℝ)
    (z : State n k) (ξ : Ξ) : State n k :=
  (fun i => z.1 i * F z ξ i, G z ξ)

/-- The i.i.d. environmental sequence with common law `ν`. -/
noncomputable def noiseLaw {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ) :
    Measure (ℕ → Ξ) :=
  Measure.infinitePi (fun _ : ℕ => ν)

/-- The process started at `z`, driven by an environmental sequence `ξ`, with fitnesses `F` and
auxiliary map `G`: its state is `z` at time $0$, and, for every time `t`, its state at time $t + 1$
is $\mathrm{update}\ F\ G$ applied to its state at time `t` and to $\xi\ t$. -/
def trajectory {n k : ℕ} {Ξ : Type*}
    (F : State n k → Ξ → Fin n → ℝ≥0) (G : State n k → Ξ → Fin k → ℝ)
    (z : State n k) (ξ : ℕ → Ξ) : ℕ → State n k
  | 0 => z
  | t + 1 => update F G (trajectory F G z ξ t) (ξ t)

/-- The law of the process from a deterministic initial state. -/
noncomputable def pathLaw {n k : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) (F : State n k → Ξ → Fin n → ℝ≥0)
    (G : State n k → Ξ → Fin k → ℝ) (z : State n k) :
    Measure (ℕ → State n k) :=
  Measure.map (trajectory F G z) (noiseLaw ν)

/-- Invariance for the one-step law, and ergodicity of the stationary path shift.
The initial state and future environment are independent. -/
def IsErgodicInvariant {n k : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) (F : State n k → Ξ → Fin n → ℝ≥0)
    (G : State n k → Ξ → Fin k → ℝ) (μ : Measure (State n k)) : Prop :=
  IsProbabilityMeasure μ ∧
    Measure.map (fun q : State n k × Ξ => update F G q.1 q.2) (μ.prod ν) = μ ∧
    Ergodic (fun w : ℕ → State n k => fun t => w (t + 1))
      (Measure.map (fun q : State n k × (ℕ → Ξ) => trajectory F G q.1 q.2)
        (μ.prod (noiseLaw ν)))

/-- Expected logarithmic fitness at a state. -/
noncomputable def meanLogFitness {n k : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) (F : State n k → Ξ → Fin n → ℝ≥0)
    (z : State n k) (i : Fin n) : ℝ :=
  ∫ ξ, Real.log (F z ξ i : ℝ) ∂ν

/-- The invasion rate of species `i` at `μ`, for the environment law `ν` and fitnesses `F`: the
`μ`-integral of $\mathrm{meanLogFitness}\ \nu\ F\ z\ i$ over states `z`, with finiteness expressed
by the theorem's integrability binders. -/
noncomputable def invasionRate {n k : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) (F : State n k → Ξ → Fin n → ℝ≥0)
    (μ : Measure (State n k)) (i : Fin n) : ℝ :=
  ∫ z, meanLogFitness ν F z i ∂μ

/-- The factor in the Lyapunov estimate at state `z` and environment `ξ`, for fitnesses `F`: the
largest of the fitnesses $F\ z\ \xi\ i$ and their inverses $(F\ z\ \xi\ i)^{-1}$ over all species
`i`, raised to the power `γ₃`. -/
noncomputable def fitnessControl {n k : ℕ} {Ξ : Type*}
    (F : State n k → Ξ → Fin n → ℝ≥0) (γ₃ : ℝ) (z : State n k) (ξ : Ξ) : ℝ :=
  ((sSup (Set.range (fun i => max (F z ξ i) (F z ξ i)⁻¹)) : ℝ≥0) : ℝ) ^ γ₃

/-- `w` is accessible from `z`: for every neighbourhood `U` of `w` there is a time `t`, which may
depend on `U`, at which the process started at `z` lies in `U` with positive probability. -/
def Accessible {n k : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) (F : State n k → Ξ → Fin n → ℝ≥0)
    (G : State n k → Ξ → Fin k → ℝ) (z w : State n k) : Prop :=
  ∀ U ∈ 𝓝 w, ∃ t : ℕ, 0 < pathLaw ν F G z {q | q t ∈ U}

/-- The logarithm of the minimum density at time `t`, divided by `t`, as an extended real. Time zero
is assigned zero; at every positive time, a zero density gives negative infinity. -/
noncomputable def minLogGrowth {n k : ℕ} (q : ℕ → State n k) (t : ℕ) : EReal :=
  if t = 0 then 0 else
    (((t : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (minDensity (q t) : ℝ≥0∞)

end WantedExt.Biology.WeightedInvasionExtinctionWanted

end

namespace WantedExt.Biology.WeightedInvasionExtinctionWanted

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

noncomputable section

open scoped BoundedContinuousFunction

/- The additional fluctuation estimate is not needed: the weighted drift already controls
both signs of the logarithmic increment. -/
private structure Community (n k : ℕ) (Ξ : Type*) [MeasurableSpace Ξ] where
  hn : 0 < n
  ν : Measure Ξ
  prob : IsProbabilityMeasure ν
  F : State n k → Ξ → Fin n → ℝ≥0
  G : State n k → Ξ → Fin k → ℝ
  pos : ∀ z ξ i, 0 < F z ξ i
  cont : ∀ ξ i, Continuous (fun z => F z ξ i)
  meas : ∀ i, Measurable (fun q : State n k × Ξ => F q.1 q.2 i)
  contG : ∀ ξ, Continuous (fun z => G z ξ)
  measG : Measurable (fun q : State n k × Ξ => G q.1 q.2)
  V : State n k → ℝ≥0
  measV : Measurable V
  lower : ∀ z, 1 ≤ (V z : ℝ)
  coercive : ∀ B : ℝ, ∃ R : ℝ, ∀ z, R ≤ stateNorm z → B ≤ (V z : ℝ)
  ρ : ℝ
  C : ℝ
  γ : ℝ
  hρ : 0 < ρ ∧ ρ < 1
  hC : 0 < C
  hγ : 0 < γ
  int : ∀ z, Integrable (fun ξ => (V (update F G z ξ) : ℝ) * fitnessControl F γ z ξ) ν
  drift : ∀ z, (∫ ξ, (V (update F G z ξ) : ℝ) * fitnessControl F γ z ξ ∂ν) ≤
    ρ * (V z : ℝ) + C
  logInt : ∀ z i, Integrable (fun ξ => Real.log (F z ξ i : ℝ)) ν
  access : ∀ z : State n k, minDensity z ≠ 0 →
    ∃ w : State n k, minDensity w = 0 ∧ Accessible ν F G z w
  invInt : ∀ μ : Measure (State n k), IsErgodicInvariant ν F G μ →
    ∀ i, Integrable (fun z => meanLogFitness ν F z i) μ
  p : Fin n → ℝ
  hp : ∀ i, 0 < p i
  neg : ∀ μ : Measure (State n k), IsErgodicInvariant ν F G μ →
    μ {z | minDensity z = 0} = 1 → ∑ i, p i * invasionRate ν F μ i < 0

namespace Community

variable {n k : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (m : Community n k Ξ)

local notation "E" => State n k
local notation "Ω" => (ℕ → Ξ)
local notation "PathS" => (ℕ → State n k)

attribute [local instance] prob

private abbrev P := noiseLaw m.ν
private abbrev Z := trajectory m.F m.G
private abbrev step := update m.F m.G
private abbrev v (z : E) : ℝ := m.V z
private abbrev B := m.C / (1 - m.ρ)
private abbrev K := 1 + m.ρ + m.C
private def law (z : E) (t : ℕ) := m.P.map fun ω => m.Z z ω t
private def paths (μ : Measure E) :=
  (μ.prod m.P).map fun x => m.Z x.1 x.2
private def push (μ : Measure E) := (μ.prod m.ν).map fun x => m.step x.1 x.2
private def shift (q : PathS) (i : ℕ) := q (i + 1)
private def chance (A : Set PathS) (z : E) := (pathLaw m.ν m.F m.G z).real A
private def reads (D : Set PathS) (t : ℕ) : Prop :=
  ∀ (q r : PathS), (∀ i ≤ t, q i = r i) → (q ∈ D ↔ r ∈ D)

private instance probP : IsProbabilityMeasure m.P := by
  unfold P noiseLaw
  infer_instance

private lemma meas_step : Measurable (fun x : E × Ξ => m.step x.1 x.2) :=
  (measurable_pi_iff.mpr fun i =>
    ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).mul
      (m.meas i)).prodMk m.measG

private lemma cont_step (ξ : Ξ) : Continuous (fun z => m.step z ξ) :=
  (continuous_pi fun i => ((continuous_apply i).comp continuous_fst).mul (m.cont ξ i)).prodMk
    (m.contG ξ)

private lemma meas_Z : Measurable (fun x : E × Ω => m.Z x.1 x.2) := by
  apply measurable_pi_iff.mpr
  intro t
  induction t with
  | zero => exact measurable_fst
  | succ t ih => exact m.meas_step.comp (ih.prodMk ((measurable_pi_apply t).comp measurable_snd))

private lemma meas_path (z : E) : Measurable (m.Z z) :=
  m.meas_Z.comp (measurable_const.prodMk measurable_id)

private lemma meas_time (z : E) (t : ℕ) : Measurable (fun ω => m.Z z ω t) :=
  (measurable_pi_apply t).comp (m.meas_path z)

private lemma cont_Z (ω : Ω) (t : ℕ) : Continuous (fun z => m.Z z ω t) := by
  induction t with
  | zero => exact continuous_id
  | succ t ih => exact (m.cont_step (ω t)).comp ih

private lemma chance_eq {A : Set PathS} (hA : MeasurableSet A) (z : E) :
    m.chance A z = m.P.real (m.Z z ⁻¹' A) := by
  unfold chance pathLaw
  rw [measureReal_def, Measure.map_apply (m.meas_path z) hA]
  rfl

private lemma meas_chance {A : Set PathS} (hA : MeasurableSet A) : Measurable (m.chance A) := by
  simp_rw [show m.chance A = fun z => m.P.real (m.Z z ⁻¹' A) from funext (m.chance_eq hA)]
  exact (measurable_measure_prodMk_left (ν := m.P) (m.meas_Z hA)).ennreal_toReal

private instance law_prob (z : E) (t : ℕ) : IsProbabilityMeasure (m.law z t) :=
  (Measure.isProbabilityMeasure_map_iff (m.meas_time z t).aemeasurable).mpr inferInstance

private lemma eq_run (z : E) (ω : Ω) (t : ℕ) :
    m.Z z ω t = ProbabilityTheory.IteratedRandomMap.run m.step z ω t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (fun x => m.step x (ω t)) ih

private lemma past_eq (z : E) {ω η : Ω} (t : ℕ) (h : ∀ i < t, ω i = η i) :
    m.Z z ω t = m.Z z η t := by
  rw [m.eq_run, m.eq_run]
  exact ProbabilityTheory.IteratedRandomMap.run_congr m.step z t h

private lemma fresh_past {Y : Type*} [MeasurableSpace Y] (t : ℕ) {X : Ω → Y}
    (hm : Measurable X) (hp : ∀ ω η : Ω, (∀ i < t, ω i = η i) → X ω = X η) :
    m.P.map (fun ω => (X ω, fun j => ω (t + j))) = (m.P.map X).prod m.P := by
  have hi : ProbabilityTheory.iIndepFun (fun i (ω : Ω) => ω i) m.P :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ ξ => ξ) (fun _ => measurable_id)
  have hj := hi.indepFun_set (Set.Iio t) (Set.Ici t)
    (Set.disjoint_left.mpr fun i hi hj => not_lt_of_ge (show t ≤ i from hj) hi)
    (fun i => measurable_pi_apply i)
  let ξ := Classical.choice (nonempty_of_isProbabilityMeasure m.ν)
  let fill := fun (a : Set.Iio t → Ξ) i => if h : i < t then a ⟨i, h⟩ else ξ
  have mf : Measurable fill := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases h : i < t
    · simpa [fill, h] using (measurable_pi_apply (X := fun _ : Set.Iio t => Ξ) ⟨i, h⟩)
    · simp [fill, h, measurable_const]
  let tail := fun (a : Set.Ici t → Ξ) (i : ℕ) => a ⟨t + i, Nat.le_add_right t i⟩
  have mt : Measurable tail := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have he : X ∘ fill ∘ (fun (ω : Ω) (i : Set.Iio t) => ω i) = X := by
    funext ω
    exact hp _ _ fun i hi => by simp [fill, hi]
  have h := hj.comp (hm.comp mf) mt
  rw [Function.comp_assoc, he] at h
  have hm' : Measurable (fun (ω : Ω) (i : ℕ) => ω (t + i)) := by fun_prop
  have he' : m.P.map (fun (ω : Ω) (i : ℕ) => ω (t + i)) = m.P :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => m.ν) (f := fun i => t + i)
      (by intro i j h; exact Nat.add_left_cancel h)
  exact (ProbabilityTheory.IndepFun.map_prod_eq_prod_map_map
    hm.aemeasurable hm'.aemeasurable h).trans
    (congrArg (m.P.map X).prod he')

private lemma fresh (z : E) (t : ℕ) :
    m.P.map (fun ω => (m.Z z ω t, fun j => ω (t + j))) = (m.law z t).prod m.P :=
  m.fresh_past t (m.meas_time z t) (fun _ _ => m.past_eq z t)

private lemma shock (z : E) (t : ℕ) :
    m.P.map (fun ω => (m.Z z ω t, ω t)) = (m.law z t).prod m.ν := by
  have h := Measure.map_prod_map (m.law z t) m.P measurable_id (measurable_pi_apply 0)
  have hm : Measurable (fun ω => (m.Z z ω t, fun j => ω (t + j))) :=
    (m.meas_time z t).prodMk (by fun_prop)
  rw [Measure.map_id, show m.P.map (fun ω => ω 0) = m.ν from
    Measure.infinitePi_map_eval (fun _ : ℕ => m.ν) 0, ← m.fresh z t,
    Measure.map_map (by fun_prop) hm] at h
  exact h.symm

private lemma law_succ (z : E) (t : ℕ) : m.law z (t + 1) = m.push (m.law z t) := by
  unfold push
  rw [← m.shock z t, Measure.map_map m.meas_step ((m.meas_time z t).prodMk (measurable_pi_apply t))]
  rfl

private lemma restart (z : E) (t : ℕ) (ω : Ω) :
    (fun j => m.Z z ω (t + j)) = m.Z (m.Z z ω t) (fun j => ω (t + j)) := by
  funext j
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (fun x => m.step x (ω (t + j))) ih

private lemma prefix_chance (z : E) (t : ℕ) {D A : Set PathS}
    (hD : MeasurableSet D) (hd : reads D t)
    (hA : MeasurableSet A) :
    m.chance (D ∩ (fun q j => q (t + j)) ⁻¹' A) z =
      ∫ ω in m.Z z ⁻¹' D, m.chance A (m.Z z ω t) ∂m.P := by
  let X : Ω → PathS := fun ω i => m.Z z ω (min i t)
  have mx : Measurable X := measurable_pi_iff.mpr fun _ => m.meas_time _ _
  have hx : ∀ ω η : Ω, (∀ i < t, ω i = η i) → X ω = X η := by
    intro ω η h
    exact funext fun i => m.past_eq z _ fun j hj => h j (lt_of_lt_of_le hj (min_le_right i t))
  have hd' (ω : Ω) : X ω ∈ D ↔ m.Z z ω ∈ D :=
    hd _ _ fun i hi => by simp [X, min_eq_left hi]
  let J : Ω → PathS × Ω := fun ω => (X ω, fun j => ω (t + j))
  have mj : Measurable J := mx.prodMk (by fun_prop)
  let B : Set (PathS × Ω) := {x | x.1 ∈ D ∧ m.Z (x.1 t) x.2 ∈ A}
  have mb : MeasurableSet B := (measurable_fst hD).inter
    ((m.meas_Z.comp (((measurable_pi_apply t).comp measurable_fst).prodMk measurable_snd)) hA)
  have he : m.Z z ⁻¹' (D ∩ (fun q j => q (t + j)) ⁻¹' A) = J ⁻¹' B := by
    ext ω
    change (m.Z z ω ∈ D ∧ (fun j => m.Z z ω (t + j)) ∈ A) ↔
      (X ω ∈ D ∧ m.Z (X ω t) (fun j => ω (t + j)) ∈ A)
    rw [m.restart, hd', show X ω t = m.Z z ω t by simp [X]]
  have hJ : m.P.map J = (m.P.map X).prod m.P := m.fresh_past t mx hx
  rw [m.chance_eq (hD.inter (hA.preimage (by fun_prop))), he, measureReal_def,
    ← Measure.map_apply mj mb, hJ, Measure.prod_apply mb,
    lintegral_map (measurable_measure_prodMk_left mb) mx,
    ← integral_toReal (by exact ((measurable_measure_prodMk_left mb).comp mx).aemeasurable)
      (ae_of_all _ fun _ => measure_lt_top _ _), ← integral_indicator (m.meas_path z hD)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have e : X ω t = m.Z z ω t := by simp [X]
  dsimp only
  by_cases hw : m.Z z ω ∈ D
  · rw [Set.indicator_of_mem (show ω ∈ m.Z z ⁻¹' D from hw), m.chance_eq hA]
    have ee : Prod.mk (X ω) ⁻¹' B = m.Z (m.Z z ω t) ⁻¹' A := by
      ext η
      simp [B, e, (hd' ω).mpr hw]
    rw [ee]; rfl
  · rw [Set.indicator_of_notMem (show ω ∉ m.Z z ⁻¹' D from hw)]
    have ee : Prod.mk (X ω) ⁻¹' B = ∅ := by
      ext η
      simp [B, hd', hw]
    simp [ee]

private lemma shift_preimage {A : Set PathS} (hi : shift ⁻¹' A = A) (t : ℕ) :
    (fun (q : PathS) j => q (t + j)) ⁻¹' A = A := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hx : (fun (q : PathS) j => q (t + 1 + j)) =
        (fun (q : PathS) j => q (t + j)) ∘ shift := by
      funext q j
      simp [shift, Nat.add_right_comm]
    rw [hx, Set.preimage_comp, ih, hi]

private lemma harmonic {A : Set PathS} (hA : MeasurableSet A) (hi : shift ⁻¹' A = A)
    (z : E) (t : ℕ) : m.chance A z = ∫ ω, m.chance A (m.Z z ω t) ∂m.P := by
  simpa [shift_preimage hi t] using
    m.prefix_chance z t MeasurableSet.univ (fun _ _ _ => iff_of_true trivial trivial) hA

private lemma bounded_mean {H : E × Ξ → ℝ} {L : ℝ} (hm : Measurable H)
    (hc : ∀ ξ, Continuous (fun z => H (z, ξ))) (hb : ∀ x, ‖H x‖ ≤ L) :
    ∃ g : E →ᵇ ℝ, ∀ z, g z = ∫ ξ, H (z, ξ) ∂m.ν := by
  let g := fun z => ∫ ξ, H (z, ξ) ∂m.ν
  have h : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact continuousAt_of_dominated (F := fun y ξ => H (y, ξ)) (bound := fun _ => L)
      (.of_forall fun _ => (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (.of_forall fun _ => ae_of_all _ fun _ => hb _) (integrable_const _)
      (ae_of_all _ fun ξ => (hc ξ).continuousAt)
  have he (z : E) : ‖g z‖ ≤ L := by
    simpa [g] using norm_integral_le_of_norm_le_const (μ := m.ν)
      (f := fun ξ => H (z, ξ)) (ae_of_all _ fun ξ => hb _)
  exact ⟨BoundedContinuousFunction.mkOfBound ⟨g, h⟩ (L + L) (fun x y =>
    (dist_le_norm_add_norm (g x) (g y)).trans (add_le_add (he x) (he y))), fun _ => rfl⟩

private lemma feller (f : E →ᵇ ℝ) :
    ∃ g : E →ᵇ ℝ, ∀ z, g z = ∫ ξ, f (m.step z ξ) ∂m.ν :=
  m.bounded_mean (f.continuous.measurable.comp m.meas_step)
    (fun ξ => f.continuous.comp (m.cont_step ξ)) (fun _ => f.norm_coe_le_norm _)

private lemma open_chance (D : E → Set Ω) (ho : ∀ ω, IsOpen {z | ω ∈ D z}) (c : ℝ) :
    IsOpen {z | c < m.P.real (D z)} := by
  apply isClosed_compl_iff.mp
  apply IsSeqClosed.isClosed
  intro u z hu hz
  let s := fun i : ℕ => ⋂ j ≥ i, D (u j)
  have hs : Monotone s := fun i j hij ω hω => Set.mem_iInter₂.mpr fun k hk =>
    Set.mem_iInter₂.mp hω k (hij.trans hk)
  have hsub : D z ⊆ ⋃ i, s i := by
    intro ω hw
    obtain ⟨i, hi⟩ := eventually_atTop.1 (hz.eventually ((ho ω).mem_nhds hw))
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iInter₂.mpr hi⟩
  have hlim := (ENNReal.tendsto_toReal (measure_ne_top m.P (⋃ i, s i))).comp
    (tendsto_measure_iUnion_atTop hs)
  refine not_lt_of_ge ((measureReal_mono (μ := m.P) hsub).trans (le_of_tendsto hlim ?_))
  exact .of_forall fun i => (measureReal_mono (Set.iInter₂_subset i le_rfl)).trans
    (le_of_not_gt (hu i))

/- Weighted densities and logarithmic increments. -/
private def a (i : Fin n) := m.γ / (∑ j, m.p j) * m.p i
private def R (z : E) := ∏ i, (z.1 i : ℝ) ^ m.a i
private def W (z : E) := m.v z * m.R z
private def f (z : E) (ξ : Ξ) := ∑ i, m.a i * Real.log (m.F z ξ i : ℝ)
private def g (z : E) := ∫ ξ, m.f z ξ ∂m.ν
private def S (z : E) (t : ℕ) (ω : Ω) := ∑ j ∈ Finset.range t, m.f (m.Z z ω j) (ω j)
private def D (z : E) (t : ℕ) (ω : Ω) :=
  m.S z t ω + Real.log (m.v (m.Z z ω t)) - Real.log (m.v z)

private lemma sum_pos : 0 < ∑ i, m.p i := by
  let : NeZero n := ⟨m.hn.ne'⟩
  exact Finset.sum_pos (fun i _ => m.hp i) Finset.univ_nonempty

private lemma a_pos (i : Fin n) : 0 < m.a i := mul_pos (div_pos m.hγ m.sum_pos) (m.hp i)

private lemma sum_a : ∑ i, m.a i = m.γ := by
  unfold a
  rw [← Finset.mul_sum, div_mul_cancel₀ _ m.sum_pos.ne']

private lemma cont_R : Continuous m.R := by
  exact continuous_finsetProd _ fun i _ =>
    (NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_fst)).rpow_const
      (fun _ => .inr (m.a_pos i).le)

private lemma R_nonneg (z : E) : 0 ≤ m.R z :=
  Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (NNReal.coe_nonneg _) _

private lemma R_lower (z : E) : (minDensity z : ℝ) ^ m.γ ≤ m.R z := by
  rw [← m.sum_a, Real.rpow_sum_of_nonneg (NNReal.coe_nonneg _) (fun i _ => (m.a_pos i).le)]
  refine Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg (NNReal.coe_nonneg _) _)
    (fun i _ => Real.rpow_le_rpow (NNReal.coe_nonneg _) ?_ (m.a_pos i).le)
  exact NNReal.coe_le_coe.mpr (csInf_le (Set.finite_range z.1).bddBelow (Set.mem_range_self i))

private lemma R_zero (z : E) : m.R z = 0 ↔ minDensity z = 0 := by
  let : NeZero n := ⟨m.hn.ne'⟩
  constructor
  · intro h
    by_contra h'
    exact (lt_of_lt_of_le (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (pos_of_ne_zero h')) _)
      (m.R_lower z)).ne' h
  · intro h
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image Finset.univ z.1 Finset.univ_nonempty
    have hz : z.1 i ≤ minDensity z := le_csInf (Set.range_nonempty _) (by
      rintro _ ⟨j, rfl⟩
      exact hmin j (Finset.mem_univ _))
    have hzero : z.1 i = 0 := nonpos_iff_eq_zero.mp (hz.trans h.le)
    unfold R
    exact Finset.prod_eq_zero hi (by rw [hzero, NNReal.coe_zero, Real.zero_rpow (m.a_pos i).ne'])

private lemma R_le (z : E) : m.R z ≤ m.W z := le_mul_of_one_le_left (m.R_nonneg z) (m.lower z)

private lemma meas_v : Measurable m.v := NNReal.continuous_coe.measurable.comp m.measV
private lemma meas_W : Measurable m.W := m.meas_v.mul m.cont_R.measurable

private lemma meas_f : Measurable (fun q : E × Ξ => m.f q.1 q.2) :=
  Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (NNReal.continuous_coe.measurable.comp (m.meas i)).log

private lemma cont_f (ξ : Ξ) : Continuous (fun z => m.f z ξ) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul
    ((NNReal.continuous_coe.comp (m.cont ξ i)).log fun z =>
      (NNReal.coe_pos.mpr (m.pos z ξ i)).ne')

private lemma meas_S (z : E) (t : ℕ) : Measurable (m.S z t) :=
  Finset.measurable_sum _ fun j _ =>
    m.meas_f.comp ((m.meas_time z j).prodMk (measurable_pi_apply j))

private lemma cont_S (ω : Ω) (t : ℕ) : Continuous (fun z => m.S z t ω) :=
  continuous_finsetSum _ fun j _ => (m.cont_f (ω j)).comp (m.cont_Z ω j)

private lemma R_step (z : E) (ξ : Ξ) : m.R (m.step z ξ) = m.R z * Real.exp (m.f z ξ) := by
  unfold R f
  rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  change ((z.1 i * m.F z ξ i : ℝ≥0) : ℝ) ^ m.a i = _
  rw [NNReal.coe_mul, Real.mul_rpow (NNReal.coe_nonneg _) (NNReal.coe_nonneg _),
    Real.rpow_def_of_pos (NNReal.coe_pos.mpr (m.pos z ξ i)), mul_comm (m.a i)]

private lemma R_eq (z : E) (ω : Ω) (t : ℕ) :
    m.R (m.Z z ω t) = m.R z * Real.exp (m.S z t ω) := by
  induction t with
  | zero => simp [Z, trajectory, S]
  | succ t ih =>
    change m.R (m.step (m.Z z ω t) (ω t)) = _
    rw [m.R_step, ih, mul_assoc, ← Real.exp_add]
    simp [S, Finset.sum_range_succ]

private lemma control (z : E) (ξ : Ξ) :
    Real.exp |m.f z ξ| ≤ fitnessControl m.F m.γ z ξ := by
  let u := fun i => max (m.F z ξ i) (m.F z ξ i)⁻¹
  let b : ℝ := (sSup (Set.range u) : ℝ≥0)
  have hb (i : Fin n) : (u i : ℝ) ≤ b :=
    NNReal.coe_le_coe.mpr (le_csSup (Set.finite_range u).bddAbove (Set.mem_range_self i))
  have hle (i : Fin n) : (m.F z ξ i : ℝ) ≤ b :=
    le_trans (NNReal.coe_le_coe.mpr (le_max_left _ _)) (hb i)
  have hl (i : Fin n) : |Real.log (m.F z ξ i : ℝ)| ≤ Real.log b := by
    have hp := NNReal.coe_pos.mpr (m.pos z ξ i)
    apply abs_le'.mpr
    refine ⟨Real.log_le_log hp (hle i), ?_⟩
    rw [← Real.log_inv]
    apply Real.log_le_log (inv_pos.mpr hp)
    rw [← NNReal.coe_inv]
    exact le_trans (NNReal.coe_le_coe.mpr (le_max_right _ _)) (hb i)
  let i₀ : Fin n := ⟨0, m.hn⟩
  have hpos := lt_of_lt_of_le (NNReal.coe_pos.mpr (m.pos z ξ i₀)) (hle i₀)
  change Real.exp _ ≤ b ^ m.γ
  rw [Real.rpow_def_of_pos hpos, Real.exp_le_exp, mul_comm, ← m.sum_a, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [abs_mul, abs_of_pos (m.a_pos i)]
    exact mul_le_mul_of_nonneg_left (hl i) (m.a_pos i).le)

private lemma prod_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {f : X × Y → ℝ} {g : X → ℝ}
    (hm : Measurable f) (hn : ∀ x, 0 ≤ f x) (hg : Integrable g μ)
    (h : ∀ x, Integrable (fun y => f (x, y)) ν ∧ (∫ y, f (x, y) ∂ν) ≤ g x) :
    Integrable f (μ.prod ν) ∧ (∫ p, f p ∂μ.prod ν) ≤ ∫ x, g x ∂μ := by
  have hi : Integrable f (μ.prod ν) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun x => (h x).1, ?_⟩
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hn _)]
    exact hg.mono_nonneg hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun _ => integral_nonneg fun _ => hn _) (ae_of_all _ fun x => (h x).2)
  exact ⟨hi, (integral_prod _ hi).trans_le
    (integral_mono hi.integral_prod_left hg fun x => (h x).2)⟩

private lemma map_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {u : X → Y} {f : Y → ℝ} {a : ℝ}
    (hu : Measurable u) (he : μ.map u = ν) (hf : Measurable f)
    (h : Integrable f ν ∧ (∫ x, f x ∂ν) ≤ a) :
    Integrable (fun x => f (u x)) μ ∧ (∫ x, f (u x) ∂μ) ≤ a := by
  subst ν
  rw [integrable_map_measure hf.aestronglyMeasurable hu.aemeasurable,
    integral_map hu.aemeasurable hf.aestronglyMeasurable] at h
  exact h

private lemma K_one : 1 ≤ m.K := by unfold K; linarith [m.hρ.1, m.hC]
private lemma v_pos (z : E) : 0 < m.v z := lt_of_lt_of_le one_pos (m.lower z)
private lemma B_pos : 0 < m.B := div_pos m.hC (sub_pos.mpr m.hρ.2)
private lemma B_eq : m.ρ * m.B + m.C = m.B := by
  have h : (1 - m.ρ) * m.B = m.C := mul_div_cancel₀ _ (sub_pos.mpr m.hρ.2).ne'
  linarith

private lemma exp_abs_meas {X : Type*} [MeasurableSpace X] {f : X → ℝ} (hf : Measurable f) :
    Measurable (fun x => Real.exp |f x|) := (continuous_abs.measurable.comp hf).exp

private lemma one_step (z : E) (s : ℝ) :
    Integrable (fun ξ => m.v (m.step z ξ) * Real.exp |s + m.f z ξ|) m.ν ∧
    (∫ ξ, m.v (m.step z ξ) * Real.exp |s + m.f z ξ| ∂m.ν) ≤
      (m.ρ * m.v z + m.C) * Real.exp |s| := by
  have h := (m.int z).mul_const (Real.exp |s|)
  have hm : Measurable (fun ξ => m.v (m.step z ξ) * Real.exp |s + m.f z ξ|) :=
    ((m.meas_v.comp m.meas_step).comp (measurable_const.prodMk measurable_id)).mul
      (exp_abs_meas (measurable_const.add (m.meas_f.comp (measurable_const.prodMk measurable_id))))
  have hle (ξ : Ξ) : m.v (m.step z ξ) * Real.exp |s + m.f z ξ| ≤
      m.v (m.step z ξ) * fitnessControl m.F m.γ z ξ * Real.exp |s| := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (m.v_pos _).le
    calc
      _ ≤ Real.exp (|m.f z ξ| + |s|) := Real.exp_le_exp.mpr (by rw [add_comm]; exact abs_add_le _ _)
      _ ≤ _ := by
        rw [Real.exp_add]
        exact mul_le_mul_of_nonneg_right (m.control z ξ) (Real.exp_pos _).le
  have hi := h.mono_nonneg hm.aestronglyMeasurable
    (ae_of_all _ fun _ => mul_nonneg (m.v_pos _).le (Real.exp_pos _).le) (ae_of_all _ hle)
  refine ⟨hi, (integral_mono hi h hle).trans ?_⟩
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (m.drift z) (Real.exp_pos _).le

private lemma weight_int (z : E) (t : ℕ) :
    Integrable (fun ω => m.v (m.Z z ω t) * Real.exp |m.S z t ω|) m.P ∧
    (∫ ω, m.v (m.Z z ω t) * Real.exp |m.S z t ω| ∂m.P) ≤ m.K ^ t * m.v z := by
  induction t with
  | zero => simp [S, Z, trajectory]
  | succ t ih =>
    let X := fun ω => (m.Z z ω t, m.S z t ω)
    have hx : Measurable X := (m.meas_time z t).prodMk (m.meas_S z t)
    have he : m.P.map (fun ω => (X ω, ω t)) = (m.P.map X).prod m.ν := by
      have h := m.fresh_past t hx (by
        intro ω η he
        refine Prod.ext (m.past_eq z t he) ?_
        change m.S z t ω = m.S z t η
        unfold S
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [m.past_eq z i (fun j hj => he j (hj.trans hi')), he i hi'])
      have e := Measure.map_prod_map (m.P.map X) m.P measurable_id (measurable_pi_apply 0)
      rw [Measure.map_id, show m.P.map (fun ω => ω 0) = m.ν from
        Measure.infinitePi_map_eval (fun _ : ℕ => m.ν) 0, ← h,
        Measure.map_map (by fun_prop) (hx.prodMk (by fun_prop))] at e
      exact e.symm
    let H : (E × ℝ) × Ξ → ℝ := fun x =>
      m.v (m.step x.1.1 x.2) * Real.exp |x.1.2 + m.f x.1.1 x.2|
    have hH : Measurable H := by
      have mm : Measurable (fun x : (E × ℝ) × Ξ => (x.1.1, x.2)) := by fun_prop
      exact ((m.meas_v.comp m.meas_step).comp mm).mul
        (exp_abs_meas ((measurable_snd.comp measurable_fst).add (m.meas_f.comp mm)))
    let w : E × ℝ → ℝ := fun y => m.v y.1 * Real.exp |y.2|
    have mw : Measurable w := (m.meas_v.comp measurable_fst).mul (exp_abs_meas measurable_snd)
    let : IsProbabilityMeasure (m.P.map X) :=
      (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
    have hi : Integrable w (m.P.map X) :=
      (integrable_map_measure mw.aestronglyMeasurable hx.aemeasurable).mpr ih.1
    have hk := (one_pos.trans_le m.K_one).le
    have hp := prod_le (ν := m.ν) hH (fun _ => mul_nonneg (m.v_pos _).le (Real.exp_pos _).le)
      (hi.const_mul m.K) (by
        intro y
        obtain ⟨hi', he'⟩ := m.one_step y.1 y.2
        refine ⟨hi', he'.trans ?_⟩
        change _ ≤ m.K * (m.v y.1 * Real.exp |y.2|)
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        unfold K
        nlinarith [m.lower y.1, m.hC])
    have hb := map_le (hx.prodMk (measurable_pi_apply t)) he hH hp
    have hh : (fun ω => m.v (m.Z z ω (t + 1)) * Real.exp |m.S z (t + 1) ω|) =
        fun ω => H (X ω, ω t) := by
      funext ω
      simp only [H, X, S, Finset.sum_range_succ]
      rfl
    rw [hh]
    refine ⟨hb.1, hb.2.trans ?_⟩
    rw [integral_const_mul, integral_map hx.aemeasurable mw.aestronglyMeasurable,
      pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ih.2 hk

private lemma single (z : E) : Integrable (fun ξ => m.v (m.step z ξ)) m.ν ∧
    (∫ ξ, m.v (m.step z ξ) ∂m.ν) ≤ m.ρ * m.v z + m.C := by
  obtain ⟨hi, h⟩ := m.one_step z 0
  have hm : Measurable (fun ξ => m.v (m.step z ξ)) :=
    (m.meas_v.comp m.meas_step).comp (measurable_const.prodMk measurable_id)
  have hle (ξ : Ξ) : m.v (m.step z ξ) ≤ m.v (m.step z ξ) * Real.exp |0 + m.f z ξ| :=
    le_mul_of_one_le_right (m.v_pos _).le (Real.one_le_exp (abs_nonneg _))
  have hv := hi.mono_nonneg hm.aestronglyMeasurable (ae_of_all _ fun _ => (m.v_pos _).le)
    (ae_of_all _ hle)
  exact ⟨hv, (integral_mono hv hi hle).trans (by simpa using h)⟩

private lemma law_zero (z : E) : m.law z 0 = Measure.dirac z := by
  change m.P.map (fun _ => z) = _
  simp [Measure.map_const]

private lemma moment (z : E) (t : ℕ) : Integrable m.v (m.law z t) ∧
    (∫ w, m.v w ∂m.law z t) ≤ m.ρ ^ t * m.v z + m.B := by
  induction t with
  | zero =>
    rw [m.law_zero, integral_dirac, pow_zero, one_mul]
    exact ⟨integrable_dirac (by finiteness), le_add_of_nonneg_right m.B_pos.le⟩
  | succ t ih =>
    have hg : Integrable (fun y => m.ρ * m.v y + m.C) (m.law z t) :=
      (ih.1.const_mul _).add (integrable_const _)
    have h := prod_le (ν := m.ν) (m.meas_v.comp m.meas_step) (fun _ => (m.v_pos _).le) hg m.single
    rw [m.law_succ, push, integrable_map_measure m.meas_v.aestronglyMeasurable
      m.meas_step.aemeasurable, integral_map m.meas_step.aemeasurable m.meas_v.aestronglyMeasurable]
    refine ⟨h.1, h.2.trans ?_⟩
    rw [integral_add (ih.1.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul, pow_succ']
    linarith [mul_le_mul_of_nonneg_left ih.2 m.hρ.1.le, m.B_eq]

private lemma sq_le_exp (x : ℝ) : x ^ 2 ≤ 4 * Real.exp |x| := by
  have h := Real.add_one_le_exp (|x| / 2)
  rw [Real.exp_half] at h
  nlinarith [Real.sq_sqrt (Real.exp_pos |x|).le, sq_abs x, abs_nonneg x]

private lemma second (z : E) : Integrable (fun ξ => m.f z ξ ^ 2) m.ν ∧
    (∫ ξ, m.f z ξ ^ 2 ∂m.ν) ≤ 4 * (m.ρ * m.v z + m.C) := by
  have hi := (m.int z).const_mul (4 : ℝ)
  have hm : Measurable (fun ξ => m.f z ξ ^ 2) :=
    (m.meas_f.comp (measurable_const.prodMk measurable_id)).pow_const 2
  have hle (ξ : Ξ) : m.f z ξ ^ 2 ≤ 4 * (m.v (m.step z ξ) * fitnessControl m.F m.γ z ξ) := by
    refine (sq_le_exp _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact (m.control z ξ).trans (le_mul_of_one_le_left ((Real.exp_pos _).le.trans (m.control z ξ))
      (m.lower _))
  have h := hi.mono_nonneg hm.aestronglyMeasurable (ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ hle)
  refine ⟨h, (integral_mono h hi hle).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (m.drift z) (by norm_num)

private lemma int_of_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hm : Measurable f) (hi : Integrable (fun x => f x ^ 2) μ) : Integrable f μ := by
  refine (hi.add (integrable_const (1 : ℝ))).mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [sq_abs (f x), sq_nonneg (|f x| - 1)]

private lemma growth_int (μ : Measure E) [IsProbabilityMeasure μ] (h : Integrable m.v μ) :
    Integrable m.g μ ∧ Integrable (fun x : E × Ξ => m.f x.1 x.2 ^ 2) (μ.prod m.ν) ∧
    (∫ x, m.f x.1 x.2 ^ 2 ∂μ.prod m.ν) ≤ 4 * (m.ρ * (∫ z, m.v z ∂μ) + m.C) := by
  have hg : Integrable (fun z => 4 * (m.ρ * m.v z + m.C)) μ :=
    ((h.const_mul _).add (integrable_const _)).const_mul _
  have hi := prod_le (ν := m.ν) (m.meas_f.pow_const 2) (fun _ => sq_nonneg _) hg m.second
  refine ⟨(int_of_sq m.meas_f hi.1).integral_prod_left, hi.1, hi.2.trans ?_⟩
  rw [integral_const_mul, integral_add (h.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul]

private lemma stationary_moment (μ : Measure E) [IsProbabilityMeasure μ] (h : m.push μ = μ) :
    Integrable m.v μ ∧ (∫ z, m.v z ∂μ) ≤ m.B := by
  let s := fun i : ℕ => {z | m.v z ≤ i}
  have hs : Monotone s := by
    intro i j hij z hz
    exact (show m.v z ≤ (i : ℝ) from hz).trans (Nat.cast_le.mpr hij)
  have he : ⋃ i, s i = Set.univ := Set.eq_univ_of_forall fun z =>
    Set.mem_iUnion.mpr (exists_nat_ge (m.v z))
  have bound (i : ℕ) : (∫⁻ z in s i, ENNReal.ofReal (m.v z) ∂μ) ≤ ENNReal.ofReal m.B := by
    let b := fun z => min (m.v z) (i : ℝ)
    have ms : MeasurableSet (s i) := measurableSet_le m.meas_v measurable_const
    have mb : Measurable b := m.meas_v.min measurable_const
    have hb (z : E) : ‖b z‖ ≤ (i : ℝ) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (m.v_pos _).le (Nat.cast_nonneg i))]
      exact min_le_right _ _
    have ib : Integrable b μ := .of_bound mb.aestronglyMeasurable _ (ae_of_all _ hb)
    have jp : Integrable (fun p : E × Ξ => b (m.step p.1 p.2)) (μ.prod m.ν) :=
      .of_bound (mb.comp m.meas_step).aestronglyMeasurable _ (ae_of_all _ fun p => hb _)
    let F := fun z => ∫ ξ, b (m.step z ξ) ∂m.ν
    have iF : Integrable F μ := jp.integral_prod_left
    have eF : (∫ z, F z ∂μ) = ∫ z, b z ∂μ := by
      calc
        _ = ∫ p, b (m.step p.1 p.2) ∂μ.prod m.ν := (integral_prod _ jp).symm
        _ = ∫ z, b z ∂m.push μ :=
          (integral_map m.meas_step.aemeasurable mb.aestronglyMeasurable).symm
        _ = _ := by rw [h]
    have iv : IntegrableOn m.v (s i) μ := Integrable.of_bound m.meas_v.aestronglyMeasurable (i : ℝ)
      ((ae_restrict_mem ms).mono fun z hz => by
        rw [Real.norm_eq_abs, abs_of_pos (m.v_pos z)]
        exact hz)
    have hle (z : E) : (1 - m.ρ) * (s i).indicator m.v z ≤ b z - F z + m.C := by
      have iz : Integrable (fun ξ => b (m.step z ξ)) m.ν := .of_bound
        ((mb.comp m.meas_step).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        _ (ae_of_all _ fun ξ => hb _)
      by_cases hz : z ∈ s i
      · have hz' : m.v z ≤ i := hz
        rw [Set.indicator_of_mem hz, show b z = _ from min_eq_left hz']
        have hf : F z ≤ m.ρ * m.v z + m.C :=
          (integral_mono iz (m.single z).1 (fun _ => min_le_left _ _)).trans (m.single z).2
        linarith
      · have hz' : (i : ℝ) ≤ m.v z := le_of_not_ge hz
        rw [Set.indicator_of_notMem hz, show b z = _ from min_eq_right hz']
        have hf : F z ≤ i := by
          simpa using integral_mono iz (integrable_const (i : ℝ)) (fun _ => min_le_right _ _)
        linarith [m.hC]
    have hi := integral_mono ((iv.integrable_indicator ms).const_mul (1 - m.ρ))
      ((ib.sub iF).add (integrable_const m.C)) hle
    simp only [Pi.add_apply, Pi.sub_apply, integral_const_mul, integral_indicator ms] at hi
    rw [integral_add (f := fun x => b x - F x) (ib.sub iF) (integrable_const m.C),
      integral_sub ib iF, eF, sub_self, zero_add, integral_const, probReal_univ, one_smul] at hi
    rw [← ofReal_integral_eq_lintegral_ofReal iv (ae_of_all _ fun z => (m.v_pos z).le)]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' (sub_pos.mpr m.hρ.2)).mpr hi)
  have hv : (∫⁻ z, ENNReal.ofReal (m.v z) ∂μ) ≤ ENNReal.ofReal m.B := by
    have e := setLIntegral_iUnion_of_directed (μ := μ) (fun z => ENNReal.ofReal (m.v z))
      hs.directed_le
    rw [he, Measure.restrict_univ] at e
    exact e.trans_le (iSup_le bound)
  have hv0 : 0 ≤ᵐ[μ] m.v := ae_of_all _ fun z => (m.v_pos z).le
  refine ⟨⟨m.meas_v.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hv0).mpr
    (hv.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hv0 m.meas_v.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal m.B_pos.le hv

/- Deterministic occupation laws and their weak limits. -/
private def boundary : Set (Measure E) :=
  {μ | IsProbabilityMeasure μ ∧ m.push μ = μ ∧ μ {z | minDensity z = 0} = 1}
private def avg (z : E) (t : ℕ) : Measure E :=
  (t : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range t, m.law z j
private def bounded (M : ℝ) : Set (ProbabilityMeasure E) :=
  {μ | Integrable m.v (μ : Measure E) ∧ (∫ z, m.v z ∂(μ : Measure E)) ≤ M}
private def score (μ : Measure E) := ∫ z, m.g z ∂μ

private lemma avg_prob (z : E) {t : ℕ} (ht : 0 < t) : IsProbabilityMeasure (m.avg z t) := by
  constructor
  simp [avg, ENNReal.inv_mul_cancel, ht.ne']

private lemma avg_integral (z : E) {t : ℕ} (ht : 0 < t) {b : E → ℝ}
    (hb : ∀ j, Integrable b (m.law z j)) : Integrable b (m.avg z t) ∧
    (∫ x, b x ∂m.avg z t) = (∑ j ∈ Finset.range t, ∫ x, b x ∂m.law z j) / t := by
  unfold avg
  refine ⟨(integrable_finsetSum_measure.mpr fun j _ => hb j).smul_measure
    (ENNReal.inv_ne_top.mpr (by exact_mod_cast ht.ne')), ?_⟩
  rw [integral_smul_measure, integral_finsetSum_measure (fun j _ => hb j), ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, div_eq_inv_mul]

private lemma avg_moment (z : E) {t : ℕ} (ht : 0 < t) : Integrable m.v (m.avg z t) ∧
    (∫ w, m.v w ∂m.avg z t) ≤ m.B + m.v z / (t * (1 - m.ρ)) := by
  obtain ⟨hi, he⟩ := m.avg_integral z ht (fun j => (m.moment z j).1)
  refine ⟨hi, he.trans_le ?_⟩
  have hg := hasSum_geometric_of_lt_one m.hρ.1.le m.hρ.2
  have hsum := (hg.summable.sum_le_tsum (Finset.range t)
    (fun i _ => pow_nonneg m.hρ.1.le i)).trans_eq hg.tsum_eq
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  refine (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun j _ => (m.moment z j).2) ht'.le).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    add_div, mul_div_cancel_left₀ _ ht'.ne', add_comm]
  refine add_le_add le_rfl ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hsum (m.v_pos z).le) ht'.le).trans_eq ?_)
  rw [div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  ring

private lemma sum_budget (z : E) {t : ℕ} (ht : 0 < t) :
    (∑ j ∈ Finset.range t, (∫ x, m.v x ∂m.law z j)) / t ≤
      m.B + m.v z / (t * (1 - m.ρ)) := by
  rw [← (m.avg_integral z ht (fun j => (m.moment z j).1)).2]
  exact (m.avg_moment z ht).2

private lemma increment (z : E) (j : ℕ) :
    Integrable (fun ω => m.f (m.Z z ω j) (ω j) ^ 2) m.P ∧
    (∫ ω, m.f (m.Z z ω j) (ω j) ^ 2 ∂m.P) ≤
      4 * (m.ρ * (∫ x, m.v x ∂m.law z j) + m.C) :=
  map_le ((m.meas_time z j).prodMk (measurable_pi_apply j)) (m.shock z j) (m.meas_f.pow_const 2)
    (m.growth_int _ (m.moment z j).1).2

private lemma avg_score (z : E) {t : ℕ} (ht : 0 < t) : Integrable (m.S z t) m.P ∧
    (∫ ω, m.S z t ω ∂m.P) / t = m.score (m.avg z t) := by
  have hi (j : ℕ) : Integrable (fun ω => m.f (m.Z z ω j) (ω j)) m.P :=
    int_of_sq (m.meas_f.comp ((m.meas_time z j).prodMk (measurable_pi_apply j)))
      (m.increment z j).1
  unfold S score
  refine ⟨integrable_finsetSum _ (fun j _ => hi j), ?_⟩
  rw [integral_finsetSum _ (fun j _ => hi j), (m.avg_integral z ht
    (fun j => (m.growth_int _ (m.moment z j).1).1)).2]
  refine congrArg (· / (t : ℝ)) (Finset.sum_congr rfl fun j _ => ?_)
  have hj := int_of_sq m.meas_f (m.growth_int _ (m.moment z j).1).2.1
  calc
    _ = ∫ x, m.f x.1 x.2 ∂(m.law z j).prod m.ν := by
      rw [← m.shock z j, integral_map
        ((m.meas_time z j).prodMk (measurable_pi_apply j)).aemeasurable
        m.meas_f.aestronglyMeasurable]
    _ = _ := integral_prod _ hj

private lemma avg_second : ∃ L : ℝ, 0 < L ∧ ∀ z : E, ∀ᶠ t : ℕ in atTop,
    Integrable (fun ω => (m.S z t ω / t) ^ 2) m.P ∧
    (∫ ω, (m.S z t ω / t) ^ 2 ∂m.P) ≤ L := by
  refine ⟨4 * (m.ρ * (m.B + 1) + m.C), by have := m.B_pos; have := m.hρ.1; have := m.hC; positivity,
    fun z => ?_⟩
  have htend : Tendsto (fun t : ℕ => m.v z / (t * (1 - m.ρ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr m.hρ.2))
  filter_upwards [eventually_gt_atTop 0, htend.eventually (gt_mem_nhds zero_lt_one)] with t ht hb
  let F := fun j (ω : Ω) => m.f (m.Z z ω j) (ω j) ^ 2
  have hf (j : ℕ) : Integrable (F j) m.P := (m.increment z j).1
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hi := (integrable_finsetSum (Finset.range t) (fun j _ => hf j)).div_const (t : ℝ)
  have hle (ω : Ω) : (m.S z t ω / t) ^ 2 ≤ (∑ j ∈ Finset.range t, F j ω) / t := by
    rw [div_pow, div_le_div_iff₀ (by positivity) ht']
    have h : m.S z t ω ^ 2 ≤ (t : ℝ) * ∑ j ∈ Finset.range t, F j ω := by
      simpa [S, F] using (sq_sum_le_card_mul_sum_sq (s := Finset.range t)
        (f := fun j => m.f (m.Z z ω j) (ω j)))
    nlinarith [mul_le_mul_of_nonneg_right h ht'.le]
  have h := hi.mono_nonneg (((m.meas_S z t).div_const (t : ℝ)).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hle)
  refine ⟨h, (integral_mono h hi hle).trans ?_⟩
  rw [integral_div, integral_finsetSum _ (fun j _ => hf j)]
  refine (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun j _ => (m.increment z j).2) ht'.le).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_div_assoc, add_div, mul_div_assoc,
    mul_div_cancel_left₀ _ ht'.ne']
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left ((m.sum_budget z ht).trans (add_le_add le_rfl hb.le)) m.hρ.1.le)
    le_rfl) (by norm_num)

private lemma box (M : ℝ) : ∃ s : Set E, IsCompact s ∧ ∀ z, z ∉ interior s → M ≤ m.v z := by
  obtain ⟨r, hr⟩ := m.coercive M
  refine ⟨Metric.closedBall 0 r, isCompact_closedBall _ _, fun z hz => hr z ?_⟩
  have h : r ≤ dist z 0 := not_lt.mp fun h => hz
    (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball (Metric.mem_ball.mpr h))
  refine h.trans ?_
  have h0 : 0 ≤ stateNorm z := Real.sqrt_nonneg _
  rw [Prod.dist_eq, max_le_iff, dist_pi_le_iff h0, dist_pi_le_iff h0]
  constructor
  · intro i
    simp only [NNReal.dist_eq, Prod.fst_zero, Pi.zero_apply, NNReal.coe_zero, sub_zero,
      abs_of_nonneg (NNReal.coe_nonneg _)]
    apply Real.le_sqrt_of_sq_le
    exact (Finset.single_le_sum (f := fun j => (z.1 j : ℝ) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_right
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · intro i
    simp only [Prod.snd_zero, Pi.zero_apply, Real.dist_eq, sub_zero]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact (Finset.single_le_sum (f := fun j => z.2 j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private lemma compact_closure (M : ℝ) : IsCompact (closure (m.bounded M)) := by
  apply isCompact_closure_of_isTightMeasureSet
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases he : ε = ∞
  · exact ⟨∅, isCompact_empty, fun _ _ => he ▸ le_top⟩
  have hp := ENNReal.toReal_pos hε.ne' he
  let L := (|M| + 1) / ε.toReal
  have hL : 0 < L := div_pos (by positivity) hp
  obtain ⟨s, hs, h⟩ := m.box L
  refine ⟨s, hs, ?_⟩
  rintro _ ⟨μ, ⟨hi, hb⟩, rfl⟩
  have hh : sᶜ ⊆ {z | L ≤ m.v z} := fun z hz => h z fun hz' => hz (interior_subset hz')
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) he).mp
  apply le_of_mul_le_mul_left _ hL
  calc
    _ ≤ L * (μ : Measure E).real {z | L ≤ m.v z} :=
      mul_le_mul_of_nonneg_left (measureReal_mono hh) hL.le
    _ ≤ M := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun z => (m.v_pos z).le) hi L).trans hb
    _ ≤ _ := by unfold L; rw [div_mul_cancel₀ _ hp.ne']; linarith [le_abs_self M]

private lemma clip (L : ℝ) (hL : 0 < L) : ∃ g : E →ᵇ ℝ,
    ∀ μ : Measure E, IsProbabilityMeasure μ → Integrable m.v μ →
      |m.score μ - ∫ z, g z ∂μ| ≤ 4 * (m.ρ * (∫ z, m.v z ∂μ) + m.C) / L := by
  let b := fun x : ℝ => max (-L) (min x L)
  let F : E × Ξ → ℝ := fun p => m.f p.1 p.2
  have mb : Measurable (b ∘ F) := measurable_const.max (m.meas_f.min measurable_const)
  have cb (ξ : Ξ) : Continuous (fun z => b (F (z, ξ))) :=
    continuous_const.max ((m.cont_f ξ).min continuous_const)
  have hb (x : E × Ξ) : ‖b (F x)‖ ≤ L := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  obtain ⟨g, he⟩ := m.bounded_mean mb cb hb
  refine ⟨g, ?_⟩
  intro μ hμ h
  have ib : Integrable (b ∘ F) (μ.prod m.ν) :=
    .of_bound mb.aestronglyMeasurable _ (ae_of_all _ hb)
  obtain ⟨_, isq, hsq⟩ := m.growth_int μ h
  have iF : Integrable F (μ.prod m.ν) := int_of_sq m.meas_f isq
  have h1 : m.score μ = ∫ p, F p ∂μ.prod m.ν := (integral_prod _ iF).symm
  have h2 : (∫ z, g z ∂μ) = ∫ p, (b ∘ F) p ∂μ.prod m.ν := by
    rw [integral_prod _ ib]
    exact integral_congr_ae (ae_of_all _ he)
  have diff (x : ℝ) : |x - b x| ≤ x ^ 2 / L := by
    rw [le_div_iff₀ hL]
    rcases le_total x L with hx | hx
    · simp only [b, min_eq_left hx]
      rcases le_total (-L) x with hy | hy
      · rw [max_eq_right hy, sub_self, abs_zero, zero_mul]; exact sq_nonneg _
      · rw [max_eq_left hy, abs_of_nonpos (by linarith)]
        nlinarith [sq_nonneg (x + L)]
    · simp only [b, min_eq_right hx, max_eq_right (show -L ≤ L by linarith),
        abs_of_nonneg (sub_nonneg.mpr hx)]
      nlinarith [sq_nonneg (x - L)]
  rw [h1, h2, ← integral_sub iF ib]
  refine abs_integral_le_integral_abs.trans ?_
  have hle := integral_mono (iF.sub ib).abs (isq.div_const L) (fun p => diff (F p))
  rw [integral_div] at hle
  exact hle.trans (div_le_div_of_nonneg_right hsq hL.le)

private lemma continuous_score (M : ℝ) :
    ContinuousOn (fun μ : ProbabilityMeasure E => m.score μ) (m.bounded M) := by
  intro μ hμ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : Tendsto (fun L : ℝ => 4 * (m.ρ * M + m.C) / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨L, hL, h⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (ht.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity)))).exists
  obtain ⟨g, hg⟩ := m.clip L hL
  have e (ν : ProbabilityMeasure E) (hv : ν ∈ m.bounded M) :
      |m.score ν - ∫ z, g z ∂(ν : Measure E)| < ε / 3 := by
    refine (hg ν inferInstance hv.1).trans_lt (lt_of_le_of_lt ?_ h)
    have := m.hρ.1
    have hle := hv.2
    gcongr
  have hc := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).continuousWithinAt
    (s := m.bounded M) (x := μ)
  filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp hc (ε / 3) (by positivity)]
    with ν hν hh
  rw [Real.dist_eq] at hh ⊢
  have x := abs_lt.mp (e ν hν)
  have y := abs_lt.mp (e μ hμ)
  have w := abs_lt.mp hh
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private instance push_prob (μ : Measure E) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (m.push μ) :=
  (Measure.isProbabilityMeasure_map_iff m.meas_step.aemeasurable).mpr inferInstance

private lemma integral_push {f g : E →ᵇ ℝ} (hg : ∀ z, g z = ∫ ξ, f (m.step z ξ) ∂m.ν)
    (μ : Measure E) [IsProbabilityMeasure μ] :
    (∫ z, f z ∂m.push μ) = ∫ z, g z ∂μ := by
  have hi : Integrable (fun p : E × Ξ => f (m.step p.1 p.2)) (μ.prod m.ν) :=
    .of_bound (f.continuous.measurable.comp m.meas_step).aestronglyMeasurable _
      (ae_of_all _ fun _ => f.norm_coe_le_norm _)
  unfold push
  rw [integral_map m.meas_step.aemeasurable f.continuous.measurable.aestronglyMeasurable,
    integral_prod _ hi]
  exact (integral_congr_ae (ae_of_all _ hg)).symm

private lemma invariant_limit {u : ℕ → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    (h : Tendsto u atTop (𝓝 μ))
    (hP : ∀ f : E →ᵇ ℝ, Tendsto (fun j => (∫ z, f z ∂m.push (u j)) -
      ∫ z, f z ∂(u j : Measure E)) atTop (𝓝 0)) : m.push μ = μ := by
  have hh := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  obtain ⟨g, hg⟩ := m.feller f
  have hx := hP f
  simp_rw [m.integral_push hg] at hx ⊢
  exact sub_eq_zero.mp (tendsto_nhds_unique ((hh g).sub (hh f)) hx)

private def probe : E →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
  ⟨fun z => min (m.R z) 1, m.cont_R.min continuous_const⟩ 1 (by
    intro x y
    change dist (min (m.R x) 1) (min (m.R y) 1) ≤ 1
    rw [Real.dist_eq, abs_le]
    have hx := m.R_nonneg x
    have hy := m.R_nonneg y
    constructor <;> linarith [min_le_right (m.R x) 1, min_le_right (m.R y) 1,
      le_min hx zero_le_one, le_min hy zero_le_one])

private lemma probe_nonneg (z : E) : 0 ≤ m.probe z := le_min (m.R_nonneg z) zero_le_one

private lemma boundary_iff (μ : Measure E) [IsProbabilityMeasure μ] :
    μ {z | minDensity z = 0} = 1 ↔ (∫ z, m.probe z ∂μ) = 0 := by
  have he : {z : E | minDensity z = 0} = {z | m.probe z = 0} := by
    ext z
    change minDensity z = 0 ↔ min (m.R z) 1 = 0
    rw [← m.R_zero z]
    by_cases hz : m.R z ≤ 1
    · rw [min_eq_left hz]
    · rw [min_eq_right (le_of_not_ge hz)]
      simp [ne_of_gt (lt_trans zero_lt_one (lt_of_not_ge hz))]
  rw [he, integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ m.probe_nonneg) (m.probe.integrable μ)]
  exact (mem_ae_iff_prob_eq_one (measurableSet_eq_fun m.probe.continuous.measurable
    (measurable_const (a := (0 : ℝ))))).symm

private lemma boundary_mem {μ : ProbabilityMeasure E} (h : (μ : Measure E) ∈ m.boundary) :
    μ ∈ m.bounded m.B := m.stationary_moment _ h.2.1

private lemma boundary_compact :
    IsCompact {μ : ProbabilityMeasure E | (μ : Measure E) ∈ m.boundary} := by
  refine (m.compact_closure m.B).of_isClosed_subset (IsSeqClosed.isClosed ?_)
    (fun μ h => subset_closure (m.boundary_mem h))
  intro u μ hu h
  have hp (j : ℕ) : m.push (u j) = (u j : Measure E) := (hu j).2.1
  refine ⟨inferInstance, m.invariant_limit h (fun f => by
    simp_rw [hp, sub_self]; exact tendsto_const_nhds),
    (m.boundary_iff _).mpr ?_⟩
  have hl := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h m.probe
  refine tendsto_nhds_unique hl (tendsto_const_nhds.congr ?_)
  exact fun j => ((m.boundary_iff _).mp (hu j).2.2).symm

private lemma discrepancy (z : E) {t : ℕ} (ht : 0 < t) (f : E →ᵇ ℝ) :
    ‖(∫ x, f x ∂m.push (m.avg z t)) - ∫ x, f x ∂m.avg z t‖ ≤ (‖f‖ + ‖f‖) / t := by
  have := m.avg_prob z ht
  obtain ⟨g, hg⟩ := m.feller f
  have he (j : ℕ) : (∫ x, g x ∂m.law z j) = ∫ x, f x ∂m.law z (j + 1) := by
    rw [m.law_succ, m.integral_push hg]
  rw [m.integral_push hg, (m.avg_integral z ht (fun j => g.integrable (m.law z j))).2,
    (m.avg_integral z ht (fun j => f.integrable (m.law z j))).2, ← sub_div,
    ← Finset.sum_sub_distrib]
  simp_rw [he]
  rw [Finset.sum_range_sub (fun j => ∫ x, f x ∂m.law z j), m.law_zero, integral_dirac,
    norm_div, Real.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hb : ‖∫ x, f x ∂m.law z t‖ ≤ ‖f‖ := by
    simpa using norm_integral_le_of_norm_le_const (μ := m.law z t) (ae_of_all _ f.norm_coe_le_norm)
  exact (norm_sub_le _ _).trans (add_le_add hb (f.norm_coe_le_norm z))

private lemma probe_bound (z : E) {t : ℕ} (ht : 0 < t) :
    (∫ x, m.probe x ∂m.avg z t) ≤ m.K ^ t * m.R z * m.v z := by
  have hi (j : ℕ) (hj : j ∈ Finset.range t) :
      (∫ x, m.probe x ∂m.law z j) ≤ m.K ^ t * m.R z * m.v z := by
    have hw := m.weight_int z j
    rw [law, integral_map (m.meas_time z j).aemeasurable
      m.probe.continuous.measurable.aestronglyMeasurable]
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => m.probe_nonneg _)
      (hw.1.const_mul (m.R z)) (ae_of_all _ fun ω => ?_)).trans ?_
    · refine ((min_le_left _ _).trans (m.R_le (m.Z z ω j))).trans ?_
      unfold W
      rw [m.R_eq, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (le_abs_self _)) (m.v_pos _).le) (m.R_nonneg _)
    · rw [integral_const_mul, mul_comm (m.K ^ t), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hw.2.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ m.K_one (Finset.mem_range.mp hj).le) (m.v_pos _).le)) (m.R_nonneg _)
  rw [(m.avg_integral z ht (fun j => m.probe.integrable (m.law z j))).2]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum hi) (Nat.cast_nonneg t)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ (by positivity)]

private lemma limit_boundary {z : ℕ → E} {t : ℕ → ℕ} (ht : Tendsto t atTop atTop)
    (hp : ∀ i, 0 < t i) {M : ℝ} (hm : ∀ i, m.v (z i) ≤ M)
    (hr : Tendsto (fun i => m.K ^ t i * m.R (z i)) atTop (𝓝 0)) :
    ∃ μ ∈ m.boundary, ∃ u : ℕ → ℕ, StrictMono u ∧
      Tendsto (fun i => m.score (m.avg (z (u i)) (t (u i)))) atTop (𝓝 (m.score μ)) := by
  let v : ℕ → ProbabilityMeasure E := fun i => ⟨m.avg (z i) (t i), m.avg_prob _ (hp i)⟩
  let L := m.B + M / (1 - m.ρ)
  have hM := (m.v_pos (z 0)).trans_le (hm 0)
  have hρ := sub_pos.mpr m.hρ.2
  have hv (i) : v i ∈ m.bounded L := by
    have ht1 : (1 : ℝ) ≤ t i := by exact_mod_cast hp i
    obtain ⟨hi, hb⟩ := m.avg_moment (z i) (hp i)
    refine ⟨hi, hb.trans (add_le_add le_rfl ?_)⟩
    have hden := le_mul_of_one_le_left hρ.le ht1
    exact (div_le_div_of_nonneg_right (hm i) (hρ.le.trans hden)).trans
      (div_le_div_of_nonneg_left hM.le hρ hden)
  obtain ⟨μ, _, u, hu, h⟩ := (m.compact_closure L).tendsto_subseq
    (x := v) (fun i => subset_closure (hv i))
  have hvμ : m.push μ = μ := by
    apply m.invariant_limit h
    intro f
    exact squeeze_zero_norm (fun i => m.discrepancy (z (u i)) (hp (u i)) f)
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (ht.comp hu.tendsto_atTop)))
  have hpμ : (∫ x, m.probe x ∂(μ : Measure E)) = 0 := by
    refine tendsto_nhds_unique (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h m.probe)
      (squeeze_zero_norm (a := fun i => m.K ^ t (u i) * m.R (z (u i)) * M) ?_ ?_)
    · intro i
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg m.probe_nonneg)]
      exact (m.probe_bound (z (u i)) (hp (u i))).trans (mul_le_mul_of_nonneg_left (hm _)
        (mul_nonneg (pow_nonneg (zero_le_one.trans m.K_one) _) (m.R_nonneg _)))
    · simpa using (hr.comp hu.tendsto_atTop).mul_const M
  have hmem : μ ∈ m.bounded L := by
    obtain ⟨hi, hb⟩ := m.stationary_moment μ hvμ
    exact ⟨hi, hb.trans (le_add_of_nonneg_right (div_nonneg hM.le hρ.le))⟩
  refine ⟨μ, ⟨inferInstance, hvμ, (m.boundary_iff μ).mpr hpμ⟩, u, hu, ?_⟩
  exact (m.continuous_score L μ hmem).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨h, .of_forall fun i => hv (u i)⟩)

/- Extreme boundary laws and ergodicity of the stationary path shift. -/
private instance path_prob (z : E) : IsProbabilityMeasure (pathLaw m.ν m.F m.G z) :=
  (Measure.isProbabilityMeasure_map_iff (m.meas_path z).aemeasurable).mpr inferInstance

private instance paths_prob (μ : Measure E) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (m.paths μ) :=
  (Measure.isProbabilityMeasure_map_iff m.meas_Z.aemeasurable).mpr inferInstance

private lemma paths_real (μ : Measure E) {A : Set PathS}
    (hA : MeasurableSet A) : (m.paths μ).real A = ∫ z, m.chance A z ∂μ := by
  unfold paths
  rw [measureReal_def, Measure.map_apply m.meas_Z hA, Measure.prod_apply (m.meas_Z hA),
    ← integral_toReal (measurable_measure_prodMk_left (m.meas_Z hA)).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _)]
  exact integral_congr_ae (ae_of_all _ fun z => (m.chance_eq hA z).symm)

private lemma chance_bounds (A : Set PathS) (z : E) : m.chance A z ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ⟩

private lemma chance_int (μ : Measure E) [IsProbabilityMeasure μ] {A : Set PathS}
    (hA : MeasurableSet A) : Integrable (m.chance A) μ := by
  refine .of_bound (m.meas_chance hA).aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (m.chance_bounds A z).1]
  exact (m.chance_bounds A z).2

private lemma chance_step {A : Set PathS} (hA : MeasurableSet A) (z : E) :
    m.chance (shift ⁻¹' A) z = ∫ ξ, m.chance A (m.step z ξ) ∂m.ν := by
  have e := m.prefix_chance z 1 MeasurableSet.univ (fun _ _ _ => iff_of_true trivial trivial) hA
  rw [Set.univ_inter, Set.preimage_univ, setIntegral_univ,
    show (fun (q : PathS) j => q (1 + j)) = shift by funext q j; simp [shift, add_comm]] at e
  rw [e]
  have he := integral_map (μ := m.P) (measurable_pi_apply 0).aemeasurable
    ((m.meas_chance hA).comp (m.meas_step.comp
      (measurable_const (a := z) |>.prodMk measurable_id))).aestronglyMeasurable
  rw [show m.P.map (fun ω => ω 0) = m.ν from Measure.infinitePi_map_eval (fun _ : ℕ => m.ν) 0] at he
  exact he.symm

private lemma stationary_path {μ : Measure E} [IsProbabilityMeasure μ] (h : m.push μ = μ) :
    MeasurePreserving shift (m.paths μ) (m.paths μ) := by
  have hs : Measurable (shift (n := n) (k := k)) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  refine ⟨hs, ?_⟩
  ext A ha
  rw [Measure.map_apply hs ha]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (m.paths μ).real (shift ⁻¹' A) = (m.paths μ).real A
  rw [m.paths_real μ (hs ha), m.paths_real μ ha]
  have hp : MeasurePreserving (fun x : E × Ξ => m.step x.1 x.2) (μ.prod m.ν) μ := ⟨m.meas_step, h⟩
  have hi := hp.integrable_comp_of_integrable (m.chance_int μ ha)
  calc
    _ = ∫ p, m.chance A (m.step p.1 p.2) ∂μ.prod m.ν :=
      (integral_congr_ae (ae_of_all _ (m.chance_step ha))).trans (integral_prod _ hi).symm
    _ = ∫ z, m.chance A z ∂m.push μ :=
      (integral_map m.meas_step.aemeasurable (m.meas_chance ha).aestronglyMeasurable).symm
    _ = _ := by rw [h]

private lemma stationary_chance {μ : Measure E} [IsProbabilityMeasure μ] (h : m.push μ = μ)
    {A : Set PathS} (hA : MeasurableSet A) (hi : shift ⁻¹' A = A) :
    ∀ᵐ x ∂μ.prod m.ν, m.chance A (m.step x.1 x.2) = m.chance A x.1 := by
  let X := fun p : E × Ξ => m.chance A p.1
  let Y := fun p : E × Ξ => m.chance A (m.step p.1 p.2)
  have hb (z : E) : ‖m.chance A z‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (m.chance_bounds A z).1]
    exact (m.chance_bounds A z).2
  have mp (b c : E × Ξ → E) (h₁ : Measurable b) (h₂ : Measurable c) :
      Integrable (fun p => m.chance A (b p) * m.chance A (c p)) (μ.prod m.ν) := by
    refine .of_bound (((m.meas_chance hA).comp h₁).mul
      ((m.meas_chance hA).comp h₂)).aestronglyMeasurable (1 * 1) (ae_of_all _ fun p => ?_)
    rw [norm_mul]
    exact mul_le_mul (hb _) (hb _) (norm_nonneg _) zero_le_one
  have hx : Integrable (fun p => X p * X p) (μ.prod m.ν) := mp _ _ measurable_fst measurable_fst
  have hy : Integrable (fun p => Y p * Y p) (μ.prod m.ν) := mp _ _ m.meas_step m.meas_step
  have hxy : Integrable (fun p => X p * Y p) (μ.prod m.ν) := mp _ _ measurable_fst m.meas_step
  let r := ∫ z, m.chance A z * m.chance A z ∂μ
  have h1 : (∫ p, X p * X p ∂μ.prod m.ν) = r := by
    simpa [r, X] using integral_fun_fst (μ := μ) (ν := m.ν) (fun z => m.chance A z * m.chance A z)
  have h2 : (∫ p, Y p * Y p ∂μ.prod m.ν) = r := by
    have e := integral_map (μ := μ.prod m.ν) m.meas_step.aemeasurable
      ((m.meas_chance hA).mul (m.meas_chance hA)).aestronglyMeasurable
    rw [show (μ.prod m.ν).map (fun x => m.step x.1 x.2) = μ from h] at e
    exact e.symm
  have h3 : (∫ p, X p * Y p ∂μ.prod m.ν) = r := by
    rw [integral_prod _ hxy]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have he := m.chance_step hA z
    rw [hi] at he
    change (∫ ξ, m.chance A z * m.chance A (m.step z ξ) ∂m.ν) = m.chance A z * m.chance A z
    rw [integral_const_mul, ← he]
  let H := fun p => X p * X p + Y p * Y p - 2 * (X p * Y p)
  have hj : Integrable H (μ.prod m.ν) := (hx.add hy).sub (hxy.const_mul _)
  have hn : 0 ≤ᵐ[μ.prod m.ν] H := ae_of_all _ fun p => by
    change 0 ≤ X p * X p + Y p * Y p - 2 * (X p * Y p)
    nlinarith [sq_nonneg (X p - Y p)]
  have h0 : (∫ p, H p ∂μ.prod m.ν) = 0 := by
    unfold H
    rw [integral_sub (f := fun p => X p * X p + Y p * Y p) (hx.add hy) (hxy.const_mul _),
      integral_add hx hy, integral_const_mul, h1, h2, h3]
    ring
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn hj).mp h0] with p hp
  change Y p = X p
  change X p * X p + Y p * Y p - 2 * (X p * Y p) = 0 at hp
  nlinarith [sq_nonneg (X p - Y p)]

private lemma extreme_set {μ : Measure E} (h : μ ∈ m.boundary.extremePoints ℝ≥0∞)
    {s : Set E} (hs : MeasurableSet s)
    (he : ∀ᵐ p ∂μ.prod m.ν, m.step p.1 p.2 ∈ s ↔ p.1 ∈ s) : μ s = 0 ∨ μ s = 1 := by
  have := h.1.1
  have hB : MeasurableSet {z : E | minDensity z = 0} := by
    simp_rw [← m.R_zero]
    exact measurableSet_eq_fun m.cont_R.measurable measurable_const
  have mem {t : Set E} (ht : MeasurableSet t) (hp : μ t ≠ 0)
      (he : ∀ᵐ p ∂μ.prod m.ν, m.step p.1 p.2 ∈ t ↔ p.1 ∈ t) :
      ProbabilityTheory.cond μ t ∈ m.boundary := by
    have hi := ProbabilityTheory.cond_isProbabilityMeasure hp
    refine ⟨hi, ?_, (mem_ae_iff_prob_eq_one hB).mp
      (ProbabilityTheory.cond_absolutelyContinuous.ae_le ((mem_ae_iff_prob_eq_one hB).mpr h.1.2.2))⟩
    have heq : t ×ˢ (Set.univ : Set Ξ) =ᵐ[μ.prod m.ν] (fun p => m.step p.1 p.2) ⁻¹' t := by
      filter_upwards [he] with p h
      exact (and_iff_left (Set.mem_univ p.2)).trans h.symm
    have mp : MeasurePreserving (fun p : E × Ξ => m.step p.1 p.2) (μ.prod m.ν) μ :=
      ⟨m.meas_step, h.1.2.1⟩
    unfold push ProbabilityTheory.cond
    rw [Measure.prod_smul_left, Measure.restrict_prod_eq_prod_univ, Measure.restrict_congr_set heq]
    exact ((mp.restrict_preimage ht).smul_measure _).map_eq
  by_cases h0 : μ s = 0
  · exact .inl h0
  right
  by_cases hc : μ sᶜ = 0
  · simpa [hc] using measure_add_measure_compl (μ := μ) hs
  have hcond : ProbabilityTheory.cond μ s = μ := by
    refine h.2 (mem hs h0 he) (mem hs.compl hc (he.mono fun _ h => not_congr h))
      ⟨μ s, μ sᶜ, pos_iff_ne_zero.mpr h0, pos_iff_ne_zero.mpr hc,
        (measure_add_measure_compl hs).trans measure_univ, ?_⟩
    simp only [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel h0 (measure_ne_top μ s),
      ENNReal.mul_inv_cancel hc (measure_ne_top μ sᶜ), one_smul,
      Measure.restrict_add_restrict_compl hs]
  exact (congrArg (fun η : Measure E => η s) hcond.symm).trans
    (ProbabilityTheory.cond_apply_self h0 (measure_ne_top _ _))

private lemma extreme_chance {μ : Measure E} (h : μ ∈ m.boundary.extremePoints ℝ≥0∞)
    {A : Set PathS} (hA : MeasurableSet A) (hi : shift ⁻¹' A = A) :
    ∀ᵐ z ∂μ, m.chance A z = (m.paths μ).real A := by
  have := h.1.1
  let c := (m.paths μ).real A
  have hc : (∫ z, m.chance A z ∂μ) = c := (m.paths_real μ hA).symm
  have hm : MeasurableSet {z | c ≤ m.chance A z} :=
    measurableSet_le measurable_const (m.meas_chance hA)
  have he := m.stationary_chance h.1.2.1 hA hi
  have hu := m.extreme_set h hm (he.mono fun _ hh => by simp only [Set.mem_ofPred_eq, hh])
  have hu' : (∀ᵐ z ∂μ, m.chance A z ≤ c) ∨ (∀ᵐ z ∂μ, c ≤ m.chance A z) := by
    rcases hu with h0 | h1
    · have hz : ∀ᵐ z ∂μ, ¬ c ≤ m.chance A z := ae_iff.mpr (by simpa using h0)
      exact .inl (hz.mono fun _ h => le_of_not_ge h)
    · exact .inr ((mem_ae_iff_prob_eq_one hm).mpr h1)
  have hj := m.chance_int μ hA
  rcases hu' with hle | hge
  · have hz : (∫ z, c - m.chance A z ∂μ) = 0 := by
      rw [integral_sub (integrable_const _) hj, integral_const, probReal_univ,
        one_smul, hc, sub_self]
    exact ((integral_eq_zero_iff_of_nonneg_ae (hle.mono fun _ hz => sub_nonneg.mpr hz)
      ((integrable_const c).sub hj)).mp hz).mono fun _ he => (sub_eq_zero.mp he).symm
  · have hz : (∫ z, m.chance A z - c ∂μ) = 0 := by
      rw [integral_sub hj (integrable_const _), integral_const, probReal_univ,
        one_smul, hc, sub_self]
    exact ((integral_eq_zero_iff_of_nonneg_ae (hge.mono fun _ hz => sub_nonneg.mpr hz)
      (hj.sub (integrable_const c))).mp hz).mono fun _ he => sub_eq_zero.mp he

private lemma approx_prefix (μ : Measure PathS) [IsProbabilityMeasure μ] {A : Set PathS}
    (hA : MeasurableSet A) {ε : ℝ} (he : 0 < ε) :
    ∃ D : Set PathS, MeasurableSet D ∧ (∃ t, reads D t) ∧ μ.real (D \ A) + μ.real (A \ D) < ε := by
  let C := measurableCylinders (fun _ : ℕ => E)
  have hr : IsSetRing C := ⟨empty_mem_measurableCylinders _,
    fun _ _ => union_mem_measurableCylinders,
    fun _ _ => sdiff_mem_measurableCylinders⟩
  obtain ⟨D, hd, hε⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := μ) hr
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr
      (univ_mem_measurableCylinders _), by simp⟩ generateFrom_measurableCylinders.symm hA
    (ENNReal.ofReal_pos.mpr he)
  have hD := MeasurableSet.of_mem_measurableCylinders hd
  refine ⟨D, hD, ?_, ?_⟩
  · simp only [C, measurableCylinders_nat, Set.mem_iUnion, Set.mem_singleton_iff] at hd
    obtain ⟨t, B, _, rfl⟩ := hd
    refine ⟨t, fun q r hr => ?_⟩
    have h : (Finset.Iic t).restrict q = (Finset.Iic t).restrict r :=
      funext fun i => hr i (Finset.mem_Iic.mp i.property)
    exact iff_of_eq (congrArg (fun x => x ∈ B) h)
  · rw [← measureReal_symmDiff_eq hD hA]
    simpa [measureReal_def, ENNReal.toReal_ofReal he.le] using
      (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hε

private lemma full_of_lower {A : Set PathS} (hA : MeasurableSet A) (hi : shift ⁻¹' A = A)
    (z : E) {c : ℝ} (hc : 0 < c) (hu : ∀ t, ∀ᵐ ω ∂m.P, c ≤ m.chance A (m.Z z ω t)) :
    ∀ᵐ q ∂pathLaw m.ν m.F m.G z, q ∈ A := by
  let μ := pathLaw m.ν m.F m.G z
  have eq := shift_preimage hi
  rw [ae_iff]
  change μ Aᶜ = 0
  by_contra h
  have hp : 0 < μ.real Aᶜ := ENNReal.toReal_pos h (measure_ne_top _ _)
  let ε := c * μ.real Aᶜ / (1 + c)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨D, hd, ⟨t, ht⟩, hh⟩ := approx_prefix μ hA.compl he
  have h1 : μ.real Aᶜ ≤ μ.real D + μ.real (Aᶜ \ D) := by
    exact (measureReal_mono (show Aᶜ ⊆ D ∪ (Aᶜ \ D) by grind)).trans (measureReal_union_le _ _)
  have h2 : μ.real D * c ≤ μ.real (D \ Aᶜ) := by
    have hj : Integrable (fun ω => m.chance A (m.Z z ω t)) m.P :=
      (integrable_map_measure (m.meas_chance hA).aestronglyMeasurable
        (m.meas_time z t).aemeasurable).mp (m.chance_int (m.law z t) hA)
    have hle := setIntegral_mono_ae (s := m.Z z ⁻¹' D) (integrable_const c).integrableOn
      hj.integrableOn (hu t)
    have ep := m.prefix_chance z t hd ht hA
    rw [eq] at ep
    rw [setIntegral_const, smul_eq_mul, ← m.chance_eq hd z, ← ep] at hle
    rw [show D \ Aᶜ = D ∩ A by ext; simp]
    exact hle
  have h3 : ε * (1 + c) = c * μ.real Aᶜ := div_mul_cancel₀ _ (by positivity)
  have h4 : μ.real (Aᶜ \ D) < ε := by linarith [measureReal_nonneg (μ := μ) (s := D \ Aᶜ)]
  linarith [mul_le_mul_of_nonneg_right h1 hc.le, mul_lt_mul_of_pos_right h4 hc,
    measureReal_nonneg (μ := μ) (s := Aᶜ \ D)]

private lemma extreme_ergodic {μ : Measure E} (h : μ ∈ m.boundary.extremePoints ℝ≥0∞) :
    IsErgodicInvariant m.ν m.F m.G μ := by
  have := h.1.1
  have hs := m.stationary_path h.1.2.1
  refine ⟨inferInstance, h.1.2.1, Ergodic.of_preimage_eq hs ?_⟩
  intro A hA hi
  change EventuallyEmptyOrUniv A (ae (m.paths μ))
  rw [eventuallyEmptyOrUniv_iff]
  by_cases h0 : m.paths μ A = 0
  · right
    simpa [ae_iff] using h0
  left
  let c := (m.paths μ).real A
  have hc : 0 < c := ENNReal.toReal_pos h0 (measure_ne_top _ _)
  have ht (t : ℕ) : ∀ᵐ q ∂m.paths μ, m.chance A (q t) = c := by
    induction t with
    | zero =>
      apply (ae_map_iff m.meas_Z.aemeasurable
        (measurableSet_eq_fun ((m.meas_chance hA).comp (measurable_pi_apply 0))
          measurable_const)).mpr
      exact Measure.quasiMeasurePreserving_fst.ae (m.extreme_chance h hA hi)
    | succ t ih => exact hs.quasiMeasurePreserving.ae ih
  have hu : ∀ᵐ z ∂μ, ∀ t, ∀ᵐ ω ∂m.P, c ≤ m.chance A (m.Z z ω t) := by
    apply ae_all_iff.mpr
    intro t
    exact Measure.ae_ae_of_ae_prod ((ae_of_ae_map m.meas_Z.aemeasurable (ht t)).mono
      fun _ he => he.ge)
  obtain ⟨z, hz, he⟩ := (hu.and (m.extreme_chance h hA hi)).exists
  have hp : pathLaw m.ν m.F m.G z A = 1 :=
    (mem_ae_iff_prob_eq_one hA).mp (m.full_of_lower hA hi z hc hz)
  apply (mem_ae_iff_prob_eq_one hA).mpr
  rw [← ENNReal.toReal_eq_one_iff]
  change (m.paths μ).real A = 1
  rw [← he, chance, measureReal_def, hp, ENNReal.toReal_one]

private lemma negative_score {μ : Measure E} (h : μ ∈ m.boundary.extremePoints ℝ≥0∞) :
    m.score μ < 0 := by
  have he := m.extreme_ergodic h
  have hg (z : E) : m.g z = ∑ i, m.a i * meanLogFitness m.ν m.F z i := by
    unfold g f meanLogFitness
    rw [integral_finsetSum _ (fun i _ => (m.logInt z i).const_mul (m.a i))]
    simp_rw [integral_const_mul]
  have hs : m.score μ = (m.γ / ∑ i, m.p i) * ∑ i, m.p i * invasionRate m.ν m.F μ i := by
    unfold score
    simp_rw [hg]
    rw [integral_finsetSum _ (fun i _ => (m.invInt μ he i).const_mul (m.a i)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, a, mul_assoc, invasionRate]
  rw [hs]
  exact mul_neg_of_pos_of_neg (div_pos m.hγ m.sum_pos) (m.neg μ he h.1.2.2)

private lemma max_score : ∃ d : ℝ, 0 < d ∧ ∀ μ ∈ m.boundary, m.score μ ≤ -4 * d := by
  let : NeZero n := ⟨m.hn.ne'⟩
  have h0 : m.R 0 = 0 := by
    apply (m.R_zero _).mpr
    simp [minDensity]
  obtain ⟨ν, hν, _⟩ := m.limit_boundary (z := fun _ => 0) (t := fun i => i + 1)
    (tendsto_add_atTop_nat 1) (fun _ => Nat.succ_pos _) (M := m.v 0) (fun _ => le_rfl)
    (by simp [h0])
  let C := {μ : ProbabilityMeasure E | (μ : Measure E) ∈ m.boundary}
  have hc : ContinuousOn (fun μ : ProbabilityMeasure E => m.score μ) C :=
    (m.continuous_score m.B).mono (fun _ h => m.boundary_mem h)
  obtain ⟨η, hη, hmax⟩ := m.boundary_compact.exists_isMaxOn ⟨⟨ν, hν.1⟩, hν⟩ hc
  have hle (μ : Measure E) (hm : μ ∈ m.boundary) : m.score μ ≤ m.score η :=
    hmax (show (⟨μ, hm.1⟩ : ProbabilityMeasure E) ∈ C from hm)
  let face := {μ ∈ m.boundary | m.score μ = m.score η}
  have hcomp : IsCompact {μ : ProbabilityMeasure E | (μ : Measure E) ∈ face} := by
    refine m.boundary_compact.of_isClosed_subset (IsSeqClosed.isClosed ?_) fun _ h => h.1
    intro u μ hu h
    have hmem : μ ∈ C := m.boundary_compact.isClosed.mem_of_tendsto h
      (.of_forall fun i => (hu i).1)
    refine ⟨hmem, tendsto_nhds_unique ((hc μ hmem).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨h, .of_forall fun i => (hu i).1⟩)) ?_⟩
    exact tendsto_const_nhds.congr fun i => (hu i).2.symm
  have hg (μ : Measure E) (hμ : μ ∈ m.boundary) : Integrable m.g μ := by
    have := hμ.1
    exact (m.growth_int μ (m.stationary_moment μ hμ.2.1).1).1
  have hface : IsExtreme ℝ≥0∞ m.boundary face := by
    refine ⟨fun _ h => h.1, ?_⟩
    rintro x hx y hy _ ⟨_, he⟩ ⟨a, b, ha, hb, hab, rfl⟩
    have hfa : a ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans_eq hab)
    have hfb : b ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans_eq hab)
    have heq : a.toReal + b.toReal = 1 := by
      rw [← ENNReal.toReal_add hfa hfb, hab, ENNReal.toReal_one]
    have he' : a.toReal * m.score x + b.toReal * m.score y = m.score η := by
      unfold score at *
      rw [integral_add_measure ((hg _ hx).smul_measure hfa) ((hg _ hy).smul_measure hfb),
        integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul] at he
      exact he
    refine ⟨hx, le_antisymm (hle _ hx) (le_of_not_gt fun hlt => ?_)⟩
    have hax := mul_lt_mul_of_pos_left hlt (ENNReal.toReal_pos ha.ne' hfa)
    have hby := mul_le_mul_of_nonneg_left (hle _ hy) (ENNReal.toReal_nonneg (a := b))
    nlinarith [congrArg (fun r : ℝ => r * m.score η) heq]
  obtain ⟨μ, hμ, _⟩ := MathlibExt.Dynamics.Ergodic.exists_mem_extremePoints_forall_integral_le
    (s := face) (fun _ h => h.1.1) hcomp ⟨η, hη, rfl⟩ 0
  have hn := m.negative_score (hface.extremePoints_subset_extremePoints hμ)
  have e : m.score μ = m.score η := hμ.1.2
  exact ⟨-m.score η / 4, by linarith, fun ν h => by linarith [hle _ h]⟩

private def Negative (d : ℝ) := ∀ μ ∈ m.boundary, m.score μ ≤ -4 * d

private lemma uniform_drift {d : ℝ} (hd : 0 < d) (h : m.Negative d) (M : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∃ δ : ℝ, 0 < δ ∧ ∀ z, m.v z ≤ M → m.R z < δ →
      (∫ ω, m.S z t ω ∂m.P) ≤ -3 * d * t := by
  by_contra hn
  rw [not_eventually] at hn
  have hbad (i : ℕ) : ∃ t, i + 1 ≤ t ∧ ∃ z, m.v z ≤ M ∧
      m.K ^ t * m.R z ≤ 1 / ((i : ℝ) + 1) ∧ -3 * d < m.score (m.avg z t) := by
    obtain ⟨t, ht, hf⟩ := frequently_atTop.mp hn (i + 1)
    push Not at hf
    have hk : 0 < m.K ^ t := pow_pos (zero_lt_one.trans_le m.K_one) _
    obtain ⟨z, hz, hr, hb⟩ := hf (1 / ((i : ℝ) + 1) / m.K ^ t) (by positivity)
    have ht' : 0 < t := by omega
    refine ⟨t, ht, z, hz, ((lt_div_iff₀' hk).mp hr).le, ?_⟩
    rw [← (m.avg_score z ht').2]
    exact (lt_div_iff₀ (by positivity)).mpr hb
  choose t ht z hz hr hs using hbad
  have ht' : Tendsto t atTop atTop := tendsto_atTop_mono ht (tendsto_add_atTop_nat 1)
  have hc := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    (fun i => mul_nonneg (pow_nonneg (zero_le_one.trans m.K_one) (t i)) (m.R_nonneg (z i))) hr
  obtain ⟨μ, hμ, u, _, hu⟩ := m.limit_boundary ht' (fun i => (Nat.succ_pos i).trans_le (ht i)) hz hc
  have hh := ge_of_tendsto hu (.of_forall fun i => (hs (u i)).le)
  linarith [h μ hμ]

/- Small powers of the weighted density. -/
private def U (q : ℝ) (z : E) := m.W z ^ q
private def success (q r : ℝ) : Set PathS :=
  {w | ∃ M : ℝ, ∀ t : ℕ, r ^ t * m.U q (w t) ≤ M}

private lemma exp_estimate {q : ℝ} (hq : 0 < q) (h : q ≤ 1 / 2) (y : ℝ) :
    Real.exp (q * y) ≤ 1 + q * y + q ^ 2 * (y ^ 2 + 16 * Real.exp y) := by
  have ha : 0 ≤ q ^ 2 * Real.exp y := by positivity
  by_cases hs : |q * y| ≤ 1
  · have h' := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hs)
    nlinarith only [ha, h']
  rcases lt_or_ge (q * y) 0 with hn | hn
  · rw [abs_of_neg hn] at hs
    have hl : 0 ≤ q * y * (q * y + 1) := mul_nonneg_of_nonpos_of_nonpos hn.le (by linarith)
    nlinarith only [ha, hl, Real.exp_le_one_iff.mpr hn.le]
  rw [abs_of_nonneg hn] at hs
  have hy : 0 ≤ y := nonneg_of_mul_nonneg_right hn hq
  have he : Real.exp (q * y) ≤ Real.exp (y / 2) := Real.exp_le_exp.mpr (by nlinarith)
  have hy2 := sq_le_exp (y / 2)
  rw [abs_of_nonneg (by positivity)] at hy2
  have h1 : 1 ≤ (q * y) ^ 2 := by nlinarith
  have h2 : Real.exp (q * y) ≤ q ^ 2 * (16 * Real.exp y) := by
    calc
      _ ≤ (q * y) ^ 2 * Real.exp (y / 2) := he.trans (le_mul_of_one_le_left (Real.exp_pos _).le h1)
      _ = q ^ 2 * (y ^ 2 * Real.exp (y / 2)) := by ring
      _ ≤ q ^ 2 * (16 * Real.exp (y / 2) * Real.exp (y / 2)) := by
        gcongr; linarith
      _ = _ := by rw [mul_assoc 16, ← Real.exp_add, add_halves]
  nlinarith only [h2, hn, sq_nonneg (q * y)]

private lemma path_moment (z : E) (t : ℕ) :
    Integrable (fun ω => m.v (m.Z z ω t)) m.P ∧
    (∫ ω, m.v (m.Z z ω t) ∂m.P) ≤ m.ρ ^ t * m.v z + m.B :=
  map_le (m.meas_time z t) rfl m.meas_v (m.moment z t)

private lemma D_exp (z : E) (t : ℕ) (ω : Ω) :
    Real.exp (m.D z t ω) = Real.exp (m.S z t ω) * m.v (m.Z z ω t) / m.v z := by
  rw [D, Real.exp_sub, Real.exp_add, Real.exp_log (m.v_pos _), Real.exp_log (m.v_pos _)]

private lemma log_v_sq (z : E) : Real.log (m.v z) ^ 2 ≤ 4 * m.v z := by
  simpa [abs_of_nonneg (Real.log_nonneg (show 1 ≤ m.v z from m.lower z)), Real.exp_log (m.v_pos z)]
    using sq_le_exp (Real.log (m.v z))

private lemma D_bounds (t : ℕ) (M : ℝ) : ∃ L : ℝ, ∀ z, m.v z ≤ M →
    Integrable (m.D z t) m.P ∧ Integrable (fun ω => m.D z t ω ^ 2) m.P ∧
    Integrable (fun ω => Real.exp (m.D z t ω)) m.P ∧
    (∫ ω, m.D z t ω ∂m.P) ≤ (∫ ω, m.S z t ω ∂m.P) + M + m.B ∧
    (∫ ω, (m.D z t ω ^ 2 + 16 * Real.exp (m.D z t ω)) ∂m.P) ≤ L := by
  refine ⟨40 * (m.K ^ t * M) + 12 * M, fun z hz => ?_⟩
  let X := fun ω => m.v (m.Z z ω t) * Real.exp |m.S z t ω|
  obtain ⟨ix, ex⟩ := m.weight_int z t
  have vx (ω : Ω) : m.v (m.Z z ω t) ≤ X ω := le_mul_of_one_le_right (m.v_pos _).le
    (Real.one_le_exp (abs_nonneg _))
  have sx (ω : Ω) : Real.exp |m.S z t ω| ≤ X ω := le_mul_of_one_le_left
    (Real.exp_pos _).le (m.lower _)
  have s2 (ω : Ω) : m.S z t ω ^ 2 ≤ 4 * X ω := (sq_le_exp _).trans
    (mul_le_mul_of_nonneg_left (sx ω) (by norm_num))
  have d2 (ω : Ω) : m.D z t ω ^ 2 ≤ 24 * X ω + 12 * M := by
    have l := m.log_v_sq (m.Z z ω t)
    have a := m.log_v_sq z
    unfold D
    nlinarith only [s2 ω, hz, vx ω, l, a,
      sq_nonneg (m.S z t ω - Real.log (m.v (m.Z z ω t))),
      sq_nonneg (m.S z t ω + Real.log (m.v z)),
      sq_nonneg (Real.log (m.v (m.Z z ω t)) + Real.log (m.v z))]
  have de (ω : Ω) : Real.exp (m.D z t ω) ≤ X ω := by
    rw [m.D_exp, mul_comm]
    exact (div_le_self (mul_nonneg (m.v_pos _).le (Real.exp_pos _).le) (m.lower z)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_abs_self _)) (m.v_pos _).le)
  have md : Measurable (m.D z t) := ((m.meas_S z t).add
    (m.meas_v.comp (m.meas_time z t)).log).sub measurable_const
  have i2 := ((ix.const_mul 24).add (integrable_const (12 * M))).mono_nonneg
    (md.pow_const 2).aestronglyMeasurable (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ d2)
  have id' := int_of_sq md i2
  have ie := ix.mono_nonneg md.exp.aestronglyMeasurable (ae_of_all _ fun _ => (Real.exp_pos _).le)
    (ae_of_all _ de)
  refine ⟨id', i2, ie, ?_, ?_⟩
  · have is' := int_of_sq (m.meas_S z t) ((ix.const_mul 4).mono_nonneg
      ((m.meas_S z t).pow_const 2).aestronglyMeasurable (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ s2))
    obtain ⟨iv, hv⟩ := m.path_moment z t
    have hl (ω : Ω) : m.D z t ω ≤ m.S z t ω + m.v (m.Z z ω t) := by
      unfold D
      linarith [Real.log_le_self (m.v_pos (m.Z z ω t)).le, Real.log_nonneg (m.lower z)]
    refine (integral_mono id' (is'.add iv) hl).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add is' iv]
    linarith [mul_le_of_le_one_left (m.v_pos z).le (pow_le_one₀ (n := t) m.hρ.1.le m.hρ.2.le)]
  · have h (ω : Ω) : m.D z t ω ^ 2 + 16 * Real.exp (m.D z t ω) ≤ 40 * X ω + 12 * M := by
      linarith [d2 ω, de ω]
    refine (integral_mono (i2.add (ie.const_mul 16)) ((ix.const_mul 40).add
      (integrable_const (12 * M))) h).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (ix.const_mul 40) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
    linarith [mul_le_mul_of_nonneg_left hz (pow_nonneg (zero_le_one.trans m.K_one) t)]

private lemma W_nonneg (z : E) : 0 ≤ m.W z := mul_nonneg (m.v_pos z).le (m.R_nonneg z)
private lemma U_nonneg (q : ℝ) (z : E) : 0 ≤ m.U q z := Real.rpow_nonneg (m.W_nonneg z) _
private lemma meas_U (q : ℝ) : Measurable (m.U q) := m.meas_W.pow_const q

private lemma jensen {q : ℝ} (hq : 0 < q) (hl : q ≤ 1) {w : Ω → ℝ} (hm : Measurable w)
    (hn : ∀ ω, 0 ≤ w ω) (hi : Integrable w m.P) :
    Integrable (fun ω => w ω ^ q) m.P ∧ (∫ ω, w ω ^ q ∂m.P) ≤ (∫ ω, w ω ∂m.P) ^ q := by
  have h (ω : Ω) : w ω ^ q ≤ w ω + 1 := by
    rcases le_total 1 (w ω) with hw | hw
    · exact (Real.rpow_le_self_of_one_le hw hl).trans (le_add_of_nonneg_right zero_le_one)
    · exact (Real.rpow_le_one (hn ω) hw hq.le).trans (le_add_of_nonneg_left (hn ω))
  have hj := (hi.add (integrable_const (1 : ℝ))).mono_nonneg (hm.pow_const q).aestronglyMeasurable
    (ae_of_all _ fun ω => Real.rpow_nonneg (hn ω) q) (ae_of_all _ h)
  exact ⟨hj, (Real.concaveOn_rpow hq.le hl).le_map_integral
    (Real.continuous_rpow_const hq.le).continuousOn isClosed_Ici (ae_of_all _ hn) hi hj⟩

private lemma global_bound {q : ℝ} (hq : 0 < q) (hl : q ≤ 1) (z : E) (t : ℕ) :
    Integrable (fun ω => m.U q (m.Z z ω t)) m.P ∧
    (∫ ω, m.U q (m.Z z ω t) ∂m.P) ≤ m.K ^ t * m.U q z := by
  obtain ⟨ix, hx⟩ := m.weight_int z t
  have hm := m.meas_W.comp (m.meas_time z t)
  have hb (ω : Ω) : m.W (m.Z z ω t) ≤
      m.R z * (m.v (m.Z z ω t) * Real.exp |m.S z t ω|) := by
    unfold W
    rw [m.R_eq, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (le_abs_self _)) (m.v_pos _).le) (m.R_nonneg _)
  have hi := (ix.const_mul (m.R z)).mono_nonneg hm.aestronglyMeasurable
    (ae_of_all _ fun _ => m.W_nonneg _) (ae_of_all _ hb)
  have hw : (∫ ω, m.W (m.Z z ω t) ∂m.P) ≤ m.K ^ t * m.W z := by
    refine (integral_mono hi (ix.const_mul _) hb).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hx (m.R_nonneg z)).trans_eq (by unfold W; ring)
  obtain ⟨hu, he⟩ := m.jensen hq hl hm (fun _ => m.W_nonneg _) hi
  refine ⟨hu, he.trans
    ((Real.rpow_le_rpow (integral_nonneg fun _ => m.W_nonneg _) hw hq.le).trans ?_)⟩
  rw [Real.mul_rpow (pow_nonneg (zero_le_one.trans m.K_one) _) (m.W_nonneg z)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (one_le_pow₀ m.K_one) hl)
    (m.U_nonneg q z)

private lemma high_bound {q M : ℝ} (hq : 0 < q) (hl : q ≤ 1) (hM : 0 < M) (z : E)
    (hz : M < m.v z) : (∫ ω, m.U q (m.Z z ω 1) ∂m.P) ≤ (m.ρ + m.C / M) ^ q * m.U q z := by
  have hm := m.meas_W.comp (m.meas_time z 1)
  have h := m.one_step z 0
  have hb := map_le (μ := m.P) (measurable_pi_apply 0)
    (Measure.infinitePi_map_eval (fun _ : ℕ => m.ν) 0)
    (((m.meas_v.comp m.meas_step).comp (measurable_const.prodMk measurable_id)).mul
      (exp_abs_meas (measurable_const.add
        (m.meas_f.comp (measurable_const.prodMk measurable_id))))) h
  have he (ω : Ω) : m.W (m.Z z ω 1) ≤
      m.R z * (m.v (m.step z (ω 0)) * Real.exp |0 + m.f z (ω 0)|) := by
    change m.W (m.step z (ω 0)) ≤ _
    rw [W, m.R_step, zero_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_abs_self _))
      (m.v_pos _).le) (m.R_nonneg _)
  have hi := (hb.1.const_mul (m.R z)).mono_nonneg hm.aestronglyMeasurable
    (ae_of_all _ fun _ => m.W_nonneg _) (ae_of_all _ he)
  have hj : (∫ ω, m.W (m.Z z ω 1) ∂m.P) ≤ (m.ρ + m.C / M) * m.W z := by
    refine (integral_mono hi (hb.1.const_mul _) he).trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hb.2 (m.R_nonneg z)).trans ?_
    rw [abs_zero, Real.exp_zero, mul_one, W, ← mul_assoc, mul_comm (m.R z)]
    refine mul_le_mul_of_nonneg_right ?_ (m.R_nonneg _)
    rw [add_mul]
    exact add_le_add le_rfl (by rw [div_mul_eq_mul_div, le_div_iff₀ hM]; gcongr; exact m.hC.le)
  refine (m.jensen hq hl hm (fun _ => m.W_nonneg _) hi).2.trans
    ((Real.rpow_le_rpow (integral_nonneg fun _ => m.W_nonneg _) hj hq.le).trans_eq ?_)
  exact Real.mul_rpow (add_nonneg m.hρ.1.le (div_nonneg m.hC.le hM.le)) (m.W_nonneg _)

private lemma U_eq (z : E) (t : ℕ) (ω : Ω) (q : ℝ) :
    m.U q (m.Z z ω t) = m.U q z * Real.exp (q * m.D z t ω) := by
  have h : m.W (m.Z z ω t) = m.W z * Real.exp (m.D z t ω) := by
    rw [W, m.R_eq, W, m.D_exp]
    have hv := (m.v_pos z).ne'
    field_simp
  rw [U, h, Real.mul_rpow (m.W_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul, mul_comm q]
  rfl

private lemma low_bound {d : ℝ} (hd : 0 < d) (h : m.Negative d) (M : ℝ) :
    ∃ T : ℕ, 0 < T ∧ ∃ δ q : ℝ, 0 < δ ∧ 0 < q ∧ q ≤ 1 ∧ ∀ z, m.v z ≤ M → m.R z < δ →
      (∫ ω, m.U q (m.Z z ω T) ∂m.P) ≤ (1 - q / 2) * m.U q z := by
  have ht : Tendsto (fun t : ℕ => 3 * d * (t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  obtain ⟨T, hT, hle, δ, hδ, hD⟩ := ((eventually_gt_atTop 0).and
    ((ht.eventually (eventually_ge_atTop (M + m.B + 1))).and (m.uniform_drift hd h M))).exists
  obtain ⟨L, hL⟩ := m.D_bounds T M
  let q := 1 / (2 * (|L| + 1))
  have hq : 0 < q := by unfold q; positivity
  have he : q * (2 * (|L| + 1)) = 1 := div_mul_cancel₀ _ (by positivity)
  have hq' : q ≤ 1 / 2 := by nlinarith [abs_nonneg L]
  have hqL : q * L ≤ 1 / 2 := by nlinarith [le_abs_self L]
  refine ⟨T, hT, δ, q, hδ, hq, by linarith, ?_⟩
  intro z hv hz
  obtain ⟨iD, i2, ie, h1, h2⟩ := hL z hv
  have hmean : (∫ ω, m.D z T ω ∂m.P) ≤ -1 := by linarith [hD z hv hz]
  let Y := fun ω => m.D z T ω ^ 2 + 16 * Real.exp (m.D z T ω)
  have iY : Integrable Y m.P := i2.add (ie.const_mul _)
  have ix : Integrable (fun ω => 1 + q * m.D z T ω) m.P :=
    (integrable_const _).add (iD.const_mul q)
  have hu : (∫ ω, Real.exp (q * m.D z T ω) ∂m.P) ≤ 1 - q / 2 := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le)
      (ix.add (iY.const_mul (q ^ 2)))
      (ae_of_all _ fun ω => exp_estimate hq hq' (m.D z T ω))).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add ix (iY.const_mul _), integral_add (integrable_const _) (iD.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
    change (∫ ω, Y ω ∂m.P) ≤ L at h2
    nlinarith only [mul_le_mul_of_nonneg_left hmean hq.le,
      mul_le_mul_of_nonneg_left hqL hq.le, mul_le_mul_of_nonneg_left h2 (sq_nonneg q)]
  simp_rw [m.U_eq]
  rw [integral_const_mul, mul_comm (1 - q / 2)]
  exact mul_le_mul_of_nonneg_left hu (m.U_nonneg _ _)

private def Contracts (T : ℕ) (q r H b : ℝ) :=
  ∀ z, m.U q z ≤ H → ∃ t : ℕ, 0 < t ∧ t ≤ T ∧
    r ^ t * (∫ ω, m.U q (m.Z z ω t) ∂m.P) ≤ b * m.U q z

private lemma contraction {d : ℝ} (hd : 0 < d) (h : m.Negative d) :
    ∃ (T : ℕ) (q r H b : ℝ), 0 < q ∧ q ≤ 1 ∧ 1 < r ∧ 0 < H ∧ b < 1 ∧
      m.Contracts T q r H b := by
  let M := m.B + 1
  have hM : 0 < M := add_pos m.B_pos one_pos
  have hρ : m.ρ + m.C / M < 1 := by
    rw [← lt_sub_iff_add_lt', div_lt_iff₀ hM]
    unfold M
    linarith [m.B_eq, m.hρ.2]
  obtain ⟨T, hT, δ, q, hδ, hq, hq', hlow⟩ := m.low_bound hd h M
  let a := (m.ρ + m.C / M) ^ q
  have ha : a < 1 := Real.rpow_lt_one (add_nonneg m.hρ.1.le (div_nonneg m.hC.le hM.le)) hρ hq
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 1, r * a < 1 := by
    exact (show Continuous (fun r : ℝ => r * a) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa using ha))
  have h2 : ∀ᶠ r : ℝ in 𝓝[>] 1, r ^ T * (1 - q / 2) < 1 := by
    have hf : Continuous (fun r : ℝ => r ^ T * (1 - q / 2)) := by fun_prop
    exact hf.continuousWithinAt.eventually
      (gt_mem_nhds (by simp; linarith))
  obtain ⟨r, hro, ha', hb'⟩ := ((eventually_mem_nhdsWithin (s := Set.Ioi (1 : ℝ))).and
    (h1.and h2)).exists
  have hr : 1 < r := hro
  have hr0 := (zero_lt_one.trans hr).le
  refine ⟨T, q, r, (δ / 2) ^ q, max (r * a) (r ^ T * (1 - q / 2)), hq, hq', hr,
    Real.rpow_pos_of_pos (by positivity) _, max_lt ha' hb', ?_⟩
  intro z hz
  rcases le_or_gt (m.v z) M with hv | hv
  · have hR : m.R z < δ := lt_of_le_of_lt ((m.R_le z).trans
      ((Real.rpow_le_rpow_iff (m.W_nonneg z) (by positivity : 0 ≤ δ / 2) hq).mp hz)) (by linarith)
    refine ⟨T, hT, le_rfl, (mul_le_mul_of_nonneg_left (hlow z hv hR) (pow_nonneg hr0 T)).trans ?_⟩
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (m.U_nonneg _ _)
  · refine ⟨1, one_pos, hT, ?_⟩
    rw [pow_one]
    refine (mul_le_mul_of_nonneg_left (m.high_bound hq hq' hM z hv) hr0).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (m.U_nonneg _ _)

private def breach (q r h : ℝ) (N : ℕ) : Set PathS :=
  {w | ∃ t ≤ N, h < r ^ t * m.U q (w t)}

private lemma breach_meas (q r h : ℝ) (N : ℕ) : MeasurableSet (m.breach q r h N) := by
  have he : m.breach q r h N = ⋃ t ≤ N, {w : PathS | h < r ^ t * m.U q (w t)} := by
    ext w; simp [breach]
  rw [he]
  exact MeasurableSet.biUnion (Set.to_countable _) fun t _ =>
    measurableSet_lt measurable_const
      (measurable_const.mul ((m.meas_U q).comp (measurable_pi_apply t)))

private lemma shift_chance (z : E) (t : ℕ) {A : Set PathS} (hA : MeasurableSet A) :
    m.chance ((fun w j => w (t + j)) ⁻¹' A) z = ∫ ω, m.chance A (m.Z z ω t) ∂m.P := by
  simpa using m.prefix_chance z t MeasurableSet.univ (fun _ _ _ => iff_of_true trivial trivial) hA

private lemma breach_bound {T : ℕ} {q r H b : ℝ} (hq : 0 < q) (hl : q ≤ 1)
    (hr : 1 < r) (hb : b < 1) (hc : m.Contracts T q r H b) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (N : ℕ) (h : ℝ), 0 < h → h ≤ H → ∀ z,
      h * m.chance (m.breach q r h N) z ≤ L * m.U q z := by
  have hr0 := zero_lt_one.trans hr
  have hK := zero_le_one.trans m.K_one
  let C := ∑ i ∈ Finset.range T, r ^ i * m.K ^ i
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => by positivity
  let L := 1 + C / (1 - b)
  have hl' := sub_pos.mpr hb
  have hL : 1 ≤ L := le_add_of_nonneg_right (div_nonneg hC hl'.le)
  have hL0 := zero_le_one.trans hL
  have hbudget : C + L * b ≤ L := by
    have he : (L - 1) * (1 - b) = C := by
      unfold L
      rw [add_sub_cancel_left, div_mul_cancel₀ _ hl'.ne']
    linarith
  refine ⟨L, hL, ?_⟩
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro h hh hH z
    have hpm := m.path_prob z
    by_cases hz : m.U q z ≤ h
    case neg =>
      exact (mul_le_of_le_one_right hh.le (m.chance_bounds _ _).2).trans
        ((le_of_not_ge hz).trans (le_mul_of_one_le_left (m.U_nonneg _ _) hL))
    obtain ⟨t, ht, htT, hstep⟩ := hc z (hz.trans hH)
    let D := fun i : ℕ => {w : PathS | h < r ^ i * m.U q (w i)}
    let early := ⋃ i ∈ Finset.range T, D i
    have hsmall : h * m.chance early z ≤ C * m.U q z := by
      refine (mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le (Finset.range T) D)
        hh.le).trans ?_
      unfold C
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have hd : MeasurableSet (D i) := measurableSet_lt measurable_const
        (measurable_const.mul ((m.meas_U q).comp (measurable_pi_apply i)))
      change h * m.chance (D i) z ≤ _
      rw [m.chance_eq hd]
      obtain ⟨hu, he⟩ := m.global_bound hq hl z i
      have hm := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun _ => mul_nonneg (pow_nonneg hr0.le i) (m.U_nonneg q _))
        (hu.const_mul (r ^ i)) h
      rw [integral_const_mul] at hm
      have hs : m.Z z ⁻¹' D i ⊆ {ω | h ≤ r ^ i * m.U q (m.Z z ω i)} := fun ω hw =>
        (show h < r ^ i * m.U q (m.Z z ω i) from hw).le
      exact (mul_le_mul_of_nonneg_left (measureReal_mono hs) hh.le).trans
        (hm.trans ((mul_le_mul_of_nonneg_left he (pow_nonneg hr0.le i)).trans_eq
          (mul_assoc ..).symm))
    by_cases hn : N < t
    · have hs : m.breach q r h N ⊆ early := by
        rintro w ⟨i, hi, he⟩
        exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (by omega), he⟩
      have hp : 0 ≤ b * m.U q z := le_trans
        (mul_nonneg (pow_nonneg hr0.le _) (integral_nonneg fun _ => m.U_nonneg _ _)) hstep
      refine (mul_le_mul_of_nonneg_left (measureReal_mono hs (measure_ne_top _ _)) hh.le).trans
        (hsmall.trans ?_)
      have h := mul_le_mul_of_nonneg_right hbudget (m.U_nonneg q z)
      rw [add_mul, mul_assoc] at h
      exact (le_add_of_nonneg_right (mul_nonneg hL0 hp)).trans h
    let a := h / r ^ t
    have ha : 0 < a := by unfold a; positivity
    have haH : a ≤ H := (div_le_self hh.le (one_le_pow₀ hr.le)).trans hH
    let A := m.breach q r a (N - t)
    let late := (fun (w : PathS) j => w (t + j)) ⁻¹' A
    have hs : m.breach q r h N ⊆ early ∪ late := by
      rintro w ⟨i, hi, he⟩
      by_cases hj : i < t
      · exact .inl (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (by omega), he⟩)
      right
      refine ⟨i - t, by omega, ?_⟩
      change h / r ^ t < r ^ (i - t) * m.U q (w (t + (i - t)))
      rw [div_lt_iff₀' (by positivity), ← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
      exact he
    have hlate : h * m.chance late z ≤ L * b * m.U q z := by
      have hA : MeasurableSet A := m.breach_meas _ _ _ _
      have hi : Integrable (fun ω => m.chance A (m.Z z ω t)) m.P :=
        (integrable_map_measure (m.meas_chance hA).aestronglyMeasurable
          (m.meas_time z t).aemeasurable).mp (m.chance_int (m.law z t) hA)
      have aux := integral_mono (hi.const_mul a) ((m.global_bound hq hl z t).1.const_mul L)
        (fun ω => ih (N - t) (by omega) a ha haH (m.Z z ω t))
      rw [integral_const_mul, integral_const_mul] at aux
      have eq : h = r ^ t * a := (mul_div_cancel₀ _ (pow_pos hr0 t).ne').symm
      change h * m.chance ((fun w j => w (t + j)) ⁻¹' A) z ≤ _
      rw [m.shift_chance z t hA, eq, mul_assoc]
      refine (mul_le_mul_of_nonneg_left aux (pow_nonneg hr0.le _)).trans ?_
      rw [mul_left_comm, mul_assoc]
      exact mul_le_mul_of_nonneg_left hstep hL0
    have htotal : m.chance (m.breach q r h N) z ≤ m.chance early z + m.chance late z :=
      (measureReal_mono hs).trans (measureReal_union_le _ _)
    refine (mul_le_mul_of_nonneg_left htotal hh.le).trans ?_
    rw [mul_add]
    refine (add_le_add hsmall hlate).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hbudget (m.U_nonneg _ _)

private lemma success_meas (q r : ℝ) : MeasurableSet (m.success q r) := by
  have he : m.success q r = ⋃ i : ℕ, ⋂ t : ℕ, {w : PathS | r ^ t * m.U q (w t) ≤ i} := by
    ext w
    simp only [success, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨L, hL⟩
      obtain ⟨i, hi⟩ := exists_nat_ge L
      exact ⟨i, fun t => (hL t).trans hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, hi⟩
  rw [he]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun t => measurableSet_le
    (measurable_const.mul ((m.meas_U q).comp (measurable_pi_apply t))) measurable_const

private lemma success_shift (q : ℝ) {r : ℝ} (hr : 1 < r) :
    shift ⁻¹' m.success q r = m.success q r := by
  have hr0 := zero_lt_one.trans hr
  ext w
  constructor
  · rintro ⟨M, h⟩
    refine ⟨max (m.U q (w 0)) (r * M), ?_⟩
    rintro (_ | t)
    · simp
    · rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left (h t) hr0.le).trans (le_max_right _ _)
  · rintro ⟨M, h⟩
    refine ⟨M / r, fun t => (le_div_iff₀' hr0).mpr ?_⟩
    rw [← mul_assoc, ← pow_succ']
    exact h (t + 1)

private lemma local_success {d : ℝ} (hd : 0 < d) (h : m.Negative d) :
    ∃ q r w : ℝ, 0 < q ∧ 1 < r ∧ 0 < w ∧ ∀ z, m.W z ≤ w →
      1 / 2 ≤ m.chance (m.success q r) z := by
  obtain ⟨T, q, r, H, b, hq, hl, hr, hH, hb, hc⟩ := m.contraction hd h
  obtain ⟨L, hL, hx⟩ := m.breach_bound hq hl hr hb hc
  have hp := zero_lt_one.trans_le hL
  let w := (H / 2 / L) ^ q⁻¹
  refine ⟨q, r, w, hq, hr, Real.rpow_pos_of_pos (by positivity) _, fun z hz => ?_⟩
  have hw : L * m.U q z ≤ H / 2 := by
    have he := Real.rpow_le_rpow (m.W_nonneg z) hz hq.le
    unfold w at he
    rw [Real.rpow_inv_rpow (by positivity) hq.ne'] at he
    exact (le_div_iff₀' hp).mp he
  let A := m.breach q r H
  have hm : Monotone A := by
    intro i j hij w
    rintro ⟨t, ht, he⟩
    exact ⟨t, ht.trans hij, he⟩
  let μ := pathLaw m.ν m.F m.G z
  have hlim := (ENNReal.tendsto_toReal (measure_ne_top μ (⋃ i, A i))).comp
    (tendsto_measure_iUnion_atTop hm)
  have hle : μ.real (⋃ i, A i) ≤ 1 / 2 := by
    refine le_of_tendsto hlim (.of_forall fun i => ?_)
    apply le_of_mul_le_mul_left _ hH
    exact (hx i H hH le_rfl z).trans (hw.trans_eq (by ring))
  have hs : (m.success q r)ᶜ ⊆ ⋃ i, A i := by
    intro u hu
    by_contra hn
    apply hu
    exact ⟨H, fun t => le_of_not_gt fun he => hn (Set.mem_iUnion.mpr ⟨t, t, le_rfl, he⟩)⟩
  have he := (measureReal_mono hs).trans hle
  rw [probReal_compl_eq_one_sub (m.success_meas q r)] at he
  change 1 / 2 ≤ μ.real (m.success q r)
  linarith

/- Passing from open events to small weighted density does not require local boundedness
of the Lyapunov function. -/
private lemma boundary_drop {d : ℝ} (hd : 0 < d) (h : m.Negative d) :
    ∃ c : ℝ, 0 < c ∧ ∀ z, m.R z = 0 → ∀ L : ℝ, ∀ᶠ t : ℕ in atTop,
      2 * c < m.P.real {ω | m.S z t ω < -L} := by
  obtain ⟨M, hM, hm⟩ := m.avg_second
  let J := M / d
  have hJ : 0 < J := div_pos hM hd
  have hMJ : M / J = d := by unfold J; field_simp
  refine ⟨d / (4 * J), by positivity, fun z hz L => ?_⟩
  have htend : Tendsto (fun t : ℕ => d * (t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hd
  filter_upwards [hm z, m.uniform_drift hd h (m.v z), htend.eventually (eventually_ge_atTop L),
    eventually_gt_atTop 0] with t h2 h1 ht ht0
  obtain ⟨δ, hδ, hb⟩ := h1
  have he := hb z le_rfl (hz.trans_lt hδ)
  let X := fun ω => m.S z t ω / t
  let A := {ω | m.S z t ω < -L}
  have ma : MeasurableSet A := measurableSet_lt (m.meas_S z t) measurable_const
  have hp : 0 < (t : ℝ) := by exact_mod_cast ht0
  have hx : Integrable X m.P := (m.avg_score z ht0).1.div_const _
  have hy : Integrable (fun ω => d + X ω ^ 2 / J) m.P := (integrable_const d).add (h2.1.div_const J)
  have hi := (integrable_const (μ := m.P) J).indicator ma
  have hle (ω : Ω) : -X ω ≤ d + X ω ^ 2 / J + A.indicator (fun _ => J) ω := by
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      have haux : -X ω - J ≤ X ω ^ 2 / J := by
        rw [le_div_iff₀ hJ]
        nlinarith [sq_nonneg (X ω + J), sq_nonneg (X ω), sq_nonneg J]
      linarith
    · rw [Set.indicator_of_notMem hω]
      have hx' : -d ≤ X ω := by
        rw [show X ω = m.S z t ω / t from rfl, le_div_iff₀ hp]
        linarith [le_of_not_gt (show ¬ m.S z t ω < -L from hω)]
      linarith [div_nonneg (sq_nonneg (X ω)) hJ.le]
  have hineq := integral_mono hx.neg (hy.add hi) hle
  simp only [Pi.neg_apply, Pi.add_apply] at hineq
  rw [integral_neg, integral_add hy hi, integral_add (integrable_const _) (h2.1.div_const J),
    integral_const, probReal_univ, one_smul, integral_div J, integral_indicator_const _ ma,
    smul_eq_mul] at hineq
  have hex : (∫ ω, X ω ∂m.P) ≤ -3 * d := by
    unfold X
    rw [integral_div, div_le_iff₀ hp]
    exact he
  have hey : (∫ ω, X ω ^ 2 ∂m.P) / J ≤ d :=
    (div_le_div_of_nonneg_right h2.2 hJ.le).trans_eq hMJ
  change 2 * (d / (4 * J)) < m.P.real A
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  linarith

private lemma v_tail (z : E) : ∀ᶠ t in atTop, (∫ ω, m.v (m.Z z ω t) ∂m.P) < m.B + 1 := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one m.hρ.1.le m.hρ.2).mul_const (m.v z)
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with t he
  exact (m.path_moment z t).2.trans_lt (by linarith)

private lemma return_box {c : ℝ} (hc : 0 < c) (M : ℝ) :
    ∃ s : Set E, IsCompact s ∧ (∀ z, m.v z ≤ M → z ∈ s) ∧
      ∀ z, ∀ᶠ t : ℕ in atTop, m.P.real {ω | m.Z z ω t ∉ interior s} < c := by
  let L := max (M + 1) ((m.B + 1) / c)
  have hb : (m.B + 1) / c ≤ L := le_max_right _ _
  have hL := (div_pos (add_pos m.B_pos one_pos) hc).trans_le hb
  obtain ⟨s, hs, h⟩ := m.box L
  refine ⟨s, hs, ?_, fun z => ?_⟩
  · intro z hz
    by_contra hn
    have he := h z (fun hi => hn (interior_subset hi))
    linarith [show M + 1 ≤ L from le_max_left _ _]
  filter_upwards [m.v_tail z] with t ht
  apply lt_of_mul_lt_mul_left _ hL.le
  have hh : {ω | m.Z z ω t ∉ interior s} ⊆ {ω | L ≤ m.v (m.Z z ω t)} := fun _ hw => h _ hw
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hh) hL.le).trans_lt
    ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => (m.v_pos _).le)
      (m.path_moment z t).1 L).trans_lt (ht.trans_le ((div_le_iff₀ hc).mp hb)))

private lemma reach (O : Set E) (hO : IsOpen O)
    (h : ∀ z, m.R z = 0 → ∃ t, 0 < m.P.real {ω | m.Z z ω t ∈ O}) (z : E) :
    ∃ t, 0 < m.P.real {ω | m.Z z ω t ∈ O} := by
  by_cases hz : minDensity z = 0
  · exact h z ((m.R_zero _).mpr hz)
  obtain ⟨y, hy, ha⟩ := m.access z hz
  obtain ⟨t, ht⟩ := h y ((m.R_zero _).mpr hy)
  let A : Set PathS := {w | w t ∈ O}
  have hA : MeasurableSet A := measurable_pi_apply t hO.measurableSet
  let U := {x : E | 0 < m.P.real {ω | m.Z x ω t ∈ O}}
  have ho : IsOpen U := m.open_chance _ (fun ω => hO.preimage (m.cont_Z ω t)) _
  obtain ⟨u, hu⟩ := ha U (ho.mem_nhds (show y ∈ U from ht))
  change 0 < m.P.map (m.Z z) ((fun w : PathS => w u) ⁻¹' U) at hu
  rw [Measure.map_apply (m.meas_path z) (measurable_pi_apply u ho.measurableSet)] at hu
  have hme : Measurable (fun (w : PathS) i => w (u + i)) := by fun_prop
  have e := m.shift_chance z u hA
  rw [m.chance_eq (hA.preimage hme)] at e
  refine ⟨u + t, ?_⟩
  change 0 < m.P.real (m.Z z ⁻¹' ((fun w i => w (u + i)) ⁻¹' A))
  rw [e]
  have hi : Integrable (fun ω => m.chance A (m.Z z ω u)) m.P :=
    (integrable_map_measure (m.meas_chance hA).aestronglyMeasurable
      (m.meas_time z u).aemeasurable).mp (m.chance_int (m.law z u) hA)
  apply (integral_pos_iff_support_of_nonneg (fun _ => (m.chance_bounds A _).1) hi).mpr
  refine hu.trans_le (measure_mono fun ω hω => ?_)
  change m.chance A (m.Z z ω u) ≠ 0
  rw [m.chance_eq hA]
  exact (show 0 < m.P.real {η | m.Z (m.Z z ω u) η t ∈ O} from hω).ne'

private lemma open_shrink {d : ℝ} (hd : 0 < d) (h : m.Negative d) (M : ℝ) :
    ∃ (s : Set E) (η c : ℝ), IsCompact s ∧ (∀ z, m.v z ≤ M → z ∈ s) ∧
      0 < η ∧ 0 < c ∧ c < 1 ∧
      (∀ z, ∃ t, 0 < m.P.real {ω | m.Z z ω t ∈ interior s ∧ m.R (m.Z z ω t) < η}) ∧
      ∀ z ∈ s, m.R z < η → ∃ t, c < m.P.real {ω | m.Z z ω t ∈ interior s ∧
        Real.exp (m.S z t ω) < c / (8 * (1 + m.B))} := by
  obtain ⟨c₀, hc₀, hdro⟩ := m.boundary_drop hd h
  let c := min c₀ (1 / 2)
  have hc : 0 < c := lt_min hc₀ (by norm_num)
  have hc' : c < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨s, hs, hm, hr⟩ := m.return_box hc M
  let a := c / (8 * (1 + m.B))
  have ha : 0 < a := by have := m.B_pos; unfold a; positivity
  let D := fun (t : ℕ) (z : E) => {ω | m.Z z ω t ∈ interior s ∧ Real.exp (m.S z t ω) < a}
  let U := ⋃ t, {z | c < m.P.real (D t z)}
  have ho : IsOpen U := isOpen_iUnion fun t => m.open_chance (D t) (fun ω =>
    (isOpen_interior.preimage (m.cont_Z ω t)).inter
      (isOpen_lt (Real.continuous_exp.comp (m.cont_S ω t)) continuous_const)) c
  have hin (z : E) (hz : m.R z = 0) : z ∈ U := by
    obtain ⟨t, ht, he⟩ := ((hdro z hz (-Real.log a)).and (hr z)).exists
    refine Set.mem_iUnion.mpr ⟨t, ?_⟩
    have hsub : {ω | m.S z t ω < - -Real.log a} ⊆
        D t z ∪ {ω | m.Z z ω t ∉ interior s} := by
      intro ω hω
      by_cases hx : m.Z z ω t ∈ interior s
      · refine .inl ⟨hx, ?_⟩
        exact (Real.exp_lt_exp.mpr (show m.S z t ω < Real.log a by simpa using hω)).trans_eq
          (Real.exp_log ha)
      · exact .inr hx
    change c < m.P.real (D t z)
    have hle := (measureReal_mono (μ := m.P) hsub).trans (measureReal_union_le _ _)
    linarith [show c ≤ c₀ from min_le_left _ _]
  have geta : ∃ η : ℝ, 0 < η ∧ ∀ z ∈ s, m.R z < η → z ∈ U := by
    by_cases hne : (s \ U).Nonempty
    · obtain ⟨z, hz, he⟩ := (hs.diff ho).exists_isMinOn hne m.cont_R.continuousOn
      refine ⟨m.R z, lt_of_le_of_ne (m.R_nonneg z) (fun h => hz.2 (hin z h.symm)), ?_⟩
      intro y hy hr
      by_contra hu
      exact not_lt_of_ge (he (show y ∈ s \ U from ⟨hy, hu⟩)) hr
    · exact ⟨1, one_pos, fun z hz _ => by_contra fun hu => hne ⟨z, hz, hu⟩⟩
  obtain ⟨η, hη, hU⟩ := geta
  refine ⟨s, η, c, hs, hm, hη, hc, hc', ?_, fun z hz hR => Set.mem_iUnion.mp (hU z hz hR)⟩
  apply m.reach (interior s ∩ {z | m.R z < η})
    (isOpen_interior.inter (isOpen_lt m.cont_R continuous_const))
  intro z hz
  obtain ⟨t, ht⟩ := (hr z).exists
  refine ⟨t, ?_⟩
  have he : {ω | m.Z z ω t ∈ interior s ∧ m.R (m.Z z ω t) < η} =
      {ω | m.Z z ω t ∉ interior s}ᶜ := by
    ext ω; simp [m.R_eq, hz, hη]
  change 0 < m.P.real {ω | m.Z z ω t ∈ interior s ∧ m.R (m.Z z ω t) < η}
  have hme : MeasurableSet {ω | m.Z z ω t ∉ interior s} :=
    (m.meas_time z t (isOpen_interior (s := s)).measurableSet).compl
  rw [he, probReal_compl_eq_one_sub hme]
  exact sub_pos.mpr (ht.trans hc')

private lemma large_set_le {c L : ℝ} (hc : 0 < c) {f : Ω → ℝ} (hf : Integrable f m.P)
    (hn : ∀ ω, 0 ≤ f ω) (he : (∫ ω, f ω ∂m.P) ≤ L) :
    m.P.real {ω | 4 * L < c * f ω} ≤ c / 4 := by
  have hL := (integral_nonneg hn).trans he
  rcases hL.eq_or_lt with h | h
  · have heq := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hn) hf).mp
      (le_antisymm (he.trans_eq h.symm) (integral_nonneg hn))
    have hz : m.P {ω | 4 * L < c * f ω} = 0 := by
      have h' : ∀ᵐ ω ∂m.P, ¬ 4 * L < c * f ω := by
        filter_upwards [heq] with ω hω
        simp [hω, ← h]
      simpa using ae_iff.mp h'
    rw [measureReal_def, hz, ENNReal.toReal_zero]
    positivity
  apply le_of_mul_le_mul_left _ (show 0 < 4 * L by positivity)
  have hs : {ω | 4 * L < c * f ω} ⊆ {ω | 4 * L ≤ c * f ω} :=
    fun ω hω => (show 4 * L < c * f ω from hω).le
  refine (mul_le_mul_of_nonneg_left (measureReal_mono hs) (by positivity : 0 ≤ 4 * L)).trans ?_
  refine (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => mul_nonneg hc.le (hn ω))
    (hf.const_mul c) _).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left he hc.le).trans_eq (by ring)

private lemma select_state {A : Set PathS} (hA : MeasurableSet A) (hi : shift ⁻¹' A = A)
    (z : E) (t : ℕ) {s : Set Ω} {c : ℝ} (hc : 0 < c)
    (hp : c < m.P.real s) : ∃ ω ∈ s, c * m.v (m.Z z ω t) ≤ 4 * (1 + m.B) * m.v z ∧
      c * m.chance A (m.Z z ω t) ≤ 4 * m.chance A z := by
  have hj : Integrable (fun ω => m.chance A (m.Z z ω t)) m.P :=
    (integrable_map_measure (m.meas_chance hA).aestronglyMeasurable
      (m.meas_time z t).aemeasurable).mp (m.chance_int (m.law z t) hA)
  have h1 := m.large_set_le hc hj (fun _ => (m.chance_bounds _ _).1) (m.harmonic hA hi z t).ge
  obtain ⟨iv, hv⟩ := m.path_moment z t
  have h2 := m.large_set_le hc iv (fun _ => (m.v_pos _).le)
    (L := (1 + m.B) * m.v z) (hv.trans (by
      have h0 : 1 ≤ m.v z := m.lower _
      nlinarith [m.B_pos, mul_le_of_le_one_left (m.v_pos z).le
        (pow_le_one₀ (n := t) m.hρ.1.le m.hρ.2.le)]))
  by_contra hn
  push Not at hn
  have hs : s ⊆ {ω | 4 * m.chance A z < c * m.chance A (m.Z z ω t)} ∪
      {ω | 4 * ((1 + m.B) * m.v z) < c * m.v (m.Z z ω t)} := by
    intro ω hω
    rcases le_or_gt (c * m.v (m.Z z ω t)) (4 * (1 + m.B) * m.v z) with h | h
    · exact .inl (hn ω hω h)
    · exact .inr (by rwa [mul_assoc] at h)
  have h := (measureReal_mono (μ := m.P) hs).trans ((measureReal_union_le _ _).trans
    (add_le_add h1 h2))
  linarith

private lemma uniform_entry {s O : Set E} (hs : IsCompact s) (ho : IsOpen O)
    (h : ∀ z, ∃ t, 0 < m.P.real {ω | m.Z z ω t ∈ O}) :
    ∃ p : ℝ, 0 < p ∧ ∀ z ∈ s, ∃ t, p < m.P.real {ω | m.Z z ω t ∈ O} := by
  let F := fun (t : ℕ) z => m.P.real {ω | m.Z z ω t ∈ O}
  refine hs.induction_on (p := fun u => ∃ p : ℝ, 0 < p ∧ ∀ z ∈ u, ∃ t, p < F t z)
    ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
  · rintro u v huv ⟨p, hp, hv⟩
    exact ⟨p, hp, fun z hz => hv _ (huv hz)⟩
  · rintro u v ⟨p, hp, hu⟩ ⟨q, hq, hv⟩
    refine ⟨min p q, lt_min hp hq, fun z hz => ?_⟩
    rcases hz with hz | hz
    · obtain ⟨t, ht⟩ := hu z hz
      exact ⟨t, (min_le_left _ _).trans_lt ht⟩
    · obtain ⟨t, ht⟩ := hv z hz
      exact ⟨t, (min_le_right _ _).trans_lt ht⟩
  · intro z _
    obtain ⟨t, ht⟩ := h z
    obtain ⟨p, hp, hp'⟩ := exists_between ht
    have hU : IsOpen {y | p < F t y} :=
      m.open_chance _ (fun ω => ho.preimage (m.cont_Z ω t)) p
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (show z ∈ {y | p < F t y} from hp')),
      p, hp, fun _ h => ⟨t, h⟩⟩

/- On a successful open event, choose just one endpoint at which neither the Lyapunov
function nor the conditional success probability has grown too much. Halving the product
at this endpoint gives a deterministic induction, without selecting random stopping times. -/
private lemma accessible_bound {d : ℝ} (hd : 0 < d) (h : m.Negative d)
    {A : Set PathS} (hA : MeasurableSet A) (hi : shift ⁻¹' A = A) {w : ℝ} (hw : 0 < w)
    (hl : ∀ z, m.W z ≤ w → 1 / 2 ≤ m.chance A z) (M : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z, m.v z ≤ M → ε ≤ m.chance A z := by
  obtain ⟨s, η, c, hs, hm, hη, hc, hc', he, hsh⟩ := m.open_shrink hd h M
  let O := interior s ∩ {z | m.R z < η}
  have ho : IsOpen O := isOpen_interior.inter (isOpen_lt m.cont_R continuous_const)
  obtain ⟨p, hp, hent⟩ := m.uniform_entry hs ho he
  have hb := m.B_pos
  let a := c / (8 * (1 + m.B))
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < 1 := by unfold a; rw [div_lt_iff₀ (by positivity)]; linarith
  have aux (N : ℕ) (z : E) (hz : z ∈ O) (hwz : m.W z ≤ 2 ^ N * w) :
      (c / 4) ^ N * (1 / 2) ≤ m.chance A z := by
    induction N generalizing z with
    | zero => simpa using hl z (by simpa using hwz)
    | succ N ih =>
      obtain ⟨t, ht⟩ := hsh z (interior_subset hz.1) hz.2
      obtain ⟨ω, ⟨hs', he'⟩, hv, hu⟩ := m.select_state hA hi z t hc ht
      let y := m.Z z ω t
      have hy : y ∈ O := by
        refine ⟨hs', ?_⟩
        change m.R y < η
        rw [show y = m.Z z ω t from rfl, m.R_eq]
        exact (mul_le_of_le_one_right (m.R_nonneg z) (he'.trans ha').le).trans_lt hz.2
      have hw' : m.W y ≤ m.W z / 2 := by
        change m.v (m.Z z ω t) * m.R (m.Z z ω t) ≤ _
        rw [m.R_eq]
        have hv' := (le_div_iff₀' hc).mpr hv
        calc
          _ ≤ (4 * (1 + m.B) * m.v z / c) * (m.R z * a) := by
            exact mul_le_mul hv' (mul_le_mul_of_nonneg_left he'.le (m.R_nonneg _))
              (mul_nonneg (m.R_nonneg _) (Real.exp_pos _).le) (by have := m.v_pos z; positivity)
          _ = _ := by
            unfold W a
            have hB : 0 < 1 + m.B := by positivity
            field_simp
            ring
      have hv' : m.W y ≤ 2 ^ N * w := hw'.trans (by rw [pow_succ] at hwz; linarith)
      have hx := mul_le_mul_of_nonneg_left (ih y hy hv') hc.le
      rw [pow_succ']
      change c * m.chance A y ≤ _ at hu
      linarith only [hx, hu]
  let L := 4 * (1 + m.B) * |M| / p
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨N, hN⟩ := ((hpow.atTop_mul_const hw).eventually (eventually_ge_atTop (L * η))).exists
  refine ⟨p / 4 * ((c / 4) ^ N * (1 / 2)), by positivity, fun z hz => ?_⟩
  obtain ⟨t, ht⟩ := hent z (hm z hz)
  obtain ⟨ω, hω, hv, hu⟩ := m.select_state hA hi z t hp ht
  let y := m.Z z ω t
  have hy : y ∈ O := hω
  have hv' : m.v y ≤ L := by
    refine (le_div_iff₀' hp).mpr (hv.trans ?_)
    exact mul_le_mul_of_nonneg_left (hz.trans (le_abs_self M)) (by positivity)
  have hw' : m.W y ≤ 2 ^ N * w := (mul_le_mul hv' (show m.R y ≤ η from le_of_lt hy.2)
    (m.R_nonneg _) ((m.v_pos _).le.trans hv')).trans hN
  have hx := mul_le_mul_of_nonneg_left (aux N y hy hw') hp.le
  change p * m.chance A y ≤ _ at hu
  linarith only [hx, hu]

private lemma almost_sure {A : Set PathS} (hA : MeasurableSet A) (hi : shift ⁻¹' A = A)
    (hp : ∀ M : ℝ, ∃ ε : ℝ, 0 < ε ∧ ∀ z, m.v z ≤ M → ε ≤ m.chance A z) (z : E) :
    ∀ᵐ w ∂pathLaw m.ν m.F m.G z, w ∈ A := by
  let M := 2 * (m.B + 1)
  have hM : 0 < M := by have := m.B_pos; unfold M; positivity
  obtain ⟨ε, he, hu⟩ := hp M
  have hl (x : E) : ε / 2 ≤ m.chance A x := by
    obtain ⟨t, ht⟩ := (m.v_tail x).exists
    let s := {ω | m.v (m.Z x ω t) ≤ M}
    have hs : MeasurableSet s := measurableSet_le (m.meas_v.comp (m.meas_time x t)) measurable_const
    have hb : 1 / 2 ≤ m.P.real s := by
      have hsub : sᶜ ⊆ {ω | M ≤ m.v (m.Z x ω t)} := fun ω hω =>
        le_of_not_ge (show ¬ m.v (m.Z x ω t) ≤ M from hω)
      have h := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := m.P) hsub) hM.le).trans
        (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => (m.v_pos _).le)
          (m.path_moment x t).1 M)
      rw [probReal_compl_eq_one_sub hs] at h
      apply le_of_mul_le_mul_left _ hM
      linarith [show M = 2 * (m.B + 1) from rfl]
    have hj : Integrable (fun ω => m.chance A (m.Z x ω t)) m.P :=
      (integrable_map_measure (m.meas_chance hA).aestronglyMeasurable
        (m.meas_time x t).aemeasurable).mp (m.chance_int (m.law x t) hA)
    have hh := integral_mono ((integrable_const ε).indicator hs) hj (fun ω => by
      by_cases hω : ω ∈ s
      · rw [Set.indicator_of_mem hω]; exact hu _ hω
      · rw [Set.indicator_of_notMem hω]; exact (m.chance_bounds _ _).1)
    rw [integral_indicator_const _ hs, smul_eq_mul, ← m.harmonic hA hi x t] at hh
    nlinarith
  exact m.full_of_lower hA hi z (half_pos he) (fun _ => ae_of_all _ fun _ => hl _)

private lemma growth_bound {q r : ℝ} (hq : 0 < q) (hr : 1 < r) :
    ∃ α : ℝ, 0 < α ∧ ∀ w ∈ m.success q r,
      Filter.limsup (fun t : ℕ => minLogGrowth w t) atTop ≤ (-(α : EReal)) := by
  have hlog := Real.log_pos hr
  have hr0 := zero_lt_one.trans hr
  have he := mul_pos m.hγ hq
  refine ⟨Real.log r / (2 * (m.γ * q)), by positivity, ?_⟩
  rintro w ⟨M, hM⟩
  have htend : Tendsto (fun t : ℕ => (t : ℝ) * Real.log r) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hlog
  refine limsup_le_of_le (h := ?_)
  filter_upwards [eventually_gt_atTop 0, htend.eventually (eventually_ge_atTop (2 * Real.log M))]
    with t ht hb
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  rw [minLogGrowth, ite_eq_right ht.ne']
  by_cases hz : minDensity (w t) = 0
  · rw [hz, ENNReal.coe_zero, ENNReal.log_zero, EReal.mul_bot_of_pos
      (EReal.coe_pos.mpr (inv_pos.mpr ht'))]
    exact bot_le
  have hx := NNReal.coe_pos.mpr (pos_of_ne_zero hz)
  have hle : r ^ t * (minDensity (w t) : ℝ) ^ (m.γ * q) ≤ M := by
    rw [Real.rpow_mul hx.le]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.rpow_nonneg hx.le _)
      ((m.R_lower _).trans (m.R_le _)) hq.le) (pow_nonneg hr0.le t)).trans (hM t)
  have hpow := Real.rpow_pos_of_pos hx (m.γ * q)
  have h1 := Real.log_le_log (mul_pos (pow_pos hr0 t) hpow) hle
  rw [Real.log_mul (pow_pos hr0 t).ne' hpow.ne', Real.log_pow, Real.log_rpow hx] at h1
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.log_ofReal_of_pos hx, ← EReal.coe_mul,
    ← EReal.coe_neg, EReal.coe_le_coe_iff, inv_mul_eq_div, ← neg_div]
  rw [div_le_div_iff₀ ht' (by positivity)]
  linarith only [hb, h1]

private theorem extinction : ∃ α : ℝ, 0 < α ∧ ∀ z : E, ∀ᵐ w ∂pathLaw m.ν m.F m.G z,
    Filter.limsup (fun t : ℕ => minLogGrowth w t) atTop ≤ (-(α : EReal)) := by
  obtain ⟨d, hd, hn⟩ := m.max_score
  obtain ⟨q, r, w, hq, hr, hw, hl⟩ := m.local_success hd hn
  have hm := m.success_meas q r
  have hi := m.success_shift q hr
  have hp := m.accessible_bound hd hn hm hi hw hl
  obtain ⟨α, hα, ha⟩ := m.growth_bound hq hr
  exact ⟨α, hα, fun z => (m.almost_sure hm hi hp z).mono ha⟩

end Community

end

/-- **Extinction from negative weighted invasion rates.** Under the Lyapunov estimates,
Assumption 2.2 and accessibility of the extinction set, negative positively weighted invasion
rates on every boundary ergodic invariant probability measure imply a uniform, almost-sure
exponential upper bound on the minimum species density, including boundary initial states.
There is at least one species; real exponents are unrestricted positive real numbers.
The integrability binders spell out the finite expectations and invasion rates in the source.
The sum of squared centered logarithmic fitness coordinates is the squared Euclidean norm.

Source: A. Hening, D. H. Nguyen and P. Chesson, "A general theory of coexistence and extinction
for stochastic ecological communities", Journal of Mathematical Biology 82 (2021), article 56,
Assumption 2.2 and the extinction theorem, https://doi.org/10.1007/s00285-021-01606-1. -/
public theorem extinction_of_negative_weighted_invasion
    (n k : ℕ) (hn : 0 < n) {Ξ : Type*}
    [TopologicalSpace Ξ] [PolishSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (F : State n k → Ξ → Fin n → ℝ≥0) (G : State n k → Ξ → Fin k → ℝ)
    (hFpos : ∀ z ξ i, 0 < F z ξ i)
    (hFcont : ∀ ξ i, Continuous (fun z => F z ξ i))
    (hFmeas : ∀ i, Measurable (fun q : State n k × Ξ => F q.1 q.2 i))
    (hGcont : ∀ ξ, Continuous (fun z => G z ξ))
    (hGmeas : Measurable (fun q : State n k × Ξ => G q.1 q.2))
    (V : State n k → ℝ≥0) (hVmeas : Measurable V)
    (ρ C γ₁ γ₃ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (hC : 0 < C) (hγ₁ : 0 < γ₁) (hγ₃ : 0 < γ₃)
    (hVlower : ∀ z, densityNorm z ^ γ₁ + 1 ≤ (V z : ℝ))
    (hVcoercive : ∀ B : ℝ, ∃ R : ℝ, ∀ z, R ≤ stateNorm z → B ≤ (V z : ℝ))
    (hweightedInt : ∀ z, Integrable
      (fun ξ => (V (update F G z ξ) : ℝ) * fitnessControl F γ₃ z ξ) ν)
    (hweightedDrift : ∀ z,
      (∫ ξ, (V (update F G z ξ) : ℝ) * fitnessControl F γ₃ z ξ ∂ν) ≤
        ρ * (V z : ℝ) + C)
    (φ : State n k → ℝ) (hφpos : ∀ z, 0 < φ z)
    (Cφ δφ : ℝ) (hCφ : 0 < Cφ) (hδφ : 0 < δφ)
    (hVint : ∀ z, Integrable (fun ξ => (V (update F G z ξ) : ℝ)) ν)
    (hlogInt : ∀ z i, Integrable (fun ξ => Real.log (F z ξ i : ℝ)) ν)
    (hVvarianceInt : ∀ z, Integrable
      (fun ξ => ((V (update F G z ξ) : ℝ) -
        ∫ η, (V (update F G z η) : ℝ) ∂ν) ^ 2) ν)
    (hlogVarianceInt : ∀ z, Integrable
      (fun ξ => ∑ i, (Real.log (F z ξ i : ℝ) - meanLogFitness ν F z i) ^ 2) ν)
    (hdrift : ∀ z, (∫ ξ, (V (update F G z ξ) : ℝ) ∂ν) ≤
      (V z : ℝ) - φ z + Cφ)
    (hfluctuation : ∀ z,
      (∫ ξ, ((V (update F G z ξ) : ℝ) -
        ∫ η, (V (update F G z η) : ℝ) ∂ν) ^ 2 ∂ν) +
      (∫ ξ, ∑ i, (Real.log (F z ξ i : ℝ) - meanLogFitness ν F z i) ^ 2 ∂ν) ≤
        δφ * φ z)
    (haccessible : ∀ z : State n k, minDensity z ≠ 0 →
      ∃ w : State n k, minDensity w = 0 ∧ Accessible ν F G z w)
    (hinvasionInt : ∀ μ : Measure (State n k), IsErgodicInvariant ν F G μ →
      ∀ i, Integrable (fun z => meanLogFitness ν F z i) μ)
    (p : Fin n → ℝ) (hp : ∀ i, 0 < p i)
    (hnegative : ∀ μ : Measure (State n k), IsErgodicInvariant ν F G μ →
      μ {z | minDensity z = 0} = 1 → ∑ i, p i * invasionRate ν F μ i < 0) :
    ∃ α : ℝ, 0 < α ∧ ∀ z : State n k,
      ∀ᵐ q ∂pathLaw ν F G z,
        Filter.limsup (fun t : ℕ => minLogGrowth q t) atTop ≤ (-(α : EReal)) := by
  -- For the moment estimates, the proof above needs only the lower bound by one and
  -- the weighted drift. Keep the separate variance hypotheses in the statement.
  clear hγ₁ hφpos hCφ hδφ hVint hVvarianceInt hlogVarianceInt hdrift hfluctuation
  have lower (z : State n k) : 1 ≤ (V z : ℝ) :=
    le_trans (le_add_of_nonneg_left (Real.rpow_nonneg (Real.sqrt_nonneg _) γ₁)) (hVlower z)
  let m : Community n k Ξ :=
    ⟨hn, ν, inferInstance, F, G, hFpos, hFcont, hFmeas, hGcont, hGmeas, V, hVmeas, lower,
      hVcoercive, ρ, C, γ₃, hρ, hC, hγ₃, hweightedInt, hweightedDrift, hlogInt, haccessible,
      hinvasionInt, p, hp, hnegative⟩
  exact m.extinction

end WantedExt.Biology.WeightedInvasionExtinctionWanted
