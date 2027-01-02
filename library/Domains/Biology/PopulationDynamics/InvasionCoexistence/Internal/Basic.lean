/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Model
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.MeasureTheory.OptimalTransport.WassersteinContraction

@[expose] public section

namespace PopulationDynamics.Invasion.EcologicalCoefficients.Internal

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

variable {n m : ℕ}

/- Real coordinates of a density vector. -/
def coords (x : Fin n → ℝ≥0) : Fin n → ℝ := fun i => x i

/- States with every species present. -/
def inner (n m : ℕ) : Set (State n m) := {z | ∀ i, 0 < z.1 i}

/- The growth control `1 + ∑ (|fᵢ| + gᵢ²)`. -/
def control (d : EcologicalCoefficients n m) (z : State n m) : ℝ :=
  1 + ∑ i, (|d.f i z| + d.g i z ^ 2)

/- Covariance form of the gradient of a mode-independent test. -/
noncomputable def carre (d : EcologicalCoefficients n m) (V : (Fin n → ℝ) → ℝ)
    (z : State n m) : ℝ :=
  ∑ i, ∑ j, (z.1 i : ℝ) * (z.1 j : ℝ) * d.g i z * d.g j z * (d.Γ.transpose * d.Γ) i j *
    fderiv ℝ V (coords z.1) (Pi.single i 1) * fderiv ℝ V (coords z.1) (Pi.single j 1)

/- Regularity and sign conditions on the coefficients. -/
structure Regular (d : EcologicalCoefficients n m) : Prop where
  drift : ∀ i k, LocallyLipschitz fun x => d.f i (x, k)
  noise : ∀ i k, LocallyLipschitz fun x => d.g i (x, k)
  rate_continuous : ∀ k l, Continuous fun x => d.q x k l
  rate_bounded : ∀ k l, ∃ B : ℝ, ∀ x, |d.q x k l| ≤ B
  rate_nonneg : ∀ k l, k ≠ l → ∀ x, 0 ≤ d.q x k l
  rows : ∀ x k, ∑ l, d.q x k l = 0

/- A Markov semigroup whose expectations solve the integrated generator equation. -/
structure Solves (d : EcologicalCoefficients n m)
    (K : ℝ≥0 → Kernel (State n m) (State n m)) : Prop where
  markov : ∀ t, IsMarkovKernel (K t)
  zero : K 0 = Kernel.id
  add : ∀ s t, K (s + t) = K t ∘ₖ K s
  dynkin : ∀ φ : Fin m → (Fin n → ℝ) → ℝ, (∀ k, ContDiff ℝ 2 (φ k) ∧ HasCompactSupport (φ k)) →
    ∀ (t : ℝ≥0) (z : State n m), (∫ y, φ y.2 (coords y.1) ∂K t z) = φ z.2 (coords z.1) +
      ∫ s in (0 : ℝ)..(t : ℝ), ∫ y, d.generator φ y ∂K s.toNNReal z

/- Tests that are `C²` near the orthant and locally constant, with one value, far out in it. -/
structure Admissible (φ : Fin m → (Fin n → ℝ) → ℝ) : Prop where
  smooth : ∀ k (x : Fin n → ℝ≥0), ContDiffAt ℝ 2 (φ k) (coords x)
  tail : ∃ a R : ℝ, ∀ k (x : Fin n → ℝ≥0), R ≤ ‖coords x‖ → φ k =ᶠ[𝓝 (coords x)] fun _ => a

/- The function that controls the tails in both cases of the theorem. -/
structure IsLyapunov (d : EcologicalCoefficients n m) (U : (Fin n → ℝ) → ℝ) : Prop where
  smooth : ∀ x : Fin n → ℝ≥0, ContDiffAt ℝ 2 U (coords x)
  one_le : ∀ x : Fin n → ℝ≥0, 1 ≤ U (coords x)
  growth : ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ x : Fin n → ℝ≥0, c * ‖coords x‖ ^ a ≤ U (coords x)
  drift : ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ z : State n m,
    d.generator (fun _ => U) z ≤ C - γ * U (coords z.1) * control d z
  noise : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : State n m,
    carre d U z ≤ C * U (coords z.1) ^ 2 * control d z

/- Squared Euclidean distance of two density vectors. -/
def gap (x y : Fin n → ℝ≥0) : ℝ := ∑ i, ((x i : ℝ) - y i) ^ 2

/- Continuity of the semigroup on bounded continuous functions. -/
def Feller (K : ℝ≥0 → Kernel (State n m) (State n m)) : Prop :=
  ∀ (t : ℝ≥0) (φ : BoundedContinuousFunction (State n m) ℝ), Continuous fun z => ∫ y, φ y ∂K t z

/- A geometric drift at one time, for a function with compact sublevels inside the interior. -/
structure Drift (K : ℝ≥0 → Kernel (State n m) (State n m)) (W : State n m → ℝ) (T : ℝ≥0)
    (κ L D : ℝ) : Prop where
  measurable : Measurable W
  continuousOn : ContinuousOn W (inner n m)
  nonneg : ∀ z, 0 ≤ W z
  compact : ∀ r : ℝ, ∃ C : Set (State n m), IsCompact C ∧ C ⊆ inner n m ∧
    ∀ z ∈ inner n m, W z ≤ r → z ∈ C
  time_pos : 0 < T
  rate_nonneg : 0 ≤ κ
  rate_lt : κ < 1
  const_nonneg : 0 ≤ L
  step : ∀ z ∈ inner n m, Integrable W (K T z) ∧ (∫ y, W y ∂K T z) ≤ κ * W z + L
  short : ∀ t ≤ T, ∀ z ∈ inner n m, Integrable W (K t z) ∧ (∫ y, W y ∂K t z) ≤ D * (W z + 1)

/- Uniform overlap of the laws from any two points of a compact part of the interior. -/
def Overlap (K : ℝ≥0 → Kernel (State n m) (State n m)) : Prop :=
  ∀ C : Set (State n m), IsCompact C → C ⊆ inner n m → ∃ (S : ℝ≥0) (a : ℝ), 0 < a ∧
    ∀ x ∈ C, ∀ y ∈ C, tvDist (K S x) (K S y) ≤ 2 * (1 - a)

theorem isOpen_inner : IsOpen (inner n m) := by
  simp only [inner, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const ((continuous_apply i).comp continuous_fst)

/- A compact set of interior states keeps all densities above one positive level. -/
theorem exists_floor {C : Set (State n m)} (hC : IsCompact C) (hi : C ⊆ inner n m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ C, ∀ i, δ ≤ (z.1 i : ℝ) := by
  have hc : Continuous fun p : State n m × Fin n => (p.1.1 p.2 : ℝ) :=
    continuous_prod_of_discrete_right.mpr fun i =>
      NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_fst)
  obtain ⟨δ, hδ, h⟩ := (hC.prod isCompact_univ).exists_forall_le' hc.continuousOn
    (a := 0) fun p hp => NNReal.coe_pos.mpr (hi hp.1 p.2)
  exact ⟨δ, hδ, fun z hz i => h (z, i) ⟨hz, mem_univ i⟩⟩

theorem one_le_control (d : EcologicalCoefficients n m) (z : State n m) : 1 ≤ control d z :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

theorem term_le_control (d : EcologicalCoefficients n m) (z : State n m) (i : Fin n) :
    |d.f i z| + d.g i z ^ 2 ≤ control d z :=
  (Finset.single_le_sum (f := fun i => |d.f i z| + d.g i z ^ 2) (fun j _ => by positivity)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

theorem Regular.continuous_drift {d : EcologicalCoefficients n m} (hd : Regular d) (i : Fin n) :
    Continuous (d.f i) :=
  continuous_prod_of_discrete_right.mpr fun k => (hd.drift i k).continuous

theorem Regular.continuous_noise {d : EcologicalCoefficients n m} (hd : Regular d) (i : Fin n) :
    Continuous (d.g i) :=
  continuous_prod_of_discrete_right.mpr fun k => (hd.noise i k).continuous

theorem continuous_control {d : EcologicalCoefficients n m} (hd : Regular d) :
    Continuous (control d) :=
  continuous_const.add <| continuous_finsetSum _ fun i _ =>
    (hd.continuous_drift i).abs.add ((hd.continuous_noise i).pow 2)

/- An invariant measure averages the means of a function over the starting states. -/
theorem integral_invariant {κ : Kernel (State n m) (State n m)} {μ : Measure (State n m)}
    (h : κ.Invariant μ) {f : State n m → ℝ} (hf : Integrable f μ) :
    ∫ x, ∫ y, f y ∂κ x ∂μ = ∫ y, f y ∂μ := by
  rw [← Measure.integral_bind μ κ (by rwa [h.def]), h.def]

end PopulationDynamics.Invasion.EcologicalCoefficients.Internal
