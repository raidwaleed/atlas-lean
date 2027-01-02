/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Model
import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Accessible
import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Elliptic
import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Feller
import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Harris
import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.InnerLaw
import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Lyapunov
import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Persistence
import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.SkeletonDrift
import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Weights

/-!
# From boundary repulsion to an interior stationary law

The theorem on stochastic coexistence stands at the end of this file. `Model.lean` has the
population model; the files in `Internal` have the parts of the proof, which fit together so:

* The martingale problem enters only through its integrated generator equation
  (`Semigroup.lean`). From there on the argument uses the transition semigroup alone.
* Gaussian approximations with common noise give a coupling of two short transitions, and
  iterating it gives the Feller property (`ShortTime.lean`, `Feller.lean`).
* One function controls the tails under either tail hypothesis (`Lyapunov.lean`). Species that
  are present stay present, and absent ones stay absent (`Faces.lean`).
* The boundary laws form a compact set, so one choice of positive weights makes all of them
  repelling (`Invariant.lean`, `Weights.lean`). Limits of time averages turn this into a
  geometric drift, uniform over interior starts (`SkeletonDrift.lean`), and persistence follows
  (`DriftBounds.lean`, `Persistence.lean`).
* With the drift, overlap of the transition laws on compact sets gives a unique interior law and
  exponential convergence to it (`InnerLaw.lean`, `Harris.lean`). An accessible Doeblin point
  provides the overlap (`Accessible.lean`), and so does nondegenerate noise when there is only
  one environment (`Elliptic.lean`).
-/

public section

namespace PopulationDynamics.Invasion.EcologicalCoefficients

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Matrix

variable {n m : ℕ}

/-- **Invasion-rate criterion for stochastic coexistence.** For positive finite numbers of
species and modes let `K` be realized by the population martingale problem with coefficients
`f, g, Γ, q`, initialized at each joint state. Assume modewise locally Lipschitz `fᵢ,gᵢ` and
bounded continuous switching rates with nonnegative off-diagonals, zero row sums and irreducible
positive-rate graph at every density. Use (A.1) and positive definite per-capita diffusion for
one-mode SDEs, compact trapping for PDMPs, or the uniform (A.1) tail condition for switching
SDEs. Suppose some corrected invasion rate is strictly positive for every invariant boundary
probability, including mixtures. Then for each `ε > 0` a single `δ > 0` gives asymptotic lower
probability at least `1 − ε` of every density being at least `δ`, from every interior start.

Under an accessible Doeblin point, or in the one-mode nondegenerate diffusion case, there is
exactly one invariant probability carried by the interior and transition laws approach it in
total variation from every interior state. A common positive exponential rate, with a prefactor
that may depend on the initial state, is stated only for the one-mode nondegenerate diffusion
(Theorem 2.1). Theorems 3.1 and 4.1 also give exponential rates under their additional
irreducibility assumptions; for switching models this statement includes convergence but not
those rate estimates. The accessible Doeblin point expresses probabilistic irreducibility; the
accessible strong bracket of Appendix A.2 supplies it for smooth PDMP fields. Appendix A.3 allows
other return-to-compact conditions; here its explicitly suggested (A.1) alternative is used.

Sources: Hening and Li, *Stationary distributions of persistent ecological systems*,
arXiv:2003.04398v2, Theorems 2.1, 3.1, 4.1, (2.2)–(2.3), (3.3)–(3.4), (4.3)–(4.4), Appendix A;
Benaïm, *Stochastic persistence*, arXiv:1806.08450, Theorem 4.10 and Corollary 6.3. -/
theorem coexistence_of_invasion {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (d : EcologicalCoefficients n m) {Ω : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (P : State n m → Measure Ω)
    (Z : ℝ≥0 → Ω → State n m) (K : ℝ≥0 → Kernel (State n m) (State n m))
    (hmodel : d.Realizes ℱ P Z K)
    (hcoeff : ∀ i k, LocallyLipschitz (fun x => d.f i (x, k)) ∧
      LocallyLipschitz (fun x => d.g i (x, k)))
    (hswitch : ∀ k l, Continuous (fun x => d.q x k l) ∧
      (∃ B : ℝ, ∀ x, |d.q x k l| ≤ B) ∧ (k ≠ l → ∀ x, 0 ≤ d.q x k l))
    (hrows : ∀ x k, ∑ l, d.q x k l = 0)
    (hchain : ∀ x k l, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < d.q x a b) k l)
    (htail : d.TrappingPDMP ∨ (d.Dissipative ∧ (m = 1 → d.Nondegenerate)))
    (hrepel : ∀ μ, IsBoundaryLaw K μ → ∃ i, 0 < invasionRate (logGrowth d.f d.g
      (d.Γ.transpose * d.Γ)) μ i) :
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : State n m, (∀ i, 0 < x.1 i) →
      1 - ε ≤ liminf (fun t : ℝ≥0 => (K t x).real {z | ∀ i, δ ≤ (z.1 i : ℝ)}) atTop) ∧
    ((AccessibleDoeblin K ∨ (m = 1 ∧ d.Nondegenerate)) →
      ∃ π : Measure (State n m), IsProbabilityMeasure π ∧ π {z | ∀ i, 0 < z.1 i} = 1 ∧
        (∀ t, (K t).Invariant π) ∧
        (∀ ν : Measure (State n m), IsProbabilityMeasure ν → ν {z | ∀ i, 0 < z.1 i} = 1 →
          (∀ t, (K t).Invariant ν) → ν = π) ∧
        (∀ x : State n m, (∀ i, 0 < x.1 i) → Tendsto (fun t => tvDist (K t x) π) atTop (𝓝 0)) ∧
        ((m = 1 ∧ d.Nondegenerate) → ∃ α : ℝ, 0 < α ∧ ∀ x : State n m, (∀ i, 0 < x.1 i) →
          ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, tvDist (K t x) π ≤ C * Real.exp (-α * (t : ℝ)))) := by
  -- The sources assume an irreducible environment. This proof does not need it.
  have _ := hchain
  have hd : Internal.Regular d := ⟨fun i k => (hcoeff i k).1, fun i k => (hcoeff i k).2,
    fun k l => (hswitch k l).1, fun k l => (hswitch k l).2.1, fun k l => (hswitch k l).2.2, hrows⟩
  have hK := Internal.solves_of_realizes hd hmodel
  obtain ⟨U, hU⟩ := Internal.exists_lyapunov hn hd (htail.imp id And.left)
  have hF := Internal.feller hd hK hU
  have hI := fun t z (hz : z ∈ Internal.inner n m) => Internal.inner_preserved hd hK hU t hz
  obtain ⟨p, hp, hb⟩ := Internal.exists_weights hn hm hd hK hU hF hrepel
  obtain ⟨W, T, κ, L, D, hW⟩ := Internal.exists_drift hd hK hU hF hp hb
  refine ⟨Internal.persistence_of_drift hK hI hW, fun hreg => ?_⟩
  have ho : Internal.Overlap K := hreg.elim (Internal.overlap_of_accessible hd hK hF hI)
    fun h => Internal.overlap_of_nondegenerate hn hd hK h.1 h.2
  obtain ⟨π, hπ, hπI, hinv, hπW⟩ := Internal.exists_inner_law hm hK hF hI hW
  obtain ⟨α, hα, hexp⟩ := Internal.harris hK hI hW ho hinv hπI hπW
  have hlim : ∀ x ∈ Internal.inner n m, Tendsto (fun t => tvDist (K t x) π) atTop (𝓝 0) := by
    intro x hx
    obtain ⟨C, _, hC⟩ := hexp x hx
    have h₀ : Tendsto (fun t : ℝ≥0 => C * Real.exp (-α * (t : ℝ))) atTop (𝓝 0) := by
      have h₁ : Tendsto (fun t : ℝ≥0 => -α * (t : ℝ)) atTop atBot :=
        (NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop_of_neg (neg_neg_of_pos hα)
      simpa using (Real.tendsto_exp_atBot.comp h₁).const_mul C
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₀
      (fun _ => tvDist_nonneg) hC
  exact ⟨π, hπ, hπI, hinv, fun ν hν hνI hνi => Internal.unique_of_convergence hK hlim hνI hνi,
    hlim, fun _ => ⟨α, hα, hexp⟩⟩

end PopulationDynamics.Invasion.EcologicalCoefficients
