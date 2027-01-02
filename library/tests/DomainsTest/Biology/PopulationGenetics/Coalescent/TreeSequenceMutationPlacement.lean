/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.Coalescent.TreeSequenceMutationPlacement
import Mathlib.Tactic.NormNum

/-! Tests for `Domains.Biology.PopulationGenetics.Coalescent.TreeSequenceMutationPlacement`: the
rate pieces of an interval for a constant rate and for a rate with one change point; the count of
mutations on a piece has the Poisson law of mean $\mu (v - u)(t - s)$; at rate zero, or on a piece
with $v \le u$, a piece carries no mutation; and tables without edges carry no mutation at all. -/

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.TreeSequenceMutationPlacement

open MeasureTheory ProbabilityTheory
open Domains.Biology.PopulationGenetics.Coalescent.TreeSequenceTables
open Domains.Biology.PopulationGenetics.Coalescent.TreeSequenceMutationPlacement
open scoped NNReal

-- A constant rate, with no change points.
def constRate (c : ℝ≥0) : RateMap := ⟨∅, fun _ ↦ c, fun _ _ _ _ ↦ rfl⟩

-- The rate `1` on `(-∞, 1)` and `2` on `[1, ∞)`, with the change point `1`.
noncomputable def stepRate : RateMap where
  breaks := {1}
  rate x := if x < 1 then 1 else 2
  rate_eq x y hxy h := by
    have h1 := h 1 (Finset.mem_singleton_self 1)
    simp only [Set.mem_Ioc, not_and, not_le] at h1
    by_cases hx : x < 1
    · simp [hx, h1 hx]
    · have hy : ¬y < 1 := not_lt.2 (le_trans (not_lt.1 hx) hxy)
      simp [hx, hy]

-- The outcome of a piece with `n` mutations, as a point of the outcome space.
private theorem measurable_sigmaMk (n : ℕ) :
    Measurable (Sigma.mk (β := fun m : ℕ ↦ Fin m → ℝ × ℝ) n) :=
  measurable_iff_le_map.2
    (iInf_le (fun m : ℕ ↦ (inferInstance : MeasurableSpace (Fin m → ℝ × ℝ)).map
      (Sigma.mk (β := fun m : ℕ ↦ Fin m → ℝ × ℝ) m)) n)

-- The number of mutations of an outcome is measurable.
private theorem measurable_sigmaFst : Measurable (Sigma.fst : (Σ m : ℕ, Fin m → ℝ × ℝ) → ℕ) :=
  fun A _ ↦ MeasurableSpace.measurableSet_iInf.2 fun n ↦ by
    change MeasurableSet (Sigma.mk (β := fun m : ℕ ↦ Fin m → ℝ × ℝ) n ⁻¹' (Sigma.fst ⁻¹' A))
    by_cases h : n ∈ A
    · convert MeasurableSet.univ
      ext
      simp [h]
    · convert MeasurableSet.empty
      ext
      simp [h]

/-- A constant rate leaves an interval whole. -/
example (c : ℝ≥0) : (constRate c).pieces 0 2 = [(0, 2)] := by
  simp [RateMap.pieces, constRate]

/-- The change point `1` splits `[0, 2)` into `[0, 1)` and `[1, 2)`. -/
example : stepRate.pieces 0 2 = [(0, 1), (1, 2)] := by
  simp [RateMap.pieces, stepRate, Finset.filter_singleton]

/-- A change point outside the interval does not split it. -/
example : stepRate.pieces 2 3 = [(2, 3)] := by
  norm_num [RateMap.pieces, stepRate, Finset.filter_singleton]

/-- On a piece $[u, v)$ of an edge from time $s$ to time $t$, with $u < v$ and $s < t$, the number
of mutations has the Poisson law of mean $\mu (v - u)(t - s)$. -/
example (μ : ℝ≥0) {u v s t : ℝ} (huv : u < v) (hst : s < t) :
    (piecePlacement μ u v s t).map Sigma.fst =
      poissonMeasure (μ * (v - u).toNNReal * (t - s).toNNReal) := by
  have h1 : IsProbabilityMeasure (cond volume (Set.Ico u v)) :=
    cond_isProbabilityMeasure_of_finite (by simp [huv]) (by simp)
  have h2 : IsProbabilityMeasure (cond volume (Set.Ico s t)) :=
    cond_isProbabilityMeasure_of_finite (by simp [hst]) (by simp)
  rw [piecePlacement, Measure.map_bind (measurable_of_countable _).aemeasurable
    measurable_sigmaFst.aemeasurable, poissonMeasureKernel_apply]
  conv_rhs => rw [← Measure.bind_dirac (m := poissonMeasure _)]
  congr 1
  funext n
  rw [Measure.map_map measurable_sigmaFst (measurable_sigmaMk n)]
  simp [Function.comp_def, Measure.map_const]

/-- At rate zero a piece carries no mutation. -/
example (u v s t : ℝ) :
    piecePlacement 0 u v s t = Measure.dirac ⟨0, Fin.elim0⟩ := by
  rw [piecePlacement, zero_mul, zero_mul, poissonMeasureKernel_apply, poissonMeasure_zero,
    Measure.dirac_bind (measurable_of_countable _), Measure.pi_of_empty (x := Fin.elim0),
    Measure.map_dirac' (measurable_sigmaMk 0)]

/-- On a piece with $v \le u$ the mean is read as $0$, so no mutation is placed. -/
example (μ : ℝ≥0) {u v : ℝ} (s t : ℝ) (h : v ≤ u) :
    piecePlacement μ u v s t = Measure.dirac ⟨0, Fin.elim0⟩ := by
  rw [piecePlacement, Real.toNNReal_of_nonpos (sub_nonpos.2 h), mul_zero, zero_mul,
    poissonMeasureKernel_apply, poissonMeasure_zero,
    Measure.dirac_bind (measurable_of_countable _), Measure.pi_of_empty (x := Fin.elim0),
    Measure.map_dirac' (measurable_sigmaMk 0)]

-- Tables with one node and no edges, on the genome `[0, 1)`.
noncomputable def noEdges : {T : Tables Unit // T.IsValid} :=
  ⟨⟨1, [0], [], [], [], by simp, by simp, by simp, by simp⟩, by simp [Tables.IsValid]⟩

/-- Without edges, no mutation is placed. -/
example (R : RateMap) (x) : placementLaw noEdges R = Measure.dirac x := by
  have : IsEmpty (Fin noEdges.1.edges.length) := by simp [noEdges]
  exact Measure.pi_of_empty _ x

end DomainsTest.Biology.PopulationGenetics.Coalescent.TreeSequenceMutationPlacement
