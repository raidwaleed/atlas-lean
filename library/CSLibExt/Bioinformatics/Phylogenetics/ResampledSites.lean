/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import CSLibExt.MachineLearning.Sampling.MonteCarlo
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Monte Carlo support for a phylogenetic split

The observed alignment is fixed. Each draw is an ordered map of site indices, so distinct
maps are counted separately even if they give the same alignment. The uniform law on these
maps samples sites independently with replacement and does not model linkage. Its split
probability is conditional on the alignment, not in general a p-value or a posterior.
-/

@[expose] public section

namespace ResampledSites

open Filter MeasureTheory ProbabilityTheory
open Cslib.MachineLearning.Sampling
open Cslib.Bioinformatics.Phylogenetics.Splits
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open scoped Topology

variable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private theorem event_frequency (p : (Fin m → Fin m) → Prop) [DecidablePred p]
    (P : Measure Ω) [IsProbabilityMeasure P] (J : ℕ → Ω → Fin m → Fin m)
    (hm : 0 < m) (hJ : ∀ i, Measurable (J i)) (hi : iIndepFun J P)
    (hu : ∀ i j, P.real {ω | J i ω = j} = 1 / (m : ℝ) ^ m) :
    let f := fun j => if p j then (1 : ℝ) else 0
    let s := (∑ j, f j) / (m : ℝ) ^ m
    (∀ i, P.real {ω | p (J i ω)} = s) ∧
    (∀ n : ℕ, 0 < n → (∫ ω, mcEstimate f J n ω ∂P) = s) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n => mcEstimate f J n ω) atTop (𝓝 s)) ∧
    (m = 1 → (s = 0 ∨ s = 1) ∧ ∀ n : ℕ, 0 < n → ∀ ω, mcEstimate f J n ω = s) := by
  intro f s
  let ν := P.map (J 0)
  have mass (i : ℕ) (j : Fin m → Fin m) : (P.map (J i)).real {j} = 1 / (m : ℝ) ^ m := by
    rw [map_measureReal_apply (hJ i) (measurableSet_singleton j)]
    exact hu i j
  have law (i : ℕ) : P.map (J i) = ν :=
    ext_iff_measureReal_singleton.mpr fun j => (mass i j).trans (mass 0 j).symm
  have hfm : Measurable f := measurable_of_countable f
  have hfi : Integrable f ν := Integrable.of_finite
  have mean : ∫ j, f j ∂ν = s := by
    rw [integral_fintype hfi]
    have hpos : 0 < (m : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr hm) _
    apply (eq_div_iff hpos.ne').mpr
    simp only [ν, mass, smul_eq_mul, ← Finset.mul_sum]
    field_simp
  refine ⟨?_, fun n hn => (integral_mcEstimate hfm hfi hJ law hn.ne').trans mean, ?_, ?_⟩
  · intro i
    have hs : MeasurableSet {j | p j} := (Set.to_countable _).measurableSet
    change P.real (J i ⁻¹' {j | p j}) = s
    rw [← map_measureReal_apply (hJ i) hs, law, ← integral_indicator_one hs]
    simpa [Set.indicator, f] using mean
  · rw [← mean]
    exact tendsto_mcEstimate hfm hfi hJ law (fun _ _ hij => hi.indepFun hij)
  · intro h
    subst m
    have hs : s = f id := by
      simp only [s, Fintype.sum_unique, Nat.cast_one, one_pow, div_one]
      exact congrArg f (Subsingleton.elim _ _)
    rw [hs]
    constructor
    · by_cases h : p id <;> simp [f, h]
    · intro n hn ω
      have same (i : ℕ) : J i ω = id := Subsingleton.elim _ _
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      simp only [mcEstimate, same, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        inv_mul_cancel_left₀ hn']

variable {X σ : Type} [Fintype X] [DecidableEq X]

/-- Monte Carlo bootstrap support for a split represented by either side `A`. With observed
alignment `M` fixed, apply `est` to each alignment resampled by the site map `J i ω`. For a
positive number `B` of replicates, return the fraction of those trees displaying the split.
At `B = 0` the average is zero by convention.

Source: J. Felsenstein, *Confidence limits on phylogenies: an approach using the bootstrap*,
Evolution 39 (1985), 783–791 (not read; unverified). -/
noncomputable def monteCarloSupport (est : (Fin m → X → σ) → UnrootedBinaryTree X)
    (M : Fin m → X → σ) (A : Finset X) (J : ℕ → Ω → Fin m → Fin m) (B : ℕ) (ω : Ω) : ℝ :=
  mcEstimate (fun j => if A ∈ edgeSplits (est (M ∘ j)) then 1 else 0) J B ω

/-- Fix an alignment with `m > 0` sites, a tree estimator, a split with side `A` and a
reference taxon `a`. Suppose the site maps are measurable, independent across replicates and
uniform on the `m ^ m` maps. For any one replicate, the probability of displaying the split
equals `bootstrapSupport` for the side away from `a`. The Monte Carlo support is unbiased for
every positive number of replicates and converges almost surely to this probability. With
one site every resampled alignment equals the original and every positive-size estimate is
exactly the same zero or one.

Source: ATLAS, `bootstrapSupport`, `clusterSet_eq_filter`, `compl_mem_edgeSplits`,
`integral_mcEstimate` and `tendsto_mcEstimate`.

Source: J. Felsenstein, *Confidence limits on phylogenies: an approach using the bootstrap*,
Evolution 39 (1985), 783–791, for the bootstrap procedure (not read; unverified). -/
theorem conditional_support_limit (est : (Fin m → X → σ) → UnrootedBinaryTree X)
    (M : Fin m → X → σ) (A : Finset X) (a : X) (P : Measure Ω) [IsProbabilityMeasure P]
    (J : ℕ → Ω → Fin m → Fin m) (hm : 0 < m) (hJ : ∀ i, Measurable (J i))
    (hi : iIndepFun J P) (hu : ∀ i j, P.real {ω | J i ω = j} = 1 / (m : ℝ) ^ m) :
    let s := bootstrapSupport est a M (if a ∈ A then Aᶜ else A)
    let Y := monteCarloSupport est M A J
    (∀ i, P.real {ω | A ∈ edgeSplits (est (M ∘ J i ω))} = s) ∧
    (∀ B : ℕ, 0 < B → (∫ ω, Y B ω ∂P) = s) ∧
    (∀ᵐ ω ∂P, Tendsto (fun B => Y B ω) atTop (𝓝 s)) ∧
    (m = 1 → (∀ j : Fin m → Fin m, M ∘ j = M) ∧ (s = 0 ∨ s = 1) ∧
      ∀ B : ℕ, 0 < B → ∀ ω, Y B ω = s) := by
  intro s Y
  have side (T : UnrootedBinaryTree X) :
      A ∈ edgeSplits T ↔ (if a ∈ A then Aᶜ else A) ∈ clusterSet T a := by
    rw [clusterSet_eq_filter, Finset.mem_filter]
    by_cases ha : a ∈ A
    · rw [ite_eq_left ha]
      refine ⟨fun h => ⟨compl_mem_edgeSplits h, by simpa using ha⟩, fun h => ?_⟩
      simpa using compl_mem_edgeSplits h.1
    · simp [ha]
  have count : (∑ j : Fin m → Fin m, if A ∈ edgeSplits (est (M ∘ j)) then (1 : ℝ) else 0) /
      (m : ℝ) ^ m = s := by
    have same : (Finset.univ.filter fun j => A ∈ edgeSplits (est (M ∘ j))) =
        Finset.univ.filter fun j => (if a ∈ A then Aᶜ else A) ∈ clusterSet (est (M ∘ j)) a :=
      Finset.filter_congr fun j _ => side (est (M ∘ j))
    rw [Finset.sum_boole, same]
    simp only [s, bootstrapSupport, Nat.cast_pow]
  have h := event_frequency (fun j => A ∈ edgeSplits (est (M ∘ j))) P J hm hJ hi hu
  dsimp only at h
  rw [count] at h
  refine ⟨h.1, h.2.1, h.2.2.1, fun hm₁ => ⟨?_, h.2.2.2 hm₁⟩⟩
  subst m
  intro j
  rw [show j = id from Subsingleton.elim _ _, Function.comp_id]

end ResampledSites
