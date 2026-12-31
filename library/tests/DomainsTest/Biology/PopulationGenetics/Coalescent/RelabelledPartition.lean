/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.RelabelledPartition

open MeasureTheory ProbabilityTheory RelabelledPartition
open MathlibExt.Biology.PopulationGenetics.Coalescent.PartitionCoalescent
open scoped NNReal

-- Relabeling at two times uses the same permutation, not two independent marginals.
example {n : ℕ} (σ : Equiv.Perm (Fin n)) (s t : ℝ≥0) :
    let μ := ctmcPathMeasure (isRateMatrix_partitionRate (n := n))
      (fun P => (PMF.pure (⊥ : SamplePartition n) P).toReal)
    μ.map (fun x => ((x s).comap σ, (x t).comap σ)) = μ.map (fun x => (x s, x t)) := by
  intro μ
  have h := congrArg (Measure.map fun x : ℝ≥0 → SamplePartition n => (x s, x t))
    (generator_relabelling_and_laws σ).2.2
  have hm : Measurable (fun (x : ℝ≥0 → SamplePartition n) u => (x u).comap σ) :=
    Measurable.of_eval fun u =>
      (Measurable.of_discrete (f := fun P : SamplePartition n => P.comap σ)).comp
        (measurable_pi_apply u)
  rw [Measure.map_map ((measurable_pi_apply s).prodMk (measurable_pi_apply t)) hm] at h
  exact h

-- A permutation may move the observed labels outside their original initial segment.
example (t : ℝ≥0) (ht : 0 < t) (ν : Measure (ℕ × ℕ → Bool)) [IsProbabilityMeasure ν]
    (hν : ∀ n : ℕ, 0 < n →
      ν.map (fun x (ij : Fin n × Fin n) => x (ij.1.val, ij.2.val)) =
        (ctmcPathMeasure (isRateMatrix_partitionRate (n := n))
          (fun P => (PMF.pure (⊥ : SamplePartition n) P).toReal)).map
            (fun x (ij : Fin n × Fin n) => decide (ij.1 ∈ (x t).part ij.2))) :
    ν.map (fun x => x (7, 1)) = ν.map (fun x => x (0, 1)) := by
  have h := congrArg (Measure.map fun x : ℕ × ℕ → Bool => x (0, 1))
    (exchangeable_at_time t ht ν hν (Equiv.swap 0 7))
  have hm : Measurable (fun (x : ℕ × ℕ → Bool) (p : ℕ × ℕ) =>
      x (Equiv.swap 0 7 p.1, Equiv.swap 0 7 p.2)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  rw [Measure.map_map (measurable_pi_apply (0, 1)) hm] at h
  exact h
