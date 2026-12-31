/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.PartitionCoalescent
public import MathlibExt.Probability.MarkovChain.StrongLumpability
import Mathlib.Logic.Equiv.Fintype

/-!
# Relabeling Kingman's coalescent

Labels start at zero, as in `SamplePartition`. A permutation acts by pulling each partition
back along the permutation. The path law is on the coordinate σ-algebra, with the chain
started at the partition into singletons.
-/

@[expose] public section

namespace RelabelledPartition

open Finset MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.Coalescent.PartitionCoalescent
open scoped NNReal

variable {n : ℕ}

private lemma pullback_le (σ : Equiv.Perm (Fin n)) {P Q : SamplePartition n} (h : P ≤ Q) :
    P.comap σ ≤ Q.comap σ := by
  intro B hB
  rw [Finpartition.parts_comap_equiv] at hB ⊢
  obtain ⟨b, hb, rfl⟩ := mem_map.mp hB
  obtain ⟨c, hc, hbc⟩ := h hb
  exact ⟨_, mem_map_of_mem _ hc, map_subset_map.mpr hbc⟩

private def relabel (σ : Equiv.Perm (Fin n)) : SamplePartition n ≃o SamplePartition n where
  toFun P := P.comap σ
  invFun P := P.comap σ.symm
  left_inv := Finpartition.comap_symm_comap σ
  right_inv := Finpartition.comap_symm_comap σ.symm
  map_rel_iff' := by
    intro P Q
    change P.comap σ ≤ Q.comap σ ↔ P ≤ Q
    refine ⟨fun h => ?_, pullback_le σ⟩
    simpa only [Finpartition.comap_symm_comap] using pullback_le σ.symm h

/-- A permutation of the `n` labels preserves the Kingman generator and its exponential
at every real time parameter. Starting from the partition into singletons, the path law is
invariant under simultaneous pullback at all nonnegative times. This includes the empty
sample, whose only partition is fixed.

Source: [N. Berestycki, *Recent Progress in Coalescent Theory*
(2009, §2.1.1)][berestycki2009coalescent] (not read; unverified) -/
theorem generator_relabelling_and_laws (σ : Equiv.Perm (Fin n)) :
    (∀ P Q : SamplePartition n, partitionRate n (P.comap σ) (Q.comap σ) = partitionRate n P Q) ∧
    (∀ t (P Q : SamplePartition n), ctmcTransition (partitionRate n) t (P.comap σ) (Q.comap σ) =
      ctmcTransition (partitionRate n) t P Q) ∧
    let μ := ctmcPathMeasure (isRateMatrix_partitionRate (n := n))
      (fun P => (PMF.pure (⊥ : SamplePartition n) P).toReal)
    μ.map (fun x t => (x t).comap σ) = μ := by
  classical
  let e := relabel σ
  have rates (P Q : SamplePartition n) : partitionRate n (e P) (e Q) = partitionRate n P Q := by
    have count (A : SamplePartition n) : #(e A).parts = #A.parts :=
      Finpartition.card_parts_comap_equiv σ A
    have merge : IsMerge (e P) (e Q) ↔ IsMerge P Q := by
      simp only [IsMerge, Finpartition.IsPairMerge, e.le_iff_le, count]
    by_cases hm : IsMerge P Q <;>
      simp only [partitionRate, Matrix.of_apply, merge, hm, ↓reduceIte, count, e.injective.eq_iff]
  have fiber (P Q : SamplePartition n) :
      ∑ R with e R = Q, partitionRate n P R = partitionRate n (e P) Q := by
    obtain ⟨R, rfl⟩ := e.surjective Q
    simp [sum_filter, e.injective.eq_iff, rates]
  refine ⟨rates, ?_, ?_⟩
  · intro t P Q
    have ht := StrongLumpability.ctmcTransition_fiber (φ := e) fiber t P (e Q)
    simpa [sum_filter, e.injective.eq_iff] using! ht.symm
  · have h := StrongLumpability.map_ctmcPathMeasure (φ := e) isRateMatrix_partitionRate
      isRateMatrix_partitionRate fiber (PMF.pure ⊥)
    rw [PMF.pure_map, e.map_bot] at h
    exact h

-- On any finite set of pairs, even an infinite permutation can be matched on every
-- observed label by a permutation of a long enough initial segment.
private lemma exchangeable_of_restrictions (ν : Measure (ℕ × ℕ → Bool)) [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, 0 < n → ∀ τ : Equiv.Perm (Fin n),
      ν.map (fun x (ij : Fin n × Fin n) => x ((τ ij.1).val, (τ ij.2).val)) =
        ν.map (fun x (ij : Fin n × Fin n) => x (ij.1.val, ij.2.val)))
    (σ : Equiv.Perm ℕ) :
    ν.map (fun x (ij : ℕ × ℕ) => x (σ ij.1, σ ij.2)) = ν := by
  refine IsProjectiveLimit.unique (P := fun I => ν.map I.restrict) (fun I => ?_) (fun _ => rfl)
  let S := I.image Prod.fst ∪ I.image Prod.snd
  let n := (S.sup fun i => max i (σ i)) + 1
  have bound (i : S) : max i.val (σ i.val) < n :=
    Nat.lt_succ_of_le (le_sup (f := fun j => max j (σ j)) i.property)
  let f : S → Fin n := fun i => ⟨i.val, (le_max_left _ _).trans_lt (bound i)⟩
  let g : S → Fin n := fun i => ⟨σ i.val, (le_max_right _ _).trans_lt (bound i)⟩
  have hf : Function.Injective f := fun _ _ e => Subtype.ext (congrArg Fin.val e)
  have hg : Function.Injective g := fun _ _ e => Subtype.ext (σ.injective (congrArg Fin.val e))
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  let a : I → S := fun i => ⟨i.val.1, mem_union_left _ (mem_image_of_mem _ i.property)⟩
  let b : I → S := fun i => ⟨i.val.2, mem_union_right _ (mem_image_of_mem _ i.property)⟩
  let read : (Fin n × Fin n → Bool) → I → Bool := fun x i => x (f (a i), f (b i))
  have hm : Measurable read := Measurable.of_eval fun i => measurable_pi_apply (f (a i), f (b i))
  have eq := congrArg (Measure.map read) (h n (Nat.succ_pos _) τ)
  rw [Measure.map_map hm (Measurable.of_eval fun _ => measurable_pi_apply _),
    Measure.map_map hm (Measurable.of_eval fun _ => measurable_pi_apply _)] at eq
  have hσ : Measurable (fun (x : ℕ × ℕ → Bool) (ij : ℕ × ℕ) => x (σ ij.1, σ ij.2)) :=
    Measurable.of_eval fun ij => measurable_pi_apply (σ ij.1, σ ij.2)
  rw [Measure.map_map I.measurable_restrict hσ]
  simpa only [Function.comp_def, read, hτ] using! eq

/-- Exchangeability at a positive time `t` of Kingman's coalescent on the natural numbers.
Encode a partition by the Boolean array recording which pairs are in the same block.
If every nonempty initial segment has the time-`t` law of the corresponding finite Kingman
chain started from singletons, then the array law `ν` is unchanged by any permutation of
the labels. Positivity specifies the times in the statement; the finite restriction argument
also works at time zero.

Source: [N. Berestycki, *Recent Progress in Coalescent Theory*
(2009, §2.1.1)][berestycki2009coalescent] (not read; unverified) -/
theorem exchangeable_at_time (t : ℝ≥0) (_ht : 0 < t)
    (ν : Measure (ℕ × ℕ → Bool)) [IsProbabilityMeasure ν]
    (hν : ∀ n : ℕ, 0 < n →
      ν.map (fun x (ij : Fin n × Fin n) => x (ij.1.val, ij.2.val)) =
        (ctmcPathMeasure (isRateMatrix_partitionRate (n := n))
          (fun P => (PMF.pure (⊥ : SamplePartition n) P).toReal)).map
            (fun x (ij : Fin n × Fin n) => decide (ij.1 ∈ (x t).part ij.2)))
    (σ : Equiv.Perm ℕ) :
    ν.map (fun x (ij : ℕ × ℕ) => x (σ ij.1, σ ij.2)) = ν := by
  refine exchangeable_of_restrictions ν (fun m hm τ => ?_) σ
  let read : (ℝ≥0 → SamplePartition m) → Fin m × Fin m → Bool :=
    fun x ij => decide (ij.1 ∈ (x t).part ij.2)
  let perm : (Fin m × Fin m → Bool) → Fin m × Fin m → Bool :=
    fun y ij => y (τ ij.1, τ ij.2)
  let act : (ℝ≥0 → SamplePartition m) → ℝ≥0 → SamplePartition m := fun x u => (x u).comap τ
  have mr : Measurable read :=
    (Measurable.of_discrete (f := fun P : SamplePartition m =>
      fun ij : Fin m × Fin m => decide (ij.1 ∈ P.part ij.2))).comp (measurable_pi_apply t)
  have mp : Measurable perm := Measurable.of_eval fun _ => measurable_pi_apply _
  have ma : Measurable act := Measurable.of_eval fun u =>
    (Measurable.of_discrete (f := fun P : SamplePartition m => P.comap τ)).comp
      (measurable_pi_apply u)
  have comm : perm ∘ read = read ∘ act := by
    funext x ij
    simp [read, perm, act, Finpartition.mem_part_iff_exists, Finpartition.parts_comap_equiv]
  have obs := congrArg (Measure.map perm) (hν m hm)
  rw [Measure.map_map mp (Measurable.of_eval fun _ => measurable_pi_apply _),
    Measure.map_map mp mr, comm, ← Measure.map_map mr ma] at obs
  have law := (generator_relabelling_and_laws τ).2.2
  exact obs.trans ((congrArg (Measure.map read) law).trans (hν m hm).symm)

end RelabelledPartition
