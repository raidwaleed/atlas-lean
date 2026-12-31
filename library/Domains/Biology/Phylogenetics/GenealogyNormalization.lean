/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.MultilocusCoalescentJC

/-!
**Normalization of the random genealogy.** A binary merger replaces two roots by one.
Consequently a population entered by $b$ lineages requires at most $b-1$ mergers, and
the infinite ancestral population leaves exactly one tree.

Source: G. Dasarathy, R. Nowak and S. Roch, *Data requirement for phylogenetic inference from
multiple loci: a new distance method*, [arXiv:1404.7055][dasarathy2015metal],
§2, multispecies coalescent with one sampled lineage per species.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open Domains.Biology.Phylogenetics.StochasticFarris
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent (SpeciesTree)

namespace Domains.Biology.Phylogenetics.GenealogyNormalization

private theorem rest_length {T : Type*} (l : List T) (a b : Fin l.length) (hab : a < b) :
    ((l.zipIdx.filter fun z ↦ z.2 != a.val && z.2 != b.val).map Prod.fst).length + 2 =
      l.length := by
  have hcount : (l.zipIdx.filter fun z ↦ z.2 != a.val && z.2 != b.val).length =
      ((List.range l.length).filter fun i ↦ i != a.val && i != b.val).length := by
    simp only [← List.countP_eq_length_filter, List.range_eq_range', ← List.zipIdx_map_snd 0 l,
      List.countP_map, Function.comp_def]
  have hset : ((List.range l.length).filter fun i ↦ i != a.val && i != b.val).toFinset =
      ((range l.length).erase a.val).erase b.val := by
    ext i
    simp [and_left_comm, and_comm, and_assoc]
  have hcard := congrArg Finset.card hset
  rw [List.toFinset_card_of_nodup (List.nodup_range.filter _), card_erase_of_mem
    (mem_erase.mpr ⟨(show a.val < b.val from hab).ne', mem_range.mpr b.isLt⟩),
    card_erase_of_mem (mem_range.mpr a.isLt), card_range] at hcard
  simp only [List.length_map, hcount, hcard]
  omega

/-- **One fewer lineage after a merger.** Choosing any allowed pair of roots in a forest
of size $b$ produces exactly $b-1$ roots, irrespective of the branch lengths.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], §2. -/
theorem coalesce_length {n : ℕ} (l : List (GeneTree n)) (p : Fin l.length × Fin l.length)
    (hp : p ∈ rootPairs l.length) : (coalesce l p).length + 1 = l.length := by
  have h := rest_length l p.1 p.2 (mem_filter.mp hp).2
  exact h

private theorem uniform_pair_average {n : ℕ} (hn : 2 ≤ n) (F : Fin n × Fin n → ℝ) (w : ℝ)
    (hF : ∀ p ∈ rootPairs n, F p = w) : (∑ p ∈ rootPairs n, F p) / (rootPairs n).card = w := by
  have hne : (rootPairs n).Nonempty := by
    exact ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), mem_filter.mpr ⟨mem_univ _, Nat.zero_lt_one⟩⟩
  rw [sum_congr rfl hF, sum_const, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hne.card_pos.ne']

private theorem within_succ {n : ℕ} (μ : ℝ) (F : List (GeneTree n) → ℝ) (fuel : ℕ)
    (H : Option ℝ) (l : List (GeneTree n)) : withinPopulation μ F (fuel + 1) H l =
      if l.length ≤ 1 then F (match H with
        | none => l
        | some u => l.map (GeneTree.elongate (μ * u)))
      else ∫ t : ℝ, (match H with
        | none => (∑ p ∈ rootPairs (l.map (GeneTree.elongate (μ * t))).length,
            withinPopulation μ F fuel none (coalesce (l.map (GeneTree.elongate (μ * t))) p)) /
              (rootPairs (l.map (GeneTree.elongate (μ * t))).length).card
        | some u => if u ≤ t then F (l.map (GeneTree.elongate (μ * u)))
            else (∑ p ∈ rootPairs (l.map (GeneTree.elongate (μ * t))).length,
              withinPopulation μ F fuel (some (u - t))
                (coalesce (l.map (GeneTree.elongate (μ * t))) p)) /
                (rootPairs (l.map (GeneTree.elongate (μ * t))).length).card)
          ∂expMeasure (l.length.choose 2 : ℝ) := by cases H <;> rfl

private theorem within_constant {n : ℕ} (μ : ℝ) (F : List (GeneTree n) → ℝ) (w : ℝ)
    (fuel : ℕ) (horizon : Option ℝ) (l : List (GeneTree n)) (hl : 0 < l.length)
    (hbudget : l.length ≤ fuel + 1)
    (hF : ∀ l' : List (GeneTree n), 0 < l'.length → l'.length ≤ l.length →
      (horizon = none → l'.length = 1) → F l' = w) :
    withinPopulation μ F fuel horizon l = w := by
  induction fuel generalizing horizon l with
  | zero => exact hF _ hl le_rfl (fun _ ↦ by omega)
  | succ fuel ih =>
    rw [within_succ]
    split_ifs with hsmall
    · cases horizon with
      | none => exact hF l hl le_rfl (fun _ ↦ by omega)
      | some t => exact hF _ (by simpa using hl) (by simp) (by simp)
    · have hsize : 2 ≤ l.length := by omega
      have hprob : IsProbabilityMeasure (expMeasure (l.length.choose 2 : ℝ)) :=
        isProbabilityMeasure_expMeasure (Nat.cast_pos.mpr (Nat.choose_pos hsize))
      trans ∫ _t : ℝ, w ∂expMeasure (l.length.choose 2 : ℝ)
      swap
      · simp
      apply integral_congr_ae
      refine ae_of_all _ fun t ↦ ?_
      have hstep (H : Option ℝ) (hH : horizon = none → H = none) :
          (∑ p ∈ rootPairs (l.map (GeneTree.elongate (μ * t))).length,
            withinPopulation μ F fuel H (coalesce (l.map (GeneTree.elongate (μ * t))) p)) /
            (rootPairs (l.map (GeneTree.elongate (μ * t))).length).card = w := by
        apply uniform_pair_average (by simpa using hsize)
        intro p hp
        have hshrink := coalesce_length _ p hp
        rw [List.length_map] at hshrink
        apply ih H _ (by omega) (by omega)
        intro l' hpos hle hsingle
        exact hF l' hpos (by omega) (fun h ↦ hsingle (hH h))
      cases horizon with
      | none => exact hstep none (by simp)
      | some t' =>
        dsimp only
        split_ifs
        · exact hF _ (by simpa using hl) (by simp) (by simp)
        · exact hstep (some (t' - t)) (by simp)

private theorem exit_constant {n : ℕ} (S : SpeciesPhylogeny n) (T : SpeciesTree n)
    (w : ℝ) (F : List (GeneTree n) → ℝ) (hbudget : T.shape.leaves.card ≤ n) (hF :
      ∀ fs : List (GeneTree n), 0 < fs.length → fs.length ≤ T.shape.leaves.card → F fs = w) :
    S.exitExpectation T F = w := by
  induction T generalizing F with
  | leaf i => exact hF _ (by simp) (by simp [SpeciesTree.shape,
      MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree.leaves])
  | node l r t hl hr =>
    simp only [SpeciesTree.shape, MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree.leaves,
      Multiset.card_add] at hbudget hF
    change (S.exitExpectation l fun ll ↦ S.exitExpectation r fun rr ↦
      withinPopulation (S.mutationRate (l.taxa ∪ r.taxa)) F n (some t) (ll ++ rr)) = w
    apply hl _ (by omega)
    intro ll hll hll'
    apply hr _ (by omega)
    intro rr hrr hrr'
    apply within_constant
    · simp only [List.length_append]
      omega
    · simp only [List.length_append]
      omega
    · intro fs hpos hle _
      exact hF fs hpos (hle.trans (by simpa using Nat.add_le_add hll' hrr'))

/-- **The random genealogy has total weight one.** When all $n$ labels occur exactly once,
the expectation of a constant $c$ over the recursively generated, mutation-weighted gene
tree is $c$. In particular the fallback for an unfinished root forest loses no mass.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
§2, coalescent genealogy; normalization of the recursive sampler derived here. -/
theorem geneExpectation_const {n : ℕ} (S : SpeciesPhylogeny n)
    (hlabels : S.tree.shape.leaves = (univ : Finset (Fin n)).val) (w : ℝ) :
    S.geneExpectation (fun _ ↦ w) = w := by
  have hsize := congrArg Multiset.card hlabels
  rw [card_val, card_univ, Fintype.card_fin] at hsize
  unfold SpeciesPhylogeny.geneExpectation
  split
  · rfl
  next l r t htree =>
    rw [htree] at hsize
    simp only [SpeciesTree.shape, MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree.leaves,
      Multiset.card_add] at hsize
    apply exit_constant _ _ _ _ (by omega)
    intro ll hll hll'
    apply exit_constant _ _ _ _ (by omega)
    intro rr hrr hrr'
    apply within_constant
    · simp only [List.length_append]
      omega
    · simp only [List.length_append]
      omega
    · intro fs _ _ hsingle
      obtain ⟨G, rfl⟩ := List.length_eq_one_iff.mp (hsingle rfl)
      rfl

end Domains.Biology.Phylogenetics.GenealogyNormalization
