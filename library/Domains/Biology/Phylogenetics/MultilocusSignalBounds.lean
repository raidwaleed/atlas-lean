/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.AlignmentExpectation
public import Domains.Biology.Phylogenetics.ConcatenatedDistanceSampling
import all Domains.Biology.Phylogenetics.MetalEdgeLengths
import all Domains.Biology.Phylogenetics.CoalescentPairPaths

/-!
**Uniform control of the species-tree signal.** Upper mutation-rate and path-length bounds
keep the expected mismatch fraction away from saturation. Under a clock the ancestral
attenuation is independent of the population in which the tracked lineages first meet.

Source: G. Dasarathy, R. Nowak and S. Roch, *Data requirement for phylogenetic inference from
multiple loci: a new distance method*, [arXiv:1404.7055][dasarathy2015metal],
§2 and Theorems 1–4.
-/

public noncomputable section

open Finset Real MeasureTheory
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent (SpeciesTree)
open Domains.Biology.Phylogenetics.StochasticFarris (SpeciesPhylogeny)
open Domains.Biology.Phylogenetics.CoalescentPairPaths
open Domains.Biology.Phylogenetics.MetalEdgeLengths
open Domains.Biology.Phylogenetics.MetalAncestralSignal
open Domains.Biology.Phylogenetics.AlignmentExpectation
open Domains.Biology.Phylogenetics.ConcatenatedDistances

namespace Domains.Biology.Phylogenetics.MultilocusSignalBounds

private theorem lower_mono {n : ℕ} (S : SpeciesPhylogeny n) (T : SpeciesTree n) {f b : ℝ}
    (hf : 0 ≤ f) (hb : 0 ≤ b) (h : lowerBounds S f b T) : lowerBounds S 0 0 T := by
  induction T with
  | leaf i => exact ⟨hf.trans h.1, hb.trans h.2⟩
  | node l r t hl hr => exact ⟨hf.trans h.1, hb.trans h.2.1, hl h.2.2.1, hr h.2.2.2⟩

/-- **Forgetting positive lower bounds.** If each physical time is at least $f\ge0$ and
mutation rate at least $b\ge0$, the nonnegative-parameter alignment law is defined.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], §2. -/
theorem boundedBelow_nonneg {n : ℕ} (S : SpeciesPhylogeny n) {f b : ℝ} (hf : 0 ≤ f) (hb : 0 ≤ b)
    (h : boundedBelow S f b) : boundedBelow S 0 0 := by
  obtain ⟨hμ, h⟩ := h
  refine ⟨hb.trans hμ, ?_⟩
  cases ht : S.tree with
  | leaf _ => trivial
  | node l r t =>
    rw [ht] at h
    exact ⟨lower_mono S l hf hb h.1, lower_mono S r hf hb h.2⟩

private theorem branch_floor {a u t q : ℝ} (ha : 0 ≤ a) (hau : a ≤ u) (ht : 0 ≤ t)
    (hq : 1 / (1 + u) ≤ q) : 1 / (1 + u) ≤ branchSignal a t q := by
  have hrec := one_div_le_one_div_of_le (show 0 < 1 + a by positivity)
    (show 1 + a ≤ 1 + u by linarith)
  have he : exp (-(1 + a) * t) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  rw [branchSignal_eq ha, div_eq_mul_one_div (1 - _)]
  calc
    _ = (1 - exp (-(1 + a) * t)) * (1 / (1 + u)) + exp (-(1 + a) * t) * (1 / (1 + u)) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hrec (sub_nonneg.mpr he))
      (mul_le_mul_of_nonneg_left hq (exp_pos _).le)

private theorem descend_floor {n : ℕ} (S : SpeciesPhylogeny n) {u : ℝ} (T : SpeciesTree n)
    (hlo : lowerBounds S 0 0 T) (hu : ∀ A ∈ T.clusters, S.mutationRate A ≤ u)
    (x y : Fin n) (q : ℝ) (hq : 1 / (1 + 8 * u / 3) ≤ q) :
    1 / (1 + 8 * u / 3) ≤ descend S.mutationRate x y q T := by
  induction T generalizing q with
  | leaf i => exact hq
  | node l r t hl hr =>
    obtain ⟨ht, hμ, hL, hR⟩ := hlo
    have hU := hu _ (SpeciesTree.taxa_mem_clusters (.node l r t))
    change S.mutationRate (l.taxa ∪ r.taxa) ≤ u at hU
    change 0 ≤ S.mutationRate (l.taxa ∪ r.taxa) at hμ
    have hq' := branch_floor (show 0 ≤ 8 * S.mutationRate (l.taxa ∪ r.taxa) / 3 by positivity)
      (show 8 * S.mutationRate (l.taxa ∪ r.taxa) / 3 ≤ 8 * u / 3 by linarith) ht hq
    rw [descend_node]
    split_ifs
    · exact hl hL (fun A hA ↦ hu A (mem_insert_of_mem (mem_union_left _ hA))) _ hq'
    · exact hr hR (fun A hA ↦ hu A (mem_insert_of_mem (mem_union_right _ hA))) _ hq'
    · exact hq'
    · exact hq

private theorem root_floor {n : ℕ} (S : SpeciesPhylogeny n) {u : ℝ} (hu : 0 < u)
    (hlo : boundedBelow S 0 0) (hμ : ∀ A ∈ S.tree.clusters, S.mutationRate A ≤ u)
    (hroot : S.mutationRate univ ≤ u) (x y : Fin n) :
    1 / (1 + 8 * u / 3) ≤ ancestralSignal S x y := by
  obtain ⟨h₀, hls⟩ := hlo
  have hq := one_div_le_one_div_of_le (show 0 < 1 + 8 * S.mutationRate univ / 3 by positivity)
    (show 1 + 8 * S.mutationRate univ / 3 ≤ 1 + 8 * u / 3 by linarith)
  delta ancestralSignal
  cases ht : S.tree with
  | leaf i => exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  | node l r t =>
    rw [ht] at hls hμ
    dsimp only
    split_ifs
    · exact descend_floor S l hls.1
        (fun A hA ↦ hμ A (mem_insert_of_mem (mem_union_left _ hA))) x y _ hq
    · exact descend_floor S r hls.2
        (fun A hA ↦ hμ A (mem_insert_of_mem (mem_union_right _ hA))) x y _ hq
    · exact hq

/-- **Population signal above saturation.** Suppose all rates are at most $u>0$, all times
and rates are nonnegative, and the species substitution distance between two distinct leaves
is at most $u\Delta$. Then $1-4\mathbb E[\hat p]/3\ge3e^{-4u\Delta/3}/(8u+3)>0$.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], Theorem 4. -/
theorem alignment_signal_floor {n k m : ℕ} (S : SpeciesPhylogeny n)
    (hlab : S.tree.shape.leaves = univ.val)
    (hlo : boundedBelow S 0 0) {u Δ : ℝ} (hu : 0 < u)
    (hμ : ∀ A ∈ S.tree.clusters, S.mutationRate A ≤ u)
    (hroot : S.mutationRate univ ≤ u) {x y : Fin n} (hxy : x ≠ y)
    (hd : speciesPath S S.mutationRate x y ≤ u * Δ) (hk : 0 < k) (hm : 0 < m) :
    3 * exp (-4 * u * Δ / 3) / (8 * u + 3) ≤ 1 - 4 / 3 *
      ∫ χ, _root_.Phylogenetics.Metal.distance (x, y) χ ∂Measure.pi
        (fun _ : Fin m ↦ (locusLaw S hlab hlo k).toMeasure) := by
  rw [integral_mismatch S hlab hlo hxy hk hm]
  have h₁ := root_floor S hu hlo hμ hroot x y
  have h₂ := exp_le_exp.mpr
    (show -4 * u * Δ / 3 ≤ -4 / 3 * speciesPath S S.mutationRate x y by linarith)
  have h₃ := mul_le_mul h₂ h₁ (by positivity) (exp_pos _).le
  have hre : 3 * exp (-4 * u * Δ / 3) / (8 * u + 3) =
      exp (-4 * u * Δ / 3) * (1 / (1 + 8 * u / 3)) := by
    field_simp
    ring
  rw [hre]
  linarith only [h₃]

private theorem through_compare {n : ℕ} (S : SpeciesPhylogeny n) {u : ℝ} (T : SpeciesTree n)
    (hlo : lowerBounds S 0 0 T) (hu : ∀ A ∈ T.clusters, S.mutationRate A ≤ u) (x y : Fin n) :
    SpeciesPhylogeny.heights.through
      {S with mutationRate := fun U ↦ if y ∈ U then 0 else S.mutationRate U} x T ≤
      u * SpeciesPhylogeny.heights.through
        {S with mutationRate := fun U ↦ if y ∈ U then 0 else 1} x T := by
  induction T with
  | leaf i =>
    have hb := hu _ (SpeciesTree.taxa_mem_clusters (.leaf i))
    have ht := hlo.1
    change S.mutationRate {i} ≤ u at hb
    change 0 ≤ S.terminalTime i at ht
    simp only [through_leaf]
    by_cases hx : i = x
    · subst x
      by_cases hy : y ∈ ({i} : Finset (Fin n)) <;> simp only [hy, ite_true, ite_false, mul_zero,
        mul_one] <;> nlinarith [mul_le_mul_of_nonneg_left hb ht]
    · simp [hx]
  | node l r t hl hr =>
    obtain ⟨ht, _, hL, hR⟩ := hlo
    have hb := hu _ (SpeciesTree.taxa_mem_clusters (.node l r t))
    change S.mutationRate (l.taxa ∪ r.taxa) ≤ u at hb
    have h₁ := hl hL (fun A ha ↦ hu A (mem_insert_of_mem (mem_union_left _ ha)))
    have h₂ := hr hR (fun A ha ↦ hu A (mem_insert_of_mem (mem_union_right _ ha)))
    simp only [through_node]
    by_cases hx : x ∈ l.taxa ∪ r.taxa <;> by_cases hy : y ∈ l.taxa ∪ r.taxa <;>
      simp only [hx, hy, ite_true, ite_false, mul_zero, mul_one, zero_add] <;>
        nlinarith only [h₁, h₂, mul_le_mul_of_nonneg_left hb ht]

private theorem path_bound {n : ℕ} (S : SpeciesPhylogeny n) (hS : boundedBelow S 0 0)
    {u : ℝ} (hμ : ∀ A ∈ S.tree.clusters, S.mutationRate A ≤ u) (x y : Fin n) :
    speciesPath S S.mutationRate x y ≤ u * speciesPath S (fun _ ↦ 1) x y := by
  have hbound := hS.2
  delta speciesPath exclusiveHeight SpeciesPhylogeny.heights
  cases ht : S.tree with
  | leaf _ => simp
  | node l r t =>
    rw [ht] at hbound hμ
    have hl (v w : Fin n) := through_compare S l hbound.1
      (fun A ha ↦ hμ A (mem_insert_of_mem (mem_union_left _ ha))) v w
    have hr (v w : Fin n) := through_compare S r hbound.2
      (fun A ha ↦ hμ A (mem_insert_of_mem (mem_union_right _ ha))) v w
    dsimp only
    rw [ht] at hl hr
    linarith only [hl x y, hl y x, hr x y, hr y x]

private theorem fixed_clock {n : ℕ} (S : SpeciesPhylogeny n) {μ : ℝ} (hμ : 0 < μ)
    (T : SpeciesTree n) (hr : ∀ A ∈ T.clusters, S.mutationRate A = μ) (x y : Fin n) :
    descend S.mutationRate x y (1 / (1 + 8 * μ / 3)) T = 1 / (1 + 8 * μ / 3) := by
  induction T with
  | leaf _ => rfl
  | node l r t hl hr' =>
    have hf : branchSignal (8 * μ / 3) t (1 / (1 + 8 * μ / 3)) = 1 / (1 + 8 * μ / 3) := by
      rw [branchSignal_eq (by positivity)]
      ring
    have ht := hr _ (SpeciesTree.taxa_mem_clusters (.node l r t))
    change S.mutationRate (l.taxa ∪ r.taxa) = μ at ht
    rw [descend_node, ht, hf]
    split_ifs <;> first
      | exact hl (fun A h ↦ hr A (mem_insert_of_mem (mem_union_left _ h)))
      | exact hr' (fun A h ↦ hr A (mem_insert_of_mem (mem_union_right _ h)))
      | rfl

private theorem through_scale {n : ℕ} (S : SpeciesPhylogeny n) (x y : Fin n) (μ : ℝ)
    (T : SpeciesTree n) :
    SpeciesPhylogeny.heights.through {S with mutationRate := fun U ↦ if y ∈ U then 0 else μ} x T =
      μ * SpeciesPhylogeny.heights.through
        {S with mutationRate := fun U ↦ if y ∈ U then 0 else 1} x T := by
  induction T with
  | leaf i =>
    simp only [through_leaf]
    by_cases hx : i = x
    · subst x
      by_cases hy : y ∈ ({i} : Finset (Fin n)) <;> simp [hy, mul_comm]
    · simp [hx]
  | node l r t hl hr =>
    simp only [through_node, hl, hr]
    by_cases hx : x ∈ l.taxa ∪ r.taxa <;> by_cases hy : y ∈ l.taxa ∪ r.taxa <;>
      simp [hx, hy] <;> ring

private theorem path_scaled {n : ℕ} (S : SpeciesPhylogeny n) (μ : ℝ) (x y : Fin n) :
    speciesPath S (fun _ ↦ μ) x y = μ * speciesPath S (fun _ ↦ 1) x y := by
  delta speciesPath exclusiveHeight SpeciesPhylogeny.heights
  cases ht : S.tree with
  | leaf _ => simp
  | node l r t =>
    dsimp only
    have hg (v w : Fin n) (T : SpeciesTree n) := through_scale S v w μ T
    rw [ht] at hg
    rw [hg x y l, hg x y r, hg y x l, hg y x r]
    ring

private theorem through_rate {n : ℕ} (S : SpeciesPhylogeny n) (μ : ℝ) (x y : Fin n)
    (T : SpeciesTree n) (hr : ∀ U ∈ T.clusters, S.mutationRate U = μ) :
    SpeciesPhylogeny.heights.through
      {S with mutationRate := fun U ↦ if y ∈ U then 0 else S.mutationRate U} x T =
      SpeciesPhylogeny.heights.through
        {S with mutationRate := fun U ↦ if y ∈ U then 0 else μ} x T := by
  induction T with
  | leaf i =>
    have h := hr _ (SpeciesTree.taxa_mem_clusters (.leaf i))
    change S.mutationRate {i} = μ at h
    simp only [through_leaf, h]
  | node l r t hl hr' =>
    have he := hr _ (SpeciesTree.taxa_mem_clusters (.node l r t))
    change S.mutationRate (l.taxa ∪ r.taxa) = μ at he
    simp only [through_node, he, hl (fun U h ↦ hr U (mem_insert_of_mem (mem_union_left _ h))),
      hr' (fun U h ↦ hr U (mem_insert_of_mem (mem_union_right _ h)))]

private theorem path_rate {n : ℕ} (S : SpeciesPhylogeny n) (μ : ℝ) (x y : Fin n)
    (hr : ∀ U ∈ S.tree.clusters, S.mutationRate U = μ) :
    speciesPath S S.mutationRate x y = speciesPath S (fun _ ↦ μ) x y := by
  delta speciesPath exclusiveHeight SpeciesPhylogeny.heights
  cases ht : S.tree with
  | leaf _ => rfl
  | node l r t =>
    rw [ht] at hr
    have hl (v w : Fin n) := through_rate S μ v w l
      (fun U h ↦ hr U (mem_insert_of_mem (mem_union_left _ h)))
    have hR (v w : Fin n) := through_rate S μ v w r
      (fun U h ↦ hr U (mem_insert_of_mem (mem_union_right _ h)))
    rw [ht] at hl hR
    dsimp only
    rw [hl, hR, hl, hR]

/-- **Clock expectation under the normalized alignment law.** With constant rate $\mu>0$,
for distinct $x,y$ the mean is the two-lineage clock mean at their total species path
$\tau_{xy}$. Self-comparisons have mean zero by definition of the mismatch statistic.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], Theorem 1. -/
theorem alignment_clock_matrix {n k m : ℕ} (S : SpeciesPhylogeny n)
    (hlab : S.tree.shape.leaves = univ.val) (hS : boundedBelow S 0 0) {μ : ℝ}
    (hμ : 0 < μ) (hr : ∀ U ∈ S.tree.clusters, S.mutationRate U = μ) (hk : 0 < k) (hm : 0 < m)
    (x y : Fin n) :
    (∫ χ, _root_.Phylogenetics.Metal.distance (x, y) χ ∂Measure.pi
      (fun _ : Fin m ↦ (locusLaw S hlab hS k).toMeasure)) =
      clockMatrix μ (speciesPath S (fun _ ↦ 1)) x y := by
  by_cases he : x = y
  · subst y
    delta _root_.Phylogenetics.Metal.distance _root_.Phylogenetics.Metal.agreement clockMatrix
    simp
  rw [integral_mismatch S hlab hS he hk hm]
  delta clockMatrix
  rw [ite_eq_right he, clockPairMean_eq hμ]
  have hq : ancestralSignal S x y = 1 / (1 + 8 * μ / 3) := by
    delta ancestralSignal
    cases ht : S.tree with
    | leaf i =>
      have hall (v : Fin n) : v = i := by
        have hv := (S.tree.mem_taxa_iff_mem_leaves v).mpr (hlab ▸ mem_univ v)
        simpa [ht, SpeciesTree.taxa] using hv
      exact (he ((hall x).trans (hall y).symm)).elim
    | node l r t =>
      have hall : S.tree.taxa = univ := eq_univ_of_forall fun v ↦
        (S.tree.mem_taxa_iff_mem_leaves v).mpr (hlab ▸ mem_univ v)
      have hroot := hr _ (SpeciesTree.taxa_mem_clusters S.tree)
      rw [hall] at hroot
      rw [ht] at hr
      simp only [hroot]
      split_ifs
      · exact fixed_clock S hμ l (fun U h ↦ hr U (mem_insert_of_mem (mem_union_left _ h))) x y
      · exact fixed_clock S hμ r (fun U h ↦ hr U (mem_insert_of_mem (mem_union_right _ h))) x y
      · rfl
  rw [hq, path_rate S μ x y hr, path_scaled]
  have heq : -4 / 3 * (μ * speciesPath S (fun _ ↦ 1) x y) =
      -4 * μ * speciesPath S (fun _ ↦ 1) x y / 3 := by ring
  rw [heq]
  field_simp
  ring

end Domains.Biology.Phylogenetics.MultilocusSignalBounds
