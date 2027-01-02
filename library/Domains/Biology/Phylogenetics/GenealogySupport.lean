/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.GenealogyLinearity
public import Domains.Biology.Phylogenetics.MarkedColumn
import all Domains.Biology.Phylogenetics.GenealogyNormalization
import all Domains.Biology.Phylogenetics.ForestPairSignal

/-!
**Support of the gene-tree expectation.** At every merger, the multiset of species labels
in the forest is preserved. Consequently a terminal genealogy has precisely the original
leaf multiset, so two tests that agree on all trees carrying this multiset have the same
expectation under the recursive gene-tree sampler.

Source: G. Dasarathy, R. Nowak and S. Roch, *Data requirement for phylogenetic inference from
multiple loci: a new distance method*, [arXiv:1404.7055][dasarathy2015metal], §2.
-/

public noncomputable section

open Finset MeasureTheory ProbabilityTheory
open Domains.Biology.Phylogenetics.StochasticFarris
open Domains.Biology.Phylogenetics.GenealogyNormalization
open Domains.Biology.Phylogenetics.ForestPairSignal
open Domains.Biology.Phylogenetics.FitchReconstructionAccuracy (leafLabels leafLabels_node)
open MathlibExt.Biology.Phylogenetics.JukesCantor (jcRateMatrix)
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent (SpeciesTree)
open Cslib.Bioinformatics.Phylogenetics (BranchLengthTree)

namespace Domains.Biology.Phylogenetics.GenealogySupport

private def leaves {n : ℕ} (g : GeneTree n) : Multiset (Fin n) :=
  leafLabels (g.2.toTree (jcRateMatrix 1))
private def labels {n : ℕ} (l : List (GeneTree n)) := (l.map leaves).sum

private theorem labels_elon {n : ℕ} (l : List (GeneTree n)) (u : ℝ) :
    labels (l.map (GeneTree.elongate u)) = labels l := by delta labels; rw [List.map_map]; rfl

private theorem labels_merge {n : ℕ} (l : List (GeneTree n)) (p : Fin l.length × Fin l.length)
    (hp : p ∈ rootPairs l.length) : labels (coalesce l p) = labels l :=
  coalesce_sum l p hp leaves (leafLabels_node _ _ _ _)

private theorem labels_append {n : ℕ} (l r : List (GeneTree n)) :
    labels (l ++ r) = labels l + labels r := by simp [labels]

private theorem within_eq {n : ℕ} (μ : ℝ) (F G : List (GeneTree n) → ℝ) (fuel : ℕ) (H : Option ℝ)
    (l : List (GeneTree n)) (hpos : 0 < l.length) (hbudget : l.length ≤ fuel + 1)
    (h : ∀ s : List (GeneTree n), labels s = labels l → 0 < s.length → s.length ≤ l.length →
      (H = none → s.length = 1) → F s = G s) : withinPopulation μ F fuel H l =
      withinPopulation μ G fuel H l := by
  induction fuel generalizing H l with
  | zero => exact h l rfl hpos le_rfl (fun _ ↦ by omega)
  | succ fuel ih =>
    rw [within_succ, within_succ]
    split_ifs with hsmall
    · cases H with
      | none => exact h l rfl hpos le_rfl (fun _ ↦ by omega)
      | some t => exact h _ (labels_elon ..) (by simpa using hpos) (by simp) (by simp)
    · apply integral_congr_ae
      refine ae_of_all _ fun u ↦ ?_
      have hstep (H' : Option ℝ) (hH : H = none → H' = none)
          (p : Fin (l.map (GeneTree.elongate (μ * u))).length ×
            Fin (l.map (GeneTree.elongate (μ * u))).length)
          (hp : p ∈ rootPairs (l.map (GeneTree.elongate (μ * u))).length) := by
        have hlen := coalesce_length _ p hp
        rw [List.length_map] at hlen
        exact ih H' (coalesce (l.map (GeneTree.elongate (μ * u))) p) (by omega) (by omega)
          (fun s hs hn hc hh ↦ h s (hs.trans ((labels_merge _ p hp).trans (labels_elon ..))) hn
            (by omega) (fun hroot ↦ hh (hH hroot)))
      cases H with
      | none => exact congrArg (· / _) (sum_congr rfl (hstep none (by simp)))
      | some t =>
        dsimp only
        split_ifs
        · exact h _ (labels_elon ..) (by simpa using hpos) (by simp) (by simp)
        · exact congrArg (· / _) (sum_congr rfl (hstep (some (t - u)) (by simp)))

private theorem exit_eq {n : ℕ} (S : SpeciesPhylogeny n) (T : SpeciesTree n)
    (hbudget : T.shape.leaves.card ≤ n) (F G : List (GeneTree n) → ℝ)
    (h : ∀ fs : List (GeneTree n), labels fs = T.shape.leaves → 0 < fs.length →
      fs.length ≤ T.shape.leaves.card → F fs = G fs) :
    S.exitExpectation T F = S.exitExpectation T G := by
  induction T generalizing F G with
  | leaf j =>
    apply h _ _ (by simp) (by rfl)
    simp [labels, leaves, BranchLengthTree.toTree, SpeciesTree.shape,
      MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree.leaves]
  | node l r t hl hr =>
    simp only [SpeciesTree.shape, MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree.leaves,
      Multiset.card_add] at hbudget
    change (S.exitExpectation l fun ll ↦ S.exitExpectation r fun rr ↦ withinPopulation
      (S.mutationRate (l.taxa ∪ r.taxa)) F n (some t) (ll ++ rr)) = _
    apply hl (by omega)
    intro ll hll hlpos hlmax
    apply hr (by omega)
    intro rr hrr hrpos hrmax
    apply within_eq
    · simp only [List.length_append]; omega
    · simp only [List.length_append]; omega
    · intro fs hv hpos hmax _
      apply h _ (hv.trans (by rw [labels_append, hll, hrr]; rfl)) hpos
      exact hmax.trans (by
        simpa [SpeciesTree.shape, MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree.leaves]
          using Nat.add_le_add hlmax hrmax)

/-- **Equality on supported genealogies.** If each of the $n$ sampled species occurs exactly
once on the species tree, tests $F,G$ agreeing on every gene tree with these labels satisfy
$\mathbb E[F]=\mathbb E[G]$. No regularity condition on the tests is needed for equality.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], §2. -/
theorem geneExpectation_congr {n : ℕ} (S : SpeciesPhylogeny n)
    (hlab : S.tree.shape.leaves = (univ : Finset (Fin n)).val) (F G : GeneTree n → ℝ)
    (h : ∀ g : GeneTree n, leafLabels (g.2.toTree (jcRateMatrix 1)) = (univ : Finset (Fin n)).val →
      F g = G g) : S.geneExpectation F = S.geneExpectation G := by
  have hsize := congrArg Multiset.card hlab
  rw [card_val, card_univ, Fintype.card_fin] at hsize
  delta SpeciesPhylogeny.geneExpectation
  cases ht : S.tree with
  | leaf i =>
    apply h
    rw [ht] at hlab
    simpa [BranchLengthTree.toTree, SpeciesTree.shape,
      MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree.leaves] using hlab
  | node l r t =>
    rw [ht] at hlab hsize
    have hn : l.shape.leaves.card + r.shape.leaves.card = n := by
      simpa [SpeciesTree.shape, MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree.leaves]
        using hsize
    apply exit_eq _ _ (by omega)
    intro ll hll hlpos hlmax
    apply exit_eq _ _ (by omega)
    intro rr hrr hrpos hrmax
    apply within_eq
    · simp only [List.length_append]; omega
    · simp only [List.length_append]; omega
    · intro fs hv _ _ hs
      obtain ⟨g, rfl⟩ := List.length_eq_one_iff.mp (hs rfl)
      apply h g
      change labels [g] = _ at hv
      rw [labels_append, hll, hrr] at hv
      simp only [SpeciesTree.shape, MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree.leaves]
        at hlab
      exact (by simpa only [labels, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, leaves] using hv : leafLabels _ = l.shape.leaves + r.shape.leaves).trans hlab

private theorem exit_scale {n : ℕ} (S : SpeciesPhylogeny n) (T : SpeciesTree n) (c : ℝ)
    (F : List (GeneTree n) → ℝ) :
    S.exitExpectation T (fun l ↦ c * F l) = c * S.exitExpectation T F := by
  induction T generalizing F with
  | leaf i => rfl
  | node L R t hl hr =>
    change (S.exitExpectation L fun l ↦ S.exitExpectation R fun r ↦ withinPopulation
      (S.mutationRate (L.taxa ∪ R.taxa)) (fun l ↦ c * F l) n (some t) (l ++ r)) = _
    simp_rw [within_mul, hr, hl]
    rfl

/-- **Constant multipliers in the genealogy expectation.** For $c\in\mathbb R$ and a
real-valued test $F$, the recursive gene-tree expectation satisfies $E(cF)=cE(F)$.
This identity also holds for totalized integrals outside their integrable domain.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], §2. -/
theorem geneExpectation_mul {n : ℕ} (S : SpeciesPhylogeny n) (c : ℝ) (F : GeneTree n → ℝ) :
    S.geneExpectation (fun g ↦ c * F g) = c * S.geneExpectation F := by
  delta SpeciesPhylogeny.geneExpectation
  cases S.tree with
  | leaf i => rfl
  | node L R t =>
    dsimp only
    have hF : (fun fs : List (GeneTree n) ↦ match fs with | [g] => c * F g | _ => 0) =
        fun fs ↦ c * (match fs with | [g] => F g | _ => 0) := by
      funext fs
      cases fs with
      | nil => exact (mul_zero _).symm
      | cons g l => cases l <;> simp
    have scaled (K : List (GeneTree n) → ℝ) :
        (S.exitExpectation L fun l ↦ S.exitExpectation R fun r ↦ withinPopulation
          (S.mutationRate univ) (fun fs ↦ c * K fs) n none (l ++ r)) =
        c * (S.exitExpectation L fun l ↦ S.exitExpectation R fun r ↦ withinPopulation
          (S.mutationRate univ) K n none (l ++ r)) := by simp_rw [within_mul, exit_scale]
    exact (congrArg (fun K ↦ S.exitExpectation L fun l ↦ S.exitExpectation R fun r ↦
      withinPopulation (S.mutationRate univ) K n none (l ++ r)) hF).trans
      (scaled (fun fs ↦ match fs with | [g] => F g | _ => 0))

end Domains.Biology.Phylogenetics.GenealogySupport
