/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.AlignmentRecovery
import all Domains.Biology.Phylogenetics.AlignmentRecovery
import all Domains.Biology.Phylogenetics.MetalEdgeLengths
import all CSLibExt.Bioinformatics.Phylogenetics.Splits

/-!
**Rooted topology from UPGMA heights.** A nonempty leaf subset is a clade precisely when
every pair of its distinct leaves forms the cherry against each outsider. Applying this
test to the recorded heights of a completed run reconstructs the actual species hierarchy,
not merely a list of true inequalities.

Source: G. Dasarathy, R. Nowak and S. Roch, *Data requirement for phylogenetic inference from
multiple loci: a new distance method*, [arXiv:1404.7055][dasarathy2015metal],
Theorems 1–2.
-/

public noncomputable section

open Finset Real MeasureTheory
open Cslib.Bioinformatics.Phylogenetics.Splits
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (IsBinaryHierarchy)
open Domains.Biology.Phylogenetics.StochasticFarris (Alignment SpeciesPhylogeny)
open Domains.Biology.Phylogenetics.MetalEdgeLengths
open Domains.Biology.Phylogenetics.CoalescentPairPaths
open Domains.Biology.Phylogenetics.ClockSpeciesGeometry
open Domains.Biology.Phylogenetics.AlignmentRecovery
open Domains.Biology.Phylogenetics.AlignmentExpectation
open Domains.Biology.Phylogenetics.MultilocusSignalBounds
open _root_.Phylogenetics.Metal (distance)

namespace Domains.Biology.Phylogenetics.RootedDecoder

private theorem cluster_of_triples {n : ℕ} {H : Finset (Finset (Fin n))}
    (hH : IsBinaryHierarchy univ H) {C : Finset (Fin n)} (hne : C.Nonempty)
    (htrue : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∉ C, x ≠ y → DisplaysTriplet H ⟨x, y, z⟩) : C ∈ H := by
  rcases hne.exists_eq_singleton_or_nontrivial with ⟨a, rfl⟩ | hnt
  · exact hH.2.2.1 a (mem_univ _)
  obtain ⟨A, B, ⟨x, hx⟩, ⟨y, hy⟩, hd, hu, hmin⟩ := exists_split_of_one_lt_card hH
    (subset_univ C) (one_lt_card_iff_nontrivial.mpr hnt)
  have hxy : x ≠ y := fun e ↦ disjoint_left.mp hd hx (e ▸ hy)
  have hxC := hu ▸ mem_union_left B hx
  have hyC := hu ▸ mem_union_right A hy
  obtain ⟨D, hD, hcard⟩ := exists_min_image (H.filter (C ⊆ ·)) Finset.card
    ⟨univ, mem_filter.mpr ⟨hH.1, subset_univ _⟩⟩
  rw [mem_filter] at hD
  by_contra hC
  obtain ⟨z, hzD, hzC⟩ := exists_of_ssubset (hD.2.ssubset_of_ne fun e ↦ hC (e ▸ hD.1))
  obtain ⟨E, hE, hxE, hyE, hzE⟩ := htrue x hxC y hyC z hzC hxy
  have hsize := hcard E (mem_filter.mpr ⟨hE, hmin E hE x hx y hy hxE hyE⟩)
  rcases hH.2.2.2.1 D hD.1 E hE with hin | hin | hdis
  · exact hzE (hin hzD)
  · exact hzE (eq_of_subset_of_card_le hin hsize ▸ hzD)
  · exact disjoint_left.mp hdis (hD.2 hxC) hxE

/-- **Clades decoded from a completed UPGMA run.** From its recorded height matrix $c$,
return all nonempty $C$ such that $c_{xy}<\min(c_{xz},c_{yz})$ for every distinct
$x,y\in C$ and $z\notin C$. This includes the singletons and the full leaf set.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], Theorem 2;
triplet characterization of the reconstructed hierarchy. -/
def clades {n : ℕ} (c : Fin n → Fin n → ℝ) : Finset (Finset (Fin n)) :=
  univ.filter fun C ↦ C.Nonempty ∧ ∀ x ∈ C, ∀ y ∈ C, ∀ z ∉ C, x ≠ y → c x y < min (c x z) (c y z)

private theorem clades_eq {n m k : ℕ} (S : SpeciesPhylogeny n)
    (hlab : S.tree.shape.leaves = univ.val)
    {χ : Alignment m k n} (h : RecoversRooted S χ) {c : Fin n → Fin n → ℝ}
    (hrun : UpgmaReaches (fun x y ↦ distance (x, y) χ) {univ} c) : clades c = S.tree.clusters := by
  have hH := clusters_binary S.tree (hlab ▸ univ.nodup)
  have ht : S.tree.taxa = univ := eq_univ_of_forall fun x ↦
    (S.tree.mem_taxa_iff_mem_leaves x).mpr (hlab ▸ mem_univ x)
  rw [ht] at hH
  ext C
  change C ∈ univ.filter _ ↔ _
  rw [mem_filter]
  constructor
  · rintro ⟨_, hne, hC⟩
    apply cluster_of_triples hH hne
    intro x hx y hy z hz hxy
    exact (h c hrun x y z hxy (fun e ↦ hz (e ▸ hx)) (fun e ↦ hz (e ▸ hy))).mpr
      (hC x hx y hy z hz hxy)
  · intro hC
    refine ⟨mem_univ _, (hH.2.1 _ hC).1, fun x hx y hy z hz hxy ↦ ?_⟩
    exact (h c hrun x y z hxy (fun e ↦ hz (e ▸ hx)) (fun e ↦ hz (e ▸ hy))).mp
      ⟨C, hC, hx, hy, hz⟩

/-- **Rooted species topology recovered by UPGMA.** For $n\ge3$, $k\ge1$ and $0<\epsilon<1$,
with contemporaneous tips, constant rate $\mu>0$, time floor $f>0$ and diameter bound
$\Delta$, the decoded hierarchy equals the species clades with probability at least
$1-\epsilon$ whenever $m\ge16e^{8\mu\Delta/3}(8\mu+3)^2\log(8\binom n3/\epsilon)/(9\mu^2 f^2)$.
A completed UPGMA run exists and every possible tie-breaking has this topology on the event.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], Theorem 2. -/
theorem upgma_recovers_rooted {n k m : ℕ} (S : SpeciesPhylogeny n) (hn : 3 ≤ n)
    (hlab : S.tree.shape.leaves = univ.val) (hc : Contemporaneous S) {μ f Δ ε : ℝ}
    (hμ : 0 < μ) (hf : 0 < f) (hbd : boundedBelow S f 0)
    (hr : ∀ U ∈ S.tree.clusters, S.mutationRate U = μ)
    (hd : ∀ x y, speciesPath S (fun _ ↦ 1) x y ≤ Δ) (hk : 0 < k) (hε : 0 < ε) (hε' : ε < 1)
    (hm : 16 * exp (8 * μ * Δ / 3) * (8 * μ + 3) ^ 2 / (9 * μ ^ 2 * f ^ 2) *
      log (8 * n.choose 3 / ε) ≤ m) : 1 - ε ≤ (Measure.pi (fun _ : Fin m ↦
        (locusLaw S hlab (boundedBelow_nonneg S hf.le le_rfl hbd) k).toMeasure)).real
        {χ | (∃ c, UpgmaReaches (fun x y ↦ distance (x, y) χ) {univ} c) ∧
          ∀ c, UpgmaReaches (fun x y ↦ distance (x, y) χ) {univ} c →
            clades c = S.tree.clusters} := by
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact (clock_recovery_probability S hn hlab hc hμ hf hbd hr hd hk hε hε' hm).trans
    (measureReal_mono (fun χ hχ ↦ ⟨exists_upgmaReaches_univ (fun x y ↦ distance (x, y) χ),
      fun _ hrun ↦ clades_eq S hlab hχ hrun⟩))

end Domains.Biology.Phylogenetics.RootedDecoder
