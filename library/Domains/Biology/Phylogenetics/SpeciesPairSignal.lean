/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.ForestPairSignal
public import Domains.Biology.Phylogenetics.MetalEdgeLengths
import all Domains.Biology.Phylogenetics.ForestPairSignal
import all Domains.Biology.Phylogenetics.MetalEdgeLengths
import all Domains.Biology.Phylogenetics.CoalescentPairPaths

/-!
**Projecting a species-tree genealogy onto a pair.** A descendant population can carry zero,
one or both of the marked species. Below their common ancestor the marked path length is
deterministic. Once they occur in the same population, the two-lineage signal propagates
through every ancestral branch, including the infinite root population.

Source: G. Dasarathy, R. Nowak and S. Roch, *Data requirement for phylogenetic inference from
multiple loci: a new distance method*, [arXiv:1404.7055][dasarathy2015metal],
§2 and Theorems 1 and 3.
-/

public noncomputable section

open Finset Real
open Cslib.Bioinformatics.Phylogenetics (BranchLengthTree)
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent (SpeciesTree)
open MathlibExt.Biology.Phylogenetics.JukesCantor (jcRateMatrix)
open Domains.Biology.Phylogenetics.StochasticFarris
open Domains.Biology.Phylogenetics.MarkedPairProjection
open Domains.Biology.Phylogenetics.ForestPairSignal
open Domains.Biology.Phylogenetics.MetalAncestralSignal
open Domains.Biology.Phylogenetics.CoalescentPairPaths
open Domains.Biology.Phylogenetics.MetalEdgeLengths

namespace Domains.Biology.Phylogenetics.SpeciesPairSignal

private def valid {n : ℕ} (x y : Fin n) (T : SpeciesTree n) (l : List (GeneTree n)) : Prop :=
  ownerCount x l = (if x ∈ T.taxa then 1 else 0) ∧ ownerCount y l = (if y ∈ T.taxa then 1 else 0) ∧
    0 < l.length ∧ l.length ≤ T.shape.leaves.card

private def payoff {n : ℕ} (x y : Fin n) (C : Finset (Fin n)) (q : ℝ) (l : List (GeneTree n)) : ℝ :=
  if x ∈ C ∧ y ∈ C then boundarySignal x y q l else signal x y l

private def advanceFactor {n : ℕ} (x y : Fin n) (C : Finset (Fin n)) (μ t : ℝ) : ℝ :=
  exp (-4 / 3 * (if x ∈ C ↔ y ∈ C then 0 else μ * t))

private theorem cross_population {n : ℕ} (x y : Fin n) (T : SpeciesTree n) (l : List (GeneTree n))
    (hl : valid x y T l) (hk : T.shape.leaves.card ≤ n) (F : List (GeneTree n) → ℝ) (c q : ℝ)
    {μ t : ℝ} (hμ : 0 ≤ μ) (ht : 0 ≤ t)
    (hF : ∀ v, valid x y T v → F v = c * payoff x y T.taxa q v) :
    withinPopulation μ F n (some t) l = c * advanceFactor x y T.taxa μ t *
      payoff x y T.taxa (branchSignal (8 * μ / 3) t q) l := by
  classical
  obtain ⟨hx, hy, hpos, hb⟩ := hl
  have hxl : ownerCount x l ≤ 1 := by rw [hx]; split <;> omega
  have hyl : ownerCount y l ≤ 1 := by rw [hy]; split <;> omega
  rw [within_ext x y μ F (fun s ↦ c * payoff x y T.taxa q s) n (some t) l hpos hxl hyl
    (fun s hs₁ hs₂ hs₃ hs₄ ↦ hF s ⟨hs₁.trans hx, hs₂.trans hy, hs₃, hs₄.trans hb⟩), within_mul]
  by_cases hboth : x ∈ T.taxa ∧ y ∈ T.taxa
  · rw [show payoff x y T.taxa q = boundarySignal x y q from funext fun s ↦ by simp [payoff, hboth]]
    simp only [payoff, advanceFactor, hboth.1, hboth.2, iff_self, ite_true,
      mul_zero, exp_zero, mul_one]
    rw [ite_eq_left hboth.1] at hx
    rw [ite_eq_left hboth.2] at hy
    exact congrArg (c * ·) (integrate_forest x y μ q hμ _ n (some t) ht l hx hy (by omega)
      (fun _ _ _ _ _ ↦ rfl))
  · rw [show payoff x y T.taxa q = signal x y from funext fun s ↦ by simp [payoff, hboth]]
    simp only [payoff, ite_eq_right hboth]
    have hz : ownerCount x l = 0 ∨ ownerCount y l = 0 := by
      by_cases hx' : x ∈ T.taxa
      · exact Or.inr (hy.trans (ite_eq_right (fun hy' ↦ hboth ⟨hx', hy'⟩)))
      · exact Or.inl (hx.trans (ite_eq_right hx'))
    have h := absent_population x y μ 1 hxl hyl hz (signal x y) n t l hpos (hb.trans hk)
      rfl rfl (fun _ _ _ _ _ ↦ (one_mul _).symm)
    rw [h, one_mul, hx, hy]
    by_cases h₁ : x ∈ T.taxa <;> by_cases h₂ : y ∈ T.taxa <;>
      simp_all [advanceFactor, mul_assoc, mul_left_comm, mul_comm]

private def crossing {n : ℕ} (x y : Fin n) (L R : Finset (Fin n)) (q : ℝ) : ℝ :=
  if (x ∈ L ∧ y ∈ R) ∨ (x ∈ R ∧ y ∈ L) then q else 1

private theorem both_if_joined {n : ℕ} {x y : Fin n} {T : SpeciesTree n} {l : List (GeneTree n)}
    (hl : valid x y T l) (hj : joined x y l) : x ∈ T.taxa ∧ y ∈ T.taxa := by
  constructor
  · by_contra hx
    exact absent_not_joined (Or.inl (hl.1.trans (ite_eq_right hx))) hj
  · by_contra hy
    exact absent_not_joined (Or.inr (hl.2.1.trans (ite_eq_right hy))) hj

private theorem valid_append {n : ℕ} {x y : Fin n} {L R : SpeciesTree n} {s t : List (GeneTree n)}
    (hs : valid x y L s) (ht : valid x y R t) (hLR : Disjoint L.taxa R.taxa) (u : ℝ) :
    valid x y (.node L R u) (s ++ t) := by
  have hc (v : Fin n) : ownerCount v (s ++ t) = ownerCount v s + ownerCount v t := by
    delta ownerCount
    rw [List.map_append, List.sum_append]
  have hadd (v : Fin n) : (if v ∈ L.taxa then 1 else 0) + (if v ∈ R.taxa then 1 else 0) =
      (if v ∈ L.taxa ∪ R.taxa then 1 else 0 : ℕ) := by
    have hd : v ∈ L.taxa → v ∉ R.taxa := fun h ↦ disjoint_left.mp hLR h
    by_cases h₁ : v ∈ L.taxa <;> by_cases h₂ : v ∈ R.taxa <;> simp_all
  exact ⟨by rw [hc, hs.1, ht.1, hadd]; rfl, by rw [hc, hs.2.1, ht.2.1, hadd]; rfl,
    by rw [List.length_append]; exact Nat.add_pos_left hs.2.2.1 _,
    by simpa [SpeciesTree.shape, MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree.leaves]
      using Nat.add_le_add hs.2.2.2 ht.2.2.2⟩

private theorem combine {n : ℕ} {x y : Fin n} {L R : SpeciesTree n} {s t : List (GeneTree n)}
    (hs : valid x y L s) (ht : valid x y R t) (hLR : Disjoint L.taxa R.taxa) (q : ℝ) :
    payoff x y (L.taxa ∪ R.taxa) q (s ++ t) =
      crossing x y L.taxa R.taxa q * payoff x y L.taxa q s * payoff x y R.taxa q t := by
  classical
  have hj : joined x y (s ++ t) ↔ joined x y s ∨ joined x y t := by
    simp only [joined, List.mem_append, or_and_right, exists_or]
  have hsig : signal x y (s ++ t) = signal x y s * signal x y t := by
    delta signal pathLength
    rw [List.map_append, List.sum_append, mul_add, exp_add]
  have dx : x ∈ L.taxa → x ∉ R.taxa := fun h ↦ disjoint_left.mp hLR h
  have dy : y ∈ L.taxa → y ∉ R.taxa := fun h ↦ disjoint_left.mp hLR h
  have hjl := both_if_joined hs
  have hjr := both_if_joined ht
  simp only [payoff, crossing, boundarySignal, hj, hsig, mem_union]
  by_cases xl : x ∈ L.taxa <;> by_cases xr : x ∈ R.taxa <;>
    by_cases yl : y ∈ L.taxa <;> by_cases yr : y ∈ R.taxa <;>
      by_cases jl : joined x y s <;> by_cases jr : joined x y t <;> simp_all <;> ring

private def target {n : ℕ} (S : SpeciesPhylogeny n) (x y : Fin n) (T : SpeciesTree n)
    (q : ℝ) : ℝ := exp (-4 / 3 * raw S x y T) *
      (if x ∈ T.taxa ∧ y ∈ T.taxa then descend S.mutationRate x y q T else 1)

private theorem target_node {n : ℕ} (S : SpeciesPhylogeny n) (x y : Fin n) (L R : SpeciesTree n)
    (t q : ℝ) (hd : Disjoint L.taxa R.taxa) :
    target S x y (.node L R t) q = advanceFactor x y (L.taxa ∪ R.taxa)
      (S.mutationRate (L.taxa ∪ R.taxa)) t * crossing x y L.taxa R.taxa
      (atChild S q (.node L R t)) * target S x y L (atChild S q (.node L R t)) *
      target S x y R (atChild S q (.node L R t)) := by
  have hdx : x ∈ L.taxa → x ∉ R.taxa := fun h ↦ disjoint_left.mp hd h
  have hdy : y ∈ L.taxa → y ∉ R.taxa := fun h ↦ disjoint_left.mp hd h
  have hat : atChild S q (.node L R t) =
      branchSignal (8 * S.mutationRate (L.taxa ∪ R.taxa) / 3) t q := rfl
  delta target
  rw [raw_node]
  simp only [descend_node, hat, advanceFactor, crossing, SpeciesTree.taxa, mem_union,
    mul_add, exp_add]
  delta cut
  simp only [mem_union]
  by_cases h₁ : x ∈ L.taxa <;> by_cases h₂ : x ∈ R.taxa <;>
    by_cases h₃ : y ∈ L.taxa <;> by_cases h₄ : y ∈ R.taxa <;>
      simp_all [mul_comm, mul_left_comm, mul_assoc]

private theorem leaf_valid {n : ℕ} (S : SpeciesPhylogeny n) (x y i : Fin n) :
    valid x y (.leaf i) [(S.terminalTime i * S.mutationRate {i}, .leaf i)] := by
  classical
  have hown (v : Fin n) (u : ℝ) : ownerCount v [(u, BranchLengthTree.leaf i)] =
      if v = i then 1 else 0 := by
    delta ownerCount carries
    simp [BranchLengthTree.toTree, FitchReconstructionAccuracy.leafLabels_leaf]
  simp [valid, SpeciesTree.taxa, hown, SpeciesTree.shape,
    MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree.leaves]

private theorem leaf_payoff {n : ℕ} (S : SpeciesPhylogeny n) {x y : Fin n} (hxy : x ≠ y)
    (i : Fin n) (q : ℝ) : payoff x y ({i} : Finset (Fin n)) q
      [(S.terminalTime i * S.mutationRate {i}, .leaf i)] = target S x y (.leaf i) q := by
  classical
  have hcarry (v : Fin n) : carries v (0, BranchLengthTree.leaf i) ↔ v = i := by
    delta carries
    simp [BranchLengthTree.toTree, FitchReconstructionAccuracy.leafLabels_leaf]
  simp only [payoff, target, SpeciesTree.taxa, mem_singleton]
  delta raw
  simp only [through_leaf]
  delta signal
  by_cases hx : x = i <;> by_cases hy : y = i <;>
    simp_all [singleton_path, inside_leaf, flag_eq, eq_comm]

private theorem exit_project {n : ℕ} (S : SpeciesPhylogeny n) {x y : Fin n} (hxy : x ≠ y)
    (T : SpeciesTree n) (hnd : T.shape.leaves.Nodup) (hk : T.shape.leaves.card ≤ n) {f b : ℝ}
    (hf : 0 ≤ f) (hb : 0 ≤ b) (hbd : lowerBounds S f b T) (c q : ℝ) (F : List (GeneTree n) → ℝ)
    (hF : ∀ l, valid x y T l → F l = c * payoff x y T.taxa q l) :
    S.exitExpectation T F = c * target S x y T q := by
  induction T generalizing F c q with
  | leaf i =>
    exact (hF _ (leaf_valid S x y i)).trans (congrArg (c * ·) (leaf_payoff S hxy i q))
  | node L R t ihl ihr =>
    obtain ⟨hl, hr, hdis⟩ := disjoint_children hnd
    have hcard : L.shape.leaves.card + R.shape.leaves.card ≤ n := by
      simpa [SpeciesTree.shape, MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree.leaves]
        using hk
    obtain ⟨ht, hμ, hbl, hbr⟩ := hbd
    generalize hq' : atChild S q (.node L R t) = q'
    have hQ : branchSignal (8 * S.mutationRate (L.taxa ∪ R.taxa) / 3) t q = q' := hq'
    have hinner (l : List (GeneTree n)) (hlv : valid x y L l) :
        S.exitExpectation R (fun r ↦ withinPopulation (S.mutationRate (L.taxa ∪ R.taxa)) F n
          (some t) (l ++ r)) = (c * advanceFactor x y (L.taxa ∪ R.taxa)
          (S.mutationRate (L.taxa ∪ R.taxa)) t * crossing x y L.taxa R.taxa q' *
          payoff x y L.taxa q' l) * target S x y R q' := by
      apply ihr hr (by omega) hbr
      intro r hrv
      have hp := cross_population x y _ _ (valid_append hlv hrv hdis t) hk F c q
        (hb.trans hμ) (hf.trans ht) hF
      simp only [SpeciesTree.taxa] at hp
      rw [hp, hQ, combine hlv hrv hdis]
      ring
    change (S.exitExpectation L fun l ↦ S.exitExpectation R (fun r ↦
      withinPopulation (S.mutationRate (L.taxa ∪ R.taxa)) F n (some t) (l ++ r))) = _
    rw [target_node S x y L R t q hdis, hq']
    have ho := ihl hl (by omega) hbl
      (c * advanceFactor x y (L.taxa ∪ R.taxa) (S.mutationRate (L.taxa ∪ R.taxa)) t *
        crossing x y L.taxa R.taxa q' * target S x y R q') q' _ (fun l hv ↦ (hinner l hv).trans
          (by ring))
    rw [ho]
    ring

private theorem root_target {n : ℕ} (S : SpeciesPhylogeny n) {x y : Fin n}
    {L R : SpeciesTree n} {t : ℝ} (ht : S.tree = .node L R t)
    (hd : Disjoint L.taxa R.taxa) (hx : x ∈ L.taxa ∪ R.taxa) (hy : y ∈ L.taxa ∪ R.taxa)
    {q : ℝ} (hq : 1 / (1 + 8 * S.mutationRate univ / 3) = q) :
    crossing x y L.taxa R.taxa q * target S x y L q * target S x y R q =
      exp (-4 / 3 * speciesPath S S.mutationRate x y) * ancestralSignal S x y := by
  have dx : x ∈ L.taxa → x ∉ R.taxa := fun h ↦ disjoint_left.mp hd h
  have dy : y ∈ L.taxa → y ∉ R.taxa := fun h ↦ disjoint_left.mp hd h
  delta target crossing ancestralSignal
  rw [ht, raw_root S ht]
  dsimp only
  rw [hq, mul_add, exp_add]
  simp only [mem_union] at hx hy
  by_cases xl : x ∈ L.taxa <;> by_cases xr : x ∈ R.taxa <;>
    by_cases yl : y ∈ L.taxa <;> by_cases yr : y ∈ R.taxa <;> simp_all <;> ring

/-- **Pair-path signal under the full multispecies genealogy.** For distinct sampled taxa,
the expectation of the Jukes–Cantor signal $e^{-4D/3}$ of their actual gene-tree path is
$e^{-4s/3}q$, where $s$ is their species substitution length and $q$ the two-lineage
ancestral signal at their common ancestor. Branch durations and rates have nonnegative
lower bounds. The derivation follows the forest recursion through every species population.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
§2 and Theorems 1 and 3; projection of the random genealogy. -/
theorem geneExpectation_pair_path {n : ℕ} (S : SpeciesPhylogeny n) {x y : Fin n} (hxy : x ≠ y)
    (hlabels : S.tree.shape.leaves = (univ : Finset (Fin n)).val) {f b : ℝ} (hf : 0 ≤ f)
    (hb : 0 ≤ b) (hbd : boundedBelow S f b) :
    S.geneExpectation (fun g ↦ exp (-4 / 3 * pathLength x y [g])) =
      exp (-4 / 3 * speciesPath S S.mutationRate x y) * ancestralSignal S x y := by
  have hall (v : Fin n) : v ∈ S.tree.taxa :=
    (S.tree.mem_taxa_iff_mem_leaves v).2 (by simp [hlabels])
  have hk := congrArg Multiset.card hlabels
  rw [card_val, card_univ, Fintype.card_fin] at hk
  have hnd : S.tree.shape.leaves.Nodup := hlabels ▸ univ.nodup
  obtain ⟨hrate, bounds⟩ := hbd
  cases ht : S.tree with
  | leaf i =>
    have hx := hall x
    have hy := hall y
    simp only [ht, SpeciesTree.taxa, mem_singleton] at hx hy
    exact (hxy (hx.trans hy.symm)).elim
  | node L R t =>
    rw [ht] at hnd bounds hk
    obtain ⟨hL, hR, hdis⟩ := disjoint_children hnd
    have hcard : L.shape.leaves.card + R.shape.leaves.card = n := by
      simpa [SpeciesTree.shape, MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree.leaves]
        using hk
    have hx := hall x
    have hy := hall y
    simp only [ht, SpeciesTree.taxa] at hx hy
    generalize hq : 1 / (1 + 8 * S.mutationRate univ / 3) = q
    have hroot (l r : List (GeneTree n)) (hlv : valid x y L l) (hrv : valid x y R r) :
        withinPopulation (S.mutationRate univ) (fun fs ↦ match fs with
          | [g] => exp (-4 / 3 * pathLength x y [g]) | _ => 0) n none (l ++ r) =
        crossing x y L.taxa R.taxa q * payoff x y L.taxa q l * payoff x y R.taxa q r := by
      obtain ⟨ha, hb', _, hsize⟩ := valid_append hlv hrv hdis t
      change ownerCount x (l ++ r) = (if x ∈ L.taxa ∪ R.taxa then 1 else 0) at ha
      change ownerCount y (l ++ r) = (if y ∈ L.taxa ∪ R.taxa then 1 else 0) at hb'
      rw [ite_eq_left hx] at ha
      rw [ite_eq_left hy] at hb'
      obtain ⟨i, hi⟩ := owner ha
      obtain ⟨j, hj⟩ := owner hb'
      have hkernel := withinPopulation_root x y _ i j hi hj (fuel := n) (by omega) (hb.trans hrate)
      refine hkernel.trans ?_
      rw [hq]
      have hc := combine hlv hrv hdis q
      simpa only [payoff, ite_eq_left (And.intro hx hy)] using hc
    delta SpeciesPhylogeny.geneExpectation
    rw [ht, ← root_target S ht hdis hx hy hq]
    have hright (l : List (GeneTree n)) (hl : valid x y L l) := exit_project S hxy R hR
      (by omega) hf hb bounds.2 (crossing x y L.taxa R.taxa q * payoff x y L.taxa q l) q _
      (fun r h ↦ hroot l r hl h)
    have hleft := exit_project S hxy L hL (by omega) hf hb bounds.1
      (crossing x y L.taxa R.taxa q * target S x y R q) q _ (fun l hl ↦ (hright l hl).trans
        (by ring))
    exact hleft.trans (by ring)

end Domains.Biology.Phylogenetics.SpeciesPairSignal
