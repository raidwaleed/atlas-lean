/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.MultilocusCoalescentJC
public import Domains.Biology.Phylogenetics.MetalAncestralSignal

/-!
**Pair paths in a species phylogeny.** The finite part of a leaf-to-leaf path traverses the
populations whose clades contain exactly one of the two labels. Above their common ancestor
both lineages accrue substitutions until a merger. The finite populations and the infinite
root population are treated separately.

Source: G. Dasarathy, R. Nowak and S. Roch, *Data requirement for phylogenetic inference from
multiple loci: a new distance method*, [arXiv:1404.7055][dasarathy2015metal],
§2 and Theorems 1 and 3.
-/

public noncomputable section

open Domains.Biology.Phylogenetics.StochasticFarris (SpeciesPhylogeny)
open Domains.Biology.Phylogenetics.MetalAncestralSignal (branchSignal)
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent (SpeciesTree)

namespace Domains.Biology.Phylogenetics.CoalescentPairPaths

private def exclusiveHeight {n : ℕ} (S : SpeciesPhylogeny n) (r : Finset (Fin n) → ℝ)
    (x y : Fin n) : ℝ :=
  ({ S with mutationRate := fun U ↦ if y ∈ U then 0 else r U } : SpeciesPhylogeny n).heights x

/-- **Total species path length.** The path length is
$\sum_{e:\,|C_e\cap\{x,y\}|=1}r_e\tau_e$ for distinct taxa $x,y$, with $C_e$ the clade
below edge $e$; a self-path has length zero. With $r_e=1$ these are coalescent units. With
$r_e=\mu_e$ these are expected substitutions on the finite species path.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], §2. -/
def speciesPath {n : ℕ} (S : SpeciesPhylogeny n) (r : Finset (Fin n) → ℝ) (x y : Fin n) : ℝ :=
  exclusiveHeight S r x y + exclusiveHeight S r y x

private def descend {n : ℕ} (r : Finset (Fin n) → ℝ) (x y : Fin n) (q : ℝ) :
    SpeciesTree n → ℝ
  | .leaf _ => q
  | T@(.node l h t) =>
    if x ∈ T.taxa ∧ y ∈ T.taxa then
      if x ∈ l.taxa ∧ y ∈ l.taxa then descend r x y (branchSignal (8 * r T.taxa / 3) t q) l
      else if x ∈ h.taxa ∧ y ∈ h.taxa then descend r x y (branchSignal (8 * r T.taxa / 3) t q) h
      else branchSignal (8 * r T.taxa / 3) t q
    else q

/-- **Signal at the common ancestral population.** Starting with
$q_{\rm root}=1/(1+8\mu_{\rm root}/3)$, descend to the most recent common ancestor by
$q_v=Q(8\mu_v/3,\tau_v,q_{\rm parent})$, where $Q$ integrates over the two-lineage merger
time in that population. Only distinct labels of the tree are used as pairs.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
§2 and Theorem 3; recursive evaluation derived here. -/
def ancestralSignal {n : ℕ} (S : SpeciesPhylogeny n) (x y : Fin n) : ℝ :=
  match S.tree with
  | .leaf _ => 1
  | .node l r _ =>
    if x ∈ l.taxa ∧ y ∈ l.taxa then
      descend S.mutationRate x y (1 / (1 + 8 * S.mutationRate Finset.univ / 3)) l
    else if x ∈ r.taxa ∧ y ∈ r.taxa then
      descend S.mutationRate x y (1 / (1 + 8 * S.mutationRate Finset.univ / 3)) r
    else 1 / (1 + 8 * S.mutationRate Finset.univ / 3)

/-- **Corrected distance in the two-lineage marginal.** For distinct leaves, with
substitution path $s$ and common-ancestor signal $q$, this is the Jukes–Cantor correction
of $\frac34(1-e^{-4s/3}q)$. Self-comparisons have distance zero.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
Theorem 3. -/
def marginalDistance {n : ℕ} (S : SpeciesPhylogeny n) (x y : Fin n) : ℝ :=
  if x = y then 0 else MathlibExt.Biology.Phylogenetics.JukesCantor.jcDistance
    (3 / 4 * (1 - Real.exp (-4 * speciesPath S S.mutationRate x y / 3) * ancestralSignal S x y))

/-- **Decomposition at the common ancestor.** For a positive signal $q$ and distinct taxa,
the corrected distance is the species substitution length minus $\tfrac34\log q$.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
Theorem 3. -/
theorem marginalDistance_eq {n : ℕ} (S : SpeciesPhylogeny n) {x y : Fin n} (hxy : x ≠ y)
    (hq : 0 < ancestralSignal S x y) :
    marginalDistance S x y = speciesPath S S.mutationRate x y - 3 / 4 * Real.log
      (ancestralSignal S x y) := by
  rw [marginalDistance, ite_eq_right hxy, MetalAncestralSignal.corrected_pair hq]

end Domains.Biology.Phylogenetics.CoalescentPairPaths
