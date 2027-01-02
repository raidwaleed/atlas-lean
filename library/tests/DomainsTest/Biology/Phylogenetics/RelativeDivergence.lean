/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.RelativeDivergence.Realization
import Mathlib.Tactic.NormNum

/-!
**Three genes with an observable transfer.** The species tree is a star of date $2$. Genes $0,1$
coalesce at date $1$ on the edge entering species $0$; the edge to gene $1$ is a transfer. Genes
$0,2$ witness the speciation at the root. The negative examples distinguish the three necessary
conditions for an explanation.

Source: examples constructed for the characterization of
[D. Schaller et al., *Relative timing information and orthology in evolutionary scenarios*
(Theorems 10 and 13)][schaller2023relative] (not read; unverified).
-/

open Domains.Biology.Phylogenetics.RelativeDivergence
open Domains.Biology.Phylogenetics.RelativeDivergence.Realization
open Phylogenetics.LaterDivergence
open Cslib.Bioinformatics.Phylogenetics.Splits
open WantedExt.Biology.AhoTreeCharacterizationWanted (lcaCluster lca_spec)

private abbrev Leaf := Fin 3
private abbrev Clade := Finset Leaf
private def crown : Clade := Finset.univ
private def cherry : Clade := {0, 1}
private def starFamily : Finset Clade := {{0}, {1}, {2}, crown}
private def fork : Finset Clade := insert cherry starFamily
private def ageT (C : Clade) : ℕ := if C = crown then 2 else if C = cherry then 1 else 0
private def ageS (C : Clade) : ℕ := if C = crown then 2 else 0
private def location (C : Clade) : Clade := if C = cherry then {0} else C

private def tTree : DatedTree Leaf where
  clusters := fork
  hierarchy := by unfold IsHierarchy; decide
  date C := ageT C
  increasing := by
    exact_mod_cast (by decide : ∀ A ∈ fork, ∀ B ∈ fork, A ⊂ B → ageT A < ageT B)

private def sTree : DatedTree Leaf where
  clusters := starFamily
  hierarchy := by unfold IsHierarchy; decide
  date C := ageS C
  increasing := by
    exact_mod_cast (by decide : ∀ A ∈ starFamily, ∀ B ∈ starFamily, A ⊂ B → ageS A < ageS B)

private def transferScenario : Scenario (id : Leaf → Leaf) where
  gene := tTree
  species := sTree
  plant := 3
  geneStem := by
    change (ageT crown : ℝ) < 3
    exact_mod_cast (by decide : ageT crown < 3)
  speciesStem := by
    change (ageS crown : ℝ) < 3
    exact_mod_cast (by decide : ageS crown < 3)
  anchor := location
  inSpecies := by exact (by decide : ∀ A ∈ fork, location A ∈ starFamily)
  lower := by
    change ∀ A ∈ fork, (ageS (location A) : ℝ) ≤ ageT A
    exact_mod_cast (by decide : ∀ A ∈ fork, ageS (location A) ≤ ageT A)
  upper := by
    change ∀ A ∈ fork, ∀ B ∈ starFamily, location A ⊂ B → (ageT A : ℝ) < ageS B
    exact_mod_cast (by decide : ∀ A ∈ fork, ∀ B ∈ starFamily, location A ⊂ B → ageT A < ageS B)
  leafAnchor := by exact (by decide : ∀ x : Leaf, location {x} = {x})
  leafDate := by
    change ∀ x : Leaf, (ageT {x} : ℝ) = ageS {x}
    exact_mod_cast (by decide : ∀ x : Leaf, ageT {x} = ageS {x})
  reflectsLeaf := by
    intro A ha eq one
    change (ageT A : ℝ) = ageS (location A) at eq
    have rule : ∀ C ∈ fork, ageT C = ageS (location C) → (location C).card = 1 → C.card = 1 :=
      by decide
    exact rule A ha (Nat.cast_injective (R := ℝ) eq) one

private def speciesJoin (x y : Leaf) : Clade := if x = y then {x} else crown
private def geneJoin (x y : Leaf) : Clade :=
  if x = y then {x} else if x ∈ cherry ∧ y ∈ cherry then cherry else crown

private theorem tableCorrect (T : DatedTree Leaf) (f : Leaf → Leaf → Clade)
    (h : ∀ x y, f x y ∈ T.clusters ∧ x ∈ f x y ∧ y ∈ f x y ∧
      ∀ C ∈ T.clusters, x ∈ C → y ∈ C → f x y ⊆ C) (x y : Leaf) :
    lcaCluster T.clusters x y = f x y := by
  obtain ⟨hc, hx, hy, hm⟩ := lca_spec T.hierarchy x y
  obtain ⟨hd, ha, hb, hn⟩ := h x y
  exact Finset.Subset.antisymm (hm _ hd ha hb) (hn _ hc hx hy)

private theorem geneTable (x y : Leaf) : lcaCluster fork x y = geneJoin x y :=
  tableCorrect tTree geneJoin (by decide) x y

private theorem speciesTable (x y : Leaf) : lcaCluster starFamily x y = speciesJoin x y :=
  tableCorrect sTree speciesJoin (by decide) x y

-- The lower endpoint of the image of the cherry is {0}; the leaf {1} is incomparable with it.
private theorem observedTransfer : transferScenario.IsTransfer cherry {1} := by
  unfold Scenario.IsTransfer IsChild
  decide

private theorem testRestricted : transferScenario.Restricted := by
  constructor
  · unfold Scenario.Witness Scenario.IsTransfer IsChild
    decide
  · intro A ha inner _
    have only : ∀ B ∈ fork, 1 < (location B).card → B = crown := by decide
    obtain rfl := only A ha inner
    constructor
    · unfold IsChild
      decide
    · refine ⟨0, 2, ?_, ?_, ?_, ?_⟩
      · unfold Scenario.Witness Scenario.IsTransfer IsChild
        decide
      · unfold Scenario.Witness Scenario.IsTransfer IsChild
        decide
      · exact (geneTable 0 2).trans (by decide)
      · exact (speciesTable 0 2).trans (by decide)

private abbrev observedLater : SimpleGraph Leaf :=
  SimpleGraph.fromRel (fun x y => x = 0 ∧ y = 1)

private def observations : Partition Leaf Leaf where
  color := id
  later := observedLater
  equal := observedLaterᶜ
  apart _ _ h e := e.2 h

-- A gene cherry may map to the open edge entering a species leaf, but never to the leaf vertex.
private theorem cherryNotLeafVertex :
    ¬ ∃ Q : Scenario (id : Leaf → Leaf), cherry ∈ Q.gene.clusters ∧ Q.anchor cherry = {2} ∧
      Q.gene.date cherry = Q.species.date {2} := by
  rintro ⟨Q, hc, image, vertex⟩
  have one := Q.reflectsLeaf cherry hc (vertex.trans (congrArg Q.species.date image).symm)
    ((congrArg Finset.card image).trans (Finset.card_singleton _))
  exact (by decide : cherry.card ≠ 1) one

private theorem swapForbidden {L M : Type} {G : Partition L M} {x y z : M} :
    (⟨x, y, z⟩ : Triplet M) ∈ G.forbidden ↔ ⟨y, x, z⟩ ∈ G.forbidden := or_comm

-- The two equal edges 02 and 12 forbid both alternative resolutions, in both sister orders.
private theorem forbiddenSisters : (⟨0, 2, 1⟩ : Triplet Leaf) ∈ observations.forbidden ∧
    ⟨2, 0, 1⟩ ∈ observations.forbidden ∧ ⟨1, 2, 0⟩ ∈ observations.forbidden ∧
    ⟨2, 1, 0⟩ ∈ observations.forbidden := by
  have first : (⟨0, 1, 2⟩ : Triplet Leaf) ∈ colorTriples observedLaterᶜ id :=
    ⟨0, 1, 2, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have second : (⟨1, 0, 2⟩ : Triplet Leaf) ∈ colorTriples observedLaterᶜ id :=
    ⟨1, 0, 2, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩
  exact ⟨Or.inl first, swapForbidden.mp (Or.inl first),
    Or.inl second, swapForbidden.mp (Or.inl second)⟩

-- The observed partition is fixed independently of the trees; both the transfer and S5–S6 matter.
private theorem restrictedObservation :
    ∃ Q : Scenario observations.color, Q.Restricted ∧ Scenario.Explains observations Q := by
  refine ⟨transferScenario, testRestricted, ⟨transferScenario.leafDate, ?_⟩, ?_⟩
  · intro x y
    change observedLater.Adj x y ↔ (ageT (lcaCluster fork x y) : ℝ) <
      ageS (lcaCluster starFamily x y)
    rw [geneTable, speciesTable]
    exact_mod_cast (by decide : ∀ a b, observedLater.Adj a b ↔
      ageT (geneJoin a b) < ageS (speciesJoin a b)) x y
  · intro x y
    change observedLaterᶜ.Adj x y ↔ x ≠ y ∧ (ageT (lcaCluster fork x y) : ℝ) =
      ageS (lcaCluster starFamily x y)
    rw [geneTable, speciesTable]
    exact_mod_cast (by decide : ∀ a b, observedLaterᶜ.Adj a b ↔
      a ≠ b ∧ ageT (geneJoin a b) = ageS (speciesJoin a b)) x y

private def onlyLater {L M : Type} (G : SimpleGraph L) (σ : L → M) : Partition L M where
  color := σ
  later := G
  equal := ⊥
  apart _ _ _ := not_false

-- A monochromatic later pair cannot occur.
private theorem monochromaticObstruction :
    ¬ (onlyLater (SimpleGraph.pathGraph 2) (fun _ => ())).Explainable := by
  intro h
  have edge : (SimpleGraph.pathGraph 2).Adj 0 1 := by decide
  exact (explainable_iff_conditions.1 h).1 0 1 (Or.inl edge) rfl

-- Four different colors do not repair an induced path in the later class.
private theorem fourPathObstruction : ¬ (onlyLater (SimpleGraph.pathGraph 4) id).Explainable := by
  intro h
  exact (explainable_iff_conditions.1 h).2.1 (.refl _)

-- Two disjoint paths demand incompatible triples on the same three species.
private abbrev twoPaths : SimpleGraph (Fin 6) := SimpleGraph.fromRel (fun x y =>
  ((x = 0 ∨ x = 1) ∧ y = 2) ∨ ((x = 3 ∨ x = 5) ∧ y = 4))

private def colorSix (x : Fin 6) : Fin 3 := ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩

private theorem incompatibleTriples : ¬ (onlyLater twoPaths colorSix).Explainable := by
  intro h
  obtain ⟨H, tree, req, _⟩ := (explainable_iff_conditions.1 h).2.2.2
  have first : (⟨0, 1, 2⟩ : Triplet (Fin 3)) ∈ colorTriples twoPaths colorSix :=
    ⟨0, 1, 2, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have second : (⟨0, 2, 1⟩ : Triplet (Fin 3)) ∈ colorTriples twoPaths colorSix :=
    ⟨3, 5, 4, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨A, ha, h0, h1, n2⟩ := req _ (Or.inl first)
  obtain ⟨B, hb, h0', h2, n1⟩ := req _ (Or.inl second)
  rcases tree.2.2.2 _ ha _ hb with sub | sub | dis
  · exact n1 (sub h1)
  · exact n2 (sub h2)
  · exact Finset.disjoint_left.mp dis h0 h0'

-- Keep the seven regression proofs as named constants for fresh-kernel replay.
example : transferScenario.IsTransfer cherry {1} ∧
    (∃ Q : Scenario observations.color, Q.Restricted ∧ Scenario.Explains observations Q) ∧
    ¬(onlyLater (SimpleGraph.pathGraph 2) (fun _ => ())).Explainable ∧
    ¬(onlyLater (SimpleGraph.pathGraph 4) id).Explainable ∧
    ¬(onlyLater twoPaths colorSix).Explainable ∧
    (¬ ∃ Q : Scenario (id : Leaf → Leaf), cherry ∈ Q.gene.clusters ∧ Q.anchor cherry = {2} ∧
      Q.gene.date cherry = Q.species.date {2}) ∧
    (⟨0, 2, 1⟩ : Triplet Leaf) ∈ observations.forbidden ∧ ⟨2, 0, 1⟩ ∈ observations.forbidden ∧
    ⟨1, 2, 0⟩ ∈ observations.forbidden ∧ ⟨2, 1, 0⟩ ∈ observations.forbidden :=
  ⟨observedTransfer, restrictedObservation, monochromaticObstruction,
    fourPathObstruction, incompatibleTriples, cherryNotLeafVertex, forbiddenSisters⟩
