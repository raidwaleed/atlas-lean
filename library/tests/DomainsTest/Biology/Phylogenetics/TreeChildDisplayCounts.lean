/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.ExtremalDisplayWitnesses
import Mathlib.Data.Fin.VecNotation

/-!
**Seven concrete networks.** Enumerate the distinct leaf-cluster families for a cherry, a
diamond, single two-, three- and four-rung ladders, and two grafted pairs of cores. The five
single-piece counts are $1,2,2,3,5$; the two two-rung cores give $2\cdot2=4$, and a two-rung
followed by a three-rung core gives $2\cdot3=6$. Each network is checked to be simple,
triangle-free and tree-child. The four-rung ladder does not attain its bound.

Source: [ATLAS, *Sharp lower bound on the number of trees displayed by a tree-child network*
(Theorem, initial cases and ladder examples)][atlasTreeChildDisplayCounts].
-/

open SimpleGraph Domains.Biology.Phylogenetics.TreeOfBlobs
open Domains.Biology.Phylogenetics.TreeChildDisplayCounts

namespace DomainsTest.Biology.Phylogenetics.TreeChildDisplayCounts

private def lineage {V : Type*} [DecidableEq V] (p : V → V) : ℕ → V → Finset V
  | 0, w => {w}
  | d + 1, w => insert w (lineage p d (p w))

private def signature {n x : ℕ} (p : Fin n → Fin n) (leaf : Fin x → Fin n) :
    Finset (Finset (Fin x)) :=
  (Finset.univ.image fun u => Finset.univ.filter fun a => u ∈ lineage p n (leaf a)).erase ∅

private def interpretation {X : Type*} (F : Finset (Finset X)) : Set (Set X) :=
  (fun C : Finset X => (C : Set X)) '' (F : Set (Finset X))

private theorem interpretation_injective {X : Type*} : Function.Injective (@interpretation X) :=
  (Set.image_injective.mpr Finset.coe_injective).comp Finset.coe_injective

variable {n x e : ℕ} (N : RootedBinaryNetwork (Fin x) (Fin n) (Fin e))

private theorem realize (p : Fin n → Fin n)
    (hp : ∀ w, w ≠ N.root → N.toDigraph.Adj (p w) w) :
    ∃ s : N.Switching, ∀ w, w ≠ N.root → (N.switchedDigraph s).Adj (p w) w := by
  have notRoot (r : N.Reticulation) : r.val ≠ N.root := by
    intro he
    have ht := r.property
    rw [he, N.indeg_root] at ht
    contradiction
  set edge := fun r : N.Reticulation => (hp r.val (notRoot r)).choose
  have he (r : N.Reticulation) : N.src (edge r) = p r.val ∧ N.tgt (edge r) = r.val :=
    (hp r.val (notRoot r)).choose_spec
  set s : N.Switching := fun r => ⟨edge r, (he r).2⟩
  refine ⟨s, fun w hw => ?_⟩
  by_cases hr : Nat.card {f // N.tgt f = w} = 2
  · exact ⟨edge ⟨w, hr⟩, (he ⟨w, hr⟩).1, (he ⟨w, hr⟩).2, fun _ => rfl⟩
  · obtain ⟨f, hfw, hft⟩ := hp w hw
    exact ⟨f, hfw, hft, fun hr' => (hr hr').elim⟩

private theorem lineage_correct (p : Fin n → Fin n) (s : N.Switching) (hp : p N.root = N.root)
    (hlt : ∀ w, w ≠ N.root → p w < w)
    (hs : ∀ w, w ≠ N.root → (N.switchedDigraph s).Adj (p w) w)
    {u : Fin n} (d : ℕ) {w : Fin n} (hw : w.val ≤ d) :
    u ∈ lineage p d w ↔ Relation.ReflTransGen (N.switchedDigraph s).Adj u w := by
  have rootLine (j : ℕ) : lineage p j N.root = {N.root} := by
    induction j with
    | zero => rfl
    | succ j ih => simp [lineage, hp, ih]
  have rootReach : Relation.ReflTransGen (N.switchedDigraph s).Adj u N.root ↔ u = N.root := by
    refine ⟨fun h => ?_, fun he => he ▸ .refl⟩
    rcases h.cases_tail with he | ⟨v, _, hv⟩
    · exact he.symm
    · exact ((N.switchedDigraph_isRootedTree s).2.1 v hv).elim
  induction d generalizing w with
  | zero =>
    have he : w = N.root := by
      by_contra hne
      have hlt' := hlt w hne
      omega
    simp [he, rootLine, rootReach]
  | succ j ih =>
    by_cases he : w = N.root
    · simp [he, rootLine, rootReach]
    have hl : (p w).val < w.val := hlt w he
    have hb : (p w).val ≤ j := by omega
    simp only [lineage, Finset.mem_insert, ih (w := p w) hb]
    refine ⟨fun h => h.elim (fun hsame => hsame ▸ .refl) (fun hprev => hprev.tail (hs w he)), ?_⟩
    intro h
    rcases h.cases_tail with hsame | ⟨v, hprev, hv⟩
    · exact Or.inl hsame.symm
    · exact Or.inr ((N.switched_parent_unique hv (hs w he)) ▸ hprev)

private theorem signature_correct (p : Fin n → Fin n) (s : N.Switching) (hp : p N.root = N.root)
    (hlt : ∀ w, w ≠ N.root → p w < w)
    (hs : ∀ w, w ≠ N.root → (N.switchedDigraph s).Adj (p w) w) :
    interpretation (signature p N.leaf) = N.displayedClusters s := by
  set C := fun u : Fin n => Finset.univ.filter fun a => u ∈ lineage p n (N.leaf a)
  have hc (u : Fin n) : (C u : Set (Fin x)) = N.switchedCluster s u := by
    ext a
    change a ∈ C u ↔ Relation.ReflTransGen (N.switchedDigraph s).Adj u (N.leaf a)
    simpa only [C, Finset.mem_filter, Finset.mem_univ, true_and] using
      lineage_correct N p s hp hlt hs (u := u) n (N.leaf a).isLt.le
  ext S
  change (∃ F ∈ (Finset.univ.image C).erase ∅, (F : Set (Fin x)) = S) ↔
    S.Nonempty ∧ ∃ u, N.switchedCluster s u = S
  simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨hn, u, rfl⟩, rfl⟩
    exact ⟨Finset.nonempty_iff_ne_empty.mpr hn, u, (hc u).symm⟩
  · rintro ⟨hS, u, rfl⟩
    rw [← hc u] at hS
    exact ⟨C u, ⟨Finset.nonempty_iff_ne_empty.mp hS, u, rfl⟩, hc u⟩

private theorem count_from_parents {I : Type*} [Fintype I] (p : I → Fin n → Fin n)
    (hroot : ∀ i, p i N.root = N.root) (hlt : ∀ i w, w ≠ N.root → p i w < w)
    (harc : ∀ i w, w ≠ N.root → N.toDigraph.Adj (p i w) w) (hd : Function.Injective p)
    (hk : Fintype.card I = 2 ^ Nat.card N.Reticulation) :
    (Set.range N.displayedClusters).ncard =
      (Finset.univ.image fun i => signature (p i) N.leaf).card := by
  classical
  choose s hs using fun i => realize N (p i) (harc i)
  have hinj : Function.Injective s := by
    intro i j he
    apply hd
    funext w
    by_cases hw : w = N.root
    · simp only [hw, hroot]
    · exact N.switched_parent_unique (he ▸ hs i w hw) (hs j w hw)
  have instSwitching : Fintype N.Switching := Fintype.ofFinite _
  have hcount : Fintype.card I = Fintype.card N.Switching :=
    hk.trans (N.card_switching.symm.trans Nat.card_eq_fintype_card)
  have hsur := ((Fintype.bijective_iff_injective_and_card s).mpr ⟨hinj, hcount⟩).surjective
  set A := fun i : I => signature (p i) N.leaf
  have heq : Set.range N.displayedClusters = interpretation '' (Finset.univ.image A : Set _) := by
    ext S
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨i, rfl⟩ := hsur t
      exact ⟨A i, ⟨i, rfl⟩, signature_correct N _ _ (hroot i) (hlt i) (hs i)⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨s i, (signature_correct N _ _ (hroot i) (hlt i) (hs i)).symm⟩
  rw [heq, Set.ncard_image_of_injective _ interpretation_injective, Set.ncard_coe_finset]

private def network {x n e : ℕ} (src tgt : Fin e → Fin n) (root : Fin n)
    (leaf : Fin x → Fin n) (labels : Function.Injective leaf := by decide)
    (leaves : ∀ w, w ∈ Set.range leaf ↔
      Fintype.card {i // tgt i = w} = 1 ∧ Fintype.card {i // src i = w} = 0 := by
        simp only [Set.mem_range]; decide)
    (rootIn : Fintype.card {i // tgt i = root} = 0 := by decide)
    (rootOut : Fintype.card {i // src i = root} = 2 := by decide)
    (degrees : ∀ w, w ≠ root →
      (Fintype.card {i // tgt i = w} = 1 ∧ Fintype.card {i // src i = w} = 0) ∨
      (Fintype.card {i // tgt i = w} = 1 ∧ Fintype.card {i // src i = w} = 2) ∨
      (Fintype.card {i // tgt i = w} = 2 ∧ Fintype.card {i // src i = w} = 1) := by decide)
    (ordered : ∀ i, src i < tgt i := by decide) : RootedBinaryNetwork (Fin x) (Fin n) (Fin e) where
  src := src
  tgt := tgt
  root := root
  leaf := leaf
  leaf_injective := labels
  mem_range_leaf := by simpa only [Nat.card_eq_fintype_card] using leaves
  indeg_root := by simpa only [Nat.card_eq_fintype_card] using rootIn
  outdeg_root := by simpa only [Nat.card_eq_fintype_card] using rootOut
  degree_cases := by simpa only [Nat.card_eq_fintype_card] using degrees
  acyclic w h := by
    have hlt {a b} (hpath : Relation.TransGen (fun u v => ∃ i, src i = u ∧ tgt i = v) a b) :
        a < b := by
      induction hpath with
      | single hstep => obtain ⟨i, rfl, rfl⟩ := hstep; exact ordered i
      | tail _ hstep ih => obtain ⟨i, rfl, rfl⟩ := hstep; exact ih.trans (ordered i)
    exact (lt_irrefl w) (hlt h)

private def cherry : RootedBinaryNetwork (Fin 2) (Fin 3) (Fin 2) :=
  network ![0, 0] ![1, 2] 0 ![1, 2]

private theorem check_count {I : Type*} [Fintype I] (p : I → Fin n → Fin n) (answer : ℕ)
    (hroot : ∀ i, p i N.root = N.root := by decide)
    (hlt : ∀ i w, w ≠ N.root → p i w < w := by decide)
    (harc : ∀ i w, w ≠ N.root → ∃ f, N.src f = p i w ∧ N.tgt f = w := by decide)
    (hd : Function.Injective p := by decide)
    (hk : Fintype.card I = 2 ^ Fintype.card {w // Fintype.card {f // N.tgt f = w} = 2} := by
      decide)
    (hc : (Finset.univ.image fun i => signature (p i) N.leaf).card = answer := by decide) :
    (Set.range N.displayedClusters).ncard = answer := by
  apply Eq.trans (count_from_parents N p hroot hlt harc hd ?_) hc
  simpa only [RootedBinaryNetwork.Reticulation, Nat.card_eq_fintype_card] using hk

-- Both leaves sit directly below the root; the empty choice gives just one tree.
private theorem cherry_count : (Set.range cherry.displayedClusters).ncard = 1 :=
  check_count cherry (fun _ : Unit => ![0, 0, 0]) 1

-- A diamond has one side leaf at each parent and a third leaf below their common child.
private def diamond : RootedBinaryNetwork (Fin 3) (Fin 7) (Fin 7) :=
  network ![0, 0, 1, 2, 1, 2, 3] ![1, 2, 3, 3, 4, 5, 6] 0 ![4, 5, 6]

private theorem diamond_count : (Set.range diamond.displayedClusters).ncard = 2 :=
  check_count diamond (fun b : Bool => ![0, 0, 0, if b then 1 else 2, 1, 2, 3]) 2

-- The two-rung spine is q₂, q₁, p₂, p₁. Vertices 4 and 5 are the reticulations.
private def ladderTwo : RootedBinaryNetwork (Fin 3) (Fin 9) (Fin 10) :=
  network ![0, 1, 2, 3, 3, 1, 0, 2, 4, 5] ![1, 2, 3, 6, 4, 4, 5, 5, 7, 8] 0 ![6, 7, 8]

private theorem ladderTwo_count : (Set.range ladderTwo.displayedClusters).ncard = 2 :=
  check_count ladderTwo (fun b : Bool × Bool =>
    ![0, 0, 1, 2, if b.1 then 3 else 1, if b.2 then 2 else 0, 3, 4, 5]) 2

-- The three-rung spine is q₃, q₂, p₃, q₁, p₂, p₁. The three reticulations are 6, 7, 8.
private def ladderThree : RootedBinaryNetwork (Fin 4) (Fin 13) (Fin 15) :=
  network ![0, 1, 2, 3, 4, 5, 5, 3, 4, 1, 2, 0, 6, 7, 8]
    ![1, 2, 3, 4, 5, 9, 6, 6, 7, 7, 8, 8, 10, 11, 12] 0 ![9, 10, 11, 12]

private theorem ladderThree_count : (Set.range ladderThree.displayedClusters).ncard = 3 :=
  check_count ladderThree (fun b : Bool × Bool × Bool =>
    ![0, 0, 1, 2, 3, 4, if b.1 then 5 else 3, if b.2.1 then 4 else 1,
      if b.2.2 then 2 else 0, 5, 6, 7, 8]) 3

private def adjacent {n x e : ℕ} (N : RootedBinaryNetwork (Fin x) (Fin n) (Fin e))
    (a b : Fin n) : Prop := ∃ f, (N.src f = a ∧ N.tgt f = b) ∨ (N.src f = b ∧ N.tgt f = a)

private def admissible {n x e : ℕ} (N : RootedBinaryNetwork (Fin x) (Fin n) (Fin e)) : Prop :=
  Function.Injective (fun f => (N.src f, N.tgt f)) ∧ N.IsTreeChild ∧
    ∀ a, ∀ p : N.toGraph.toSimpleGraph.Walk a a, p.IsCycle → p.length ≠ 3

private theorem check_shape (simple : Function.Injective (fun f => (N.src f, N.tgt f)) := by decide)
    (tc : ∀ v, (¬ ∃ a, N.leaf a = v) →
      ∃ f, N.src f = v ∧ Fintype.card {j // N.tgt j = N.tgt f} = 1 := by decide)
    (ht : ∀ a b c, adjacent N a b → adjacent N b c → ¬ adjacent N c a := by
      unfold adjacent; decide) : admissible N := by
  refine ⟨simple, ?_, ?_⟩
  · intro v hv
    obtain ⟨f, hs, hd⟩ := tc v hv
    exact ⟨N.tgt f, ⟨f, hs, rfl⟩, Nat.card_eq_fintype_card.trans hd⟩
  · intro a walk _ len
    match walk with
    | .nil | .cons _ .nil | .cons _ (.cons _ .nil) => simp at len
    | .cons h₁ (.cons h₂ (.cons h₃ .nil)) => exact ht _ _ _ h₁.2 h₂.2 h₃.2
    | .cons _ (.cons _ (.cons _ (.cons _ _))) =>
      simp only [SimpleGraph.Walk.length_cons] at len
      omega

private theorem all_shapes : admissible cherry ∧ admissible diamond ∧
    admissible ladderTwo ∧ admissible ladderThree :=
  ⟨check_shape cherry, check_shape diamond, check_shape ladderTwo, check_shape ladderThree⟩

-- Check the general base-case proofs on explicit admissible inputs as well as by enumeration.
example : (Set.range cherry.displayedClusters).ncard = 1 :=
  displayCount_of_zero cherry (by
    simp only [RootedBinaryNetwork.Reticulation, Nat.card_eq_fintype_card]; decide)

example : (Set.range diamond.displayedClusters).ncard = 2 :=
  displayCount_of_one diamond all_shapes.2.1.1 all_shapes.2.1.2.2 (by
    simp only [RootedBinaryNetwork.Reticulation, Nat.card_eq_fintype_card]; decide)

example : (Set.range cherry.displayedClusters).ncard = 1 ∧
    (Set.range diamond.displayedClusters).ncard = 2 ∧
    (Set.range ladderTwo.displayedClusters).ncard = 2 ∧
    (Set.range ladderThree.displayedClusters).ncard = 3 :=
  ⟨cherry_count, diamond_count, ladderTwo_count, ladderThree_count⟩

-- Exercise the general two-reticulation inequality and the sharp numerical value on a ladder.
example : displayBound (Nat.card ladderTwo.Reticulation) ≤
    (Set.range ladderTwo.displayedClusters).ncard :=
  displayBound_le_of_le_two ladderTwo all_shapes.2.2.1.1 all_shapes.2.2.1.2.1
    all_shapes.2.2.1.2.2 (by simp only [RootedBinaryNetwork.Reticulation,
      Nat.card_eq_fintype_card]; decide)

example : (Set.range ladderTwo.displayedClusters).ncard = displayBound 2 := ladderTwo_count

example : (Set.range ladderThree.displayedClusters).ncard = displayBound 3 := ladderThree_count

-- Apply the unrestricted inequality to the three-rung ladder, not just to its numerical count.
example : displayBound (Nat.card ladderThree.Reticulation) ≤
    (Set.range ladderThree.displayedClusters).ncard :=
  Domains.Biology.Phylogenetics.DisplayChoicePacking.displayedTree_lower_bound ladderThree
    all_shapes.2.2.2.1 all_shapes.2.2.2.2.1 all_shapes.2.2.2.2.2

-- A longer, single-block ladder: the sharp numerical value is four, but five trees occur.
private def ladderFour : RootedBinaryNetwork (Fin 5) (Fin 17) (Fin 20) :=
  network ![0, 1, 2, 3, 4, 5, 6, 7, 5, 7, 3, 6, 1, 4, 0, 2, 8, 9, 10, 11]
    ![1, 2, 3, 4, 5, 6, 7, 12, 8, 8, 9, 9, 10, 10, 11, 11, 13, 14, 15, 16] 0
    ![12, 13, 14, 15, 16]

example : admissible ladderFour := check_shape ladderFour

private theorem ladderFour_counts : (Set.range ladderFour.displayedClusters).ncard = 5 ∧
    displayBound 4 = 4 :=
  ⟨check_count ladderFour (fun b : Bool × Bool × Bool × Bool =>
    ![0, 0, 1, 2, 3, 4, 5, 6, if b.1 then 5 else 7, if b.2.1 then 3 else 6,
      if b.2.2.1 then 1 else 4, if b.2.2.2 then 0 else 2, 7, 8, 9, 10, 11]) 5
    (hc := by decide +kernel), rfl⟩

open Domains.Biology.Phylogenetics.OctopusCores
open Domains.Biology.Phylogenetics.OctopusCharacterization

/-- **Concrete extremizers of both parities.** There exists a three-leaf octopus with two
reticulations displaying exactly two trees, and a four-leaf octopus with three reticulations
displaying exactly three trees. The witnesses are the explicit two- and three-rung ladders.
The displayed counts used to check the classification are computed from the arc tables.
The two triples $(n,k,|T|)$ are $(3,2,2)$ and $(4,3,3)$.

Source: [ATLAS, *Sharp lower bound on the number of trees displayed by a tree-child network*
(Theorem, sharp examples)][atlasTreeChildDisplayCounts]. -/
public theorem concrete_octopus_witnesses :
    (∃ N : RootedBinaryNetwork (Fin 3) (Fin 9) (Fin 10), Nat.card N.Reticulation = 2 ∧
      (Set.range N.displayedClusters).ncard = 2 ∧ IsOctopus N) ∧
    (∃ N : RootedBinaryNetwork (Fin 4) (Fin 13) (Fin 15), Nat.card N.Reticulation = 3 ∧
      (Set.range N.displayedClusters).ncard = 3 ∧ IsOctopus N) := by
  have k₂ : Nat.card ladderTwo.Reticulation = 2 := by
    simp only [RootedBinaryNetwork.Reticulation, Nat.card_eq_fintype_card]; decide
  have k₃ : Nat.card ladderThree.Reticulation = 3 := by
    simp only [RootedBinaryNetwork.Reticulation, Nat.card_eq_fintype_card]; decide
  obtain ⟨simple₂, tc₂, nt₂⟩ := all_shapes.2.2.1
  obtain ⟨simple₃, tc₃, nt₃⟩ := all_shapes.2.2.2
  refine ⟨⟨ladderTwo, k₂, ladderTwo_count, ?_⟩, ⟨ladderThree, k₃, ladderThree_count, ?_⟩⟩
  · apply ((sharp_display_count ladderTwo tc₂ simple₂ nt₂).2.2.2 (by omega)).mp
    rw [k₂]; exact ladderTwo_count
  · apply ((sharp_display_count ladderThree tc₃ simple₃ nt₃).2.2.2 (by omega)).mp
    rw [k₃]; exact ladderThree_count

example : ¬ IsOctopus ladderFour := by
  obtain ⟨simple, tc, nt⟩ := check_shape ladderFour
  have k₄ : Nat.card ladderFour.Reticulation = 4 := by
    simp only [RootedBinaryNetwork.Reticulation, Nat.card_eq_fintype_card]; decide
  intro oct
  have he := ((sharp_display_count ladderFour tc simple nt).2.2.2 (by omega)).mpr oct
  rw [k₄, ladderFour_counts.1, ladderFour_counts.2] at he
  contradiction

-- Joining two cores at the terminal spine leaf realizes the minimum with no spare taxa.
private def pairPair : RootedBinaryNetwork (Fin 5) (Fin 17) (Fin 20) :=
  network ![0,1,2,3,3,1,0,2,4,5,8,9,10,11,11,9,8,10,12,13]
    ![1,2,3,8,4,4,5,5,6,7,9,10,11,14,12,12,13,13,15,16] 0 ![6,7,14,15,16]

private def pairTriple : RootedBinaryNetwork (Fin 6) (Fin 21) (Fin 25) :=
  network ![0,1,2,3,3,1,0,2,4,5,8,9,10,11,12,13,13,11,12,9,10,8,14,15,16]
    ![1,2,3,8,4,4,5,5,6,7,9,10,11,12,13,17,14,14,15,15,16,16,18,19,20] 0 ![6,7,17,18,19,20]

private theorem pairPair_count : (Set.range pairPair.displayedClusters).ncard = 4 :=
  check_count pairPair (fun b : Bool × Bool × Bool × Bool =>
    ![0,0,1,2,if b.1 then 3 else 1,if b.2.1 then 2 else 0,4,5,3,8,9,10,
      if b.2.2.1 then 11 else 9,if b.2.2.2 then 10 else 8,11,12,13]) 4 (hc := by decide +kernel)

private theorem pairTriple_count : (Set.range pairTriple.displayedClusters).ncard = 6 :=
  check_count pairTriple (fun b : Bool × Bool × Bool × Bool × Bool =>
    ![0,0,1,2,if b.1 then 3 else 1,if b.2.1 then 2 else 0,4,5,3,8,9,10,11,12,
      if b.2.2.1 then 13 else 11,if b.2.2.2.1 then 12 else 9,if b.2.2.2.2 then 10 else 8,
      13,14,15,16]) 6 (hd := by decide +kernel) (hc := by decide +kernel)

example : admissible pairPair ∧ Nat.card pairPair.Reticulation = 4 ∧
    (Set.range pairPair.displayedClusters).ncard = displayBound 4 ∧ IsOctopus pairPair := by
  have ok := check_shape pairPair
  have cnt : Nat.card pairPair.Reticulation = 4 := by
    simp only [RootedBinaryNetwork.Reticulation, Nat.card_eq_fintype_card]; decide
  refine ⟨ok, cnt, pairPair_count, ?_⟩
  apply ((sharp_display_count pairPair ok.2.1 ok.1 ok.2.2).2.2.2 (by omega)).mp
  rw [cnt]; exact pairPair_count

example : admissible pairTriple ∧ Nat.card pairTriple.Reticulation = 5 ∧
    (Set.range pairTriple.displayedClusters).ncard = displayBound 5 ∧ IsOctopus pairTriple := by
  have ok := check_shape pairTriple
  have cnt : Nat.card pairTriple.Reticulation = 5 := by
    simp only [RootedBinaryNetwork.Reticulation, Nat.card_eq_fintype_card]; decide
  refine ⟨ok, cnt, pairTriple_count, ?_⟩
  apply ((sharp_display_count pairTriple ok.2.1 ok.1 ok.2.2).2.2.2 (by omega)).mp
  rw [cnt]; exact pairTriple_count

open Domains.Biology.Phylogenetics.ExtremalDisplayWitnesses

example : ¬ FeasibleCounts 2 1 ∧ ¬ FeasibleCounts 1 0 ∧
    FeasibleCounts 3 1 ∧ FeasibleCounts 6 5 := by
  unfold FeasibleCounts; decide

end DomainsTest.Biology.Phylogenetics.TreeChildDisplayCounts
