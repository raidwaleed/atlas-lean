/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.OrchardNetworks
public import Cslib.Foundations.Semantics.LTS.Reverse

/-!
# Relocating and reversing an endpoint of a network arc

We use the planted binary networks of `OrchardNetworks`. Only active vertex names matter:
presentations may use spare names for the temporary subdivision vertex. A move subdivides
before suppressing, including when the target touches the endpoint being moved.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.EndpointReversal

open WantedExt.Biology.OrchardNetworksWanted

variable {V X : Type*}

open Classical in
/-- Replace `a → b` by `a → w → b`, adjoining `w` to the vertex set. The arc and
freshness requirements are imposed by `Subdivides`. -/
noncomputable def subdivide (A : NetworkData V X) (a b w : V) : NetworkData V X :=
  { A with
    vertices := insert w A.vertices
    graph := ⟨fun i j => (deleteArc A a b).graph.Adj i j ∨ i = a ∧ j = w ∨ i = w ∧ j = b⟩ }

/-- Subdivide an existing arc of `A` at a vertex `w` outside its vertex set. -/
def Subdivides (A B : NetworkData V X) (w : V) : Prop :=
  w ∉ A.vertices ∧ ∃ a b, A.graph.Adj a b ∧ B = subdivide A a b w

/-- Remove `w` with its unique incoming and outgoing arcs and join its parent to its
child. The shortcut must not already be present. -/
def Suppresses (B A : NetworkData V X) (w : V) : Prop :=
  w ∈ B.vertices ∧ ∃ p q, p ≠ w ∧ q ≠ w ∧
    (∀ i, B.graph.Adj i w ↔ i = p) ∧ (∀ j, B.graph.Adj w j ↔ j = q) ∧
    ¬B.graph.Adj p q ∧ A = suppress B w p q

private theorem subdivision_iff {A B : NetworkData V X} {w : V}
    (inside : ∀ i j, A.graph.Adj i j → i ∈ A.vertices ∧ j ∈ A.vertices) :
    Subdivides A B w ↔ Suppresses B A w := by
  classical
  constructor
  · rintro ⟨hw, a, b, hab, rfl⟩
    have ha : a ≠ w := ne_of_mem_of_not_mem (inside a b hab).1 hw
    have hb : b ≠ w := ne_of_mem_of_not_mem (inside a b hab).2 hw
    have hi (i) : ¬A.graph.Adj i w := fun h => hw (inside _ _ h).2
    have ho (j) : ¬A.graph.Adj w j := fun h => hw (inside _ _ h).1
    refine ⟨Finset.mem_insert_self _ _, a, b, ha, hb, ?_, ?_, ?_, ?_⟩
    · simp [subdivide, deleteArc, hi, hb.symm]
    · simp [subdivide, deleteArc, ho, ha.symm]
    · simp [subdivide, deleteArc, ha, hb]
    · have hg : A.graph = (suppress (subdivide A a b w) w a b).graph := by
        ext i j
        simp only [suppress, subdivide, deleteArc]
        grind
      cases A
      simp only [suppress, subdivide, Finset.erase_insert hw, NetworkData.mk.injEq,
        true_and, and_true]
      exact hg
  · rintro ⟨hw, p, q, hp, hq, hin, hout, hfree, rfl⟩
    refine ⟨by simp [suppress], p, q, ⟨hp, hq, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
    have hg : B.graph = (subdivide (suppress B w p q) p q w).graph := by
      ext i j
      simp only [subdivide, deleteArc, suppress]
      grind
    cases B
    simp only [subdivide, suppress, Finset.insert_erase hw, NetworkData.mk.injEq,
      true_and, and_true]
    exact hg

-- If the target touches z, its replacement in the shortcut supplies the missing neighbor.
private theorem neighbors_after_suppression {A B C : NetworkData V X} {w z : V}
    (hw : Suppresses B A w) (hz : Suppresses B C z) (hne : w ≠ z) :
    (∃ i, C.graph.Adj i w) ∧ ∃ j, C.graph.Adj w j := by
  obtain ⟨_, a, b, _, _, ha, hb, _⟩ := hw
  obtain ⟨_, p, q, hp, hq, hin, hout, _, rfl⟩ := hz
  constructor
  · by_cases he : a = z
    · subst a
      exact ⟨p, hp, hne, Or.inr ⟨rfl, (hout w).mp ((ha z).mpr rfl)⟩⟩
    · exact ⟨a, he, hne, Or.inl ((ha a).mpr rfl)⟩
  · by_cases he : b = z
    · subst b
      exact ⟨q, hne, hq, Or.inr ⟨(hin w).mp ((hb z).mpr rfl), rfl⟩⟩
    · exact ⟨b, hne, he, Or.inl ((hb b).mpr rfl)⟩

/-- Which end of the chosen arc changes. -/
inductive Kind where
  /-- The head moves; the tail stays fixed. -/
  | head
  /-- The tail moves; the head stays fixed. -/
  | tail
  deriving DecidableEq

/-- The chosen arc has fixed end `x` and moving end `z`. -/
def Kind.HasArc (d : Kind) (N : NetworkData V X) (x z : V) : Prop :=
  match d with
  | .head => N.graph.Adj x z
  | .tail => N.graph.Adj z x

/-- Delete the chosen arc, leaving both vertices in place. -/
def Kind.cut (d : Kind) (N : NetworkData V X) (x z : V) : NetworkData V X :=
  match d with
  | .head => deleteArc N x z
  | .tail => deleteArc N z x

variable [Fintype V]

/-- The moving end must be a reticulation for a head move or a tree node for a tail move.
In a binary network these have degrees `(2,1)` and `(1,2)`, respectively. -/
def Kind.Eligible (d : Kind) (N : NetworkData V X) (z : V) : Prop :=
  match d with
  | .head => IsReticulation N z
  | .tail => IsTreeNode N z

/-- An endpoint edit on named vertices. Delete the chosen arc with fixed end `x` and
moving end `z`. Subdivide a remaining arc at a fresh `w`, then suppress `z` without a
parallel shortcut. Reattaching at `w` must add a new arc: that arc belongs to `M`, and
deleting it from `M` gives exactly the suppression result. The binary network, tier and
label requirements are imposed by `moves`. -/
def Relocates (N : NetworkData V X) (d : Kind) (M : NetworkData V X) : Prop :=
  ∃ x z w B, d.HasArc N x z ∧ d.Eligible N z ∧ Subdivides (d.cut N x z) B w ∧
    Suppresses B (d.cut M x w) z ∧ d.HasArc M x w

private theorem cut_inside {N : NetworkData V X} (h : IsNetwork N) (d : Kind) (x z : V) :
    ∀ i j, (d.cut N x z).graph.Adj i j →
      i ∈ (d.cut N x z).vertices ∧ j ∈ (d.cut N x z).vertices := by
  cases d <;> exact fun i j hij => h.2.1 i j hij.1

private theorem eligible_of_cut {N : NetworkData V X} {d : Kind} {x z : V}
    (h : IsNetwork N) (he : d.HasArc N x z)
    (hcut : (∃ i, (d.cut N x z).graph.Adj i z) ∧ ∃ j, (d.cut N x z).graph.Adj z j) :
    d.Eligible N z := by
  classical
  obtain ⟨_, inside, _, hr, hs, casesN, _⟩ := h
  cases d with
  | head =>
    obtain ⟨i, hi, hne⟩ := hcut.1
    have hdeg : 1 < indegree N z := by
      unfold indegree
      exact Finset.one_lt_card.mpr ⟨i, Digraph.mem_parentsOf.mpr hi, x,
        Digraph.mem_parentsOf.mpr he, fun e => hne ⟨e, rfl⟩⟩
    have hz : z ≠ N.root := by rintro rfl; omega
    rcases casesN z (inside x z he).2 hz with ht | hret | hl
    · exact False.elim ((ne_of_gt hdeg) ht.2.1)
    · exact hret
    · exact False.elim ((ne_of_gt hdeg) hl.2.1)
  | tail =>
    obtain ⟨j, hj, hne⟩ := hcut.2
    have hdeg : 1 < outdegree N z := by
      unfold outdegree
      exact Finset.one_lt_card.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩,
        x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, fun e => hne ⟨rfl, e⟩⟩
    have hz : z ≠ N.root := by rintro rfl; omega
    rcases casesN z (inside z x he).1 hz with ht | hret | hl
    · exact ht
    · exact False.elim ((ne_of_gt hdeg) hret.2.2)
    · have := hl.2.2
      omega

/-- On networks, an endpoint edit can be undone on the same vertex names with the same
kind of move, even when the target is incident to the old endpoint. -/
theorem Relocates.reverse {N M : NetworkData V X} {d : Kind} (hmove : Relocates N d M)
    (hN : IsNetwork N) (hM : IsNetwork M) : Relocates M d N := by
  obtain ⟨x, z, w, B, he, _, hsub, hsup, he'⟩ := hmove
  have hne : w ≠ z := by
    intro hw
    apply hsub.1
    rw [hw]
    cases d with
    | head => exact (hN.2.1 x z he).2
    | tail => exact (hN.2.1 z x he).1
  have hw := (subdivision_iff (cut_inside hN d x z)).mp hsub
  exact ⟨x, w, z, B, he', eligible_of_cut hM he' (neighbors_after_suppression hw hsup hne),
    (subdivision_iff (cut_inside hM d x w)).mpr hsup, hw, he⟩

open Classical in
/-- A binary network on the specified labels with exactly `k` reticulations. `IsBinary`
requires a simple acyclic digraph with one root of degree pair `(0,1)`, bijectively labelled
leaves `(1,0)`, splits `(1,2)` and reticulations `(2,1)`, with indegree listed first. -/
def InTier (taxa : Finset X) (k : ℕ) (N : NetworkData V X) : Prop :=
  IsBinary N ∧ N.taxa = taxa ∧ (N.vertices.filter (IsReticulation N)).card = k

/-- A presentation uses finitely many names. Unused names need not be shared across
presentations, so a fresh name can be used for subdivision. -/
abbrev Presentation (taxa : Finset X) (k : ℕ) :=
  Σ n : ℕ, {N : NetworkData (Fin n) X // InTier taxa k N}

/-- An isomorphism is a bijection of the active vertices preserving all arcs in both
directions and fixing the label on each leaf. -/
def Isomorphic {taxa : Finset X} {k : ℕ} (P Q : Presentation taxa k) : Prop :=
  let N := P.2.val
  let M := Q.2.val
  ∃ e : N.vertices ≃ M.vertices,
    (∀ i j : N.vertices, N.graph.Adj i j ↔ M.graph.Adj (e i) (e j)) ∧
    ∀ i : N.vertices, N.label i = M.label (e i)

/-- Tier `k` on `taxa`, up to label-preserving directed graph isomorphism. -/
abbrev Tier (taxa : Finset X) (k : ℕ) := Quot (Isomorphic (taxa := taxa) (k := k))

/-- **Relocating one end of a network arc.** In tier `k` on `taxa`, delete an arc and
subdivide a different arc at a fresh vertex. A head move suppresses the old reticulation
and directs the fixed tail to the new vertex. A tail move suppresses the old split and
directs the new vertex to the fixed head. Neither operation may coalesce parallel arcs.
Validity requires a binary result in the same tier on the same labels, but does not
exclude a result isomorphic to the input.

Source: [R. Janssen, *Heading in the right direction? Using head moves to traverse phylogenetic
network space* (Definitions 5 and 9–10) (not read; unverified)][janssen2018headmoves], for
the setting. The network page cites DOI 10.7155/jgaa.00559 (not read; unverified).
The order of operations and validity tests follow the stated convention. -/
def moves (taxa : Finset X) (k : ℕ) : Cslib.LTS (Tier taxa k) Kind where
  Tr P d Q := ∃ (n : ℕ) (N M : NetworkData (Fin n) X) (hN : InTier taxa k N) (hM : InTier taxa k M),
    P = Quot.mk Isomorphic ⟨n, N, hN⟩ ∧ Q = Quot.mk Isomorphic ⟨n, M, hM⟩ ∧ Relocates N d M

variable {taxa : Finset X} {k : ℕ} {P Q : Tier taxa k}

/-- Every valid head or tail move between binary networks of the same tier can be reversed
by a move of the same kind, up to isomorphism fixing the leaf labels. Derived here. -/
theorem reverse_network_move {d : Kind} (h : (moves taxa k).Tr P d Q) :
    (moves taxa k).Tr Q d P := by
  obtain ⟨n, N, M, hN, hM, rfl, rfl, edit⟩ := h
  exact ⟨n, M, N, hM, hN, rfl, rfl, edit.reverse hN.1.1 hM.1.1⟩

/-- A sequence of valid endpoint moves can be reversed within the same tier with the
same length and exactly the reversed list of head and tail tags. Derived here. -/
theorem reverse_moves {ds : List Kind} (h : (moves taxa k).MTr P ds Q) :
    (moves taxa k).MTr Q ds.reverse P ∧ ds.reverse.length = ds.length := by
  have hs : (moves taxa k).reverse = moves taxa k := by
    apply Cslib.LTS.ext
    funext A d B
    exact propext ⟨reverse_network_move, reverse_network_move⟩
  rw [← Cslib.LTS.reverse_mTr, hs]
  exact ⟨h, List.length_reverse⟩

end Domains.Biology.Phylogenetics.EndpointReversal
