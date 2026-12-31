/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.TreeOfBlobs
public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount
public import MathlibExt.Combinatorics.Enumerative.PlaneTreeAddress
public import Mathlib.Data.Finset.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin

/-!
# Universal binary tree-based networks

A circuit starts at a list of active branches. A fork splits the first branch; a switch selects
between two matchings of its input and output branches. At each width we concatenate one switch
for each permutation. To realize a particular tree, bring a branch that still has children to the
front and split it. Once only leaves remain, a final permutation puts the labels in order.

The network contains both matchings of each switch, counting coincident arcs separately.
Keeping one matching leaves every switch vertex with one incoming and one outgoing arc.
Following these unary vertices recovers the two children at each fork. Extra two-rail switches
preserve every base tree and increase the number of vertices by four apiece.
-/

@[expose] public section

namespace WantedExt.Biology.UniversalTreeBasedNetworksWanted

open Domains.Biology.Phylogenetics.TreeOfBlobs
open MathlibExt.Biology.Phylogenetics.TreeCount

/-- A kept adjacency of `N`: an edge outside the linking arcs `I`, from `u` to `v`. -/
def keptEdge {X V E : Type*} [Finite V] [Finite E]
    (N : RootedBinaryNetwork X V E) (I : Set E) (u v : V) : Prop :=
  ∃ e : E, e ∉ I ∧ N.src e = u ∧ N.tgt e = v

/-- Indegree of `v` counting only the edges outside the linking arcs `I`. -/
noncomputable def keptIndeg {X V E : Type*} [Finite V] [Finite E]
    (N : RootedBinaryNetwork X V E) (I : Set E) (v : V) : ℕ :=
  Nat.card {e : E // e ∉ I ∧ N.tgt e = v}

/-- Outdegree of `v` counting only the edges outside the linking arcs `I`. -/
noncomputable def keptOutdeg {X V E : Type*} [Finite V] [Finite E]
    (N : RootedBinaryNetwork X V E) (I : Set E) (v : V) : ℕ :=
  Nat.card {e : E // e ∉ I ∧ N.src e = v}

/-- `u` is a tree-child of `w`: the first vertex past the subdivision vertices on a kept ray
out of `w`, i.e. a kept neighbour followed by subdivision vertices only. -/
def treeChild {X V E : Type*} [Finite V] [Finite E]
    (N : RootedBinaryNetwork X V E) (I : Set E) (w u : V) : Prop :=
  ∃ x, keptEdge N I w x ∧
    Relation.ReflTransGen (fun a b => keptEdge N I a b ∧ keptOutdeg N I a = 1) x u ∧
    keptOutdeg N I u ≠ 1

/-- `N` is tree-based with base tree `T`: for some set `I` of pairwise vertex-disjoint linking
arcs joining subdivision vertices, deleting `I` leaves a subdivision of (a planar drawing of)
`T`, witnessed by the embedding `ψ` of the drawing's addresses. -/
def TreeBasedWith {V E : Type*} [Finite V] [Finite E] (n : ℕ)
    (N : RootedBinaryNetwork (Fin n) V E)
    (T : RootedBinaryTree (Finset.univ : Finset (Fin n))) : Prop :=
  ∃ I : Set E, ∃ ψ : List Bool → V, ∃ t : PlaneTree.On (Finset.univ : Finset (Fin n)),
    ⟦t⟧ = T ∧
    (∀ e₁ e₂ : E, e₁ ∈ I → e₂ ∈ I → e₁ ≠ e₂ →
      N.src e₁ ≠ N.src e₂ ∧ N.src e₁ ≠ N.tgt e₂ ∧
        N.tgt e₁ ≠ N.src e₂ ∧ N.tgt e₁ ≠ N.tgt e₂) ∧
    (∀ e ∈ I, keptIndeg N I (N.src e) = 1 ∧ keptOutdeg N I (N.src e) = 1 ∧
      keptIndeg N I (N.tgt e) = 1 ∧ keptOutdeg N I (N.tgt e) = 1) ∧
    keptIndeg N I N.root = 0 ∧
    (∀ v, v ≠ N.root → keptIndeg N I v = 1) ∧
    (∀ v, Relation.ReflTransGen (keptEdge N I) N.root v) ∧
    (∀ v, keptOutdeg N I v = 0 ↔ v ∈ Set.range N.leaf) ∧
    (∀ p q, p ∈ t.1.nodes → q ∈ t.1.nodes → ψ p = ψ q → p = q) ∧
    ψ [] = N.root ∧
    (∀ p ∈ t.1.leafNodes, ∀ a, PlaneTree.subtreeAt t.1 p = some (PlaneTree.leaf a) →
      ψ p = N.leaf a) ∧
    (∀ p ∈ t.1.internalNodes, keptOutdeg N I (ψ p) = 2) ∧
    ∀ p ∈ t.1.internalNodes, ∀ u,
      treeChild N I (ψ p) u ↔ (u = ψ (p ++ [false]) ∨ u = ψ (p ++ [true]))

/-- `N` is universal: every rooted binary phylogenetic tree on the taxa is a base tree of it. -/
def Universal {V E : Type*} [Finite V] [Finite E] (n : ℕ)
    (N : RootedBinaryNetwork (Fin n) V E) : Prop :=
  ∀ T : RootedBinaryTree (Finset.univ : Finset (Fin n)), TreeBasedWith n N T

/-! ### Reading binary trees from a circuit -/

-- A switch chooses between two perfect matchings of its inputs and outputs.
private inductive Circuit (n : ℕ) : ℕ → Type where
  | leaves : Circuit n n
  | switch {k : ℕ} (π : Equiv.Perm (Fin k)) (rest : Circuit n k) : Circuit n k
  | fork {k : ℕ} (rest : Circuit n (k + 2)) : Circuit n (k + 1)

private abbrev Row (n k : ℕ) := Fin k → PlaneTree (Fin n)

private def joinRow {n k : ℕ} (f : Row n (k + 2)) : Row n (k + 1) :=
  Fin.cases (.node (f 0) (f 1)) (fun i => f i.succ.succ)

private inductive Reads {n : ℕ} : {k : ℕ} → Circuit n k → Row n k → Prop where
  | leaves : Reads .leaves PlaneTree.leaf
  | straight {k : ℕ} {π : Equiv.Perm (Fin k)} {rest : Circuit n k} {f : Row n k}
      (h : Reads rest f) : Reads (.switch π rest) f
  | cross {k : ℕ} {π : Equiv.Perm (Fin k)} {rest : Circuit n k} {f : Row n k}
      (h : Reads rest f) : Reads (.switch π rest) (f ∘ π)
  | fork {k : ℕ} {rest : Circuit n (k + 2)} {f : Row n (k + 2)}
      (h : Reads rest f) : Reads (.fork rest) (joinRow f)

private def switches {n k : ℕ} (l : List (Equiv.Perm (Fin k))) (c : Circuit n k) :=
  l.foldr Circuit.switch c

private theorem read_straight {n k : ℕ} (l : List (Equiv.Perm (Fin k))) {c : Circuit n k}
    {f : Row n k} (h : Reads c f) : Reads (switches l c) f := by
  induction l with
  | nil => exact h
  | cons _ _ ih => exact .straight ih

private theorem read_switch {n k : ℕ} {π : Equiv.Perm (Fin k)} (l : List (Equiv.Perm (Fin k)))
    (hπ : π ∈ l) {c : Circuit n k} {f : Row n k} (h : Reads c f) :
    Reads (switches l c) (f ∘ π) := by
  induction l with
  | nil => simp at hπ
  | cons p l ih =>
    rcases List.mem_cons.mp hπ with rfl | hp
    · exact .cross (read_straight l h)
    · exact .straight (ih hp)

private noncomputable def permute {n k : ℕ} (c : Circuit n k) : Circuit n k :=
  switches (Finset.univ : Finset (Equiv.Perm (Fin k))).toList c

private theorem read_permute {n k : ℕ} {c : Circuit n k} {f : Row n k} (h : Reads c f)
    (π : Equiv.Perm (Fin k)) : Reads (permute c) (f ∘ π) :=
  read_switch _ (by simp) h

private def forks {n : ℕ} (t : PlaneTree (Fin n)) := t.internalNodes.card

private theorem forks_node {n : ℕ} (l r : PlaneTree (Fin n)) :
    forks (.node l r) = forks l + forks r + 1 := by
  have hl := Multiset.card_pos.mpr (PlaneTree.leaves_ne_zero l)
  have hr := Multiset.card_pos.mpr (PlaneTree.leaves_ne_zero r)
  simp only [forks, PlaneTree.card_internalNodes, PlaneTree.leaves, Multiset.card_add]
  omega

private def cost {n k : ℕ} (f : Row n k) := ∑ i, forks (f i)

private def covers {n k : ℕ} (f : Row n k) := ∀ a, ∃ i, a ∈ (f i).leaves

private theorem cost_reorder {n k : ℕ} (f : Row n k) (π : Equiv.Perm (Fin k)) :
    cost (f ∘ π) = cost f := Equiv.sum_comp π (fun i => forks (f i))

private theorem covers_reorder {n k : ℕ} {f : Row n k} (hf : covers f) (π : Equiv.Perm (Fin k)) :
    covers (f ∘ π) := by
  intro a
  obtain ⟨i, hi⟩ := hf a
  exact ⟨π.symm i, by simpa using hi⟩

private def splitRow {n k : ℕ} (f : Row n (k + 1)) (l r : PlaneTree (Fin n)) : Row n (k + 2) :=
  Fin.cases l (Fin.cases r fun i => f i.succ)

private theorem join_split {n k : ℕ} {f : Row n (k + 1)} {l r : PlaneTree (Fin n)}
    (h : f 0 = .node l r) : joinRow (splitRow f l r) = f := by
  funext i
  exact Fin.cases h.symm (fun _ => rfl) i

private theorem cost_join {n k : ℕ} (g : Row n (k + 2)) : cost (joinRow g) = cost g + 1 := by
  simp only [cost, joinRow, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
    Fin.succ_zero_eq_one, forks_node]
  omega

private theorem covers_split {n k : ℕ} (g : Row n (k + 2)) (h : covers (joinRow g)) : covers g := by
  intro a
  obtain ⟨i, hi⟩ := h a
  revert hi
  refine Fin.cases ?_ (fun j hj => ⟨j.succ.succ, hj⟩) i
  intro ha
  rcases Multiset.mem_add.mp ha with hl | hr
  · exact ⟨0, hl⟩
  · exact ⟨1, hr⟩

private theorem zero_row {n : ℕ} (f : Row n n) (hs : cost f = 0) (hc : covers f) :
    Reads (permute Circuit.leaves) f := by
  have hzero (i : Fin n) : forks (f i) = 0 := by
    have hle := Finset.single_le_sum (f := fun j => forks (f j))
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    exact Nat.eq_zero_of_le_zero (hle.trans_eq hs)
  have hleaf (i : Fin n) : ∃ a, f i = .leaf a := by
    cases he : f i with
    | leaf a => exact ⟨a, rfl⟩
    | node l r => simpa [he, forks_node] using hzero i
  choose g hg using hleaf
  have hsur : Function.Surjective g := by
    intro a
    obtain ⟨i, hm⟩ := hc a
    exact ⟨i, by simpa [hg, PlaneTree.leaves, eq_comm] using hm⟩
  let π := Equiv.ofBijective g ((Finite.injective_iff_surjective.mpr hsur).bijective_of_finite)
  have he : PlaneTree.leaf ∘ π = f := funext fun i => (hg i).symm
  exact he ▸ read_permute Reads.leaves π

private noncomputable def tower (s n k : ℕ) (hn : k + 1 + s = n) : Circuit n (k + 1) :=
  match s with
  | 0 => hn ▸ permute Circuit.leaves
  | s + 1 => permute (.fork (tower s n (k + 1) (by omega)))

private theorem row_circuit (s n k : ℕ) (hn : k + 1 + s = n) :
    ∀ f : Row n (k + 1), cost f = s → covers f → Reads (tower s n k hn) f := by
  induction s generalizing k with
  | zero =>
    subst n
    exact zero_row
  | succ s ih =>
    have hd := ih (k + 1) (by omega)
    intro f hf hc
    have hex : ∃ i l r, f i = .node l r := by
      by_contra! h
      have hz (i : Fin (k + 1)) : forks (f i) = 0 := by
        cases he : f i with
        | leaf a => rfl
        | node l r => exact (h i l r he).elim
      simp [cost, hz] at hf
    obtain ⟨i, l, r, hi⟩ := hex
    let π := Equiv.swap (0 : Fin (k + 1)) i
    let g := splitRow (f ∘ π) l r
    have hj : joinRow g = f ∘ π := join_split (by simpa [π] using hi)
    have hg := cost_join g
    rw [hj, cost_reorder, hf] at hg
    have hread := Reads.fork (hd g (by omega) (covers_split g (hj ▸ covers_reorder hc π)))
    have hback : joinRow g ∘ π.symm = f := by rw [hj]; ext j; simp
    exact hback ▸ read_permute hread π.symm

private def twins {n : ℕ} (l r : PlaneTree (Fin n)) : Row n 2 :=
  Fin.cases l (Fin.cases r Fin.elim0)

private theorem root_rows {n : ℕ} {l r : PlaneTree (Fin n)}
    (ht : (PlaneTree.node l r).leaves = (Finset.univ : Finset (Fin n)).val) :
    cost (twins l r) = n - 2 ∧ covers (twins l r) := by
  have hf := forks_node l r
  rw [forks, PlaneTree.card_internalNodes, ht] at hf
  simp only [← Finset.card_def, Finset.card_univ, Fintype.card_fin] at hf
  refine ⟨?_, fun a => ?_⟩
  · simp only [cost, Fin.sum_univ_two]
    change forks l + forks r = n - 2
    omega
  · have hm : a ∈ (PlaneTree.node l r).leaves := by simp [ht]
    rcases Multiset.mem_add.mp hm with hl | hr
    · exact ⟨0, hl⟩
    · exact ⟨1, hr⟩

private theorem complete_rows (n : ℕ) (hn : 1 < n) :
    ∀ l r : PlaneTree (Fin n),
      (PlaneTree.node l r).leaves = (Finset.univ : Finset (Fin n)).val →
        Reads (tower (n - 2) n 1 (by omega)) (twins l r) := by
  intro l r ht
  have hc := row_circuit (n - 2) n 1 (by omega)
  obtain ⟨hs, ha⟩ := root_rows ht
  exact hc _ hs ha

/-! ### Vertices and arc multiplicities -/

@[reducible] private def Carrier {n : ℕ} : {k : ℕ} → Circuit n k → Type
  | _, .leaves => Fin n
  | k, .switch _ d => (Fin k ⊕ Fin k) ⊕ Carrier d
  | _, .fork d => Unit ⊕ Carrier d

private instance instFintypeCarrier {n : ℕ} : {k : ℕ} → (c : Circuit n k) → Fintype (Carrier c)
  | _, .leaves => inferInstanceAs (Fintype (Fin n))
  | k, .switch _ d =>
    letI _instRest := instFintypeCarrier d
    inferInstanceAs (Fintype ((Fin k ⊕ Fin k) ⊕ Carrier d))
  | _, .fork d =>
    letI _instRest := instFintypeCarrier d
    inferInstanceAs (Fintype (Unit ⊕ Carrier d))

private def port {n : ℕ} : {k : ℕ} → (c : Circuit n k) → Fin k → Carrier c
  | _, .leaves, i => i
  | _, .switch _ _, i => Sum.inl (Sum.inl i)
  | _, .fork d, i => Fin.cases (Sum.inl ()) (fun j => Sum.inr (port d j.succ.succ)) i

private def tip {n : ℕ} : {k : ℕ} → (c : Circuit n k) → Fin n → Carrier c
  | _, .leaves, a => a
  | _, .switch _ d, a => Sum.inr (tip d a)
  | _, .fork d, a => Sum.inr (tip d a)

private inductive Role where
  | leaf | fork | upper | lower
  deriving DecidableEq

private def role {n : ℕ} : {k : ℕ} → (c : Circuit n k) → Carrier c → Role
  | _, .leaves => fun _ => .leaf
  | _, .switch _ d => Sum.elim (Sum.elim (fun _ => .upper) (fun _ => .lower)) (role d)
  | _, .fork d => Sum.elim (fun _ => .fork) (role d)

private def stage {n : ℕ} : {k : ℕ} → Circuit n k → ℕ
  | _, .leaves => 0
  | _, .switch _ d => stage d + 2
  | _, .fork d => stage d + 1

private def level {n : ℕ} : {k : ℕ} → (c : Circuit n k) → Carrier c → ℕ
  | _, .leaves => fun _ => 0
  | _, .switch _ d =>
    Sum.elim (Sum.elim (fun _ => stage d + 2) (fun _ => stage d + 1)) (level d)
  | _, .fork d => Sum.elim (fun _ => stage d + 1) (level d)

private theorem level_le {n k : ℕ} (c : Circuit n k) (v : Carrier c) : level c v ≤ stage c := by
  induction c with
  | leaves => exact le_rfl
  | switch π d ih =>
    rcases v with (i | i) | v <;> simp only [level, stage, Sum.elim_inl, Sum.elim_inr]
    · exact le_rfl
    · omega
    · exact (ih v).trans (by omega)
  | fork d ih =>
    rcases v with u | v
    · exact le_rfl
    · exact (ih v).trans (Nat.le_succ _)

private noncomputable def hit {α : Type} (a b : α) : ℕ := by
  classical
  exact if a = b then 1 else 0

-- A doubled switch has both matchings. Otherwise its control bit selects one matching.
private noncomputable def wiring {n : ℕ} (both : Bool) (bits : ℕ → Bool) :
    {k : ℕ} → (c : Circuit n k) → Carrier c → Carrier c → ℕ
  | _, .leaves => fun _ _ => 0
  | _, .fork d => fun
    | Sum.inl _, Sum.inr v => hit (port d 0) v + hit (port d 1) v
    | Sum.inr u, Sum.inr v => wiring both bits d u v
    | _, Sum.inl _ => 0
  | _, .switch π d => fun
    | Sum.inl (Sum.inl i), Sum.inl (Sum.inr j) =>
      if both then hit i j + hit (π i) j else if bits (stage d) then hit (π i) j else hit i j
    | Sum.inl (Sum.inr i), Sum.inr v => hit (port d i) v
    | Sum.inr u, Sum.inr v => wiring both bits d u v
    | _, _ => 0

private theorem sum_switch {n k : ℕ} (d : Circuit n k) (π : Equiv.Perm (Fin k))
    (f : Carrier (.switch π d) → ℕ) :
    ∑ v, f v = (∑ i, f (Sum.inl (Sum.inl i))) + (∑ i, f (Sum.inl (Sum.inr i))) +
      ∑ v, f (Sum.inr v) := by
  change ∑ v : (Fin k ⊕ Fin k) ⊕ Carrier d, f v = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]

private theorem sum_fork {n k : ℕ} (d : Circuit n (k + 2)) (f : Carrier d.fork → ℕ) :
    ∑ v, f v = f (Sum.inl ()) + ∑ v, f (Sum.inr v) := by
  change ∑ v : Unit ⊕ Carrier d, f v = _
  simp [Fintype.sum_sum_type]

private theorem hit_col {α : Type} [Fintype α] (a : α) : ∑ b, hit a b = 1 := by
  classical
  simp [hit]

private theorem hit_row {α : Type} [Fintype α] (a : α) : ∑ b, hit b a = 1 := by
  classical
  simp [hit]

@[simp] private theorem hit_ll {α β : Type} (a b : α) :
    hit (Sum.inl a : α ⊕ β) (Sum.inl b) = hit a b := by classical simp [hit]

@[simp] private theorem hit_rr {α β : Type} (a b : β) :
    hit (Sum.inr a : α ⊕ β) (Sum.inr b) = hit a b := by classical simp [hit]

@[simp] private theorem hit_lr {α β : Type} (a : α) (b : β) :
    hit (Sum.inl a : α ⊕ β) (Sum.inr b) = 0 := by classical simp [hit]

private def inputs (both : Bool) : Role → ℕ
  | .lower => if both then 2 else 1
  | _ => 1

private def outputs (both : Bool) (r : Role) : ℕ :=
  Role.casesOn r 0 2 (if both then 2 else 1) 1

private theorem out_total {n k : ℕ} (c : Circuit n k) (b : Bool) (bits : ℕ → Bool)
    (u : Carrier c) : ∑ v, wiring b bits c u v = outputs b (role c u) := by
  induction c with
  | leaves => simp [wiring, role, outputs]
  | fork d ih =>
    rcases u with ⟨⟩ | u <;> rw [sum_fork] <;>
      simp [wiring, role, outputs, Finset.sum_add_distrib, hit_col, ih]
  | switch π d ih =>
    rcases u with (i | i) | u <;> rw [sum_switch]
    · cases b <;> cases h : bits (stage d) <;>
        simp [wiring, role, outputs, h, Finset.sum_add_distrib, hit_col]
    · simp [wiring, role, outputs, hit_col]
    · simp [wiring, role, ih]

private theorem in_total {n k : ℕ} (c : Circuit n k) (b : Bool) (bits : ℕ → Bool)
    (v : Carrier c) : (∑ u, wiring b bits c u v) + (∑ i, hit (port c i) v) =
      inputs b (role c v) := by
  induction c with
  | leaves => simp only [wiring, Finset.sum_const_zero, zero_add, port, inputs, role]
              exact hit_row (α := Fin n) v
  | @fork k d ih =>
    rcases v with u | v <;> rw [sum_fork, Fin.sum_univ_succ]
    · cases u
      simp [wiring, role, inputs, port, hit]
    · have hh := ih v
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hh
      simpa [wiring, role, port, Fin.succ_zero_eq_one, Nat.add_comm, Nat.add_left_comm,
        Nat.add_assoc] using hh
  | switch π d ih =>
    rcases v with (j | j) | v <;> rw [sum_switch]
    · simp [wiring, port, role, inputs, hit_row]
    · have hs : (∑ i, hit (π i) j) = 1 := (Equiv.sum_comp π (fun z => hit z j)).trans (hit_row j)
      cases b <;> cases h : bits (stage d) <;>
        simp [wiring, port, role, inputs, h, Finset.sum_add_distrib, hs, hit_row]
    · simpa [wiring, role, port, hit, Nat.add_comm] using ih v

private theorem tip_injective {n k : ℕ} (c : Circuit n k) : Function.Injective (tip c) := by
  induction c with
  | leaves => exact Function.injective_id
  | fork d ih => exact Sum.inr_injective.comp ih
  | switch π d ih => exact Sum.inr_injective.comp ih

private theorem tip_iff {n k : ℕ} {c : Circuit n k} {v : Carrier c} :
    v ∈ Set.range (tip c) ↔ role c v = .leaf := by
  induction c with
  | leaves => exact ⟨fun _ => rfl, fun _ => ⟨v, rfl⟩⟩
  | fork d ih =>
    rcases v with u | v
    · simp [tip, role, Set.mem_range]
    · simpa [tip, role, Set.mem_range] using @ih v
  | switch π d ih =>
    rcases v with (i | i) | v
    · simp [tip, role, Set.mem_range]
    · simp [tip, role, Set.mem_range]
    · simpa [tip, role, Set.mem_range] using @ih v

private theorem descends {n k : ℕ} (c : Circuit n k) (b : Bool) (bits : ℕ → Bool)
    {u v : Carrier c} (h : 0 < wiring b bits c u v) : level c v < level c u := by
  induction c with
  | leaves => contradiction
  | fork d ih =>
    rcases u with z | u <;> rcases v with w | v <;>
      first | exact ih h | exact Nat.lt_succ_of_le (level_le d _) |
        exact (Nat.not_lt_zero _ h).elim
  | switch π d ih =>
    rcases u with (i | i) | u <;> rcases v with (j | j) | v <;>
      first | exact ih h | exact Nat.lt_succ_of_le (level_le d _) |
        exact Nat.lt_succ_self _ | exact (Nat.not_lt_zero _ h).elim

private theorem wired_le {n k : ℕ} (c : Circuit n k) (bits : ℕ → Bool) (u v : Carrier c) :
    wiring false bits c u v ≤ wiring true (fun _ => false) c u v := by
  induction c with
  | leaves => exact le_rfl
  | fork d ih =>
    rcases u with z | u <;> rcases v with w | v <;> first | exact le_rfl | exact ih _ _
  | switch π d ih =>
    rcases u with (i | i) | u <;> rcases v with (j | j) | v <;>
      first | exact le_rfl | exact ih _ _ | simp [wiring]; split <;> omega

private theorem wiring_congr {n k : ℕ} (c : Circuit n k) {f g : ℕ → Bool}
    (h : ∀ j < stage c, f j = g j) (u v : Carrier c) :
    wiring false f c u v = wiring false g c u v := by
  induction c with
  | leaves => rfl
  | fork d ih =>
    have hd : stage d < stage d.fork := Nat.lt_succ_self _
    rcases u with z | u <;> rcases v with w | v <;>
      first | rfl | exact ih (fun i hi => h i (hi.trans hd)) _ _
  | switch π d ih =>
    have hd : stage d < stage (.switch π d) := by simp [stage]
    rcases u with (i | i) | u <;> rcases v with (j | j) | v <;>
      first | rfl | exact ih (fun i hi => h i (hi.trans hd)) _ _ | simp [wiring, h _ hd]

/-! ### The tree carried at each vertex after switching -/

private def Follows {V : Type} {n : ℕ} (r : Role) (v : V) (arc : V → Prop)
    (leaf : Fin n → V) (value : V → PlaneTree (Fin n)) : Prop :=
  match r with
  | .leaf => ∃ a, v = leaf a ∧ value v = .leaf a
  | .fork => ∃ l r, (∀ z, arc z ↔ z = l ∨ z = r) ∧ value v = .node (value l) (value r)
  | _ => ∃ w, (∀ z, arc z ↔ z = w) ∧ value v = value w

private theorem follows_map {V W : Type} {n : ℕ} {r : Role} {v : V} {a : V → Prop}
    {leaf : Fin n → V} {f : V → PlaneTree (Fin n)} (h : Follows r v a leaf f)
    (ι : V → W) {next : W → Prop} {g : W → PlaneTree (Fin n)} (hg : ∀ z, g (ι z) = f z)
    (ha : ∀ w, next w ↔ ∃ z, a z ∧ ι z = w) : Follows r (ι v) next (ι ∘ leaf) g := by
  cases r with
  | leaf =>
    obtain ⟨x, hx, hv⟩ := h
    exact ⟨x, congrArg ι hx, (hg v).trans hv⟩
  | fork =>
    obtain ⟨l, r, hs, hv⟩ := h
    refine ⟨ι l, ι r, fun w => ?_, by rw [hg, hg, hg, hv]⟩
    rw [ha]
    simp [hs, eq_comm, or_and_right, exists_or]
  | upper | lower =>
    obtain ⟨w, hs, hv⟩ := h
    exact ⟨ι w, fun u => by simp [ha, hs, eq_comm], by rw [hg, hg, hv]⟩

private def Interpretation {n k : ℕ} (c : Circuit n k) (f : Row n k) : Prop :=
  ∃ bits : ℕ → Bool, ∃ val : Carrier c → PlaneTree (Fin n),
    (∀ i, val (port c i) = f i) ∧ ∀ v, Follows (role c v) v
      (fun u => 0 < wiring false bits c v u) (tip c) val

private theorem interpretation_fork {n k : ℕ} {c : Circuit n (k + 2)} {f : Row n (k + 2)}
    (h : Interpretation c f) : Interpretation c.fork (joinRow f) := by
  obtain ⟨bits, val, hp, hl⟩ := h
  let g : Carrier c.fork → PlaneTree (Fin n) := Sum.elim (fun _ => .node (f 0) (f 1)) val
  refine ⟨bits, g, fun i => Fin.cases rfl (fun j => hp j.succ.succ) i, ?_⟩
  rintro (z | v)
  · refine ⟨Sum.inr (port c 0), Sum.inr (port c 1), ?_, by simp [g, hp]⟩
    rintro (z | v) <;> simp [wiring, hit, Nat.pos_iff_ne_zero, eq_comm]
  · apply follows_map (hl v) Sum.inr (fun _ => rfl)
    rintro (z | u) <;> simp [wiring]

private theorem interpretation_switch {n k : ℕ} {c : Circuit n k} {f : Row n k}
    (h : Interpretation c f) (π : Equiv.Perm (Fin k)) (b : Bool) :
    Interpretation (.switch π c) (fun i => f (if b then π i else i)) := by
  classical
  obtain ⟨bits, val, hp, hl⟩ := h
  let control := Function.update bits (stage c) b
  let g : Carrier (.switch π c) → PlaneTree (Fin n) :=
    Sum.elim (Sum.elim (fun i => f (if b then π i else i)) f) val
  have hc (u v : Carrier c) : wiring false control c u v = wiring false bits c u v :=
    wiring_congr c (fun _ hj => Function.update_of_ne (Nat.ne_of_lt hj) ..) _ _
  refine ⟨control, g, fun _ => rfl, ?_⟩
  rintro ((i | i) | v)
  · refine ⟨Sum.inl (Sum.inr (if b then π i else i)), ?_, rfl⟩
    rintro ((j | j) | u) <;> cases b <;> simp [wiring, control, hit, Nat.pos_iff_ne_zero, eq_comm]
  · refine ⟨Sum.inr (port c i), ?_, (hp i).symm⟩
    rintro ((j | j) | u) <;> simp [wiring, hit, Nat.pos_iff_ne_zero, eq_comm]
  · apply follows_map (hl v) Sum.inr (fun _ => rfl)
    rintro ((j | j) | u) <;> simp [wiring, hc]

private theorem interpretation_of_reads {n k : ℕ} {c : Circuit n k} {f : Row n k}
    (h : Reads c f) : Interpretation c f := by
  induction h with
  | leaves => exact ⟨fun _ => false, PlaneTree.leaf, fun _ => rfl, fun i => ⟨i, rfl, rfl⟩⟩
  | straight h ih => exact interpretation_switch ih _ false
  | cross h ih => exact interpretation_switch ih _ true
  | fork h ih => exact interpretation_fork ih

/-! ### The labelled network and its retained edges -/

private abbrev Arcs {V : Type} (m : V → V → ℕ) := Σ u v, Fin (m u v)

private def live {V : Type} {m : V → V → ℕ} (k : V → V → ℕ) (x : Arcs m) :=
  x.2.2.val < k x.1 x.2.1

private def sliceEquiv {V : Type} {m k : V → V → ℕ} (h : ∀ u v, k u v ≤ m u v) :
    {x : Arcs m // live k x} ≃ Arcs k where
  toFun x := ⟨x.val.1, x.val.2.1, x.val.2.2.val, x.property⟩
  invFun x := ⟨⟨x.1, x.2.1, x.2.2.val, x.2.2.isLt.trans_le (h _ _)⟩, x.2.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def outFiber {V : Type} {m : V → V → ℕ} (u : V) :
    {x : Arcs m // x.1 = u} ≃ Σ v, Fin (m u v) where
  toFun := fun ⟨⟨i, p⟩, h⟩ => h ▸ p
  invFun := fun p => ⟨⟨u, p⟩, rfl⟩
  left_inv := by rintro ⟨⟨i, p⟩, rfl⟩; rfl
  right_inv _ := rfl

private def inFiber {V : Type} {m : V → V → ℕ} (v : V) :
    {x : Arcs m // x.2.1 = v} ≃ Σ u, Fin (m u v) where
  toFun := fun ⟨⟨i, j, a⟩, h⟩ => ⟨i, h ▸ a⟩
  invFun := fun ⟨u, a⟩ => ⟨⟨u, v, a⟩, rfl⟩
  left_inv := by rintro ⟨⟨i, j, a⟩, rfl⟩; rfl
  right_inv _ := rfl

private theorem full_out {V E : Type} [Fintype V] {m : V → V → ℕ} (e : E ≃ Arcs m) (u : V) :
    Nat.card {z : E // (e z).1 = u} = ∑ v, m u v := by
  rw [Nat.card_congr ((Equiv.subtypeEquiv e (fun _ => Iff.rfl)).trans (outFiber u)),
    Nat.card_sigma]
  simp

private theorem full_in {V E : Type} [Fintype V] {m : V → V → ℕ} (e : E ≃ Arcs m) (v : V) :
    Nat.card {z : E // (e z).2.1 = v} = ∑ u, m u v := by
  rw [Nat.card_congr ((Equiv.subtypeEquiv e (fun _ => Iff.rfl)).trans (inFiber v)), Nat.card_sigma]
  simp

private theorem slice_degree {V E : Type} {m k : V → V → ℕ} (e : E ≃ Arcs m)
    (h : ∀ u v, k u v ≤ m u v) (p : V → V → Prop) :
    Nat.card {z : E // live k (e z) ∧ p (e z).1 (e z).2.1} =
      Nat.card {z : Arcs k // p z.1 z.2.1} := by
  let f : {z : E // live k (e z)} ≃ Arcs k :=
    (Equiv.subtypeEquiv e (fun _ => Iff.rfl)).trans (sliceEquiv h)
  apply Nat.card_congr
  exact (Equiv.subtypeSubtypeEquivSubtypeInter ..).symm.trans
    (Equiv.subtypeEquiv f (fun _ => Iff.rfl))

private noncomputable def matrix {n k a : ℕ} (c : Circuit n k) (v : Fin a ≃ Carrier c) (s : Bool)
    (f : ℕ → Bool) (i j : Fin a) := wiring s f c (v i) (v j)

private theorem single_in {n : ℕ} (c : Circuit n 1) (b : Bool) (f : ℕ → Bool) (w : Carrier c) :
    (∑ u, wiring b f c u w) + hit (port c 0) w = inputs b (role c w) := by
  simpa using in_total c b f w

private theorem packed_out {n a : ℕ} (c : Circuit n 1) (v : Fin a ≃ Carrier c) (s : Bool)
    (f : ℕ → Bool) (w : Fin a) : ∑ i, matrix c v s f w i = outputs s (role c (v w)) :=
  (Equiv.sum_comp v (wiring s f c (v w))).trans (out_total c s f (v w))

private theorem packed_in {n a : ℕ} (c : Circuit n 1) (v : Fin a ≃ Carrier c) (s : Bool)
    (f : ℕ → Bool) (w : Fin a) :
    (∑ i, matrix c v s f i w) + hit (port c 0) (v w) = inputs s (role c (v w)) := by
  unfold matrix
  rw [Equiv.sum_comp v (fun i => wiring s f c i (v w))]
  exact single_in c s f _

private noncomputable abbrev Full {n a : ℕ} (c : Circuit n 1) (v : Fin a ≃ Carrier c) :=
  matrix c v true (fun _ => false)

open Classical in
private theorem physical_in {n a : ℕ} (c : Circuit n 1) (v : Fin a ≃ Carrier c)
    (hr : role c (port c 0) = .fork) (w : Fin a) :
    (∑ i, Full c v i w) = if v w = port c 0 then 0 else inputs true (role c (v w)) := by
  have hi := packed_in c v true (fun _ => false) w
  by_cases he : v w = port c 0
  · simpa [he, hr, inputs, hit] using hi
  · simpa [he, Ne.symm he, hit] using hi

private noncomputable def network {n a b : ℕ} (c : Circuit n 1) (v : Fin a ≃ Carrier c)
    (hr : role c (port c 0) = .fork) (e : Fin b ≃ Arcs (Full c v)) :
    RootedBinaryNetwork (Fin n) (Fin a) (Fin b) where
  src z := (e z).1
  tgt z := (e z).2.1
  root := v.symm (port c 0)
  leaf := v.symm ∘ tip c
  leaf_injective := v.symm.injective.comp (tip_injective c)
  mem_range_leaf w := by
    rw [full_out e, full_in e, physical_in c v hr, packed_out]
    have ht : w ∈ Set.range (v.symm ∘ tip c) ↔ role c (v w) = .leaf := by
      rw [← tip_iff]
      exact ⟨fun ⟨x, hx⟩ => ⟨x, by rw [← hx]; simp⟩,
        fun ⟨x, hx⟩ => ⟨x, v.injective (by simpa using hx)⟩⟩
    rw [ht]
    by_cases he : v w = port c 0
    · simp [he, hr, outputs]
    · cases role c (v w) <;> simp [he, inputs, outputs]
  indeg_root := by rw [full_in e, physical_in c v hr]; simp
  outdeg_root := by rw [full_out e, packed_out]; simp [hr, outputs]
  degree_cases w hw := by
    have hne : v w ≠ port c 0 := fun h => hw (v.injective (by simpa using h))
    rw [full_in e, full_out e, physical_in c v hr, packed_out, ite_eq_right hne]
    cases role c (v w) <;> simp [inputs, outputs]
  acyclic w h := by
    have ltLevel {i j : Fin a}
        (hpath : Relation.TransGen (fun u z => ∃ p : Fin b, (e p).1 = u ∧ (e p).2.1 = z) i j) :
        level c (v j) < level c (v i) := by
      induction hpath with
      | single h =>
        obtain ⟨p, rfl, rfl⟩ := h
        exact descends c true _ (Nat.zero_lt_of_lt (e p).2.2.isLt)
      | tail _ h ih =>
        obtain ⟨p, hs, rfl⟩ := h
        exact lt_trans (descends c true _ (Nat.zero_lt_of_lt (e p).2.2.isLt)) (hs ▸ ih)
    exact (Nat.lt_irrefl _ (ltLevel h))

private def removed {n a b : ℕ} (c : Circuit n 1) (v : Fin a ≃ Carrier c)
    (e : Fin b ≃ Arcs (Full c v)) (bits : ℕ → Bool) : Set (Fin b) :=
  {z | ¬live (matrix c v false bits) (e z)}

private theorem remain_src {n a b : ℕ} (c : Circuit n 1) (v : Fin a ≃ Carrier c)
    (hr : role c (port c 0) = .fork)
    (e : Fin b ≃ Arcs (Full c v)) (bits : ℕ → Bool)
    (u : Fin a) : keptOutdeg (network c v hr e) (removed c v e bits) u =
    outputs false (role c (v u)) := by
  unfold keptOutdeg
  change Nat.card {z // (¬¬live (matrix c v false bits) (e z)) ∧ (e z).1 = u} = _
  simp only [not_not]
  rw [slice_degree (k := matrix c v false bits) e (fun i j => wired_le c bits (v i) (v j))
    (fun i _ => i = u)]
  exact (full_out (Equiv.refl _) u).trans (packed_out c v false bits u)

open Classical in
private theorem remain_tgt {n a b : ℕ} (c : Circuit n 1) (v : Fin a ≃ Carrier c)
    (hr : role c (port c 0) = .fork)
    (e : Fin b ≃ Arcs (Full c v)) (bits : ℕ → Bool)
    (u : Fin a) : keptIndeg (network c v hr e) (removed c v e bits) u =
    if v u = port c 0 then 0 else 1 := by
  unfold keptIndeg
  change Nat.card {z // (¬¬live (matrix c v false bits) (e z)) ∧ (e z).2.1 = u} = _
  simp only [not_not]
  rw [slice_degree (k := matrix c v false bits) e (fun i j => wired_le c bits (v i) (v j))
    (fun _ j => j = u)]
  have he := full_in (Equiv.refl (Arcs (matrix c v false bits))) u
  change Nat.card {z : Arcs (matrix c v false bits) // z.2.1 = u} = _ at he
  rw [he]
  have hi := packed_in c v false bits u
  have hone : inputs false (role c (v u)) = 1 := by cases role c (v u) <;> rfl
  rw [hone] at hi
  by_cases hz : v u = port c 0
  · simpa [hz, hit] using hi
  · simpa [hz, Ne.symm hz, hit] using hi

private theorem remain_edge {n a b : ℕ} {c : Circuit n 1} {v : Fin a ≃ Carrier c}
    (hr : role c (port c 0) = .fork)
    (e : Fin b ≃ Arcs (Full c v)) {bits : ℕ → Bool}
    {u w : Fin a} :
    keptEdge (network c v hr e) (removed c v e bits) u w ↔ 0 < matrix c v false bits u w := by
  constructor
  · rintro ⟨z, hz, rfl, rfl⟩
    exact Nat.zero_lt_of_lt (not_not.mp hz : live (matrix c v false bits) (e z))
  · intro h
    let x : Arcs (Full c v) := ⟨u, w, 0, h.trans_le (wired_le c bits _ _)⟩
    refine ⟨e.symm x, ?_, ?_, ?_⟩
    · change ¬¬ live _ (e (e.symm x))
      rw [e.apply_symm_apply]; exact not_not.mpr h
    · change (e (e.symm x)).1 = u
      rw [e.apply_symm_apply]
    · change (e (e.symm x)).2.1 = w
      rw [e.apply_symm_apply]

private theorem discarded_count {E : Type} [Finite E] (I : Set E) (q : E → Prop) :
    Nat.card {x : E // x ∉ I ∧ q x} + Nat.card {x : E // x ∈ I ∧ q x} = Nat.card {x // q x} := by
  classical
  let p (x : {x // q x}) := x.val ∉ I
  have ea : {x : {x // q x} // p x} ≃ {x : E // x ∉ I ∧ q x} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter q (· ∉ I)).trans
      (Equiv.subtypeEquivRight fun _ => and_comm)
  have eb : {x : {x // q x} // ¬p x} ≃ {x : E // x ∈ I ∧ q x} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter q (fun x => ¬x ∉ I)).trans
      (Equiv.subtypeEquivRight fun _ => by simp [and_comm])
  rw [← Nat.card_congr ea, ← Nat.card_congr eb, ← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl p)

private theorem discarded_unique {E V : Type} [Finite E] {I : Set E} (f : E → V)
    (h : ∀ v, Nat.card {x : E // x ∈ I ∧ f x = v} ≤ 1) {x y : E} (hx : x ∈ I) (hy : y ∈ I)
    (he : f x = f y) : x = y :=
  congrArg Subtype.val
    ((Finite.card_le_one_iff_subsingleton.mp (h (f y))).elim ⟨x, hx, he⟩ ⟨y, hy, rfl⟩)

private theorem discarded_pos {E V : Type} [Finite E] {I : Set E} (f : E → V)
    {x : E} (hx : x ∈ I) :
    0 < Nat.card {z : E // z ∈ I ∧ f z = f x} :=
  Nat.card_pos_iff.mpr ⟨⟨⟨x, hx, rfl⟩⟩, inferInstance⟩

private theorem excess {n a b : ℕ} (c : Circuit n 1) (v : Fin a ≃ Carrier c)
    (hr : role c (port c 0) = .fork) (e : Fin b ≃ Arcs (Full c v)) (bits : ℕ → Bool)
    (w : Fin a) :
    Nat.card {z // z ∈ removed c v e bits ∧ (e z).1 = w} =
      (if role c (v w) = .upper then 1 else 0) ∧
    Nat.card {z // z ∈ removed c v e bits ∧ (e z).2.1 = w} =
      (if role c (v w) = .lower then 1 else 0) := by
  classical
  have hs := discarded_count (removed c v e bits) (fun z => (e z).1 = w)
  have ht := discarded_count (removed c v e bits) (fun z => (e z).2.1 = w)
  change keptOutdeg (network c v hr e) _ w + _ = _ at hs
  change keptIndeg (network c v hr e) _ w + _ = _ at ht
  rw [remain_src, full_out e, packed_out] at hs
  rw [remain_tgt, full_in e, physical_in c v hr] at ht
  by_cases he : v w = port c 0
  · simpa [he, hr, outputs] using And.intro hs ht
  · cases h : role c (v w) <;> simp [he, h, inputs, outputs] at hs ht ⊢ <;> omega

private structure Support {n a b : ℕ} (N : RootedBinaryNetwork (Fin n) (Fin a) (Fin b))
    (I : Set (Fin b)) : Prop where
  matching : ∀ x y, x ∈ I → y ∈ I → x ≠ y → N.src x ≠ N.src y ∧ N.src x ≠ N.tgt y ∧
    N.tgt x ≠ N.src y ∧ N.tgt x ≠ N.tgt y
  endpoints : ∀ z ∈ I, keptIndeg N I (N.src z) = 1 ∧ keptOutdeg N I (N.src z) = 1 ∧
    keptIndeg N I (N.tgt z) = 1 ∧ keptOutdeg N I (N.tgt z) = 1
  root : keptIndeg N I N.root = 0
  parents : ∀ w, w ≠ N.root → keptIndeg N I w = 1
  reach : ∀ w, Relation.ReflTransGen (keptEdge N I) N.root w
  sinks : ∀ {w}, keptOutdeg N I w = 0 ↔ w ∈ Set.range N.leaf

private theorem support {n a b : ℕ} (c : Circuit n 1) (v : Fin a ≃ Carrier c)
    (hr : role c (port c 0) = .fork) (e : Fin b ≃ Arcs (Full c v)) (bits : ℕ → Bool) :
    Support (network c v hr e) (removed c v e bits) := by
  classical
  let N := network c v hr e
  let I := removed c v e bits
  have counts (w : Fin a) :
      Nat.card {z // z ∈ I ∧ N.src z = w} = (if role c (v w) = .upper then 1 else 0) ∧
      Nat.card {z // z ∈ I ∧ N.tgt z = w} = (if role c (v w) = .lower then 1 else 0) :=
    excess c v hr e bits w
  have hends (z : Fin b) (hz : z ∈ I) : role c (v (N.src z)) = .upper ∧
      role c (v (N.tgt z)) = .lower := by
    have h1 := discarded_pos (I := I) N.src hz
    have h2 := discarded_pos (I := I) N.tgt hz
    rw [(counts (N.src z)).1] at h1
    rw [(counts (N.tgt z)).2] at h2
    exact ⟨by split at h1 <;> simp_all, by split at h2 <;> simp_all⟩
  have hn (w : Fin a) (h : w ≠ N.root) : keptIndeg N I w = 1 := by
    have hh : v w ≠ port c 0 := fun he => h (v.injective (by simpa [N, network] using he))
    rw [remain_tgt, ite_eq_right hh]
  refine ⟨?_, ?_, ?_, hn, ?_, ?_⟩
  · intro x y hx hy hxy
    obtain ⟨hxs, hxt⟩ := hends x hx
    obtain ⟨hys, hyt⟩ := hends y hy
    refine ⟨fun h => hxy (discarded_unique (I := I) N.src (fun w => ?_) hx hy h), ?_, ?_,
      fun h => hxy (discarded_unique (I := I) N.tgt (fun w => ?_) hx hy h)⟩
    · rw [(counts w).1]; split <;> decide
    · change N.src x ≠ N.tgt y
      intro he; rw [he, hyt] at hxs; contradiction
    · change N.tgt x ≠ N.src y
      intro he; rw [he, hys] at hxt; contradiction
    · rw [(counts w).2]; split <;> decide
  · intro z hz
    obtain ⟨hs, ht⟩ := hends z hz
    have hroot : role c (v N.root) = .fork := by simpa [N, network] using hr
    change keptIndeg N I (N.src z) = 1 ∧ keptOutdeg N I (N.src z) = 1 ∧
      keptIndeg N I (N.tgt z) = 1 ∧ keptOutdeg N I (N.tgt z) = 1
    rw [remain_src, remain_src, hs, ht]
    refine ⟨hn _ (fun h => ?_), rfl, hn _ (fun h => ?_), rfl⟩
    · rw [h, hroot] at hs; contradiction
    · rw [h, hroot] at ht; contradiction
  · rw [remain_tgt]; simp [network]
  · intro w
    induction w using N.wellFounded_adj.induction with
    | h w ih =>
      by_cases hw : w = N.root
      · subst w; exact .refl
      · have hp : 0 < keptIndeg N I w := by rw [hn w hw]; decide
        obtain ⟨⟨z, hz, hzw⟩⟩ := Finite.card_pos_iff.mp hp
        exact (ih (N.src z) ⟨z, rfl, hzw⟩).tail ⟨z, hz, rfl, hzw⟩
  · intro w
    have he : w ∈ Set.range N.leaf ↔ role c (v w) = .leaf := by
      rw [← tip_iff]
      exact ⟨fun ⟨x, hx⟩ => ⟨x, by rw [← hx]; simp [N, network]⟩,
        fun ⟨x, hx⟩ => ⟨x, v.injective (by simpa [N, network] using hx)⟩⟩
    rw [he, remain_src]; cases role c (v w) <;> decide

/-! ### Recovering the drawing and its addresses -/

private theorem subtree_mass {X : Type} {t s : PlaneTree X} {p : List Bool}
    (h : t.subtreeAt p = some s) : s.leaves ≤ t.leaves := by
  induction t generalizing p with
  | leaf a =>
    cases p with
    | nil => exact (Option.some.inj h) ▸ le_rfl
    | cons b p => cases h
  | node l r il ir =>
    cases p with
    | nil => exact (Option.some.inj h) ▸ le_rfl
    | cons b p =>
      cases b
      · exact (il h).trans (Multiset.le_add_right _ _)
      · exact (ir h).trans (Multiset.le_add_left _ _)

private theorem strict_subtree {X : Type} {t s : PlaneTree X} {p : List Bool} {b : Bool}
    (h : t.subtreeAt (b :: p) = some s) : s.leaves.card < t.leaves.card := by
  cases t with
  | leaf a => cases h
  | node l r =>
    have hl := Multiset.card_pos.mpr (PlaneTree.leaves_ne_zero l)
    have hr := Multiset.card_pos.mpr (PlaneTree.leaves_ne_zero r)
    change s.leaves.card < (l.leaves + r.leaves).card
    rw [Multiset.card_add]
    cases b
    · have hle := Multiset.card_le_card (subtree_mass (t := l) h)
      omega
    · have hle := Multiset.card_le_card (subtree_mass (t := r) h)
      omega

private theorem address_unique {X : Type} {t s : PlaneTree X} (ht : t.leaves.Nodup)
    {p q : List Bool} (hp : t.subtreeAt p = some s) (hq : t.subtreeAt q = some s) : p = q := by
  induction t generalizing p q with
  | leaf a => cases p <;> cases q <;> simp_all [PlaneTree.subtreeAt]
  | node l r il ir =>
    rcases p with _ | ⟨b, p⟩ <;> rcases q with _ | ⟨d, q⟩
    · rfl
    · obtain rfl := Option.some.inj hp
      exact (lt_irrefl _ (strict_subtree hq)).elim
    · obtain rfl := Option.some.inj hq
      exact (lt_irrefl _ (strict_subtree hp)).elim
    · obtain ⟨hl, hr, hd⟩ := Multiset.nodup_add.mp ht
      have not_shared {i j : List Bool} (hi : l.subtreeAt i = some s)
          (hj : r.subtreeAt j = some s) : False := by
        obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero (PlaneTree.leaves_ne_zero s)
        exact Multiset.disjoint_left.mp hd (Multiset.mem_of_le (subtree_mass hi) ha)
          (Multiset.mem_of_le (subtree_mass hj) ha)
      cases b <;> cases d
      · exact congrArg _ (il hl hp hq)
      · exact (not_shared hp hq).elim
      · exact (not_shared hq hp).elim
      · exact congrArg _ (ir hr hp hq)

private def Ray {V : Type} (A : V → V → Prop) (s : V → Role) (u v : V) : Prop :=
  Relation.ReflTransGen (fun i j => A i j ∧ outputs false (s i) = 1) u v ∧ outputs false (s v) ≠ 1

private theorem stops {V : Type} {n : ℕ} (A : V → V → Prop) (s : V → Role)
    (hgt : V → ℕ) (hd : ∀ i j, A i j → hgt j < hgt i) (lab : Fin n → V)
    (val : V → PlaneTree (Fin n)) (hl : ∀ v, Follows (s v) v (A v) lab val) (u : V) :
    ∃ v, Ray A s u v ∧ val v = val u ∧ ∀ w, Ray A s u w → w = v := by
  induction u using (measure hgt).wf.induction with
  | h u ih =>
    by_cases hu : outputs false (s u) = 1
    · have hnext : ∃ j, (∀ w, A u w ↔ w = j) ∧ val u = val j := by
        have hf := hl u
        cases hs : s u <;> rw [hs] at hu hf <;> first | exact hf | contradiction
      obtain ⟨j, hj, hv⟩ := hnext
      have ha := (hj j).mpr rfl
      obtain ⟨v, ⟨hr, hvn⟩, he, hh⟩ := ih j (hd _ _ ha)
      refine ⟨v, ⟨hr.head ⟨ha, hu⟩, hvn⟩, he.trans hv.symm, ?_⟩
      rintro w ⟨hw, hwn⟩
      rcases Relation.ReflTransGen.cases_head hw with heq | ⟨z, hz, hrest⟩
      · subst w
        exact (hwn hu).elim
      · obtain rfl := (hj z).mp hz.1
        exact hh w ⟨hrest, hwn⟩
    · refine ⟨u, ⟨.refl, hu⟩, rfl, ?_⟩
      rintro w ⟨hw, -⟩
      rcases Relation.ReflTransGen.cases_head hw with h | ⟨z, hz, -⟩
      · exact h.symm
      · exact (hu hz.2).elim

private def Next {V : Type} (A : V → V → Prop) (s : V → Role) (u v : V) : Prop :=
  ∃ w, A u w ∧ Ray A s w v

private structure Drawing {V : Type} {n : ℕ} (A : V → V → Prop) (s : V → Role)
    (leaf : Fin n → V) (val : V → PlaneTree (Fin n)) (t : PlaneTree (Fin n)) (v : V) where
  addr : List Bool → V
  root_eq : addr [] = v
  sub : ∀ p u, t.subtreeAt p = some u → val (addr p) = u
  leaves : ∀ p a, t.subtreeAt p = some (.leaf a) → addr p = leaf a
  branch : ∀ p ∈ t.internalNodes, s (addr p) = .fork
  child : ∀ p ∈ t.internalNodes, Next A s (addr p) =
    fun u => u = addr (p ++ [false]) ∨ u = addr (p ++ [true])

private def graftAddr {V : Type} (v : V) (l r : List Bool → V) : List Bool → V
  | [] => v
  | false :: p => l p
  | true :: p => r p

private theorem make_drawing {n : ℕ} {V : Type} (A : V → V → Prop) (s : V → Role)
    (lab : Fin n → V) (val : V → PlaneTree (Fin n))
    (hl : ∀ v, Follows (s v) v (A v) lab val)
    (hs : ∀ u, ∃ v, Ray A s u v ∧ val v = val u ∧ ∀ w, Ray A s u w → w = v)
    (t : PlaneTree (Fin n)) (v : V) (ht : val v = t) (hv : outputs false (s v) ≠ 1) :
    Nonempty (Drawing A s lab val t v) := by
  induction t generalizing v with
  | leaf a =>
    have he : v = lab a := by
      have hf := hl v
      cases h : s v <;> rw [h] at hf hv
      · obtain ⟨b, hb, hvb⟩ := hf
        exact (PlaneTree.leaf.inj (hvb.symm.trans ht)) ▸ hb
      · obtain ⟨_, _, _, hbad⟩ := hf
        rw [ht] at hbad
        contradiction
      all_goals exact (hv rfl).elim
    refine ⟨⟨fun _ => v, rfl, ?_, ?_, ?_, ?_⟩⟩
    · rintro (_ | ⟨b, p⟩) u h
      · exact ht.trans (Option.some.inj h)
      · cases h
    · rintro (_ | ⟨b, p⟩) x h
      · exact PlaneTree.leaf.inj (Option.some.inj h) ▸ he
      · cases h
    · simp [PlaneTree.internalNodes]
    · simp [PlaneTree.internalNodes]
  | node l r il ir =>
    have hkind : s v = .fork := by
      have hf := hl v
      cases h : s v <;> rw [h] at hf hv
      · obtain ⟨_, _, hbad⟩ := hf
        rw [ht] at hbad
        contradiction
      all_goals exact (hv rfl).elim
    obtain ⟨u, w, hw, hm⟩ := hkind ▸ hl v
    obtain ⟨vl, hrayl, hvl, hul⟩ := hs u
    obtain ⟨vr, hrayr, hvr, hur⟩ := hs w
    obtain ⟨hleft, hright⟩ := PlaneTree.node.inj (hm.symm.trans ht)
    obtain ⟨dl⟩ := il vl (hvl.trans hleft) hrayl.2
    obtain ⟨dr⟩ := ir vr (hvr.trans hright) hrayr.2
    let adr := graftAddr v dl.addr dr.addr
    refine ⟨⟨adr, rfl, ?_, ?_, ?_, ?_⟩⟩
    · rintro (_ | ⟨b, p⟩) z h
      · exact ht.trans (Option.some.inj h)
      · cases b
        · exact dl.sub p z h
        · exact dr.sub p z h
    · rintro (_ | ⟨b, p⟩) x h
      · cases h
      · cases b
        · exact dl.leaves p x h
        · exact dr.leaves p x h
    · rintro (_ | ⟨b, p⟩) hp
      · exact hkind
      · cases b
        · exact dl.branch p (PlaneTree.cons_mem_internalNodes_node_false.mp hp)
        · exact dr.branch p (PlaneTree.cons_mem_internalNodes_node_true.mp hp)
    · rintro (_ | ⟨b, p⟩) hp
      · funext z
        apply propext
        change (∃ j, A v j ∧ Ray A s j z) ↔ z = dl.addr [] ∨ z = dr.addr []
        rw [dl.root_eq, dr.root_eq]
        constructor
        · rintro ⟨j, hj, hz⟩
          rcases (hw j).mp hj with rfl | rfl
          · exact Or.inl (hul z hz)
          · exact Or.inr (hur z hz)
        · rintro (rfl | rfl)
          · exact ⟨u, (hw u).mpr (Or.inl rfl), hrayl⟩
          · exact ⟨w, (hw w).mpr (Or.inr rfl), hrayr⟩
      · cases b
        · exact dl.child p (PlaneTree.cons_mem_internalNodes_node_false.mp hp)
        · exact dr.child p (PlaneTree.cons_mem_internalNodes_node_true.mp hp)

private theorem displays {n a b : ℕ} (c : Circuit n 1) (v : Fin a ≃ Carrier c)
    (hr : role c (port c 0) = .fork) (e : Fin b ≃ Arcs (Full c v))
    (t : PlaneTree.On (Finset.univ : Finset (Fin n))) (hf : Reads c (fun _ => t.val)) :
    TreeBasedWith n (network c v hr e) ⟦t⟧ := by
  obtain ⟨bits, value, hp, hl⟩ := interpretation_of_reads hf
  let N := network c v hr e
  let I := removed c v e bits
  let A := keptEdge N I
  let s := role c ∘ v
  let f := value ∘ v
  have hlocal (w : Fin a) : Follows (s w) w (A w) N.leaf f := by
    have hmap := follows_map (hl (v w)) v.symm (g := f) (fun z => by simp [f])
      (next := A w) (fun j => ?_)
    · simpa [N, network, s] using hmap
    · change keptEdge (network c v hr e) (removed c v e bits) w j ↔ _
      rw [remain_edge]; constructor
      · intro h; exact ⟨v j, h, v.symm_apply_apply j⟩
      · rintro ⟨z, hz, rfl⟩; simpa [matrix] using hz
  have hd (i j : Fin a) (h : A i j) : level c (v j) < level c (v i) :=
    descends c false bits ((remain_edge (bits := bits) hr e (u := i) (w := j)).mp h)
  have hroot : s N.root = .fork := by simpa [s, N, network] using hr
  have hval : f N.root = t.val := by simpa [f, N, network] using hp 0
  obtain ⟨d⟩ := make_drawing A s N.leaf f hlocal
    (stops A s (level c ∘ v) hd N.leaf f hlocal) t.val N.root hval (by rw [hroot]; decide)
  have hs := support c v hr e bits
  refine ⟨I, d.addr, t, rfl, hs.matching, hs.endpoints, hs.root, hs.parents, hs.reach,
    fun _ => hs.sinks, ?_, d.root_eq, fun p _ x hx => d.leaves p x hx, ?_, ?_⟩
  · intro p q hp hq he
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (PlaneTree.mem_nodes_iff.mp hp)
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (PlaneTree.mem_nodes_iff.mp hq)
    have huv : u = w := (d.sub p u hu).symm.trans ((congrArg f he).trans (d.sub q w hw))
    exact address_unique (t.property.symm ▸ Finset.univ.nodup) (huv ▸ hu) hw
  · intro p h
    rw [remain_src, show role c (v (d.addr p)) = .fork from d.branch p h]; rfl
  · intro p h j
    change (∃ x, keptEdge N I (d.addr p) x ∧
      Relation.ReflTransGen (fun a b => keptEdge N I a b ∧ keptOutdeg N I a = 1) x j ∧
      keptOutdeg N I j ≠ 1) ↔ _
    simpa only [remain_src, Next, Ray, A, N, I, s, Function.comp_apply]
      using (congrFun (d.child p h) j).to_iff

/-! ### Padding gives infinitely many labelled networks -/

private def pad {n : ℕ} (c : Circuit n 2) : ℕ → Circuit n 2
  | 0 => c
  | m + 1 => .switch (Equiv.swap 0 1) (pad c m)

private theorem pad_read {n : ℕ} {c : Circuit n 2} {f : Row n 2} (h : Reads c f) (m : ℕ) :
    Reads (pad c m) f := by
  induction m with
  | zero => exact h
  | succ m ih => exact .straight ih

private theorem pad_size {n : ℕ} (c : Circuit n 2) (m : ℕ) :
    Fintype.card (Carrier (pad c m)) = Fintype.card (Carrier c) + 4 * m := by
  induction m with
  | zero => change Fintype.card (Carrier c) = Fintype.card (Carrier c) + 4 * 0; omega
  | succ m ih =>
    change Fintype.card ((Fin 2 ⊕ Fin 2) ⊕ Carrier (pad c m)) = _
    simp only [Fintype.card_sum, Fintype.card_fin, ih]
    omega

private noncomputable def vertices {n : ℕ} (d : Circuit n 2) :
    Fin (@Fintype.card (Carrier d.fork) (instFintypeCarrier d.fork)) ≃ Carrier d.fork :=
  (@Fintype.equivFin (Carrier d.fork) (instFintypeCarrier d.fork)).symm

private noncomputable def organism {n : ℕ} (d : Circuit n 2) :=
  network d.fork (vertices d) (by rfl) (Fintype.equivFin (Arcs (Full d.fork (vertices d)))).symm

private theorem universal_padded (n : ℕ) (hn : 1 < n) (m : ℕ) :
    Universal n (organism (pad (tower (n - 2) n 1 (by omega)) m)) := by
  intro T
  induction T using Quotient.ind with
  | _ t =>
    apply displays
    rcases t with ⟨t, ht⟩
    cases t with
    | leaf a =>
      have hc := congrArg Multiset.card ht
      simp only [PlaneTree.leaves, Multiset.card_singleton, ← Finset.card_def, Finset.card_univ,
        Fintype.card_fin] at hc
      omega
    | node l r =>
      have h := Reads.fork (pad_read (complete_rows n hn l r ht) m)
      have hz : joinRow (twins l r) = fun _ : Fin 1 => .node l r := by
        funext i
        obtain rfl : i = 0 := Fin.ext (by omega)
        rfl
      exact hz ▸ h

private abbrev Population (n : ℕ) :=
  {p : (Σ a b : ℕ, RootedBinaryNetwork (Fin n) (Fin a) (Fin b)) // Universal n p.2.2}

private noncomputable def specimen (n : ℕ) (hn : 1 < n) (m : ℕ) : Population n :=
  ⟨⟨_, _, organism (pad (tower (n - 2) n 1 (by omega)) m)⟩, universal_padded n hn m⟩

private theorem size_specimen (n : ℕ) (hn : 1 < n) (m : ℕ) :
    (specimen n hn m).val.1 =
      1 + Fintype.card (Carrier (tower (n - 2) n 1 (by omega))) + 4 * m := by
  change Fintype.card (Unit ⊕ Carrier (pad (tower (n - 2) n 1 (by omega)) m)) = _
  rw [Fintype.card_sum, Fintype.card_unit, pad_size]
  exact (Nat.add_assoc ..).symm

/-- **Infinitely many universal tree-based networks, parallel arcs allowed.** For every
`n > 1` there are infinitely many universal tree-based networks on a set of `n` leaves:
networks on the taxa `Fin n` of which every rooted binary phylogenetic tree is a base tree.
The networks here may have parallel arcs, which the networks of Hayamizu (2016), Definition 1.1,
do not, so this is a consequence of Hayamizu's Theorem 3.1, not that theorem itself. The trees
ranged over are the `(2 * n - 3)‼` rooted binary phylogenetic trees counted by
`MathlibExt.Biology.Phylogenetics.TreeCount.nat_card_rootedBinaryTree`. Networks are counted
as labelled networks, with vertices in `Fin a` and edges in `Fin b`. Theorem 3.1 answers in the
affirmative the question of Francis and Steel, who had exhibited a universal tree-based network
for `n = 3`.

Sources: M. Hayamizu, "On the existence of infinitely many universal tree-based networks",
Journal of Theoretical Biology 396 (2016), 204–206, https://doi.org/10.1016/j.jtbi.2016.02.023;
M. Hayamizu, arXiv:1512.02402 (2015), Section 2 (definitions), Proposition 2.2 and Theorem 3.1,
https://doi.org/10.48550/arXiv.1512.02402. -/
public theorem infinite_universal_treeBasedNetworks (n : ℕ) (hn : 1 < n) :
  Infinite {p : (Σ a b : ℕ, RootedBinaryNetwork (Fin n) (Fin a) (Fin b)) // Universal n p.2.2} := by
  apply Infinite.of_injective (specimen n hn)
  intro i j h
  have hs := congrArg (fun p : Population n => p.val.1) h
  simp only [size_specimen, Nat.add_left_cancel_iff] at hs
  omega

end WantedExt.Biology.UniversalTreeBasedNetworksWanted
