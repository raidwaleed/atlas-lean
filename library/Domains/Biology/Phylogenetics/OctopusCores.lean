/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.DisplayChoicePacking
public import Mathlib.Data.Fin.VecNotation

/-!
**Octopus networks and ladder cores.** Nontrivial blocks are maximal biconnected vertex sets
of size at least three in the underlying graph. The ladder shapes retain the directions of the
network arcs; an undirected isomorphism alone does not define either core.

Source: [ATLAS, *Sharp lower bound on the number of trees displayed by a tree-child network*
(Theorem, the definition of an octopus)][atlasTreeChildDisplayCounts].
-/

namespace Domains.Biology.Phylogenetics.OctopusCores

open Domains.Biology.Phylogenetics.TreeOfBlobs
open Domains.Biology.Phylogenetics.TreeChildDisplayCounts
open Domains.Biology.Phylogenetics.DisplayChoicePacking

private abbrev Rung (three : Bool) := Fin (if three then 3 else 2)
private abbrev lastSlot (three : Bool) := if three then 5 else 3
private abbrev Slot (three : Bool) := Fin (lastSlot three + 1)
private abbrev Tag (three : Bool) := Slot three ⊕ Rung three

private def upper : (three : Bool) → Rung three → Slot three
  | false => ![1, 0]
  | true => ![3, 1, 0]

private def lower : (three : Bool) → Rung three → Slot three
  | false => ![3, 2]
  | true => ![5, 4, 2]

private abbrev RungAt (b : Bool) (i : Slot b) (j : Rung b) := i = upper b j ∨ i = lower b j

private def shapeArc (b : Bool) : Tag b → Tag b → Prop
  | .inl i, .inl j => j.val = i.val + 1
  | .inl i, .inr j => RungAt b i j
  | .inr _, _ => False

private theorem positions_ne (b : Bool) (j : Rung b) : upper b j ≠ lower b j := by
  revert j; cases b <;> decide

private theorem slot_has_rung (b : Bool) (i : Slot b) : ∃ j, RungAt b i j := by
  revert i; cases b <;> decide

variable {X V E : Type*} [Finite V] [Finite E] (N : RootedBinaryNetwork X V E)

private abbrev vtx (v : V) : N.toGraph.vertexSet := ⟨v, trivial⟩

/-- **Nontrivial blocks.** These are the maximal nonempty vertex sets $B$ which remain
connected after deleting at most one vertex and which satisfy $|B|\ge3$. Connectivity here
uses the underlying undirected simple graph.
In particular, $\mathcal B=\{B:B\text{ is a block of the underlying graph},\ |B|\ge3\}$.

Source: [ATLAS, *Sharp lower bound on the number of trees displayed by a tree-child network*
(Theorem, nontrivial 2-connected components)][atlasTreeChildDisplayCounts]. -/
public abbrev NontrivialBlock :=
  {B : Set N.toGraph.vertexSet // N.toGraph.toSimpleGraph.IsBlockSet B ∧ 3 ≤ B.ncard}

private abbrev InducedCore (b : Bool) (e : Tag b ↪ V) :=
  ∀ i j, N.toDigraph.Adj (e i) (e j) ↔ shapeArc b i j

/-- **Directed tight-ladder core.** The induced digraph on $B$ must consist of a directed spine
on four vertices with rungs at position pairs $(1,3),(0,2)$, or, when the flag is true, on six
vertices with rungs at $(3,5),(1,4),(0,2)$. Positions start at zero. Each pair gives two arcs
from the specified spine vertices to one vertex outside the spine, distinct for every pair.
Only the core is described: the components attached outside $B$ are not counted as part of it.
If $s_i$ are the spine vertices and $r_j$ the rung vertices with position pairs $(u_j,v_j)$, the
induced arc set is exactly $\{s_i\to s_{i+1}\}_i\cup\{s_{u_j}\to r_j,s_{v_j}\to r_j\}_j$.

Source: [ATLAS, *Sharp lower bound on the number of trees displayed by a tree-child network*
(Theorem, the two ladder cores)][atlasTreeChildDisplayCounts]. -/
@[expose] public def IsLadderCore (B : Set N.toGraph.vertexSet) (three : Bool) : Prop :=
  if three then
    ∃ e : (Fin 6 ⊕ Fin 3) ↪ V, Set.range (fun i => (⟨e i, trivial⟩ : N.toGraph.vertexSet)) = B ∧
      ∀ i j, N.toDigraph.Adj (e i) (e j) ↔ match i, j with
        | .inl a, .inl b => b.val = a.val + 1
        | .inl a, .inr b => a = ![3, 1, 0] b ∨ a = ![5, 4, 2] b
        | .inr _, _ => False
  else
    ∃ e : (Fin 4 ⊕ Fin 2) ↪ V, Set.range (fun i => (⟨e i, trivial⟩ : N.toGraph.vertexSet)) = B ∧
      ∀ i j, N.toDigraph.Adj (e i) (e j) ↔ match i, j with
        | .inl a, .inl b => b.val = a.val + 1
        | .inl a, .inr b => a = ![1, 0] b ∨ a = ![3, 2] b
        | .inr _, _ => False

private theorem core_data {B : Set N.toGraph.vertexSet} {b : Bool} (h : IsLadderCore N B b) :
    ∃ e : Tag b ↪ V, Set.range (fun i => vtx N (e i)) = B ∧ InducedCore N b e := by
  cases b <;> obtain ⟨e, he, arcs⟩ := h <;> refine ⟨e, he, ?_⟩
  all_goals rintro (i | i) (j | j) <;> exact arcs _ _

/-- **Octopus.** Write $\mathcal B$ for the nontrivial blocks, $k$ for the reticulation count,
and $L_j(B)$ for the assertion that the induced directed block $B$ is a $j$-rung tight ladder
core. For even $k$, the defining condition is $\forall B\in\mathcal B,\ L_2(B)$. For odd $k$ it is
$\exists B\in\mathcal B,\ L_3(B)\land\forall D\in\mathcal B\setminus\{B\},\ L_2(D)$.
The three-rung block is unique since $L_2$ and $L_3$ have different numbers of vertices.

Source: [ATLAS, *Sharp lower bound on the number of trees displayed by a tree-child network*
(Theorem, characterization of equality)][atlasTreeChildDisplayCounts]. -/
@[expose] public def IsOctopus : Prop :=
  if Nat.card N.Reticulation % 2 = 0 then ∀ B : NontrivialBlock N, IsLadderCore N B.val false
  else ∃ B : NontrivialBlock N, IsLadderCore N B.val true ∧
    ∀ D : NontrivialBlock N, D ≠ B → IsLadderCore N D.val false

private abbrev Adj := N.toDigraph.Adj
private noncomputable abbrev InDeg (v : V) := Nat.card {e // N.tgt e = v}
private abbrev Reach (s : N.Switching) := Relation.ReflTransGen (N.switchedDigraph s).Adj

private theorem at_most_two {A : Type*} [Finite A] {a b : A} (hn : a ≠ b) (h : Nat.card A ≤ 2)
    (x : A) : x = a ∨ x = b := by
  by_contra! ne
  have lt := (Set.two_lt_ncard (s := Set.univ)).mpr
    ⟨x, trivial, a, trivial, b, trivial, ne.1, ne.2, hn⟩
  simp [Set.ncard_univ, Nat.not_lt_of_ge h] at lt

private theorem incoming_two {a b w : V} (ha : Adj N a w) (hb : Adj N b w) (ne : a ≠ b) :
    InDeg N w = 2 ∧ ∀ v, Adj N v w → v = a ∨ v = b := by
  obtain ⟨e, ea, ew⟩ := ha
  obtain ⟨f, fb, fw⟩ := hb
  have ef : (⟨e, ew⟩ : {i // N.tgt i = w}) ≠ ⟨f, fw⟩ := fun h => ne
    (ea.symm.trans ((congrArg (fun i : {i // N.tgt i = w} => N.src i.val) h).trans fb))
  have lb := (Set.one_lt_ncard (s := Set.univ)).mpr ⟨_, trivial, _, trivial, ef⟩
  rw [Set.ncard_univ] at lb
  refine ⟨le_antisymm (N.indeg_le_two w) lb, ?_⟩
  rintro v ⟨d, dv, dw⟩
  rcases at_most_two ef (N.indeg_le_two w) ⟨d, dw⟩ with eq | eq
  · exact Or.inl (dv.symm.trans
      ((congrArg (fun i : {i // N.tgt i = w} => N.src i.val) eq).trans ea))
  · exact Or.inr (dv.symm.trans
      ((congrArg (fun i : {i // N.tgt i = w} => N.src i.val) eq).trans fb))

private theorem outgoing_two {a b w : V} (ha : Adj N w a) (hb : Adj N w b) (ne : a ≠ b)
    {v : V} (hv : Adj N w v) : v = a ∨ v = b := by
  obtain ⟨e, ew, ea⟩ := ha
  obtain ⟨f, fw, fb⟩ := hb
  obtain ⟨d, dw, dv⟩ := hv
  have ef : (⟨e, ew⟩ : {i // N.src i = w}) ≠ ⟨f, fw⟩ := fun h => ne
    (ea.symm.trans ((congrArg (fun i : {i // N.src i = w} => N.tgt i.val) h).trans fb))
  rcases at_most_two ef (N.outdeg_le_two w) ⟨d, dw⟩ with eq | eq
  · exact Or.inl (dv.symm.trans
      ((congrArg (fun i : {i // N.src i = w} => N.tgt i.val) eq).trans ea))
  · exact Or.inr (dv.symm.trans
      ((congrArg (fun i : {i // N.src i = w} => N.tgt i.val) eq).trans fb))

private abbrev spine {b : Bool} (e : Tag b ↪ V) (i : Slot b) := e (.inl i)
private abbrev tip {b : Bool} (e : Tag b ↪ V) (j : Rung b) := e (.inr j)

section Inside

variable {N} {b : Bool} {e : Tag b ↪ V} (hc : InducedCore N b e)
include hc

private theorem parents (j : Rung b) : InDeg N (tip e j) = 2 ∧ ∀ u, Adj N u (tip e j) →
    u = spine e (upper b j) ∨ u = spine e (lower b j) := by
  apply incoming_two N
  · exact (hc _ _).mpr (Or.inl rfl)
  · exact (hc _ _).mpr (Or.inr rfl)
  · exact fun h => positions_ne b j (Sum.inl.inj (e.injective h))

private abbrev rung (j : Rung b) : N.Reticulation := ⟨tip e j, (parents hc j).1⟩

private theorem spine_tree (tc : N.IsTreeChild) (i : Slot b) : InDeg N (spine e i) ≠ 2 := by
  obtain ⟨j, pos⟩ := slot_has_rung b i
  have arc : Adj N (spine e i) (tip e j) := (hc _ _).mpr pos
  obtain ⟨f, hs, ht⟩ := arc
  obtain ⟨v, ⟨g, gs, gt⟩, one⟩ := tc (spine e i)
    (fun ⟨x, hx⟩ => N.src_ne_leaf x f (hs.trans hx.symm))
  intro two
  have nr : spine e i ≠ N.root := fun he => by simp [InDeg, he, N.indeg_root] at two
  have card : Nat.card {a // N.src a = spine e i} = 1 := by
    change Nat.card {a // N.tgt a = spine e i} = 2 at two
    rcases N.degree_cases _ nr with h | h | h <;> omega
  obtain ⟨sub, _⟩ := Nat.card_eq_one_iff_unique.mp card
  have eq := congrArg (fun h : {a // N.src a = spine e i} => N.tgt h.val)
    (sub.elim ⟨g, gs⟩ ⟨f, hs⟩)
  change N.tgt g = N.tgt f at eq
  have rv : v = tip e j := gt.symm.trans (eq.trans ht)
  rw [rv] at one
  exact (by have hd := (parents hc j).1; change InDeg N (tip e j) = 1 at one; omega)

private theorem spine_not_leaf (i : Slot b) (x : X) : spine e i ≠ N.leaf x := by
  obtain ⟨j, pos⟩ := slot_has_rung b i
  obtain ⟨f, hs, _⟩ := (hc (.inl i) (.inr j)).mpr pos
  exact fun he => N.src_ne_leaf x f (hs.trans he)

private theorem into_spine (tc : N.IsTreeChild) (s : N.Switching) {u : V} {i : Slot b}
    (h : Adj N u (spine e i)) : (N.switchedDigraph s).Adj u (spine e i) := by
  obtain ⟨f, hs, ht⟩ := h
  exact ⟨f, hs, ht, fun two => (spine_tree hc tc i two).elim⟩

private theorem forward (tc : N.IsTreeChild) (s : N.Switching) {i j : Slot b} (le : i ≤ j) :
    Reach N s (spine e i) (spine e j) := by
  induction j using Fin.induction with
  | zero => exact (Fin.le_zero_iff.mp le) ▸ Relation.ReflTransGen.refl
  | succ j ih =>
    by_cases eq : i = j.succ
    · exact eq ▸ Relation.ReflTransGen.refl
    · have hlt := lt_of_le_of_ne le eq
      have hle : i ≤ j.castSucc := by
        change i.val < j.val + 1 at hlt
        change i.val ≤ j.val
        omega
      exact (ih hle).tail (into_spine hc tc s ((hc (.inl j.castSucc) (.inl j.succ)).mpr rfl))

private theorem entry_at_top (tc : N.IsTreeChild) (s : N.Switching) {u : V}
    (out : u ∉ Set.range (spine e)) {i : Slot b} (h : (N.switchedDigraph s).Adj u (spine e i)) :
    i = 0 := by
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    have arc := into_spine hc tc s ((hc (.inl j.castSucc) (.inl j.succ)).mpr rfl)
    exact (out ⟨j.castSucc, N.switched_parent_unique arc h⟩).elim

private theorem selected_in (s : N.Switching) (j : Rung b) :
    (N.switchedDigraph s).Adj (N.src (s (rung hc j)).val) (tip e j) :=
  ⟨_, rfl, (s (rung hc j)).property, fun _ => rfl⟩

private def chosen (b : Bool) (bits : Rung b → Bool) (j : Rung b) :=
  if bits j then upper b j else lower b j

private def cut (b : Bool) (bits : Rung b → Bool) (i : Slot b) : Finset (Rung b) :=
  Finset.univ.filter fun j => i ≤ chosen b bits j

private def cuts (b : Bool) (bits : Rung b → Bool) := insert ∅ (Finset.univ.image (cut b bits))

private def records (b : Bool) := Finset.univ.image (cuts b)

omit hc [Finite V] [Finite E] in
private theorem card_records (b : Bool) : (records b).card = if b then 3 else 2 := by
  cases b <;> decide +kernel

private noncomputable def mask (s : N.Switching) (j : Rung b) : Bool := by
  classical
  exact decide (N.src (s (rung hc j)).val = spine e (upper b j))

private theorem chosen_parent (s : N.Switching) (j : Rung b) :
    N.src (s (rung hc j)).val = spine e (chosen b (mask hc s) j) := by
  classical
  rcases (parents hc j).2 _ (N.switchedAdj_le s (selected_in hc s j)) with h | h
  · simp [mask, chosen, h]
  · have ne : spine e (lower b j) ≠ spine e (upper b j) :=
      fun eq => positions_ne b j (Sum.inl.inj (e.injective eq.symm))
    simp [mask, chosen, h, ne]

private abbrev Off (s t : N.Switching) :=
  ∀ r : N.Reticulation, (∀ j, r ≠ rung hc j) → s r = t r

private theorem outside_arc {s t : N.Switching} (off : Off hc s t) {u v : V}
    (noTip : ∀ j, v ≠ tip e j) (h : (N.switchedDigraph s).Adj u v) :
    (N.switchedDigraph t).Adj u v := by
  obtain ⟨a, ha, hv, on⟩ := h
  refine ⟨a, ha, hv, fun hr => (on hr).trans (congrArg Subtype.val (off ⟨v, hr⟩ ?_))⟩
  exact fun j he => noTip j (congrArg Subtype.val he)

private abbrev Sim (s t : N.Switching) (u v : V) :=
  (u ∉ Set.range (spine e) ∧ u = v) ∨ ∃ i l, u = spine e i ∧ v = spine e l ∧
    cut b (mask hc s) i ⊆ cut b (mask hc t) l

private theorem sim_step (tc : N.IsTreeChild) {s t : N.Switching} (off : Off hc s t)
    {u v w : V} (related : Sim hc s t u v) (h : (N.switchedDigraph s).Adj u w) :
    ∃ v', Reach N t v v' ∧ Sim hc s t w v' := by
  classical
  rcases related with ⟨out, rfl⟩ | ⟨i, l, rfl, rfl, incl⟩
  · have stable : (N.switchedDigraph t).Adj u w := by
      apply outside_arc hc off _ h
      rintro j rfl
      rcases (parents hc j).2 u (N.switchedAdj_le s h) with hu | hu
      · exact out ⟨_, hu.symm⟩
      · exact out ⟨_, hu.symm⟩
    refine ⟨w, .single stable, ?_⟩
    by_cases win : w ∈ Set.range (spine e)
    · obtain ⟨i, rfl⟩ := win
      obtain rfl := entry_at_top hc tc s out h
      exact Or.inr ⟨0, 0, rfl, rfl, by simp [cut]⟩
    · exact Or.inl ⟨win, rfl⟩
  · by_cases win : w ∈ Set.range (spine e)
    · obtain ⟨j, rfl⟩ := win
      have next : j.val = i.val + 1 := (hc _ _).mp (N.switchedAdj_le s h)
      refine ⟨spine e l, .refl, Or.inr ⟨j, l, rfl, rfl, ?_⟩⟩
      apply Finset.Subset.trans _ incl
      intro a ha
      have hij : i ≤ j := by change i.val ≤ j.val; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hij (Finset.mem_filter.mp ha).2⟩
    · by_cases tipW : ∃ j, w = tip e j
      · obtain ⟨j, rfl⟩ := tipW
        have eq := (N.switched_parent_unique h (selected_in hc s j)).trans (chosen_parent hc s j)
        have pos : i = chosen b (mask hc s) j := Sum.inl.inj (e.injective eq)
        have hl := (Finset.mem_filter.mp (incl (Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, pos.le⟩))).2
        have lastArc := selected_in hc t j
        rw [chosen_parent hc t j] at lastArc
        exact ⟨_, (forward hc tc t hl).tail lastArc, Or.inl ⟨win, rfl⟩⟩
      · have last : i = Fin.last (lastSlot b) := by
          apply Fin.ext
          by_contra neq
          change i.val ≠ lastSlot b at neq
          have lt : i.val < lastSlot b := by have hi := i.isLt; omega
          obtain ⟨a, ha⟩ := slot_has_rung b i
          have child := outgoing_two N ((hc (.inl i) (.inl (⟨i.val + 1, by omega⟩ : Slot b))).mpr
            rfl) ((hc (.inl i) (.inr a)).mpr ha) (fun he => by cases e.injective he)
            (N.switchedAdj_le s h)
          exact child.elim (fun he => win ⟨_, he.symm⟩) (fun he => tipW ⟨_, he⟩)
        have arc := outside_arc hc off (fun j he => tipW ⟨j, he⟩) h
        exact ⟨_, (forward hc tc t (last ▸ Fin.le_last l)).tail arc, Or.inl ⟨win, rfl⟩⟩

private theorem cluster_transfer (tc : N.IsTreeChild) {s t : N.Switching} (off : Off hc s t)
    {u v : V} (related : Sim hc s t u v) : N.switchedCluster s u ⊆ N.switchedCluster t v := by
  intro x hx
  have transfer {w : V} (walk : Reach N s u w) : ∃ y, Reach N t v y ∧ Sim hc s t w y := by
    induction walk with
    | refl => exact ⟨_, .refl, related⟩
    | tail _ edge ih =>
      obtain ⟨y, hy, hrel⟩ := ih
      obtain ⟨z, yz, hz⟩ := sim_step hc tc off hrel edge
      exact ⟨z, hy.trans yz, hz⟩
  obtain ⟨y, p, h | h⟩ := transfer hx
  · change Reach N t v (N.leaf x)
    rwa [h.2]
  · obtain ⟨i, _, hi, _⟩ := h
    exact (spine_not_leaf hc i x hi.symm).elim

private theorem nonempty_representative (tc : N.IsTreeChild) (s : N.Switching) (u : V) :
    ∃ w, N.switchedCluster s u = N.switchedCluster s w ∧ (w ∉ Set.range (spine e) ∨
      ∃ i, w = spine e i ∧ (cut b (mask hc s) i).Nonempty) := by
  induction u using N.wellFounded_flip_adj.induction with
  | h u ih =>
    by_cases inside : u ∈ Set.range (spine e)
    · obtain ⟨i, rfl⟩ := inside
      by_cases used : (cut b (mask hc s) i).Nonempty
      · exact ⟨_, rfl, .inr ⟨i, rfl, used⟩⟩
      obtain ⟨j, pos⟩ := slot_has_rung b i
      have hr : Adj N (spine e i) (tip e j) := (hc _ _).mpr pos
      obtain ⟨v, hv, deg⟩ := tc (spine e i) (fun ⟨x, hx⟩ => spine_not_leaf hc i x hx.symm)
      have ne : v ≠ tip e j := by
        rintro rfl
        have two := (rung hc j).property
        change Nat.card {f // N.tgt f = tip e j} = 2 at two
        omega
      have keep : (N.switchedDigraph s).Adj (spine e i) v := by
        obtain ⟨f, hs, ht⟩ := hv
        exact ⟨f, hs, ht, fun two => by omega⟩
      have unary {z : V} (hz : (N.switchedDigraph s).Adj (spine e i) z) : z = v := by
        rcases outgoing_two N hv hr ne (N.switchedAdj_le s hz) with he | rfl
        · exact he
        · have eq := (N.switched_parent_unique hz (selected_in hc s j)).trans (chosen_parent hc s j)
          have choice := Sum.inl.inj (e.injective eq)
          exact (used ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, choice.le⟩⟩).elim
      have eq : N.switchedCluster s (spine e i) = N.switchedCluster s v := by
        ext x
        refine ⟨fun hx => ?_, fun hx => hx.head keep⟩
        rcases Relation.ReflTransGen.cases_head hx with he | ⟨z, hz, path⟩
        · exact (spine_not_leaf hc i x he).elim
        · exact unary hz ▸ path
      obtain ⟨w, hw, rest⟩ := ih v hv
      exact ⟨w, eq.trans hw, rest⟩
    · exact ⟨_, rfl, .inl inside⟩

private theorem same_family (tc : N.IsTreeChild) {s t : N.Switching} (off : Off hc s t)
    (order : cuts b (mask hc s) = cuts b (mask hc t)) :
    N.displayedClusters s = N.displayedClusters t := by
  classical
  have rev : Off hc t s := fun r h => (off r h).symm
  have transfer {s₁ s₂ : N.Switching} (h₁ : Off hc s₁ s₂) (h₂ : Off hc s₂ s₁)
      (heq : cuts b (mask hc s₁) = cuts b (mask hc s₂)) :
      N.displayedClusters s₁ ⊆ N.displayedClusters s₂ := by
    rintro _ ⟨hne, u, rfl⟩
    obtain ⟨v, eq, outside | ⟨i, rfl, non⟩⟩ := nonempty_representative hc tc s₁ u
    · exact ⟨hne, v, (Set.Subset.antisymm (cluster_transfer hc tc h₂ (.inl ⟨outside, rfl⟩))
        (cluster_transfer hc tc h₁ (.inl ⟨outside, rfl⟩))).trans eq.symm⟩
    · have mem : cut b (mask hc s₁) i ∈ cuts b (mask hc s₂) := heq ▸
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      obtain ⟨j, _, same⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp mem).resolve_left
        non.ne_empty)
      refine ⟨hne, spine e j, (Set.Subset.antisymm ?_ ?_).trans eq.symm⟩
      · exact cluster_transfer hc tc h₂ (.inr ⟨j, i, rfl, rfl, same.le⟩)
      · exact cluster_transfer hc tc h₁ (.inr ⟨i, j, rfl, rfl, same.ge⟩)
  exact Set.Subset.antisymm (transfer off rev order) (transfer rev off order.symm)

end Inside

section Blocks

variable {N} {kind : NontrivialBlock N → Bool}
  {emb : (B : NontrivialBlock N) → Tag (kind B) ↪ V}
  (core : ∀ B, InducedCore N (kind B) (emb B))
  (covers : ∀ B, Set.range (fun i => vtx N (emb B i)) = B.val)

private abbrev fromBlock (z : (B : NontrivialBlock N) × Rung (kind B)) := rung (core z.1) z.2

include covers in
private theorem retic_bijection (tc : N.IsTreeChild)
    (simple : Function.Injective fun f => (N.src f, N.tgt f))
    (nt : ∀ a, ∀ p : N.toGraph.toSimpleGraph.Walk a a, p.IsCycle → p.length ≠ 3) :
    Function.Bijective (fromBlock core) := by
  have member (B : NontrivialBlock N) (i : Tag (kind B)) : vtx N (emb B i) ∈ B.val :=
    covers B ▸ Set.mem_range_self i
  constructor
  · rintro ⟨B, i⟩ ⟨C, j⟩ eq
    have tips : tip (emb B) i = tip (emb C) j := congrArg Subtype.val eq
    have hb : B = C := by
      by_contra ne
      have single := (B.property.1.inter_subsingleton_and_isCutVertex C.property.1
        (fun he => ne (Subtype.ext he))).1
      have up : Adj N (spine (emb B) (upper (kind B) i)) (tip (emb C) j) :=
        tips ▸ (core B _ _).mpr (Or.inl rfl)
      have common : vtx N (spine (emb B) (upper (kind B) i)) ∈ C.val := by
        rcases (parents (core C) j).2 _ up with he | he
        · exact he ▸ member C (.inl _)
        · exact he ▸ member C (.inl _)
      have same := single (show vtx N (tip (emb B) i) ∈ B.val ∩ C.val from
        ⟨member B (.inr i), tips ▸ member C (.inr j)⟩) ⟨member B (.inl _), common⟩
      cases (emb B).injective (congrArg Subtype.val same)
    subst C
    exact Sigma.ext rfl (heq_of_eq (Sum.inr.inj ((emb B).injective tips)))
  · intro r
    obtain ⟨S, hS, card, hr⟩ := reticulation_in_block N simple nt r
    obtain ⟨i, hi⟩ := (show vtx N r.val ∈ Set.range (fun i => vtx N (emb ⟨S, hS, card⟩ i)) from
      (covers ⟨S, hS, card⟩) ▸ hr)
    rcases i with i | j
    · have he : spine (emb ⟨S, hS, card⟩) i = r.val := congrArg Subtype.val hi
      exact (spine_tree (core ⟨S, hS, card⟩) tc i (he ▸ r.property)).elim
    · exact ⟨⟨⟨S, hS, card⟩, j⟩, Subtype.ext (congrArg (fun v : N.toGraph.vertexSet => v.val) hi)⟩

private noncomputable def code (s : N.Switching) (B : NontrivialBlock N) : records (kind B) :=
  ⟨cuts _ (mask (core B) s), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

private theorem codes_determine (tc : N.IsTreeChild) (bij : Function.Bijective (fromBlock core))
    {s t : N.Switching} (heq : code core s = code core t) : N.displayedClusters s =
      N.displayedClusters t := by
  classical
  set eqv := Equiv.ofBijective (fromBlock core) bij with he
  set home := fun r : N.Reticulation => (eqv.symm r).1 with hh
  have atHome (B : NontrivialBlock N) (j : Rung (kind B)) : home (rung (core B) j) = B := by
    exact congrArg Sigma.fst (eqv.symm_apply_apply ⟨B, j⟩)
  have homeRung {r : N.Reticulation} {B : NontrivialBlock N} (hb : home r = B) :
      ∃ j, r = rung (core B) j := by
    obtain ⟨⟨D, j⟩, rfl⟩ := bij.surjective r
    obtain rfl : D = B := (atHome D j).symm.trans hb
    exact ⟨j, rfl⟩
  set mix := fun (A : Finset (NontrivialBlock N)) (r : N.Reticulation) =>
    if home r ∈ A then t r else s r with hm
  have replace (A : Finset (NontrivialBlock N)) : N.displayedClusters s =
      N.displayedClusters (mix A) := by
    induction A using Finset.induction_on with
    | empty => simp [hm]
    | @insert B A hB ih =>
      apply ih.trans (same_family (core B) tc ?_ ?_)
      · intro r out
        have nr : home r ≠ B := fun h => (homeRung h).elim fun j heq => out j heq
        simp [hm, nr]
      · have first : mask (core B) (mix A) = mask (core B) s := by
          funext j
          simp [mask, hm, atHome, hB]
        have second : mask (core B) (mix (insert B A)) = mask (core B) t := by
          funext j
          simp [mask, hm, atHome]
        rw [first, second]
        exact congrArg Subtype.val (congrFun heq B)
  have allBlocks : Fintype (NontrivialBlock N) := Fintype.ofFinite _
  simpa only [hm, Finset.mem_univ, ↓reduceIte] using replace Finset.univ

private theorem code_bound (tc : N.IsTreeChild) (bij : Function.Bijective (fromBlock core)) :
    (Set.range N.displayedClusters).ncard ≤
      Nat.card ((B : NontrivialBlock N) → records (kind B)) := by
  classical
  set pick := fun T : Set.range N.displayedClusters => T.property.choose with hp
  have inj : Function.Injective (fun T => code core (pick T)) := by
    intro T U h
    apply Subtype.ext
    exact T.property.choose_spec.symm.trans ((codes_determine core tc bij h).trans
      U.property.choose_spec)
  exact (Nat.card_coe_set_eq _ ▸ Nat.card_le_card_of_injective _ inj)

end Blocks

private theorem price {D : Type*} [Fintype D] (kind : D → Bool)
    (unique : ∀ i j, kind i = true → kind j = true → i = j) :
    (∏ i, (if kind i then 3 else 2 : ℕ)) = displayBound (∑ i, (if kind i then 3 else 2)) := by
  classical
  suffices allS : ∀ S : Finset D, (∏ i ∈ S, (if kind i then 3 else 2 : ℕ)) =
      displayBound (∑ i ∈ S, (if kind i then 3 else 2)) from allS Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty]; rfl
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
    by_cases sn : S.Nonempty
    · obtain ⟨w, hw⟩ := sn
      have pos : 2 ≤ ∑ v ∈ S, (if kind v then 3 else 2 : ℕ) := by
        have lower := Finset.single_le_sum (f := fun v => (if kind v then 3 else 2 : ℕ))
          (fun _ _ => Nat.zero_le _) hw
        split at lower <;> omega
      cases hh : kind i with
      | false =>
        exact ((displayBound_add_eq_mul_iff (a := 2) (b := _) (by decide) (by omega)).mpr
          ⟨by decide, pos, Or.inl rfl⟩).symm
      | true =>
        have rest (j : D) (hj : j ∈ S) : kind j = false := by
          cases h : kind j with
          | false => rfl
          | true => exact (hi (unique j i h hh ▸ hj)).elim
        have even : (∑ v ∈ S, (if kind v then 3 else 2 : ℕ)) % 2 = 0 := by
          have eq := Finset.sum_congr (s₁ := S) rfl
            (show ∀ j ∈ S, (if kind j then 3 else 2 : ℕ) = 2 from fun j hj => by simp [rest j hj])
          rw [eq, Finset.sum_const, smul_eq_mul, Nat.mul_mod_left]
        exact ((displayBound_add_eq_mul_iff (a := 3) (b := _) (by decide) (by omega)).mpr
          ⟨by decide, pos, Or.inr even⟩).symm
    · rw [Finset.not_nonempty_iff_eq_empty.mp sn, Finset.sum_empty, Nat.add_zero]
      cases kind i <;> rfl

/-- **An octopus attains the bound.** For every finite simple triangle-free binary tree-child
network of octopus shape, $|T|=b(k)$. Each ladder contributes only its possible orders of
reticulation attachments along the spine. These orders give two records on a two-rung core
and three on a three-rung core, irrespective of the trees or networks attached to the core.

Source: [ATLAS, *Sharp lower bound on the number of trees displayed by a tree-child network*
(Theorem, sufficiency of the octopus condition)][atlasTreeChildDisplayCounts], crediting
[Semple and Wicke, *A sharp lower bound for the number of phylogenetic trees displayed by a
tree-child network* (Theorem 1.1) (not read; unverified)][sempleWicke2026display]. -/
public theorem displayCount_eq_of_octopus (tc : N.IsTreeChild)
    (simple : Function.Injective fun f => (N.src f, N.tgt f))
    (nt : ∀ a, ∀ p : N.toGraph.toSimpleGraph.Walk a a, p.IsCycle → p.length ≠ 3)
    (oct : IsOctopus N) :
    (Set.range N.displayedClusters).ncard = displayBound (Nat.card N.Reticulation) := by
  classical
  obtain ⟨kind, shape, unique⟩ : ∃ kind : NontrivialBlock N → Bool,
      (∀ B, IsLadderCore N B.val (kind B)) ∧ (∀ B D, kind B = true → kind D = true → B = D) := by
    unfold IsOctopus at oct
    split at oct
    · exact ⟨fun _ => false, oct, by simp⟩
    · obtain ⟨B, three, two⟩ := oct
      refine ⟨fun D => decide (D = B), ?_, ?_⟩
      · intro D
        by_cases h : D = B
        · subst D; simpa using three
        · simpa [h] using two D h
      · intro C D hC hD
        exact (of_decide_eq_true hC).trans (of_decide_eq_true hD).symm
  choose emb range core using fun B => core_data N (shape B)
  have bij := retic_bijection core range tc simple nt
  have fin : Fintype (NontrivialBlock N) := Fintype.ofFinite _
  have count := Nat.card_congr (Equiv.ofBijective _ bij)
  rw [Nat.card_sigma] at count
  refine le_antisymm ((code_bound core tc bij).trans_eq ?_)
    (displayedTree_lower_bound N simple tc nt)
  rw [Nat.card_pi, ← count]
  simpa only [Rung, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_fin,
    card_records] using
    price kind unique

private theorem induced_of_arcs (tc : N.IsTreeChild) {b : Bool} (e : Tag b ↪ V)
    (next : ∀ i : Fin (lastSlot b), Adj N (spine e i.castSucc) (spine e i.succ))
    (ends : ∀ j, Adj N (spine e (upper b j)) (tip e j) ∧ Adj N (spine e (lower b j)) (tip e j)) :
    InducedCore N b e := by
  have fam (j : Rung b) := incoming_two N (ends j).1 (ends j).2
    (fun h => positions_ne b j (Sum.inl.inj (e.injective h)))
  have full (j : Slot b) : Relation.ReflTransGen (Adj N) (spine e 0) (spine e j) := by
    induction j using Fin.induction with
    | zero => exact .refl
    | succ j ih => exact ih.tail (next j)
  have reach (i j : Slot b) (h : i ≤ j) :
      Relation.ReflTransGen (Adj N) (spine e i) (spine e j) := by
    induction j using Fin.induction with
    | zero => exact (Fin.le_zero_iff.mp h) ▸ Relation.ReflTransGen.refl
    | succ j ih =>
      by_cases eq : i = j.succ
      · exact eq ▸ Relation.ReflTransGen.refl
      · have lt := lt_of_le_of_ne h eq
        have le : i ≤ j.castSucc := by change i.val < j.val + 1 at lt; change i.val ≤ j.val; omega
        exact (ih le).tail (next j)
  have rungAdj {i : Slot b} {j : Rung b} (h : RungAt b i j) : Adj N (spine e i) (tip e j) :=
    h.elim (fun he => he ▸ (ends j).1) (fun he => he ▸ (ends j).2)
  rintro (i | r) (j | t)
  · change _ ↔ j.val = i.val + 1
    constructor
    · intro arc
      by_cases le : i.val < lastSlot b
      · obtain ⟨a, ha⟩ := slot_has_rung b i
        have step := next (⟨i.val, le⟩ : Fin (lastSlot b))
        rcases outgoing_two N step (rungAdj ha) (fun h => by cases e.injective h) arc with h | h
        · exact congrArg Fin.val (Sum.inl.inj (e.injective h))
        · cases e.injective h
      · have ji : j ≤ i := by have bound := j.isLt; change j.val ≤ i.val; omega
        exact (N.acyclic _ (Relation.TransGen.tail' (reach j i ji) arc)).elim
    · intro eq
      have h : i.val < lastSlot b := by have bound := j.isLt; omega
      have index : j = (⟨i.val,h⟩ : Fin (lastSlot b)).succ := Fin.ext eq
      exact index ▸ next ⟨i.val,h⟩
  · exact ⟨fun arc => ((fam t).2 _ arc).imp (fun h => Sum.inl.inj (e.injective h))
      (fun h => Sum.inl.inj (e.injective h)), rungAdj⟩
  · refine ⟨fun arc => ?_, False.elim⟩
    cases j using Fin.cases with
    | zero => exact N.acyclic _ ((Relation.TransGen.tail' (full _) (ends r).1).tail arc)
    | succ j =>
      obtain ⟨t, ht⟩ := slot_has_rung b j.succ
      have jt := rungAdj ht
      obtain ⟨g, hs, gt⟩ := jt
      obtain ⟨u, ⟨f, fs, ft⟩, deg⟩ := tc _ (fun ⟨x, hx⟩ => N.src_ne_leaf x g (hs.trans hx.symm))
      have two := (incoming_two N arc (next j) (fun h => by cases e.injective h)).1
      have nr : spine e j.succ ≠ N.root := fun he => by simp [InDeg, he, N.indeg_root] at two
      have card : Nat.card {f // N.src f = spine e j.succ} = 1 := by
        change Nat.card {f // N.tgt f = spine e j.succ} = 2 at two
        rcases N.degree_cases _ nr with h | h | h <;> omega
      obtain ⟨sub, _⟩ := Nat.card_eq_one_iff_unique.mp card
      have same := congrArg (fun a : {i // N.src i = spine e j.succ} => N.tgt a.val)
        (sub.elim ⟨f,fs⟩ ⟨g,hs⟩)
      have eq : u = tip e t := ft.symm.trans (same.trans gt)
      rw [eq] at deg
      exact (by have cardT := (fam t).1; change InDeg N (tip e t) = 1 at deg; omega)
  · refine ⟨fun arc => ?_, False.elim⟩
    rcases (fam t).2 _ arc with h | h <;> cases e.injective h

/-- **Two-rung core from its arcs.** Inject six distinct vertices as four successive spine
vertices and two rung vertices. If the spine edges and both pairs of incoming edges at
positions $(1,3),(0,2)$ exist in a binary tree-child network, there are no additional induced
edges on their image. Hence that image is exactly the two-rung core.

Source: derived here for [ATLAS, *Sharp lower bound on the number of trees displayed by a
tree-child network* (Theorem, ladder cores)][atlasTreeChildDisplayCounts]. -/
public theorem two_core_of_arcs (tc : N.IsTreeChild) (e : (Fin 4 ⊕ Fin 2) ↪ V)
    (sp : ∀ i : Fin 3, N.toDigraph.Adj (e (.inl i.castSucc)) (e (.inl i.succ)))
    (rs : ∀ j : Fin 2, N.toDigraph.Adj (e (.inl (![1,0] j))) (e (.inr j)) ∧
      N.toDigraph.Adj (e (.inl (![3,2] j))) (e (.inr j))) :
    IsLadderCore N (Set.range fun i => (⟨e i, trivial⟩ : N.toGraph.vertexSet)) false := by
  refine ⟨e, rfl, ?_⟩
  have arcs := induced_of_arcs N (b := false) tc e sp rs
  rintro (a | a) (b | b) <;> exact arcs _ _

/-- **Three-rung core from its arcs.** Inject six successive spine vertices and three rung
vertices. In a binary tree-child network the spine edges and the three pairs of incoming edges
at $(3,5),(1,4),(0,2)$ guarantee that the image is the induced three-rung core.

Source: derived here for [ATLAS, *Sharp lower bound on the number of trees displayed by a
tree-child network* (Theorem, ladder cores)][atlasTreeChildDisplayCounts]. -/
public theorem three_core_of_arcs (tc : N.IsTreeChild) (e : (Fin 6 ⊕ Fin 3) ↪ V)
    (sp : ∀ i : Fin 5, N.toDigraph.Adj (e (.inl i.castSucc)) (e (.inl i.succ)))
    (rs : ∀ j : Fin 3, N.toDigraph.Adj (e (.inl (![3,1,0] j))) (e (.inr j)) ∧
      N.toDigraph.Adj (e (.inl (![5,4,2] j))) (e (.inr j))) :
    IsLadderCore N (Set.range fun i => (⟨e i, trivial⟩ : N.toGraph.vertexSet)) true := by
  refine ⟨e, rfl, ?_⟩
  have arcs := induced_of_arcs N (b := true) tc e sp rs
  rintro (a | a) (b | b) <;> exact arcs _ _

private def modelDir (b : Bool) : Tag b → Tag b → Bool
  | .inl i, .inl j => decide (j.val = i.val + 1)
  | .inl i, .inr j => decide (i = upper b j ∨ i = lower b j)
  | .inr _, _ => false

private theorem modelDir_iff {b : Bool} {i j : Tag b} : modelDir b i j = true ↔ shapeArc b i j := by
  cases i <;> cases j <;> simp [modelDir, shapeArc, RungAt]

private def anchor (b : Bool) (d : Option (Tag b)) : Tag b :=
  if d = some (.inl 0) then .inl ⟨1, by cases b <;> decide⟩ else .inl 0

private def ball (b : Bool) (d : Option (Tag b)) : ℕ → Finset (Tag b)
  | 0 => {anchor b d}
  | n + 1 => (ball b d n) ∪ (Finset.univ.filter fun v => some v ≠ d ∧
      ∃ u ∈ ball b d n, (modelDir b u v || modelDir b v u) = true)

private theorem model_connected (b : Bool) : ∀ d : Option (Tag b), some (anchor b d) ≠ d ∧
    ∀ i : Tag b, some i ≠ d → i ∈ ball b d 8 := by
  cases b <;> decide +kernel

private theorem undir {u v : V} (arc : Adj N u v) :
    N.toGraph.toSimpleGraph.Adj (vtx N u) (vtx N v) := by
  obtain ⟨f, hs, ht⟩ := arc
  exact ⟨fun he => N.isAcyclic u (.single ⟨f, hs, ht.trans (congrArg Subtype.val he).symm⟩),
    f, Or.inl ⟨hs, ht⟩⟩

private theorem direction {u v : N.toGraph.vertexSet} (h : N.toGraph.toSimpleGraph.Adj u v) :
    Adj N u.val v.val ∨ Adj N v.val u.val := by
  rcases h.2 with ⟨f, ⟨hu,hv⟩ | ⟨hv,hu⟩⟩
  · exact Or.inl ⟨f, hu, hv⟩
  · exact Or.inr ⟨f, hv, hu⟩

private theorem encloses_core {B : Set N.toGraph.vertexSet} {b : Bool} (h : IsLadderCore N B b) :
    ∃ C : NontrivialBlock N, B ⊆ C.val := by
  classical
  obtain ⟨e, range, hc⟩ := core_data N h
  have inj : Function.Injective (fun i => vtx N (e i)) := fun _ _ eq =>
    e.injective (congrArg Subtype.val eq)
  have mem (i : Tag b) : vtx N (e i) ∈ B := range ▸ Set.mem_range_self i
  have ok : B.Nonempty ∧ ∀ D : Set N.toGraph.vertexSet, D.Subsingleton →
      (N.toGraph.toSimpleGraph.induce (B \ D)).Preconnected := by
    refine ⟨⟨_, mem (.inl 0)⟩, ?_⟩
    intro D hd
    obtain ⟨d, forbidden⟩ : ∃ d : Option (Tag b), ∀ i, vtx N (e i) ∈ D ↔ some i = d := by
      by_cases meet : ∃ i, vtx N (e i) ∈ D
      · obtain ⟨i, hi⟩ := meet
        exact ⟨some i, fun j => ⟨fun hj => congrArg some (inj (hd hj hi)), fun he =>
          Option.some.inj he ▸ hi⟩⟩
      · exact ⟨none, fun i => ⟨fun hi => (meet ⟨i, hi⟩).elim, fun no => by cases no⟩⟩
    have start : vtx N (e (anchor b d)) ∈ B \ D :=
      ⟨mem _, fun hD => (model_connected b d).1 ((forbidden _).mp hD)⟩
    have visit (n : ℕ) : ∀ i ∈ ball b d n, ∃ hi : vtx N (e i) ∈ B \ D,
        (N.toGraph.toSimpleGraph.induce (B \ D)).Reachable ⟨_, start⟩ ⟨_, hi⟩ := by
      induction n with
      | zero =>
        intro i hi
        obtain rfl := Finset.mem_singleton.mp hi
        exact ⟨start, .rfl⟩
      | succ n ih =>
        intro i hi
        rcases Finset.mem_union.mp hi with prev | new
        · exact ih _ prev
        · obtain ⟨avoid, u, hu, arc⟩ := (Finset.mem_filter.mp new).2
          obtain ⟨up, path⟩ := ih u hu
          have im : vtx N (e i) ∈ B \ D := ⟨mem _, fun hD => avoid ((forbidden _).mp hD)⟩
          refine ⟨im, path.trans (SimpleGraph.Adj.reachable ?_)⟩
          change N.toGraph.toSimpleGraph.Adj (vtx N (e u)) (vtx N (e i))
          rcases Bool.or_eq_true_iff.mp arc with h₁ | h₂
          · exact undir N ((hc u i).mpr (modelDir_iff.mp h₁))
          · exact (undir N ((hc i u).mpr (modelDir_iff.mp h₂))).symm
    have connect (x : ↥(B \ D)) :
        (N.toGraph.toSimpleGraph.induce (B \ D)).Reachable ⟨_,start⟩ x := by
      obtain ⟨i, hi⟩ := (show x.val ∈ Set.range (fun j => vtx N (e j)) from range ▸ x.property.1)
      have avoid : some i ≠ d := fun he => x.property.2 (hi ▸ (forbidden i).mpr he)
      obtain ⟨_, path⟩ := visit 8 i ((model_connected b d).2 _ avoid)
      exact (Subtype.ext hi : (⟨_, _⟩ : ↥(B \ D)) = x) ▸ path
    exact fun x y => (connect x).symm.trans (connect y)
  obtain ⟨C, sub, hc'⟩ := Finite.exists_le_maximal (p := fun T : Set N.toGraph.vertexSet =>
    T.Nonempty ∧ ∀ D : Set N.toGraph.vertexSet, D.Subsingleton →
      (N.toGraph.toSimpleGraph.induce (T \ D)).Preconnected) ok
  have sz : 3 ≤ B.ncard := by
    rw [← range, Set.ncard_range_of_injective inj]
    cases b <;> simp [Tag, Slot, Rung, lastSlot]
  exact ⟨⟨C, hc', sz.trans (Set.ncard_le_ncard sub)⟩, sub⟩

private theorem crossing {W : Type*} {G : SimpleGraph W} {S : Set W} (P : W → Prop)
    {x y : S} (walk : (G.induce S).Walk x y) (px : P x.val) (ny : ¬ P y.val) :
    ∃ u ∈ S, ∃ v ∈ S, P u ∧ ¬ P v ∧ G.Adj u v := by
  induction walk with
  | nil => exact (ny px).elim
  | @cons a b c h _ ih =>
    by_cases hb : P b.val
    · exact ih hb ny
    · exact ⟨_, a.property, _, b.property, px, hb, h⟩

private theorem no_single_cross {W : Type*} {G : SimpleGraph W} [Finite W] {B : Set W}
    (block : G.IsBlockSet B) (large : 3 ≤ B.ncard) (P : W → Prop) {a b : W}
    (ma : a ∈ B) (mb : b ∈ B) (pa : P a) (nb : ¬ P b)
    (limit : ∀ u ∈ B, ∀ v ∈ B, P u → ¬ P v → G.Adj u v → u = a ∧ v = b) : False := by
  classical
  have excl (d x y : W) (hx : x ∈ B) (hy : y ∈ B) (dx : x ≠ d) (dy : y ≠ d)
      (px : P x) (py : ¬ P y) : d ≠ a ∧ d ≠ b := by
    obtain ⟨walk⟩ := block.1.2 {d} Set.subsingleton_singleton ⟨x, hx, dx⟩ ⟨y, hy, dy⟩
    obtain ⟨u, hu, v, hv, h₁, h₂, edge⟩ := crossing P walk px py
    obtain ⟨rfl, rfl⟩ := limit u hu.1 v hv.1 h₁ h₂ edge
    exact ⟨Ne.symm hu.2, Ne.symm hv.2⟩
  have ne : a ≠ b := fun h => nb (h ▸ pa)
  have sub : B ⊆ {a,b} := by
    intro x hx
    by_cases yes : P x
    · by_cases eq : x = a
      · exact Or.inl eq
      · exact ((excl a x b hx mb eq ne.symm yes nb).1 rfl).elim
    · by_cases eq : x = b
      · exact Or.inr eq
      · exact ((excl b a x ma hx ne eq pa yes).2 rfl).elim
  have hi := Set.ncard_le_ncard sub
  rw [Set.ncard_pair ne] at hi
  omega

private theorem confined (head : V → V) (reach : ∀ u, Relation.ReflTransGen (Adj N) (head u) u)
    (entry : ∀ u v, Adj N u v → head u ≠ head v → v = head v)
    (one : ∀ v, InDeg N (head v) ≠ 2) (B : NontrivialBlock N) :
    ∃ h, ∀ w ∈ B.val, head w.val = h := by
  classical
  have vfin : Fintype V := Fintype.ofFinite _
  obtain ⟨top, ord⟩ := N.isAcyclic.exists_isTopologicalOrder
  have monot {x y : V} (h : Relation.ReflTransGen (Adj N) x y) : top x ≤ top y := by
    induction h with
    | refl => rfl
    | tail _ arc ih => exact ih.trans (ord arc).le
  have crosslt {u v : V} (arc : Adj N u v) (diff : head u ≠ head v) :
      top (head u) < top (head v) := entry u v arc diff ▸ (monot (reach u)).trans_lt (ord arc)
  obtain ⟨m, hm, maximal⟩ := Finset.exists_max_image B.val.toFinite.toFinset
    (fun w => top (head w.val)) (by
      obtain ⟨u, hu⟩ := B.property.1.1.1
      exact ⟨u, B.val.toFinite.mem_toFinset.mpr hu⟩)
  have bound (w : N.toGraph.vertexSet) (hw : w ∈ B.val) := maximal w (by simpa using hw)
  refine ⟨head m.val, fun w hw => ?_⟩
  by_contra ne
  set P := fun x : N.toGraph.vertexSet => head x.val = head m.val with hP
  have directed {u v : N.toGraph.vertexSet} (hu : u ∈ B.val) (hv : v ∈ B.val) (pu : P u)
      (nv : ¬ P v) (arc : N.toGraph.toSimpleGraph.Adj u v) : Adj N v.val u.val := by
    rcases direction N arc with h | h
    · have lt := crosslt h (fun he => nv (he.symm.trans pu))
      exact ((bound v hv).not_gt (pu ▸ lt)).elim
    · exact h
  have mm : m ∈ B.val := by simpa using hm
  obtain ⟨walk⟩ := B.property.1.1.2 ∅ (by simp) (⟨m, mm, by simp⟩ : ↥(B.val \ ∅))
    (⟨w, hw, by simp⟩ : ↥(B.val \ ∅))
  obtain ⟨a, ha, b, hb, pa, nb, ab⟩ := crossing P walk rfl ne
  have inArc {u v : N.toGraph.vertexSet} (hu : u ∈ B.val) (hv : v ∈ B.val) (pu : P u)
      (nv : ¬ P v) (arc : N.toGraph.toSimpleGraph.Adj u v) : u.val = head m.val :=
    (entry _ _ (directed hu hv pu nv arc) (fun he => nv (he.trans pu))).trans pu
  have aeq := inArc ha.1 hb.1 pa nb ab
  obtain ⟨s⟩ := (Nat.card_pos_iff.mp (N.card_switching ▸ Nat.two_pow_pos _)).1
  have fixed {u : V} (h : Adj N u (head m.val)) : (N.switchedDigraph s).Adj u (head m.val) := by
    obtain ⟨f, hf, ht⟩ := h
    exact ⟨f, hf, ht, fun hr => (one _ hr).elim⟩
  apply no_single_cross B.property.1 B.property.2 P ha.1 hb.1 pa nb
  intro u hu v hv pu nv arc
  have ueq := inArc hu hv pu nv arc
  exact ⟨Subtype.ext (ueq.trans aeq.symm), Subtype.ext (N.switched_parent_unique
    (fixed (ueq ▸ directed hu hv pu nv arc)) (fixed (aeq ▸ directed ha.1 hb.1 pa nb ab)))⟩

private theorem piece_properties {S : Set N.toGraph.vertexSet} {b : Bool} (tc : N.IsTreeChild)
    (core : IsLadderCore N S b) : ∃ head : V, vtx N head ∈ S ∧ InDeg N head ≠ 2 ∧
      (∀ v : V, vtx N v ∈ S → Relation.ReflTransGen (Adj N) head v) ∧
      ∀ x y : V, vtx N x ∉ S → vtx N y ∈ S → Adj N x y → y = head := by
  obtain ⟨e, cover, hc⟩ := core_data N core
  obtain ⟨s⟩ := (Nat.card_pos_iff.mp (N.card_switching ▸ Nat.two_pow_pos _)).1
  have mem (i : Tag b) : vtx N (e i) ∈ S := cover ▸ Set.mem_range_self i
  have locate {v : V} (hv : vtx N v ∈ S) : ∃ i, e i = v := by
    obtain ⟨i, eq⟩ := (show vtx N v ∈ Set.range (fun j => vtx N (e j)) from cover ▸ hv)
    exact ⟨i, congrArg Subtype.val eq⟩
  refine ⟨spine e 0, mem (.inl 0), spine_tree hc tc 0, ?_, ?_⟩
  · intro v hv
    obtain ⟨i, rfl⟩ := locate hv
    have reach (i : Slot b) : Relation.ReflTransGen (Adj N) (spine e 0) (spine e i) :=
      (forward hc tc s (Fin.zero_le i)).mono (fun _ _ h => N.switchedAdj_le s h) _ _
    rcases i with i | j
    · exact reach i
    · exact (reach (upper b j)).tail ((hc _ _).mpr (.inl rfl))
  · intro x y out into arc
    obtain ⟨i, rfl⟩ := locate into
    rcases i with i | j
    · have ne : x ∉ Set.range (spine e) := fun ⟨w, he⟩ => out (he ▸ mem (.inl w))
      have eq := entry_at_top hc tc s ne (into_spine hc tc s arc)
      exact congrArg (spine e) eq
    · rcases (parents hc j).2 x arc with he | he <;> exact (out (he ▸ mem (.inl _))).elim

/-- **Disjoint ladder cores exhaust the nontrivial blocks.** Suppose a family of vertex-disjoint
induced two- or three-rung cores covers all reticulations in a finite rooted binary tree-child
network. Then its members, and no other vertex sets, are the maximal biconnected blocks with
at least three vertices. This does not assume the cores are already maximal.
In symbols, $\mathcal B=\{S_i:i\in I\}$ for the given family of cores $(S_i)_{i\in I}$.

Source: derived here for [ATLAS, *Sharp lower bound on the number of trees displayed by a
tree-child network* (Theorem, equality classification)][atlasTreeChildDisplayCounts]. -/
public theorem blocks_of_core_cover {K : Type*} (tc : N.IsTreeChild)
    (S : K → Set N.toGraph.vertexSet) (kind : K → Bool) (shape : ∀ i, IsLadderCore N (S i) (kind i))
    (dis : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (cover : ∀ r : N.Reticulation, ∃ i, (⟨r.val, trivial⟩ : N.toGraph.vertexSet) ∈ S i) :
    (∀ B : NontrivialBlock N, ∃ i, B.val = S i) ∧
    ∀ i, ∃ B : NontrivialBlock N, B.val = S i := by
  classical
  choose h hm deg path ent using fun i => piece_properties N tc (shape i)
  set head := fun v : V => if H : ∃ i, vtx N v ∈ S i then h H.choose else v with hhead
  have uniq {i j : K} {u : N.toGraph.vertexSet} (hi : u ∈ S i) (hj : u ∈ S j) : i = j :=
    not_ne_iff.mp (fun ne => Set.disjoint_left.mp (dis _ _ ne) hi hj)
  have known {i : K} {v : V} (mem : vtx N v ∈ S i) : head v = h i := by
    have H : ∃ j, vtx N v ∈ S j := ⟨i, mem⟩
    exact (show head v = h H.choose by simp [hhead, H]).trans (congrArg h (uniq H.choose_spec mem))
  have outside {v : V} (no : ¬ ∃ j, vtx N v ∈ S j) : head v = v := by simp [hhead, no]
  have reach (v : V) : Relation.ReflTransGen (Adj N) (head v) v := by
    by_cases H : ∃ j, vtx N v ∈ S j
    · obtain ⟨j,hj⟩ := H; exact known hj ▸ path j v hj
    · rw [outside H]
  have entry (u v : V) (arc : Adj N u v) (ne : head u ≠ head v) : v = head v := by
    by_cases H : ∃ j, vtx N v ∈ S j
    · obtain ⟨j,hj⟩ := H
      exact (ent j u v (fun hu => ne ((known hu).trans (known hj).symm)) hj arc).trans
        (known hj).symm
    · exact (outside H).symm
  have one (v : V) : InDeg N (head v) ≠ 2 := by
    by_cases H : ∃ j, vtx N v ∈ S j
    · obtain ⟨j,hj⟩ := H; exact known hj ▸ deg j
    · rw [outside H]
      exact fun hr => H (cover ⟨v, hr⟩)
  have allB (B : NontrivialBlock N) : ∃ i, B.val = S i := by
    obtain ⟨r, bound⟩ := confined N head reach entry one B
    have has : ∃ i, vtx N r ∈ S i := by
      by_contra no
      have tiny : B.val ⊆ {vtx N r} := by
        intro x hx
        by_cases h₁ : ∃ i, x ∈ S i
        · obtain ⟨j,hj⟩ := h₁
          have eq := (known (v := x.val) hj).symm.trans (bound x hx)
          exact (no ⟨j, eq ▸ hm j⟩).elim
        · exact Subtype.ext ((outside (v := x.val) h₁).symm.trans (bound x hx))
      have sz := Set.ncard_le_ncard tiny
      rw [Set.ncard_singleton] at sz
      have lb := B.property.2
      omega
    obtain ⟨j, hr⟩ := has
    have sub : B.val ⊆ S j := by
      intro x hx
      by_cases h₁ : ∃ i, x ∈ S i
      · obtain ⟨i, hi⟩ := h₁
        have eq := (known (v := x.val) hi).symm.trans (bound x hx)
        exact uniq (eq ▸ hm i) hr ▸ hi
      · have eq := (outside (v := x.val) h₁).symm.trans (bound x hx)
        exact (Subtype.ext eq : x = vtx N r) ▸ hr
    obtain ⟨C, hC⟩ := encloses_core N (shape j)
    have eq : B.val = C.val := B.property.1.eq_of_subset C.property.1.1 (sub.trans hC)
    exact ⟨j, Set.Subset.antisymm sub (eq ▸ hC)⟩
  refine ⟨allB, fun i => ?_⟩
  obtain ⟨B, sub⟩ := encloses_core N (shape i)
  obtain ⟨j, eq⟩ := allB B
  exact ⟨B, (uniq (hm i) (eq ▸ sub (hm i))) ▸ eq⟩

/-- **One reticulation is not an octopus.** For $k=1$ the odd block condition would require
three distinct reticulations in a single block, so $k=1\Rightarrow\neg\mathrm{Octopus}(N)$.
Attaining the numerical bound in this base case does not imply the octopus condition.

Source: derived here from [ATLAS, *Sharp lower bound on the number of trees displayed by a
tree-child network* (Theorem, octopus condition for at least two reticulations)]
[atlasTreeChildDisplayCounts]. -/
public theorem not_octopus_of_one (hk : Nat.card N.Reticulation = 1) : ¬ IsOctopus N := by
  intro oct
  unfold IsOctopus at oct
  rw [hk] at oct
  obtain ⟨B, hB, _⟩ := oct
  obtain ⟨e, _, hc⟩ := core_data N hB
  have inj : Function.Injective (fun j : Rung true => rung hc j) := fun _ _ h =>
    Sum.inr.inj (e.injective (congrArg Subtype.val h))
  have lower := Nat.card_le_card_of_injective _ inj
  rw [hk] at lower
  change Nat.card (Fin 3) ≤ 1 at lower
  simp at lower

end Domains.Biology.Phylogenetics.OctopusCores
