/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Original formalization by vonbers (@vonbo); ported with attribution.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import MathlibExt.Combinatorics.Graph.Fans
public import MathlibExt.Combinatorics.Graph.MengerVertex
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card

@[expose] public section

section
namespace MathlibExt.Combinatorics.SimpleGraph.SeparatorAPI

open _root_.SimpleGraph
open MathlibExt.Combinatorics.Graph.Fans

/-!
# A–B separators in simple graphs

Reusable interface for vertex sets separating two terminal sets `A` and `B`.

## Endpoint convention

The walk-hitting core `SeparatesAB G A B X` only asks that `X` meet the support
of **every** `A–B` walk (endpoints included), with **no** endpoint restrictions.
Endpoint avoidance is a separate hypothesis: `IsSeparatorAB G A B X` adds
**disjointness of `X` from `A ∪ B`**.  Because of the disjointness requirement,
a hit can never be an endpoint outside degenerate cases, so this is effectively
internal hitting; as a consequence, separators can only exist when `A` and `B`
are disjoint (`IsSeparatorAB.disjointAB`) with no edges between them
(`IsSeparatorAB.not_adj_of_mem`). The core API (`SeparatesAB.mono_left`,
`SeparatesAB.mono_right`, `SeparatesAB.mono_sep`, `SeparatesAB.symm`,
`SeparatesAB.hit_path`) needs no disjointness; the `IsSeparatorAB` wrappers
are derived from it via `IsSeparatorAB.toSeparatesAB`.

Singleton terminal sets recover MathlibExt's `s-t` vertex cuts
(`isSeparatorAB_singleton_iff_isSTVertexCut`), via the walk-hitting
characterization `MengerVertexWanted.isSTVertexCut_iff_walkSeparator`; a left
singleton recovers the fan separator predicate
(`isSeparatorAB_singleton_left_iff_separatesVertexFromSet`).

We do **not** prove the full A–B max-min duality here (Menger's classical A–B
duality theorem, not yet formalized in this file); we only prove the cheap
counting direction: `k` pairwise-disjoint `A–B` walks force every separator to
have cardinality at least `k`.
-/

/-- `X` meets every `A–B` walk. This is the walk-hitting core shared by the
separator predicates in this file; it imposes no endpoint restrictions. -/
def SeparatesAB {V : Type*} (G : SimpleGraph V) (A B : Set V) (X : Finset V) : Prop :=
  ∀ a b : V, a ∈ A → b ∈ B → ∀ p : G.Walk a b, ∃ v ∈ p.support, v ∈ X

/-- `X` separates `A` from `B`: `X` is disjoint from `A ∪ B` (endpoint
avoidance) and meets every `A–B` walk (the `SeparatesAB` core). -/
def IsSeparatorAB {V : Type*} (G : SimpleGraph V) (A B : Set V) (X : Finset V) : Prop :=
  Disjoint (↑X : Set V) (A ∪ B) ∧ SeparatesAB G A B X

/-- Named projection to the walk-hitting core. -/
theorem IsSeparatorAB.toSeparatesAB {V : Type*} {G : SimpleGraph V} {A B : Set V}
    {X : Finset V} (h : IsSeparatorAB G A B X) : SeparatesAB G A B X :=
  h.2

/-- The walk-hitting core is antitone in the left terminal set. -/
theorem SeparatesAB.mono_left {V : Type*} {G : SimpleGraph V} {A A' B : Set V}
    {X : Finset V} (hsub : A' ⊆ A) (h : SeparatesAB G A B X) :
    SeparatesAB G A' B X :=
  fun a b ha hb p => h a b (hsub ha) hb p

/-- The walk-hitting core is antitone in the right terminal set. -/
theorem SeparatesAB.mono_right {V : Type*} {G : SimpleGraph V} {A B B' : Set V}
    {X : Finset V} (hsub : B' ⊆ B) (h : SeparatesAB G A B X) :
    SeparatesAB G A B' X :=
  fun a b ha hb p => h a b ha (hsub hb) p

/-- The walk-hitting core is monotone in the separator set, with no
disjointness hypothesis. -/
theorem SeparatesAB.mono_sep {V : Type*} {G : SimpleGraph V} {A B : Set V}
    {X Y : Finset V} (hsub : X ⊆ Y) (h : SeparatesAB G A B X) :
    SeparatesAB G A B Y := by
  intro a b ha hb p
  obtain ⟨v, hv, hvX⟩ := h a b ha hb p
  exact ⟨v, hv, hsub hvX⟩

/-- The walk-hitting core is symmetric in the terminal sets. -/
theorem SeparatesAB.symm {V : Type*} {G : SimpleGraph V} {A B : Set V}
    {X : Finset V} (h : SeparatesAB G A B X) : SeparatesAB G B A X := by
  intro b a hb ha q
  obtain ⟨v, hv, hvX⟩ := h a b ha hb q.reverse
  rw [SimpleGraph.Walk.support_reverse] at hv
  exact ⟨v, List.mem_reverse.mp hv, hvX⟩

/-- Every `A–B` path meets every walk-hitting set. -/
theorem SeparatesAB.hit_path {V : Type*} {G : SimpleGraph V} {A B : Set V}
    {X : Finset V} (h : SeparatesAB G A B X)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) (p : G.Path a b) :
    ∃ v ∈ p.val.support, v ∈ X :=
  h a b ha hb p.val

/-- Separator vertices avoid `A`. -/
theorem IsSeparatorAB.not_mem_left {V : Type*} {G : SimpleGraph V} {A B : Set V}
    {X : Finset V} (h : IsSeparatorAB G A B X) {x : V} (hx : x ∈ X) : x ∉ A :=
  fun hxA => Set.disjoint_left.mp h.1 hx (Set.mem_union_left B hxA)

/-- Separator vertices avoid `B`. -/
theorem IsSeparatorAB.not_mem_right {V : Type*} {G : SimpleGraph V} {A B : Set V}
    {X : Finset V} (h : IsSeparatorAB G A B X) {x : V} (hx : x ∈ X) : x ∉ B :=
  fun hxB => Set.disjoint_left.mp h.1 hx (Set.mem_union_right A hxB)

/-- Separators are antitone in the left terminal set. -/
theorem IsSeparatorAB.mono_left {V : Type*} {G : SimpleGraph V} {A A' B : Set V}
    {X : Finset V} (hsub : A' ⊆ A) (h : IsSeparatorAB G A B X) :
    IsSeparatorAB G A' B X :=
  ⟨h.1.mono_right (Set.union_subset_union hsub (fun _ hx => hx)),
    h.toSeparatesAB.mono_left hsub⟩

/-- Separators are antitone in the right terminal set. -/
theorem IsSeparatorAB.mono_right {V : Type*} {G : SimpleGraph V} {A B B' : Set V}
    {X : Finset V} (hsub : B' ⊆ B) (h : IsSeparatorAB G A B X) :
    IsSeparatorAB G A B' X :=
  ⟨h.1.mono_right (Set.union_subset_union (fun _ hx => hx) hsub),
    h.toSeparatesAB.mono_right hsub⟩

/-- Separators are monotone in the separator set, provided the larger set stays
disjoint from the terminals (a larger set could otherwise meet `A ∪ B`). -/
theorem IsSeparatorAB.mono_sep {V : Type*} {G : SimpleGraph V} {A B : Set V}
    {X Y : Finset V} (hsub : X ⊆ Y) (hdisj : Disjoint (↑Y : Set V) (A ∪ B))
    (h : IsSeparatorAB G A B X) :
    IsSeparatorAB G A B Y :=
  ⟨hdisj, h.toSeparatesAB.mono_sep hsub⟩

/-- Separation is symmetric in the terminal sets. -/
theorem IsSeparatorAB.symm {V : Type*} {G : SimpleGraph V} {A B : Set V}
    {X : Finset V} (h : IsSeparatorAB G A B X) : IsSeparatorAB G B A X :=
  ⟨by rw [Set.union_comm B A]; exact h.1, h.toSeparatesAB.symm⟩

/-- Every `A–B` path meets every `A–B` separator. -/
theorem IsSeparatorAB.hit_path {V : Type*} {G : SimpleGraph V} {A B : Set V}
    {X : Finset V} (h : IsSeparatorAB G A B X)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) (p : G.Path a b) :
    ∃ v ∈ p.val.support, v ∈ X :=
  h.toSeparatesAB.hit_path ha hb p

/-- Separated terminal sets are disjoint: a common vertex would give the trivial
walk, which no set disjoint from `A ∪ B` can hit. -/
theorem IsSeparatorAB.disjointAB {V : Type*} {G : SimpleGraph V} {A B : Set V}
    {X : Finset V} (h : IsSeparatorAB G A B X) : Disjoint A B := by
  refine Set.disjoint_left.mpr fun x hxA hxB => ?_
  have hx : x ∈ X := by simpa using h.toSeparatesAB x x hxA hxB .nil
  exact h.not_mem_left hx hxA

/-- No edge joins separated terminal sets: an edge gives a two-vertex walk that a
set disjoint from `A ∪ B` cannot hit. -/
theorem IsSeparatorAB.not_adj_of_mem {V : Type*} {G : SimpleGraph V} {A B : Set V}
    {X : Finset V} (h : IsSeparatorAB G A B X)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) : ¬ G.Adj a b := by
  intro hadj
  have hit : a ∈ X ∨ b ∈ X := by simpa using h.toSeparatesAB a b ha hb (.cons hadj .nil)
  exact hit.elim (fun hx => h.not_mem_left hx ha) (fun hx => h.not_mem_right hx hb)

/-- The empty set separates `A` from `B` iff no `A`-vertex can reach a `B`-vertex.
Both directions are proved (reachability is walk-existence by definition). -/
theorem isSeparatorAB_empty_iff {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    IsSeparatorAB G A B ∅ ↔ ∀ a b : V, a ∈ A → b ∈ B → ¬ G.Reachable a b := by
  constructor
  · rintro ⟨-, hhit⟩ a b ha hb ⟨p⟩
    obtain ⟨v, -, hv⟩ := hhit a b ha hb p
    exact Finset.notMem_empty v hv
  · intro hno
    refine ⟨by simp, fun a b ha hb p => ?_⟩
    exact (hno a b ha hb ⟨p⟩).elim

/-- Walk-hitting core at singleton terminals: `SeparatesAB` on `{s}, {t}`
says every `s-t` walk meets `X`. -/
theorem separatesAB_singleton_iff {V : Type*} (G : SimpleGraph V) (s t : V)
    (X : Finset V) :
    SeparatesAB G {s} {t} X ↔
      ∀ p : G.Walk s t, ∃ v ∈ p.support, v ∈ X := by
  simp [SeparatesAB]

/-- Walk-hitting core at a left singleton: `SeparatesAB` on `{a}, B` says every
walk from `a` to a vertex of `B` meets `X`. -/
theorem separatesAB_singleton_left_iff {V : Type*} (G : SimpleGraph V) (a : V)
    (B : Set V) (X : Finset V) :
    SeparatesAB G {a} B X ↔
      ∀ b ∈ B, ∀ p : G.Walk a b, ∃ v ∈ p.support, v ∈ X := by
  refine ⟨fun h b => h a b (Set.mem_singleton a), ?_⟩
  intro h x b hx
  rw [Set.mem_singleton_iff.mp hx]
  exact h b

/-- A left singleton recovers the fan separator predicate: separating `{a}`
from `B` is separating `a` from `B` in the fan sense plus disjointness from
`B` (the fan predicate only asks `a ∉ C`). -/
theorem isSeparatorAB_singleton_left_iff_separatesVertexFromSet {V : Type*}
    (G : SimpleGraph V) (a : V) (B : Set V) (C : Finset V) :
    IsSeparatorAB G {a} B C ↔
      SeparatesVertexFromSet G a B C ∧ Disjoint (↑C : Set V) B := by
  rw [IsSeparatorAB, Set.disjoint_union_right, Set.disjoint_singleton_right, Finset.mem_coe,
    separatesAB_singleton_left_iff, SeparatesVertexFromSet, and_right_comm]

/-- Singleton terminal sets recover `s-t` vertex cuts, in both directions. -/
theorem isSeparatorAB_singleton_iff_isSTVertexCut {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (s t : V)
    (C : Finset V) :
    IsSeparatorAB G {s} {t} C ↔
      MengerVertexWanted.IsSTVertexCut G s t C := by
  rw [MengerVertexWanted.isSTVertexCut_iff_walkSeparator]
  simp only [IsSeparatorAB, Set.disjoint_union_right, Set.disjoint_singleton_right,
    Finset.mem_coe, separatesAB_singleton_iff, and_assoc]

/-- Menger-flavored counting bound: `k` pairwise-disjoint `A–B` walks (distinct
walks sharing only vertices of `A ∪ B`) force every `A–B` separator to have
cardinality at least `k`. -/
theorem IsSeparatorAB.card_le_of_disjointWalks {V : Type*} {G : SimpleGraph V}
    {A B : Set V} {X : Finset V} {k : ℕ} (ends : Fin k → V × V)
    (hA : ∀ i, (ends i).1 ∈ A) (hB : ∀ i, (ends i).2 ∈ B)
    (Q : ∀ i, G.Walk (ends i).1 (ends i).2)
    (hdisj : ∀ i j, i ≠ j → ∀ v, v ∈ (Q i).support → v ∈ (Q j).support → v ∈ A ∪ B)
    (hsep : IsSeparatorAB G A B X) : k ≤ X.card := by
  classical
  choose f hfmem hfX using (fun i => hsep.toSeparatesAB _ _ (hA i) (hB i) (Q i))
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact Set.disjoint_left.mp hsep.1 (hfX i)
      (hdisj i j hne _ (hfmem i) (hij.symm ▸ hfmem j))
  have hsub : Finset.univ.image f ⊆ X := Finset.image_subset_iff.mpr fun i _ => hfX i
  simpa only [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    using Finset.card_le_card hsub

/-- Path-family version of the counting bound: `k` pairwise-disjoint `A–B` paths
force every `A–B` separator to have cardinality at least `k`. -/
theorem IsSeparatorAB.card_le_of_disjointPaths {V : Type*} {G : SimpleGraph V}
    {A B : Set V} {X : Finset V} {k : ℕ} (ends : Fin k → V × V)
    (hA : ∀ i, (ends i).1 ∈ A) (hB : ∀ i, (ends i).2 ∈ B)
    (P : ∀ i, G.Path (ends i).1 (ends i).2)
    (hdisj : ∀ i j, i ≠ j → ∀ v, v ∈ (P i).val.support →
      v ∈ (P j).val.support → v ∈ A ∪ B)
    (hsep : IsSeparatorAB G A B X) : k ≤ X.card :=
  hsep.card_le_of_disjointWalks ends hA hB (fun i => (P i).val) hdisj

end MathlibExt.Combinatorics.SimpleGraph.SeparatorAPI
end
