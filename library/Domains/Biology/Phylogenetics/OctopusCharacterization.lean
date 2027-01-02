/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.OctopusCores
public import Domains.Biology.Phylogenetics.SpineOrderRigidity

/-!
**Extremal attachment positions.** Unobservable reticulation choices give disjoint chains of
ports. The order in which retained attachments occur on a chain can be read from crossings of
leaf clusters. This turns the equality question into rigidity of words with two occurrences of
each symbol.

Source: [ATLAS, *Sharp lower bound on the number of trees displayed by a tree-child network*
(Theorem, equality cases)][atlasTreeChildDisplayCounts].
-/

namespace Domains.Biology.Phylogenetics.OctopusCharacterization

open Domains.Biology.Phylogenetics.TreeOfBlobs
open Domains.Biology.Phylogenetics.TreeChildDisplayCounts
open Domains.Biology.Phylogenetics.DisplayChoicePacking
open Domains.Biology.Phylogenetics.ReticulationDisplayWitness
open Domains.Biology.Phylogenetics.OctopusCores
open Domains.Biology.Phylogenetics.SpineOrderRigidity

variable {X V E : Type*} [Finite V] [Finite E] (N : RootedBinaryNetwork X V E)

private abbrev A := N.toDigraph.Adj
private abbrev Step (u v : V) := A N u v ∧ Nat.card {f // N.tgt f = v} ≠ 2 ∧ IsPort N u
private abbrev R := PortPath N
private abbrev Sw (s : N.Switching) := Relation.ReflTransGen (N.switchedDigraph s).Adj

private theorem fixed (s : N.Switching) {u v : V} (h : A N u v)
    (hd : Nat.card {f // N.tgt f = v} ≠ 2) : (N.switchedDigraph s).Adj u v := by
  obtain ⟨f, hs, ht⟩ := h
  exact ⟨f, hs, ht, fun h => (hd h).elim⟩

private theorem kept_path (s : N.Switching) {u v : V} (h : R N u v) : Sw N s u v :=
  h.mono (fun _ _ a => fixed N s a.1 a.2.1) _ _

private theorem endpoint_cases {u v w : V} (h : A N u v) (h' : A N u w) (nw : v ≠ w)
    {z : V} (hz : A N u z) : z = v ∨ z = w := by
  obtain ⟨a, au, av⟩ := h
  obtain ⟨b, bu, bw⟩ := h'
  obtain ⟨c, cu, cz⟩ := hz
  by_contra! ne
  have inj {e f : E} {x y : V} (he : N.tgt e = x) (hf : N.tgt f = y) (hn : x ≠ y)
      (hs : N.src e = u) (ht : N.src f = u) :
      (⟨e, hs⟩ : {g // N.src g = u}) ≠ ⟨f, ht⟩ := fun eq =>
    hn (he.symm.trans ((congrArg (fun g : {i // N.src i = u} => N.tgt g.val) eq).trans hf))
  have bound := (Set.two_lt_ncard (s := Set.univ)).mpr ⟨_, trivial, _, trivial, _, trivial,
    inj cz av ne.1 cu au, inj cz bw ne.2 cu bu, inj av bw nw au bu⟩
  rw [Set.ncard_univ] at bound
  exact (not_lt_of_ge (N.outdeg_le_two u)) bound

private theorem chain_relation : Equivalence (fun a b : V => R N a b ∨ R N b a) := by
  have right : Relator.RightUnique (Step N) := by
    rintro u v w hv hw
    obtain ⟨r, hr⟩ := hv.2.2
    have vr : v ≠ r.val := fun eq => hv.2.1 (eq ▸ r.property)
    exact ((endpoint_cases N hv.1 hr vr hw.1).resolve_right
      (fun eq => hw.2.1 (eq ▸ r.property))).symm
  have left : Relator.RightUnique (Function.swap (Step N)) := by
    obtain ⟨s⟩ := (Nat.card_pos_iff.mp (N.card_switching ▸ Nat.two_pow_pos _)).1
    intro z a b h j
    exact N.switched_parent_unique (fixed N s h.1 h.2.1) (fixed N s j.1 j.2.1)
  refine ⟨fun _ => .inl .refl, fun h => h.symm, ?_⟩
  rintro a b c (ab | ba) (bc | cb)
  · exact .inl (ab.trans bc)
  · rcases Relation.ReflTransGen.total_of_right_unique left (Relation.reflTransGen_swap.mpr ab)
      (Relation.reflTransGen_swap.mpr cb) with h | h
    · exact .inr (Relation.reflTransGen_swap.mp h)
    · exact .inl (Relation.reflTransGen_swap.mp h)
  · exact Relation.ReflTransGen.total_of_right_unique right ba bc
  · exact .inr (cb.trans ba)

/-- **Linear numbering of port chains.** The vertices can be numbered injectively so that every
port path goes forward and its span is convex: between positions on one path, all intermediate
vertices in the numbering occur on that path. Unrelated chains are placed in separate ranges.

Source: derived here for [ATLAS, *Sharp lower bound on the number of trees displayed by a
tree-child network* (Theorem, ladder cores)][atlasTreeChildDisplayCounts]. -/
private theorem rank_ports : ∃ rank : V ↪ ℕ, (∀ u v, PortPath N u v → rank u ≤ rank v) ∧
    ∀ a b v, PortPath N a b → rank a ≤ rank v → rank v ≤ rank b →
      PortPath N a v ∧ PortPath N v b := by
  classical
  have finV : Fintype V := Fintype.ofFinite _
  obtain ⟨top, ordered⟩ := N.isAcyclic.exists_isTopologicalOrder
  set S : Setoid V := ⟨_, chain_relation N⟩ with hS
  have finC : Fintype (Quotient S) := Fintype.ofFinite _
  set c := fun v : V => (Fintype.equivFin (Quotient S) (Quotient.mk S v)).val with hc
  have same {a b : V} : c a = c b ↔ R N a b ∨ R N b a := by
    exact ⟨fun he => Quotient.exact ((Fintype.equivFin _).injective (Fin.ext he)),
      fun h => congrArg (fun q : Quotient S => (Fintype.equivFin _ q).val) (Quotient.sound h)⟩
  set key := fun v => c v * Fintype.card V + (top v).val with hk
  have sep {a b : V} (lt : c a < c b) : key a < key b := calc
    _ < c a * Fintype.card V + Fintype.card V := Nat.add_lt_add_left (top a).isLt _
    _ = (c a + 1) * Fintype.card V := (Nat.succ_mul ..).symm
    _ ≤ c b * Fintype.card V := Nat.mul_le_mul_right _ lt
    _ ≤ _ := Nat.le_add_right ..
  have ki : Function.Injective key := by
    intro a b he
    have eq : c a = c b := le_antisymm (le_of_not_gt fun h => (sep h).ne he.symm)
      (le_of_not_gt fun h => (sep h).ne he)
    exact top.injective (Fin.ext (Nat.add_left_cancel (show c a * _ + (top a).val =
      c a * _ + (top b).val by simpa only [hk, eq] using he)))
  have mono {a b : V} (h : R N a b) : key a ≤ key b := by
    have eq := same.mpr (Or.inl h)
    change c a * _ + (top a).val ≤ c b * _ + (top b).val
    rw [eq]
    apply Nat.add_le_add_left
    clear eq
    induction h with
    | refl => rfl
    | tail _ edge ih => exact ih.trans (ordered edge.1).le
  have order {a b : V} (eq : c a = c b) (le : key a ≤ key b) : R N a b := by
    rcases same.mp eq with h | h
    · exact h
    · exact ki (le_antisymm le (mono h)) ▸ Relation.ReflTransGen.refl
  refine ⟨⟨key, ki⟩, fun _ _ => mono, fun a b v h av vb => ?_⟩
  have ab := same.mpr (Or.inl h)
  have eq : c a = c v := le_antisymm (le_of_not_gt fun hv => (not_lt_of_ge av) (sep hv))
    (le_of_not_gt fun hv => (not_lt_of_ge vb) (sep (ab ▸ hv)))
  exact ⟨order eq av, order (eq.symm.trans ab) vb⟩

private structure Layout where
  edge : (r : N.Reticulation) → Bool → {f // N.tgt f = r.val}
  distinct : Function.Injective (fun z : N.Reticulation × Bool => N.src (edge z.1 z.2).val)
  path : ∀ r, R N (N.src (edge r false).val) (N.src (edge r true).val)
  every : ∀ u, IsPort N u → ∃ r b, N.src (edge r b).val = u
  rank : V ↪ ℕ
  mono : ∀ u v, R N u v → rank u ≤ rank v
  convex : ∀ u v a, R N u v → rank u ≤ rank a → rank a ≤ rank v → R N u a ∧ R N a v

private theorem layout_exists (tc : N.IsTreeChild) (simple : Function.Injective fun e =>
    (N.src e, N.tgt e)) (no : ∀ r : N.Reticulation, ¬ ∀ s t : N.Switching, s r ≠ t r →
    N.displayedClusters s ≠ N.displayedClusters t) : Nonempty (Layout N) := by
  classical
  choose low high neq tails path using parents_on_one_spine N tc simple no
  obtain ⟨rank, mono, conv⟩ := rank_ports N
  set edges : (r : N.Reticulation) → Bool → {f // N.tgt f = r.val} :=
    fun r b => if b then high r else low r with hedges
  refine ⟨⟨edges, ?_, path, ?_, rank, mono, conv⟩⟩
  · rintro ⟨i,a⟩ ⟨j,b⟩ he
    change N.src (edges i a).val = N.src (edges j b).val at he
    have ai : A N (N.src (edges i a).val) i.val := ⟨_, rfl, (edges i a).property⟩
    have aj : A N (N.src (edges i a).val) j.val := ⟨_, he.symm, (edges j b).property⟩
    have ij : i = j := by
      obtain ⟨v, hv, card⟩ := tc _ (fun ⟨x,hx⟩ => N.src_ne_leaf x (edges i a).val hx.symm)
      by_contra hn
      have same := endpoint_cases N ai aj (fun eq => hn (Subtype.ext eq)) hv
      rcases same with eq | eq <;> rw [eq] at card
      · have d := i.property; omega
      · have d := j.property; omega
    subst j
    cases a <;> cases b <;> first | rfl | exact (tails i he).elim | exact (tails i he.symm).elim
  · rintro u ⟨i,f,hs,ht⟩
    obtain ⟨_, _, uniq⟩ := (Nat.card_eq_two_iff' (low i)).mp i.property
    by_cases eq : (⟨f, ht⟩ : {g // N.tgt g = i.val}) = low i
    · exact ⟨i, false, (congrArg (fun a : {g // N.tgt g = i.val} => N.src a.val) eq).symm.trans hs⟩
    · have eq' := (uniq _ eq).trans (uniq _ (neq i).symm).symm
      exact ⟨i, true, (congrArg (fun a : {g // N.tgt g = i.val} => N.src a.val) eq').symm.trans hs⟩

variable {N} (L : Layout N)
private abbrev parent (r : N.Reticulation) (b : Bool) := N.src (L.edge r b).val
private abbrev pos (r : N.Reticulation) (b : Bool) := L.rank (parent L r b)
private abbrev chooseSw (bits : N.Reticulation → Bool) : N.Switching := fun r => L.edge r (bits r)

private theorem Asc (r : N.Reticulation) : pos L r false < pos L r true :=
  lt_of_le_of_ne (L.mono _ _ (L.path r)) fun eq => by
    have no := L.distinct (a₁ := (r,false)) (a₂ := (r,true)) (L.rank.injective eq)
    cases no

private theorem valid_intervals (nt : ∀ a, ∀ p : N.toGraph.toSimpleGraph.Walk a a,
    p.IsCycle → p.length ≠ 3) (r : N.Reticulation) :
    ∃ j c, pos L r false < pos L j c ∧ pos L j c < pos L r true := by
  obtain ⟨z, port, lz, zh, zl, zr⟩ := interior_parent N nt
    (show A N (parent L r false) r.val from ⟨_, rfl, (L.edge r false).property⟩)
    (show A N (parent L r true) r.val from ⟨_, rfl, (L.edge r true).property⟩)
    (fun he => (Asc L r).ne (congrArg L.rank he)) (L.path r)
  obtain ⟨j,c,rfl⟩ := L.every z port
  refine ⟨j,c, ?_, ?_⟩
  · exact lt_of_le_of_ne (L.mono _ _ lz) (fun he => zl (L.rank.injective he).symm)
  · exact lt_of_le_of_ne (L.mono _ _ zh) (fun he => zr (L.rank.injective he))

private theorem same_path {i j : N.Reticulation} (lo : pos L i false < pos L j true)
    (hi : pos L j false < pos L i true) (u v : Bool) (sorted : pos L i u ≤ pos L j v) :
    R N (parent L i u) (parent L j v) := by
  have equiv := chain_relation N
  have key : R N (parent L i false) (parent L j false) ∨
      R N (parent L j false) (parent L i false) := by
    by_cases h : pos L i false ≤ pos L j false
    · exact .inl (L.convex _ _ _ (L.path i) h hi.le).1
    · exact .inr (L.convex _ _ _ (L.path j) (le_of_not_ge h) lo.le).1
  have comp : R N (parent L i u) (parent L j v) ∨ R N (parent L j v) (parent L i u) := by
    cases u <;> cases v
    · exact key
    · exact equiv.trans key (.inl (L.path j))
    · exact equiv.trans (.inr (L.path i)) key
    · exact equiv.trans (equiv.trans (.inr (L.path i)) key) (.inl (L.path j))
  rcases comp with h | h
  · exact h
  · exact L.rank.injective (le_antisymm sorted (L.mono _ _ h)) ▸ Relation.ReflTransGen.refl

private theorem selected (s : N.Switching) (r : N.Reticulation) :
    (N.switchedDigraph s).Adj (N.src (s r).val) r.val := ⟨_, rfl, (s r).property, fun _ => rfl⟩

private theorem skip_disjoint {s : N.Switching} {a b : V} {r : N.Reticulation}
    (path : R N a b) (ne : a ≠ b) (ar : (N.switchedDigraph s).Adj a r.val) {x : X}
    (hx : x ∈ N.switchedCluster s r.val) : x ∉ N.switchedCluster s b := by
  have cannot : ∀ {u : V}, R N a u → Sw N s r.val u → Sw N s r.val a := by
    intro u h
    induction h with
    | refl => exact id
    | @tail w z _ step ih =>
      intro h
      rcases h.cases_tail with eq | ⟨k, pr, ke⟩
      · exact (step.2.1 (eq ▸ r.property)).elim
      · exact ih (N.switched_parent_unique ke (fixed N s step.1 step.2.1) ▸ pr)
  have noRa : ¬ Sw N s r.val a := fun h => N.acyclic a
    ((Relation.TransGen.single (N.switchedAdj_le s ar)).trans_left (h.mono (fun _ _ e =>
      N.switchedAdj_le s e) _ _))
  intro hb
  rcases N.switchedAncestors_comparable s hx hb with h | h
  · exact noRa (cannot path h)
  · rcases h.cases_tail with eq | ⟨j, bj, jr⟩
    · exact noRa (cannot path (eq.symm ▸ Relation.ReflTransGen.refl))
    · have back : Sw N s b a := N.switched_parent_unique jr ar ▸ bj
      have strict := (Relation.reflTransGen_iff_eq_or_transGen.mp (kept_path N s path)).resolve_left
        ne.symm
      exact N.acyclic a ((strict.trans_left back).mono (fun _ _ e => N.switchedAdj_le s e) _ _)

private theorem own_path (i : N.Reticulation) (b : Bool) :
    R N (parent L i b) (parent L i true) := by
  cases b
  · exact L.path i
  · exact .refl

private theorem reversed {i j : N.Reticulation} {x y : N.Reticulation → Bool}
    (tc : N.IsTreeChild) (ab : pos L i (x i) < pos L j (x j)) (ba : pos L j (y j) < pos L i (y i)) :
    N.displayedClusters (chooseSw L x) ≠ N.displayedClusters (chooseSw L y) := by
  have low (r : N.Reticulation) (b : Bool) : pos L r false ≤ pos L r b := by
    cases b
    · exact le_rfl
    · exact (Asc L r).le
  have high (r : N.Reticulation) (b : Bool) : pos L r b ≤ pos L r true :=
    L.mono _ _ (own_path L r b)
  have u := (low _ _).trans_lt (ab.trans_le (high _ _))
  have v := (low _ _).trans_lt (ba.trans_le (high _ _))
  have sx (r : N.Reticulation) := selected (chooseSw L x) r
  have sy (r : N.Reticulation) := selected (chooseSw L y) r
  obtain ⟨lc, l⟩ := tc.exists_persistent_leaf i.val
  obtain ⟨rc, r⟩ := tc.exists_persistent_leaf j.val
  have wantX : lc ∉ N.switchedCluster (chooseSw L x) (parent L j (x j)) :=
    skip_disjoint (same_path L u v _ _ ab.le) (fun he => ab.ne (congrArg L.rank he)) (sx i) (l _)
  have wantY : rc ∉ N.switchedCluster (chooseSw L y) (parent L i (y i)) :=
    skip_disjoint (same_path L v u _ _ ba.le) (fun he => ba.ne (congrArg L.rank he)) (sy j) (r _)
  have common : ∃ z, z ∈ N.switchedCluster (chooseSw L x) (parent L j (x j)) ∧
      z ∈ N.switchedCluster (chooseSw L y) (parent L i (y i)) := by
    rcases le_total (pos L i true) (pos L j true) with h | h
    · obtain ⟨z, hz⟩ := tc.exists_persistent_leaf (parent L j true)
      exact ⟨z, (kept_path N _ (own_path L _ _)).trans (hz _), (kept_path N _
        (same_path L u v _ _ ((high _ _).trans h))).trans (hz _)⟩
    · obtain ⟨z, hz⟩ := tc.exists_persistent_leaf (parent L i true)
      exact ⟨z, (kept_path N _ (same_path L v u _ _ ((high _ _).trans h))).trans (hz _),
        (kept_path N _ (own_path L _ _)).trans (hz _)⟩
  obtain ⟨z, zx, zy⟩ := common
  intro eq
  obtain ⟨_, w, hw⟩ : N.switchedCluster (chooseSw L y) (parent L i (y i)) ∈
      N.displayedClusters (chooseSw L x) := eq ▸ ⟨⟨z, zy⟩, _, rfl⟩
  rcases N.switchedAncestors_comparable _ zx (show z ∈ N.switchedCluster (chooseSw L x) w from
    hw ▸ zy) with h | h
  · exact wantX (h.trans (show lc ∈ N.switchedCluster (chooseSw L x) w from hw ▸ (l _).head (sy i)))
  · exact wantY (hw ▸ (show rc ∈ N.switchedCluster (chooseSw L x) w from
      h.trans ((r _).head (sx j))))

variable {L} in
private theorem observe (tc : N.IsTreeChild) {x y : N.Reticulation → Bool}
    (eq : N.displayedClusters (chooseSw L x) = N.displayedClusters (chooseSw L y))
    {i j : N.Reticulation} :
    (pos L i (x i) < pos L j (x j)) ↔ pos L i (y i) < pos L j (y j) := by
  have sep (w : N.Reticulation → Bool) (ne : i ≠ j) : pos L i (w i) ≠ pos L j (w j) :=
    fun h => ne (congrArg Prod.fst (L.distinct (a₁ := (i,w i)) (a₂ := (j,w j))
      (L.rank.injective h)))
  by_cases ne : i = j
  · subst j; simp
  · constructor
    · intro h
      by_contra! le
      exact reversed L tc h (lt_of_le_of_ne le (sep y ne).symm) eq
    · intro h
      by_contra! le
      exact reversed L tc h (lt_of_le_of_ne le (sep x ne).symm) eq.symm

private theorem orders_le (tc : N.IsTreeChild) [Fintype N.Reticulation]
    [DecidableEq N.Reticulation] :
    (orders (pos L) Finset.univ).card ≤ (Set.range N.displayedClusters).ncard := by
  classical
  set T := orders (pos L) Finset.univ with hT
  have rep (rec : T) : ∃ x : N.Reticulation → Bool,
      Finset.univ.filter (fun ij : N.Reticulation × N.Reticulation =>
        pos L ij.1 (x ij.1) < pos L ij.2 (x ij.2)) = rec.val := by
    obtain ⟨x, _, h⟩ := Finset.mem_image.mp rec.property
    change (Finset.univ ×ˢ Finset.univ).filter _ = rec.val at h
    exact ⟨x, by simpa using h⟩
  choose x hx using rep
  have inj : Function.Injective (fun r : T => (⟨_, Set.mem_range_self (chooseSw L (x r))⟩ :
      Set.range N.displayedClusters)) := by
    intro i j h
    apply Subtype.ext
    rw [← hx i, ← hx j]
    ext v
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      observe (L := L) tc (congrArg Subtype.val h) (i := v.1) (j := v.2)
  simpa only [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_coe] using
    Nat.card_le_card_of_injective _ inj

private abbrev Carrier (S : Finset N.Reticulation) : Set N.toGraph.vertexSet :=
  {v | ∃ r ∈ S, v.val = r.val ∨ ∃ b, v.val = parent L r b}

private theorem not_rung (tc : N.IsTreeChild) (r j : N.Reticulation) (b : Bool) :
    parent L r b ≠ j.val := by
  intro eq
  obtain ⟨w, ⟨g, gs, gt⟩, hd⟩ := tc (parent L r b) (fun ⟨x, hx⟩ =>
    N.src_ne_leaf x (L.edge r b).val hx.symm)
  have nr : j.val ≠ N.root := fun h => by have ret := j.property; simp [h, N.indeg_root] at ret
  have one : Nat.card {f // N.src f = j.val} = 1 := by
    have ret := j.property
    rcases N.degree_cases j.val nr with h | h | h <;> omega
  obtain ⟨sub, _⟩ := Nat.card_eq_one_iff_unique.mp one
  have same := congrArg (fun a : {f // N.src f = j.val} => N.tgt a.val)
    (sub.elim ⟨g, gs.trans eq⟩ ⟨(L.edge r b).val, eq⟩)
  have wr := gt.symm.trans (same.trans (L.edge r b).property)
  rw [wr] at hd
  have ret := r.property
  omega

private theorem gap_arc {r : N.Reticulation} {a b : V} (lo : pos L r false ≤ L.rank a)
    (lt : L.rank a < L.rank b) (hi : L.rank b ≤ pos L r true)
    (gap : ∀ j c, L.rank a < pos L j c → ¬ pos L j c < L.rank b) : A N a b := by
  have inside := (L.convex _ _ _ (L.path r) lo (lt.le.trans hi)).2
  have path := (L.convex _ _ _ inside lt.le hi).1
  rcases path.cases_tail with eq | ⟨z, pre, edge⟩
  · exact (lt.ne (congrArg L.rank eq.symm)).elim
  · by_cases he : z = a
    · exact he ▸ edge.1
    · obtain ⟨j,c,rfl⟩ := L.every z edge.2.2
      have ne : parent L j c ≠ b := fun hh => N.acyclic b (.single (hh ▸ edge.1))
      exact (gap j c (lt_of_le_of_ne (L.mono _ _ pre) (fun h => he (L.rank.injective h).symm))
        (lt_of_le_of_ne (L.mono _ _ (.single edge)) (fun h => ne (L.rank.injective h)))).elim

private abbrev tableVertex {d k : ℕ} (f : Fin k → N.Reticulation) (t : Fin (d + 1) → Fin k × Bool)
    (i : Fin (d + 1) ⊕ Fin k) : V := match i with
  | .inl a => parent L (f (t a).1) (t a).2
  | .inr j => (f j).val

private theorem table_inj (tc : N.IsTreeChild) {d k : ℕ} {f : Fin k → N.Reticulation}
    {t : Fin (d + 1) → Fin k × Bool} (fi : Function.Injective f) (ti : Function.Injective t) :
    Function.Injective (tableVertex L f t) := by
  rintro (i | j) (v | w) eq
  · have same := L.distinct (a₁ := (f (t i).1,(t i).2)) (a₂ := (f (t v).1,(t v).2)) eq
    exact congrArg Sum.inl (ti (Prod.ext (fi (congrArg Prod.fst same))
      (congrArg (fun a : N.Reticulation × Bool => a.2) same)))
  · exact (not_rung L tc _ _ _ eq).elim
  · exact (not_rung L tc _ _ _ eq.symm).elim
  · exact congrArg Sum.inr (fi (Subtype.ext eq))

private theorem table_range {d k : ℕ} {S : Finset N.Reticulation} (f : Fin k → N.Reticulation)
    (t : Fin (d + 1) → Fin k × Bool) (sur : Function.Surjective t)
    (mem : ∀ r, r ∈ S ↔ ∃ i, f i = r) :
    Set.range (fun i => (⟨tableVertex L f t i, trivial⟩ : N.toGraph.vertexSet)) = Carrier L S := by
  ext v
  constructor
  · rintro ⟨a, rfl⟩
    rcases a with a | r
    · exact ⟨_, (mem _).mpr ⟨_, rfl⟩, Or.inr ⟨(t a).2, rfl⟩⟩
    · exact ⟨_, (mem _).mpr ⟨r, rfl⟩, Or.inl rfl⟩
  · rintro ⟨r, hr, h | ⟨b,h⟩⟩ <;> obtain ⟨i, rfl⟩ := (mem _).mp hr
    · exact ⟨.inr i, Subtype.ext h.symm⟩
    · obtain ⟨j, hq⟩ := sur (i,b)
      exact ⟨.inl j, Subtype.ext (by simpa only [tableVertex, hq] using h.symm)⟩

private theorem adjacent_slots {d k : ℕ} {S : Finset N.Reticulation} (f : Fin k → N.Reticulation)
    (t : Fin (d + 1) → Fin k × Bool) (sur : Function.Surjective t)
    (mem : ∀ r, r ∈ S ↔ ∃ i, f i = r)
    (closed : ∀ r ∈ S, ∀ j b, pos L r false < pos L j b → pos L j b < pos L r true → j ∈ S)
    (mono : StrictMono (fun i => L.rank (tableVertex L f t (.inl i))))
    (bracket : ∀ i : Fin d, ∃ j u v, u ≤ i.castSucc ∧ i.succ ≤ v ∧ t u = (j,false) ∧ t v = (j,true))
    (i : Fin d) : A N (tableVertex L f t (.inl i.castSucc)) (tableVertex L f t (.inl i.succ)) := by
  obtain ⟨j,u,v,hu,hv,l,r⟩ := bracket i
  have lo := mono.monotone hu
  have hi := mono.monotone hv
  have step := mono (Fin.castSucc_lt_succ (i := i))
  simp only [tableVertex, l, r] at lo hi
  apply gap_arc L (r := f j) lo step hi
  intro a b left right
  have ha := closed _ ((mem _).mpr ⟨j,rfl⟩) a b (lo.trans_lt left) (right.trans_le hi)
  obtain ⟨w, rfl⟩ := (mem _).mp ha
  obtain ⟨z, h⟩ := sur (w,b)
  have eq : L.rank (tableVertex L f t (.inl z)) = pos L (f w) b := by simp [tableVertex, h, pos]
  have a₁ := mono.lt_iff_lt.mp (eq ▸ left)
  have a₂ := mono.lt_iff_lt.mp (eq ▸ right)
  change i.val < z.val at a₁
  change z.val < i.val + 1 at a₂
  omega

private def tag₂ : Fin 4 → Fin 2 × Bool := ![(1,false),(0,false),(1,true),(0,true)]
private def tag₃ : Fin 6 → Fin 3 × Bool :=
  ![(2,false),(1,false),(2,true),(0,false),(1,true),(0,true)]

private abbrev Closed (S : Finset N.Reticulation) := ∀ r ∈ S, ∀ j b,
  pos L r false < pos L j b → pos L j b < pos L r true → j ∈ S

private theorem core_of_two [DecidableEq N.Reticulation] (tc : N.IsTreeChild)
    {S : Finset N.Reticulation}
    (h : TwoPattern (pos L) S) (closed : Closed L S) : IsLadderCore N (Carrier L S) false := by
  classical
  obtain ⟨a,b,rfl,h1,h2,h3⟩ := h
  set f : Fin 2 → N.Reticulation := ![b,a] with hf
  have ne : a ≠ b := fun eq => h1.ne (congrArg (fun j => pos L j false) eq)
  have fi : Function.Injective f := by
    intro i j; fin_cases i <;> fin_cases j <;> simp_all
    grind
  have mem (r : N.Reticulation) : r ∈ ({a,b} : Finset _) ↔ ∃ i, f i = r := by
    simp [hf, Fin.exists_fin_succ, eq_comm, or_comm]
  have sur : Function.Surjective tag₂ := by decide
  set emb : (Fin 4 ⊕ Fin 2) ↪ V := ⟨tableVertex L f tag₂, table_inj L tc fi (by decide)⟩ with he
  have range := table_range L f tag₂ sur mem
  rw [← range]
  apply two_core_of_arcs N tc emb
  · apply adjacent_slots L f tag₂ sur mem closed
    · apply Fin.strictMono_iff_lt_succ.mpr
      intro i; fin_cases i <;> solve_by_elim
    · decide
  · intro j
    have edge (r : N.Reticulation) (b : Bool) : A N (parent L r b) r.val :=
      ⟨_, rfl, (L.edge r b).property⟩
    fin_cases j <;> exact ⟨edge _ false, edge _ true⟩

private theorem core_of_three [DecidableEq N.Reticulation] (tc : N.IsTreeChild)
    {S : Finset N.Reticulation}
    (h : ThreePattern (pos L) S) (closed : Closed L S) : IsLadderCore N (Carrier L S) true := by
  classical
  obtain ⟨a,b,c,rfl,h1,h2,h3,h4,h5⟩ := h
  set f : Fin 3 → N.Reticulation := ![c,b,a] with hf
  have ab : a ≠ b := fun eq => h1.ne (congrArg (fun j => pos L j false) eq)
  have ac : a ≠ c := fun eq => (h1.trans (h2.trans h3)).ne (congrArg (fun j => pos L j false) eq)
  have bc : b ≠ c := fun eq => (h2.trans h3).ne (congrArg (fun j => pos L j false) eq)
  have fi : Function.Injective f := by
    intro i j; fin_cases i <;> fin_cases j <;> simp_all
    all_goals grind
  have mem (r : N.Reticulation) : r ∈ ({a,b,c} : Finset _) ↔ ∃ i, f i = r := by
    simp [hf, Fin.exists_fin_succ, eq_comm, or_comm, or_left_comm]
  have sur : Function.Surjective tag₃ := by decide
  set emb : (Fin 6 ⊕ Fin 3) ↪ V := ⟨tableVertex L f tag₃, table_inj L tc fi (by decide)⟩ with he
  rw [← table_range L f tag₃ sur mem]
  apply three_core_of_arcs N tc emb
  · apply adjacent_slots L f tag₃ sur mem closed
    · apply Fin.strictMono_iff_lt_succ.mpr
      intro i; fin_cases i <;> solve_by_elim
    · decide
  · intro j
    have edge (r : N.Reticulation) (b : Bool) : A N (parent L r b) r.val :=
      ⟨_, rfl, (L.edge r b).property⟩
    fin_cases j <;> exact ⟨edge _ false, edge _ true⟩

private theorem carriers_disjoint (tc : N.IsTreeChild) {S T : Finset N.Reticulation}
    (dis : Disjoint S T) : Disjoint (Carrier L S) (Carrier L T) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨i,hi,h | ⟨u, h⟩⟩ ⟨j,hj,h' | ⟨v, h'⟩⟩
  · exact Finset.disjoint_left.mp dis hi (Subtype.ext (h.symm.trans h') ▸ hj)
  · exact not_rung L tc j i _ (h'.symm.trans h)
  · exact not_rung L tc i j _ (h.symm.trans h')
  · have eq := L.distinct (a₁ := (i,u)) (a₂ := (j,v)) (h.symm.trans h')
    have same : i = j := congrArg Prod.fst eq
    exact Finset.disjoint_left.mp dis hi (same ▸ hj)

private theorem two_size [DecidableEq N.Reticulation] {S : Finset N.Reticulation}
    (h : TwoPattern (pos L) S) : S.card = 2 := by
  obtain ⟨a,b,rfl,h₁,_⟩ := h
  exact Finset.card_pair (fun eq => h₁.ne (congrArg (fun i => pos L i false) eq))

private theorem three_size [DecidableEq N.Reticulation] {S : Finset N.Reticulation}
    (h : ThreePattern (pos L) S) : S.card = 3 := by
  obtain ⟨a,b,c,rfl,h₁,h₂,h₃,_⟩ := h
  have ab : a ≠ b := fun eq => h₁.ne (congrArg (fun i => pos L i false) eq)
  have ac : a ≠ c := fun eq => (h₁.trans (h₂.trans h₃)).ne (congrArg (fun i => pos L i false) eq)
  have bc : b ≠ c := fun eq => (h₂.trans h₃).ne (congrArg (fun i => pos L i false) eq)
  simp [ab, ac, bc]

include L in
private theorem extremal_partition (tc : N.IsTreeChild)
    (nt : ∀ a, ∀ w : N.toGraph.toSimpleGraph.Walk a a,
      w.IsCycle → w.length ≠ 3) (eq : (Set.range N.displayedClusters).ncard =
      displayBound (Nat.card N.Reticulation)) : IsOctopus N := by
  classical
  have instR : Fintype N.Reticulation := Fintype.ofFinite _
  obtain ⟨M, home, patterns, gaps, unique⟩ := partition_of_few_orders (pos L) (Asc L)
    (fun _ _ h => L.distinct (L.rank.injective h)) (valid_intervals L nt)
    ((orders_le L tc).trans (eq.trans (congrArg displayBound Nat.card_eq_fintype_card)).le)
  set S := fun v : M => Finset.univ.filter (fun i => home i = v) with hS
  have cls (v : M) : Closed L (S v) := by
    intro r hr j c lo hi
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (gaps r j c lo hi).trans (Finset.mem_filter.mp hr).2⟩
  set kind := fun v : M => decide ((S v).card = 3) with hkind
  have core (v : M) : IsLadderCore N (Carrier L (S v)) (kind v) := by
    rcases patterns v with t | t
    · have h : (S v).card = 2 := two_size L t
      have b : kind v = false := by simp [hkind, h]
      exact b ▸ core_of_two L tc t (cls v)
    · have h : (S v).card = 3 := three_size L t
      have b : kind v = true := by simp [hkind, h]
      exact b ▸ core_of_three L tc t (cls v)
  have dis (i j : M) (ne : i ≠ j) : Disjoint (Carrier L (S i)) (Carrier L (S j)) := by
    apply carriers_disjoint L tc (Finset.disjoint_left.mpr ?_)
    exact fun _ h₁ h₂ => ne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have cover (r : N.Reticulation) : ∃ v : M,
      (⟨r.val, trivial⟩ : N.toGraph.vertexSet) ∈ Carrier L (S v) :=
    ⟨home r, r, by simp [hS], Or.inl rfl⟩
  obtain ⟨forward, back⟩ := blocks_of_core_cover N tc _ kind core dis cover
  have total : ∑ v : M, (S v).card = Nat.card N.Reticulation := by
    simpa only [hS, Fintype.card_sigma, Fintype.card_subtype, Nat.card_eq_fintype_card] using
      Fintype.card_congr (Equiv.sigmaFiberEquiv home)
  have small (v : M) : (S v).card ≠ 3 → (S v).card = 2 := fun ne =>
    (patterns v).elim (two_size L) (fun h => (ne (three_size L h)).elim)
  unfold IsOctopus
  by_cases one : ∃ v : M, (S v).card = 3
  · obtain ⟨v, hv⟩ := one
    have count (w : M) : (S w).card = 2 + if w = v then 1 else 0 := by
      by_cases he : w = v
      · subst w; simp [hv]
      · simpa [he] using small w (fun h => he (unique _ _ h hv))
    have odd : Nat.card N.Reticulation % 2 ≠ 0 := by
      rw [← total, Finset.sum_congr rfl (fun i _ => count i), Finset.sum_add_distrib]
      simp
    simp only [odd, ↓reduceIte]
    obtain ⟨B, hB⟩ := back v
    refine ⟨B, ?_, ?_⟩
    · simpa only [hB, hkind, hv, decide_true] using core v
    · intro D ne
      obtain ⟨w, hw⟩ := forward D
      have wv : w ≠ v := fun eq => ne (Subtype.ext (hw.trans (eq ▸ hB.symm)))
      have hn : (S w).card ≠ 3 := fun h => wv (unique w v h hv)
      have he : kind w = false := by simp [hkind, hn]
      exact hw ▸ he ▸ core w
  · have count (v : M) := small v (fun h => one ⟨v,h⟩)
    have even : Nat.card N.Reticulation % 2 = 0 := by
      rw [← total, Finset.sum_congr rfl (fun i _ => count i)]
      simp
    simp only [even, ↓reduceIte]
    intro B
    obtain ⟨v, eq⟩ := forward B
    simpa [eq, hkind, count] using core v

/-- **Sharp lower bound and classification of equality for tree-child networks.** In a finite
rooted binary tree-child network with no parallel arcs or undirected triangles, the number of
leaf-labelled displays is one with no reticulations and two with one reticulation. For $k\ge2$
reticulations the display count is at least $b(k)$, where $b(2j+2)=2^{j+1}$ and
$b(2j+3)=3\cdot 2^j$ for $j\ge0$. Equality for $k\ge2$ holds exactly for octopuses: every
nontrivial biconnected block is a two-rung core when $k$ is even, and precisely one is a
three-rung core with all the others two-rung when $k$ is odd.

Source: [ATLAS, *Sharp lower bound on the number of trees displayed by a tree-child network*
(Theorem)][atlasTreeChildDisplayCounts], crediting [C. Semple and K. Wicke, *A sharp lower bound
for the number of phylogenetic trees displayed by a tree-child network* (Theorem 1.1)
(not read; unverified)][sempleWicke2026display]. The proof via attachment orders is derived here. -/
public theorem sharp_display_count (N : RootedBinaryNetwork X V E) (tc : N.IsTreeChild)
    (simple : Function.Injective fun f => (N.src f, N.tgt f))
    (nt : ∀ a, ∀ w : N.toGraph.toSimpleGraph.Walk a a, w.IsCycle → w.length ≠ 3)
    : (Nat.card N.Reticulation = 0 → (Set.range N.displayedClusters).ncard = 1) ∧
      (Nat.card N.Reticulation = 1 → (Set.range N.displayedClusters).ncard = 2) ∧
      displayBound (Nat.card N.Reticulation) ≤ (Set.range N.displayedClusters).ncard ∧
      (2 ≤ Nat.card N.Reticulation →
        ((Set.range N.displayedClusters).ncard = displayBound (Nat.card N.Reticulation) ↔
          IsOctopus N)) := by
  classical
  refine ⟨displayCount_of_zero N, displayCount_of_one N simple nt,
    displayedTree_lower_bound N simple tc nt, fun hk => ⟨fun he => ?_,
      displayCount_eq_of_octopus N tc simple nt⟩⟩
  obtain ⟨L⟩ := layout_exists N tc simple (fun r h => (displayBound_lt_of_observable N simple tc nt
    hk r h).ne he.symm)
  exact extremal_partition L tc nt he

end Domains.Biology.Phylogenetics.OctopusCharacterization
