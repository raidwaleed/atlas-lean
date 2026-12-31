/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.StronglyChordalSplitHamiltonianPathDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Computability.Complexity.Karp.UnaryGraph
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairEncodingConverter

/-!
# SAT reduces to Hamiltonian path on strongly chordal split graphs

There is a polynomial-time many-one reduction from SAT to the problem of deciding whether
an undirected strongly chordal split graph has a Hamiltonian path with unspecified endpoints.
The reduction preserves the answer on every bit string. The target rejects malformed inputs
and graphs outside the class.

## References

* [A. Brandstädt, V. B. Le and J. P. Spinrad, *Graph Classes: A Survey*
  (Definition 3.4.1)][brandstadt1999graph] (not read; unverified) for strong chordality.
-/

namespace MetaMathlibExt.Complexity.NPComplete.StronglyChordalSplitHamiltonianPath

open Cslib.Complexity Cslib.Complexity.Karp

private structure Input where
  s : ℕ
  t : ℕ
  n : ℕ
  m : ℕ
  src : ℕ → ℕ
  dst : ℕ → ℕ

private inductive Port where
  | node (u : ℕ)
  | a (e : ℕ)
  | mid (e : ℕ)
  | b (e : ℕ)
  deriving DecidableEq

open Port

private def triple (e : ℕ) := [a e, mid e, b e]

private def ports (g : Input) :=
  (List.range g.n).map node ++ (List.range g.m).flatMap triple

private def terminal (g : Input) : Port → Bool
  | node u => decide (u = g.t)
  | a _ => true
  | _ => false

-- A node other than the target must enter an outgoing arc. The middle has
-- just two possible neighbours, so the traversal through that arc is forced.
private def link (g : Input) : Port → Port → Bool
  | node _, mid _ => false
  | node u, a e => decide (u = g.t) || decide (u = g.src e)
  | node u, _ => decide (u = g.t)
  | a e, mid f => decide (e = f)
  | a _, _ => true
  | mid e, a f | mid e, b f => decide (e = f)
  | b e, mid f => decide (e = f)
  | b e, node u => decide (u = g.dst e)
  | _, _ => false

private theorem mem_ports (g : Input) (z : Port) : z ∈ ports g ↔
    match z with
    | node u => u < g.n
    | a e | mid e | b e => e < g.m := by
  cases z <;> simp [ports, triple]

private theorem ports_nodup (g : Input) : (ports g).Nodup := by
  refine List.nodup_append.mpr ⟨List.nodup_range.map (fun _ _ => node.inj), ?_, ?_⟩
  · apply List.nodup_flatMap.mpr
    refine ⟨fun i _ => by simp [triple], List.nodup_range.pairwise_of_forall_ne ?_⟩
    intro i _ j _ h
    simp [List.disjoint_left, triple, h]
  · simp [triple]; grind

private def Routed (g : Input) : Prop := ∃ p : List Port, p.Perm (ports g) ∧
  p.head? = some (node g.s) ∧ (∃ z, p.getLast? = some z ∧ terminal g z) ∧
  p.IsChain (fun x y => link g x y)

private def represents (g : Input) (es : List (ℕ × ℕ)) :=
  ∀ u v, (u, v) ∈ es ↔ ∃ e < g.m, u = g.src e ∧ v = g.dst e

private theorem select_arcs {g : Input} {es : List (ℕ × ℕ)} (hr : represents g es)
    (u : ℕ) (l : List ℕ) (hd : (u :: l).Nodup) (hl : (u :: l).getLast? = some g.t)
    (hc : (u :: l).IsChain (Path.arc g.n es)) :
    ∃ used : List ℕ, used.Nodup ∧ (∀ e ∈ used, e < g.m ∧ g.src e ∈ u :: l) ∧
    ∃ w, (node u :: w).Perm ((u :: l).map node ++ used.flatMap triple) ∧
      (node u :: w).getLast? = some (node g.t) ∧ (node u :: w).IsChain (fun x y => link g x y) := by
  induction l generalizing u with
  | nil =>
    obtain rfl := Option.some.inj hl
    exact ⟨[], by simp, by simp, [], .refl _, rfl, by simp⟩
  | cons v l ih =>
    obtain ⟨hu, hd⟩ := List.nodup_cons.mp hd
    obtain ⟨huv, hc⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨e, he, hs, ht⟩ := (hr u v).mp huv.1
    obtain ⟨used, hd', hm, w, hw, hlast, hchain⟩ := ih v hd hl hc
    refine ⟨e :: used, List.nodup_cons.mpr ⟨fun h => hu (hs.symm ▸ (hm e h).2), hd'⟩,
      ?_, a e :: mid e :: b e :: node v :: w, ?_, hlast, ?_⟩
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact ⟨he, by simp [hs]⟩
      · exact ⟨(hm f hf).1, List.mem_cons_of_mem _ (hm f hf).2⟩
    · rw [List.map_cons, List.cons_append, List.flatMap_cons, ← List.append_assoc]
      apply List.Perm.cons
      refine (hw.append_left (triple e)).trans ?_
      rw [← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm
    · exact List.isChain_cons_cons.mpr ⟨by simp [link, hs],
        List.isChain_cons_cons.mpr ⟨by simp [link], List.isChain_cons_cons.mpr ⟨by simp [link],
          List.isChain_cons_cons.mpr ⟨by simp [link, ht], hchain⟩⟩⟩⟩

private def sweep (e : ℕ) := [b e, mid e, a e]

private theorem cleanup (g : Input) (z : Port) (hz : terminal g z) (l : List ℕ) :
    (∃ y, (z :: l.flatMap sweep).getLast? = some y ∧ terminal g y) ∧
    (z :: l.flatMap sweep).IsChain (fun x y => link g x y) := by
  induction l generalizing z with
  | nil => exact ⟨⟨z, rfl, hz⟩, by simp⟩
  | cons e l ih =>
    obtain ⟨hl, hc⟩ := ih (a e) rfl
    refine ⟨hl, ?_⟩
    have h : link g z (b e) := by cases z <;> simp_all [link, terminal]
    exact List.isChain_cons_cons.mpr ⟨h, List.isChain_cons_cons.mpr ⟨by simp [link],
      List.isChain_cons_cons.mpr ⟨by simp [link], hc⟩⟩⟩

private theorem perm_range {l : List ℕ} {n : ℕ} (hd : l.Nodup)
    (hm : ∀ i, i ∈ l ↔ i < n) : l.Perm (List.range n) :=
  List.perm_ext_iff_of_nodup hd List.nodup_range |>.mpr fun i => by rw [hm, List.mem_range]

private theorem route {g : Input} {es : List (ℕ × ℕ)} (hr : represents g es)
    {p : List ℕ} (h : IsHamPath g.n es g.s g.t p) : Routed g := by
  have hp := perm_range h.1 (fun i => ⟨h.2.2.1 i, fun hi => mem_of_isHamPath h hi⟩)
  obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp h.2.2.2.1
  obtain ⟨used, hd, hm, w, hw, hl, hc⟩ := select_arcs hr _ _ h.1 h.2.2.2.2.1 h.2.2.2.2.2
  let rest := (List.range g.m).filter fun i => i ∉ used
  have he : (used ++ rest).Perm (List.range g.m) := by
    apply perm_range
    · refine List.nodup_append.mpr ⟨hd, List.nodup_range.filter _, ?_⟩
      simp [rest]; grind
    · intro i
      by_cases hi : i ∈ used
      · simp [hi, (hm i hi).1]
      · simp [rest, hi]
  have hs : (rest.flatMap sweep).Perm (rest.flatMap triple) := by
    induction rest with
    | nil => exact .refl _
    | cons e l ih =>
      rw [List.flatMap_cons, List.flatMap_cons]
      exact (List.reverse_perm (triple e)).append ih
  refine ⟨(node g.s :: w) ++ rest.flatMap sweep, ?_, rfl, ?_⟩
  · refine (hw.append hs).trans ?_
    rw [List.append_assoc, ← List.flatMap_append]
    exact (hp.map node).append (he.flatMap_right _)
  · obtain ⟨q, hq⟩ := List.getLast?_eq_some_iff.mp hl
    rw [hq] at hc ⊢
    obtain ⟨h₁, h₂⟩ := cleanup g (node g.t) (by simp [terminal]) rest
    refine ⟨?_, hc.append_overlap (l₃ := rest.flatMap sweep) h₂ (by simp)⟩
    rw [List.append_assoc, List.getLast?_append_of_ne_nil _ (by simp)]
    exact h₁

/-! ### Recovering the original path -/

private theorem internal_pair {α : Type} {l : List α} {x : α} (hd : l.Nodup)
    (hm : x ∈ l) (hh : l.head? ≠ some x) (hl : l.getLast? ≠ some x) :
    ∃ y z, [y, x] <:+: l ∧ [x, z] <:+: l ∧ y ≠ z := by
  obtain ⟨y, hy⟩ := exists_pair_infix_right (List.mem_reverse.mpr hm) (by simpa using hh)
  have h : [y, x] <:+: l := by simpa using hy.reverse
  obtain ⟨z, hz⟩ := exists_pair_infix_right hm hl
  exact ⟨y, z, h, hz, fun he => not_pair_infix_swap hd h (he.symm ▸ hz)⟩

private theorem pair_last {α : Type} {l : List α} {x y : α} (hd : l.Nodup)
    (h : [x, y] <:+: l) : l.getLast? ≠ some x := by
  rintro he
  obtain ⟨p, q, rfl⟩ := h
  have hm : x ∈ y :: q := by
    have hl : (y :: q).getLast? = some x := by simpa using he
    exact List.mem_of_getLast? hl
  rw [List.append_assoc, List.cons_append, List.cons_append, List.nil_append] at hd
  exact (List.nodup_cons.mp (List.nodup_append.mp hd).2.1).1 hm

private def original : Port → Option ℕ
  | node u => some u
  | _ => none

private theorem forward_step {g : Input} {p : List Port} (hd : p.Nodup)
    (hp : p.Perm (ports g)) (hh : p.head? = some (node g.s))
    (hl : ∃ z, p.getLast? = some z ∧ terminal g z)
    (hc : p.IsChain (fun x y => link g x y)) {u : ℕ} (hu : node u ∈ p) (hne : u ≠ g.t) :
    ∃ e < g.m, u = g.src e ∧ [u, g.dst e] <:+: p.filterMap original := by
  have last (x : Port) (h : terminal g x = false) : p.getLast? ≠ some x := by
    obtain ⟨z, hz, ht⟩ := hl
    rw [hz]
    exact fun he => by rw [Option.some.inj he, h] at ht; contradiction
  obtain ⟨x, hx⟩ := exists_pair_infix_right hu (last _ (by simp [terminal, hne]))
  have hux := List.isChain_pair.mp (hc.infix hx)
  cases x with
  | a e =>
    have he : e < g.m := (mem_ports g (a e)).mp (hp.mem_iff.mp (hx.subset (by simp)))
    have hm : mid e ∈ p := hp.mem_iff.mpr ((mem_ports g (mid e)).mpr he)
    obtain ⟨y, z, hy, hz, hyz⟩ := internal_pair hd hm (by simp [hh]) (last _ rfl)
    have h₁ : y = a e ∨ y = b e := by
      have := List.isChain_pair.mp (hc.infix hy)
      cases y <;> simp [link] at this ⊢ <;> grind
    have h₂ : z = a e ∨ z = b e := by
      have := List.isChain_pair.mp (hc.infix hz)
      cases z <;> simp [link] at this ⊢ <;> grind
    have hza : z ≠ a e := fun h => by cases pair_infix_left_unique hd hx (h ▸ hz)
    obtain rfl := h₂.resolve_left hza
    obtain rfl := h₁.resolve_right hyz
    obtain ⟨w, hw⟩ := exists_pair_infix_right (hz.subset (by simp : b e ∈ [mid e, b e]))
      (last _ rfl)
    have h₃ : w = node (g.dst e) := by
      have := List.isChain_pair.mp (hc.infix hw)
      cases w with
      | mid f =>
        obtain rfl : e = f := by simpa [link] using this
        exact (not_pair_infix_swap hd hz hw).elim
      | node _ => simpa [link] using this
      | a _ | b _ => simp [link] at this
    subst w
    refine ⟨e, he, by simpa [link, hne] using hux, ?_⟩
    obtain ⟨l, r, rfl⟩ := hx
    have step {α : Type} {p l r : List α} {x y : α} (hd : p.Nodup)
        (he : p = l ++ x :: r) (h : [x, y] <:+: p) : ∃ q, r = y :: q := by
      subst p
      cases r with
      | nil => exact (pair_last hd h (by simp)).elim
      | cons v r => exact ⟨r, by rw [pair_infix_right_unique hd (show [x, v] <:+: _ from
          ⟨l, r, by simp⟩) h]⟩
    obtain ⟨r, rfl⟩ := step hd (l := l ++ [node u]) (r := r) (by simp) hy
    obtain ⟨r, rfl⟩ := step hd (l := l ++ [node u, a e]) (r := r) (by simp) hz
    obtain ⟨r, rfl⟩ := step hd (l := l ++ [node u, a e, mid e]) (r := r) (by simp) hw
    exact ⟨l.filterMap original, r.filterMap original, by simp [List.filterMap_cons, original]⟩
  | _ => simp [link, hne] at hux

private theorem unroute {g : Input} {es : List (ℕ × ℕ)} (hr : represents g es) (h : Routed g) :
    ∃ p, IsHamPath g.n es g.s g.t p := by
  obtain ⟨p, hp, hh, hl, hc⟩ := h
  have hd := hp.symm.nodup (ports_nodup g)
  let q := p.filterMap original
  have hq : q.Nodup := hd.filterMap (by
    intro x y z hx hy
    cases x <;> cases y <;> simp [original] at hx hy; simp [hx, hy])
  have hm (u : ℕ) : u ∈ q ↔ node u ∈ p := by
    simp only [q, List.mem_filterMap]
    exact ⟨by rintro ⟨x, hx, he⟩; cases x <;> simp only [original, Option.some.injEq,
        reduceCtorEq] at he; grind,
      fun h => ⟨node u, h, rfl⟩⟩
  have hb (u : ℕ) : u ∈ q ↔ u < g.n := by rw [hm, hp.mem_iff, mem_ports]
  have hs : q.head? = some g.s := by
    obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp hh
    rfl
  have step (u : ℕ) (hu : u ∈ q) (hne : u ≠ g.t) : ∃ v, [u, v] <:+: q ∧ (u, v) ∈ es := by
    obtain ⟨e, he, hsrc, hi⟩ := forward_step hd hp hh hl hc ((hm _).mp hu) hne
    exact ⟨_, hi, (hr _ _).mpr ⟨e, he, hsrc, rfl⟩⟩
  have ht : q.getLast? = some g.t := by
    cases he : q.getLast? with
    | none => simp [List.getLast?_eq_none_iff.mp he] at hs
    | some u =>
      by_cases hu : u = g.t
      · rw [hu]
      obtain ⟨_, hi, _⟩ := step _ (List.mem_of_getLast? he) hu
      exact (pair_last hq hi he).elim
  refine ⟨q, hq, by simpa using (perm_range hq hb).length_eq, fun i => (hb i).mp, hs, ht, ?_⟩
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  intro u v l r he
  have hi : [u, v] <:+: q := ⟨l, r, by simpa using he.symm⟩
  have hu := hi.subset (by simp : u ∈ [u, v])
  obtain ⟨w, hw, hew⟩ := step u hu (fun h => pair_last hq hi (h.symm ▸ ht))
  exact ⟨pair_infix_right_unique hq hw hi ▸ hew, (hb u).mp hu, (hb v).mp (hi.subset (by simp))⟩

/-! ### The split graph on named vertices -/

private inductive V where
  | first | last | cap
  | pin (p : Port) | left (p : Port) | centre (p : Port)
  | right (p : Port) | anchor (p : Port) | exitV (p : Port)
  deriving DecidableEq

open V

private def block (p : Port) := [pin p, left p, centre p, right p, anchor p, exitV p]

private def vertices (g : Input) := first :: last :: cap :: (ports g).flatMap block

private def clique : V → Bool
  | pin _ | centre _ | anchor _ | cap => true
  | _ => false

private def cross (g : Input) : V → V → Bool
  | pin p, first => decide (p = node g.s)
  | cap, last => true
  | cap, exitV p => terminal g p
  | pin p, left q | centre p, left q | centre p, right q | anchor p, right q
  | anchor p, exitV q => decide (p = q)
  | centre _, exitV _ => true
  | pin p, exitV q => link g q p
  | _, _ => false

private def adj (g : Input) (x y : V) : Bool :=
  (clique x && clique y) || cross g x y || cross g y x

private theorem cross_sides {g : Input} {x y : V} (h : cross g x y) :
    clique x = true ∧ clique y = false := by
  cases x <;> cases y <;> simp [cross, clique] at h ⊢

private theorem adj_swap (g : Input) (x y : V) : adj g x y = adj g y x := by
  simp only [adj, Bool.and_comm (clique y), Bool.or_assoc, Bool.or_comm (cross g y x)]

private theorem vertex_mem (g : Input) (x : V) : x ∈ vertices g ↔
    match x with
    | first | last | cap => True
    | pin p | left p | centre p | right p | anchor p | exitV p => p ∈ ports g := by
  cases x <;> simp [vertices, block]

private theorem block_inj {x y : Port} {v : V} (hx : v ∈ block x) (hy : v ∈ block y) : x = y := by
  cases v <;> simp [block] at hx hy <;> grind

private theorem vertices_nodup (g : Input) : (vertices g).Nodup := by
  have h : ((ports g).flatMap block).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun _ _ => by simp [block],
      (ports_nodup g).pairwise_of_forall_ne ?_⟩
    intro i _ j _ hij
    exact List.disjoint_left.mpr fun _ hx hy => hij (block_inj hx hy)
  simp only [vertices, List.nodup_cons, h]
  simp [block]

private def Spanning (g : Input) : Prop := ∃ p : List V, p.Perm (vertices g) ∧
  p.IsChain (fun x y => adj g x y)

private theorem build_blocks (g : Input) (p : Port) (l : List Port)
    (hc : (p :: l).IsChain (fun x y => link g x y))
    (hl : ∃ z, (p :: l).getLast? = some z ∧ terminal g z) :
    (((p :: l).flatMap block) ++ [cap, last]).IsChain (fun x y => adj g x y) := by
  induction l generalizing p with
  | nil =>
    obtain ⟨z, hz, ht⟩ := hl
    change some p = some z at hz
    obtain rfl := Option.some.inj hz
    simp [block, adj, cross, clique, ht]
  | cons q l ih =>
    obtain ⟨hp, hc⟩ := List.isChain_cons_cons.mp hc
    have h := ih q hc hl
    rw [List.flatMap_cons, List.append_assoc, block]
    change (pin p :: left p :: centre p :: right p :: anchor p :: exitV p ::
      ((q :: l).flatMap block ++ [cap, last])).IsChain _
    simp only [List.isChain_cons_cons]
    refine ⟨by simp [adj, cross, clique], by simp [adj, cross, clique],
      by simp [adj, cross, clique], by simp [adj, cross, clique], by simp [adj, cross, clique], ?_⟩
    exact List.isChain_cons_cons.mpr ⟨show adj g (exitV p) (pin q) by
      simp [adj, cross, clique, hp], h⟩

private theorem expand {g : Input} (h : Routed g) : Spanning g := by
  obtain ⟨p, hp, hh, hl, hc⟩ := h
  obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp hh
  refine ⟨first :: ((node g.s :: l).flatMap block ++ [cap, last]), ?_, ?_⟩
  · apply List.Perm.cons
    refine ((hp.flatMap_right block).append_right _).trans ?_
    exact List.perm_append_comm.trans (List.Perm.swap _ _ _)
  · exact List.isChain_cons_cons.mpr ⟨show adj g first (pin (node g.s)) by
      simp [adj, clique, cross], build_blocks g _ _ hc hl⟩

/-! ### Alternation forces each six-vertex block -/

private def cost (v : V) : ℤ := if clique v then 1 else -1

private def across (g : Input) (x y : V) : Prop := cross g x y ∨ cross g y x

private theorem balance {g : Input} {x : V} {l : List V}
    (h : (x :: l).IsChain (fun x y => adj g x y)) :
    (if clique x then 0 else -1 : ℤ) ≤ ((x :: l).map cost).sum ∧
    (((x :: l).map cost).sum = (if clique x then 0 else -1 : ℤ) →
      (x :: l).IsChain (across g)) := by
  induction l generalizing x with
  | nil => cases hx : clique x <;> simp [cost, hx]
  | cons y l ih =>
    obtain ⟨hxy, h⟩ := List.isChain_cons_cons.mp h
    obtain ⟨hb, hi⟩ := ih h
    have hside : clique x = true ∨ clique y = true := by
      simp only [adj, Bool.or_eq_true, Bool.and_eq_true] at hxy
      rcases hxy with (h | h) | h
      exacts [.inl h.1, .inl (cross_sides h).1, .inr (cross_sides h).1]
    rw [List.map_cons, List.sum_cons, List.isChain_cons_cons, cost]
    cases hx : clique x <;> cases hy : clique y <;>
      simp [hx, hy, adj, across] at hside hb hi hxy ⊢ <;> grind

private theorem alternate {g : Input} {p : List V} (hp : p.Perm (vertices g))
    (hc : p.IsChain (fun x y => adj g x y)) : p.IsChain (across g) := by
  have hz (l : List Port) : ((l.flatMap block).map cost).sum = 0 := by
    induction l with
    | nil => rfl
    | cons p l ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih]; rfl
  have h : (p.map cost).sum = -1 := by
    rw [(hp.map cost).sum_eq]
    simp only [vertices, List.map_cons, List.sum_cons, hz]
    rfl
  cases p with
  | nil => simp
  | cons x l =>
    obtain ⟨hb, hi⟩ := balance hc
    exact hi (by split_ifs at * <;> omega)

private theorem orient {g : Input} (h : Spanning g) :
    ∃ p : List V, p.Perm (vertices g) ∧ p.IsChain (across g) ∧ p.head? = some first ∧
      p.getLast? = some last := by
  obtain ⟨p, hp, hc⟩ := h
  have ha := alternate hp hc
  have hd := hp.symm.nodup (vertices_nodup g)
  have leaf (x y : V) (hx : x ∈ vertices g) (he : ∀ z, across g x z → z = y) :
      p.head? = some x ∨ p.getLast? = some x := by
    by_contra! hn
    obtain ⟨u, v, hu, hv, hne⟩ := internal_pair hd (hp.mem_iff.mpr hx) hn.1 hn.2
    exact hne ((he _ (List.isChain_pair.mp (ha.infix hu)).symm).trans
      (he _ (List.isChain_pair.mp (ha.infix hv))).symm)
  have h₁ := leaf first (pin (node g.s)) (by simp [vertices]) (by
    intro z; cases z <;> simp [across, cross])
  have h₂ := leaf last cap (by simp [vertices]) (by intro z; cases z <;> simp [across, cross])
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · simp [h₁] at h₂
  · exact ⟨p, hp, ha, h₁, h₂⟩
  · refine ⟨p.reverse, (List.reverse_perm p).trans hp, List.isChain_reverse.mpr ?_,
      by simpa, by simpa⟩
    exact ha.imp fun _ _ h => h.symm
  · simp [h₁] at h₂

private structure Traversal (g : Input) (p : List V) : Prop where
  perm : p.Perm (vertices g)
  chain : p.IsChain (across g)
  start : p.head? = some first
  stop : p.getLast? = some last

private theorem Traversal.nodup {g : Input} {p : List V} (h : Traversal g p) : p.Nodup :=
  h.perm.symm.nodup (vertices_nodup g)

private theorem Traversal.force {g : Input} {p : List V} (h : Traversal g p)
    {w x y z : V} (hm : y ∈ vertices g) (hy : y ≠ first) (hy' : y ≠ last)
    (he : ∀ u, across g y u → u = x ∨ u = z) (hw : [w, x] <:+: p) (hne : w ≠ y) :
    [x, y] <:+: p ∧ [y, z] <:+: p := by
  obtain ⟨u, v, hu, hv, huv⟩ := internal_pair h.nodup (h.perm.mem_iff.mpr hm)
    (by simp [h.start, Ne.symm hy]) (by simp [h.stop, Ne.symm hy'])
  have hut := he u (List.isChain_pair.mp (h.chain.infix hu)).symm
  have hvt := he v (List.isChain_pair.mp (h.chain.infix hv))
  obtain rfl := hvt.resolve_left (fun h' => hne (pair_infix_left_unique h.nodup hw (h' ▸ hv)))
  obtain rfl := hut.resolve_right huv
  exact ⟨hu, hv⟩

private theorem after_pair {p : List V} (hd : p.Nodup) {x y : V} {l : List V}
    (hl : x :: l <:+ p) (h : [x, y] <:+: p) : ∃ r, l = y :: r ∧ y :: r <:+ p := by
  cases l with
  | nil =>
    obtain ⟨l, rfl⟩ := hl
    exact (pair_last hd h (by simp)).elim
  | cons z l =>
    have hz : [x, z] <:+: p := (show [x, z] <+: x :: z :: l from ⟨l, rfl⟩).isInfix.trans hl.isInfix
    obtain rfl := pair_infix_right_unique hd hz h
    exact ⟨l, rfl, (show z :: l <:+ x :: z :: l from ⟨[x], rfl⟩).trans hl⟩

private theorem contract_blocks {g : Input} {p : List V} (h : Traversal g p)
    (k : ℕ) (i : Port) (w : V) (l : List V) (hk : l.length ≤ k) (hw : w ≠ left i)
    (hp : [w, pin i] <:+: p) (hl : pin i :: l <:+ p) :
    ∃ q, pin i :: l = (i :: q).flatMap block ++ [cap, last] ∧
      (i :: q).IsChain (fun x y => link g x y) ∧
      ∃ z, (i :: q).getLast? = some z ∧ terminal g z := by
  induction k using Nat.strong_induction_on generalizing i w l with
  | ind k ih =>
    have hi : i ∈ ports g := (vertex_mem g (pin i)).mp
      (h.perm.mem_iff.mp (hp.subset (by simp)))
    obtain ⟨h₁, h₂⟩ := h.force (y := left i) (z := centre i) ((vertex_mem _ _).mpr hi)
      (by simp) (by simp) (by intro x; cases x <;> simp [across, cross]) hp hw
    obtain ⟨h₃, h₄⟩ := h.force (y := right i) (z := anchor i) ((vertex_mem _ _).mpr hi)
      (by simp) (by simp) (by intro x; cases x <;> simp [across, cross]) h₂ (by simp)
    obtain ⟨_, h₅⟩ := h.force (y := anchor i) (z := exitV i) ((vertex_mem _ _).mpr hi)
      (by simp) (by simp) (by intro x; cases x <;> simp [across, cross, eq_comm]) h₃ (by simp)
    obtain ⟨l, rfl, hl₁⟩ := after_pair h.nodup hl h₁
    obtain ⟨l, rfl, hl₂⟩ := after_pair h.nodup hl₁ h₂
    obtain ⟨l, rfl, hl₃⟩ := after_pair h.nodup hl₂ h₃
    obtain ⟨l, rfl, hl₄⟩ := after_pair h.nodup hl₃ h₄
    obtain ⟨l, rfl, hl₅⟩ := after_pair h.nodup hl₄ h₅
    obtain ⟨x, hx⟩ := exists_pair_infix_right (h₅.subset (by simp : exitV i ∈ [anchor i, exitV i]))
      (by simp [h.stop])
    obtain ⟨r, rfl, hr⟩ := after_pair h.nodup hl₅ hx
    have hnext : (x = cap ∧ terminal g i) ∨ ∃ j, x = pin j ∧ link g i j := by
      have hx' := List.isChain_pair.mp (h.chain.infix hx)
      have nn (y) (hy : [y, exitV i] <:+: p) : x ≠ y :=
        fun h' => not_pair_infix_swap h.nodup hy (h' ▸ hx)
      cases x with
      | anchor j =>
        have he : j = i := by simpa [across, cross] using hx'
        exact (nn _ h₅ (by rw [he])).elim
      | centre j =>
        -- Centres are already saturated by their own left and right neighbours.
        have hj : j ∈ ports g := (vertex_mem g (centre j)).mp
          (h.perm.mem_iff.mp (hx.subset (by simp)))
        have forceSide (y z : V) (hm : y ∈ vertices g) (hy : y ≠ first) (hy' : y ≠ last)
            (he : ∀ u, across g y u → u = centre j ∨ u = z) (hne : exitV i ≠ y) :=
          (h.force hm hy hy' he hx hne).1
        have hL := forceSide (left j) (pin j) ((vertex_mem _ _).mpr hj) (by simp) (by simp)
          (by intro u; cases u <;> simp [across, cross]) (by simp)
        have hR := forceSide (right j) (anchor j) ((vertex_mem _ _).mpr hj) (by simp) (by simp)
          (by intro u; cases u <;> simp [across, cross]) (by simp)
        cases pair_infix_right_unique h.nodup hL hR
      | pin _ | cap => simpa [across, cross] using hx'
      | _ => simp [across, cross] at hx'
    rcases hnext with ⟨rfl, ht⟩ | ⟨j, rfl, hj⟩
    · obtain ⟨v, hv⟩ := exists_pair_infix_right (List.mem_reverse.mpr
        (h.perm.mem_iff.mpr (by simp [vertices] : last ∈ vertices g))) (by simp [h.start])
      have hv' : [v, last] <:+: p := by simpa using hv.reverse
      have hvv : v = cap := by
        have := List.isChain_pair.mp (h.chain.infix hv')
        cases v <;> simp [across, cross] at this ⊢
      subst v
      obtain ⟨l, rfl, hr'⟩ := after_pair h.nodup hr hv'
      cases l with
      | nil => exact ⟨[], rfl, by simp, i, rfl, ht⟩
      | cons v l =>
        have hi := (show [last, v] <+: last :: v :: l from ⟨l, rfl⟩).isInfix.trans hr'.isInfix
        exact (pair_last h.nodup hi h.stop).elim
    · obtain ⟨q, hq, hc, ht⟩ := ih r.length (by simp at hk; omega) j (exitV i) r le_rfl
        (by simp) hx hr
      refine ⟨j :: q, ?_, List.isChain_cons_cons.mpr ⟨hj, hc⟩, ht⟩
      rw [List.flatMap_cons, List.append_assoc, ← hq]
      rfl

private theorem contract {g : Input} (h : Spanning g) : Routed g := by
  obtain ⟨p, hp, hc, hh, ht⟩ := orient h
  have tr : Traversal g p := ⟨hp, hc, hh, ht⟩
  obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp hh
  obtain ⟨x, hx⟩ := exists_pair_infix_right (List.mem_cons_self : first ∈ first :: l)
    (by simp [ht])
  have he : x = pin (node g.s) := by
    have := List.isChain_pair.mp (hc.infix hx)
    cases x with
    | pin _ => simpa [across, cross] using this
    | _ => simp [across, cross] at this
  subst x
  obtain ⟨l, rfl, hl⟩ := after_pair tr.nodup (List.suffix_refl _) hx
  obtain ⟨q, hq, hc', ht'⟩ := contract_blocks tr l.length _ first l le_rfl (by simp) hx hl
  refine ⟨node g.s :: q, ?_, rfl, ht', hc'⟩
  let f : V → Option Port := fun x => match x with | pin i => some i | _ => none
  have recover (r : List Port) : (r.flatMap block).filterMap f = r := by
    induction r with
    | nil => rfl
    | cons i r ih => rw [List.flatMap_cons, List.filterMap_append, ih]; rfl
  rw [hq] at hp
  have hr := hp.filterMap f
  change (((node g.s :: q).flatMap block ++ [cap, last]).filterMap f).Perm
    (((ports g).flatMap block).filterMap f) at hr
  simpa only [List.filterMap_append, recover, show [cap, last].filterMap f = [] from rfl,
    List.append_nil] using hr

/-! ### A simple elimination order -/

private def rank (g : Input) : V → ℕ
  | first | last => 0
  | left _ => 1
  | right _ => 2
  | exitV (mid _) => 3
  | exitV (b _) => 4
  | exitV (node u) => if u = g.t then 6 else 5
  | exitV (a _) => 6
  | _ => 7

private def weight : V → ℕ
  | anchor _ => 0
  | pin (mid _) => 1
  | pin (b _) => 2
  | centre _ => 4
  | _ => 3

private theorem rank_clique (g : Input) (x : V) : rank g x = 7 ↔ clique x = true := by
  cases x with
  | exitV p => cases p <;> simp [rank, clique]; split <;> omega
  | _ => simp [rank, clique]

-- The neighbours of an exit among the pins are ordered by their remaining
-- neighbourhoods. At a middle, the B pin precedes the A pin; at B the middle
-- pin precedes the destination pin. The other exits come after those two rounds.
private theorem pin_mono (g : Input) (p i j q : Port)
    (hi : link g p i) (hj : link g p j) (hw : weight (pin i) ≤ weight (pin j))
    (hr : rank g (exitV p) ≤ rank g (exitV q)) (hq : link g q i) : link g q j := by
  cases p with
  | mid e =>
    have h (x : Port) (hx : link g (mid e) x) : x = a e ∨ x = b e := by
      cases x <;> simp [link] at hx ⊢ <;> grind
    rcases h i hi with rfl | rfl <;> rcases h j hj with rfl | rfl <;>
      first | exact hq | contradiction | simp [weight] at hw
    cases q <;> simp [link] at hq ⊢ <;> simp [hq]
  | b e =>
    have h (x : Port) (hx : link g (b e) x) : x = mid e ∨ x = node (g.dst e) := by
      cases x <;> simp [link] at hx ⊢ <;> grind
    rcases h i hi with rfl | rfl <;> rcases h j hj with rfl | rfl <;>
      first | exact hq | contradiction | simp [weight] at hw
    cases q <;> simp [link] at hq ⊢; simp [hq]
  | node u =>
    by_cases hu : u = g.t
    · subst u
      cases q <;> cases j <;> simp [link, rank] at hr hj ⊢ <;> split at hr <;> simp_all
    · have h (x : Port) (hx : link g (node u) x) : ∃ e, x = a e ∧ u = g.src e := by
        cases x <;> simp [link, hu] at hx ⊢; grind
      obtain ⟨e, rfl, he⟩ := h i hi
      obtain ⟨f, rfl, hf⟩ := h j hj
      cases q <;> simp [link, rank, hu, ← he, ← hf] at hr hq ⊢; grind
  | a e =>
    cases q with
    | node u =>
      have hu : u = g.t := by by_contra h; simp [rank, h] at hr
      cases j <;> simp [link, hu] at hj ⊢
      cases i <;> simp [link, weight] at hw hq
    | mid _ | b _ => simp [rank] at hr
    | a f =>
      cases j <;> simp [link] at hj ⊢
      cases i <;> simp [weight, link] at hw hq hi
      grind

private theorem exit_mono (g : Input) (p q : Port) (x z : V)
    (hx : cross g x (exitV p)) (hz : cross g z (exitV p)) (hw : weight x ≤ weight z)
    (hr : rank g (exitV p) ≤ rank g (exitV q)) (hq : cross g x (exitV q)) :
    cross g z (exitV q) := by
  cases x with
  | centre i =>
    cases z with
    | pin j => cases j <;> simp [weight] at hw
    | _ => simp [weight, cross] at hw hz ⊢
  | anchor i =>
    obtain rfl : i = p := by simpa [cross] using hx
    obtain rfl : i = q := by simpa [cross] using hq
    exact hz
  | pin i =>
    cases z with
    | pin j => exact pin_mono g p i j q hx hz hw hr hq
    | anchor j => cases i <;> simp [weight] at hw
    | cap => cases p <;> cases q <;> simp [cross, terminal, rank] at hz hr ⊢ <;> grind
    | _ => simp [cross] at hz ⊢
  | cap =>
    cases z with
    | pin j =>
      cases j <;> cases q <;> simp [cross, terminal, weight, link] at hw hq ⊢ <;> simp [hq]
    | cap => exact hq
    | _ => simp [cross, weight] at hz hw ⊢
  | _ => simp [cross] at hx

private theorem nested (g : Input) (y x z w : V) (hx : cross g x y) (hz : cross g z y)
    (hw : weight x ≤ weight z) (hr : rank g y ≤ rank g w) (hq : cross g x w) : cross g z w := by
  cases y with
  | first =>
    have h (v : V) (hv : cross g v first) : v = pin (node g.s) := by
      cases v <;> simp [cross] at hv ⊢; grind
    rwa [h z hz, ← h x hx]
  | last =>
    have h (v : V) (hv : cross g v last) : v = cap := by cases v <;> simp [cross] at hv ⊢
    rwa [h z hz, ← h x hx]
  | left p =>
    have h (v : V) (hv : cross g v (left p)) : v = pin p ∨ v = centre p := by
      cases v <;> simp [cross] at hv ⊢ <;> grind
    rcases h x hx with rfl | rfl <;> rcases h z hz with rfl | rfl <;> try exact hq
    · cases w <;> simp [cross, rank] at hq hr ⊢; grind
    · cases p <;> simp [weight] at hw
  | right p =>
    have h (v : V) (hv : cross g v (right p)) : v = anchor p ∨ v = centre p := by
      cases v <;> simp [cross] at hv ⊢ <;> grind
    rcases h x hx with rfl | rfl <;> rcases h z hz with rfl | rfl <;> try exact hq
    · cases w <;> simp [cross] at hq ⊢; grind
    · contradiction
  | exitV p =>
    cases w with
    | exitV q => exact exit_mono g p q x z hx hz hw hr hq
    | cap | pin _ | centre _ | anchor _ => have := (cross_sides hq).2; contradiction
    | _ => cases p <;> simp [rank] at hr; split at hr <;> omega
  | _ => have := (cross_sides hx).2; contradiction

/-! ### Chords from the elimination order -/

private theorem rank_le (g : Input) (v : V) : rank g v ≤ 7 := by
  cases v with
  | exitV p => cases p <;> simp [rank]; split <;> omega
  | _ => simp [rank]

private theorem neighbour_top {g : Input} {x y : V} (h : adj g x y)
    (hr : rank g y ≤ rank g x) : clique x := by
  simp only [adj, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (h | h) | h
  · exact h.1
  · exact (cross_sides h).1
  · rw [(rank_clique g y).mpr (cross_sides h).1] at hr
    exact (rank_clique g x).mp (le_antisymm (rank_le _ _) hr)

private theorem shortcut {g : Input} {x y z w : V} (hx : adj g x y) (hz : adj g z y)
    (hw : adj g x w) (rx : rank g y ≤ rank g x) (rz : rank g y ≤ rank g z)
    (rw : rank g y ≤ rank g w) (h : weight x ≤ weight z) : adj g z w := by
  have cx := neighbour_top hx rx
  have cz := neighbour_top hz rz
  by_cases cw : clique w = true
  · simp [adj, cz, cw]
  have cy : clique y ≠ true := fun he => cw ((rank_clique g w).mp
    (le_antisymm (rank_le _ _) (((rank_clique g y).mpr he) ▸ rw)))
  have edge (u v : V) (hv : clique v ≠ true) (he : adj g u v) : cross g u v := by
    simp [adj, hv] at he
    exact he.resolve_right fun h' => hv (cross_sides h').1
  have hh := nested g y x z w (edge _ _ cy hx) (edge _ _ cy hz) h rw (edge _ _ cw hw)
  simp [adj, hh]

private def consecutive {k : ℕ} (i j : Fin k) :=
  i.val + 1 = j.val ∨ (i.val + 1 = k ∧ j.val = 0)

private theorem around {k : ℕ} (i : Fin k) : ∃ l r, consecutive l i ∧ consecutive i r := by
  refine ⟨⟨if i.val = 0 then k - 1 else i.val - 1, by split <;> omega⟩,
    ⟨if i.val + 1 = k then 0 else i.val + 1, by split <;> omega⟩, ?_⟩
  simp only [consecutive]
  split_ifs <;> omega

private theorem cycle_step {k : ℕ} (hk : 4 ≤ k) (i j : Fin k) :
    (SimpleGraph.cycleGraph k).Adj i j ↔ consecutive i j ∨ consecutive j i := by
  have key (a b : Fin k) : (a - b).val = 1 ↔ consecutive b a := by
    rcases lt_or_ge a b with h | h
    · rw [Fin.coe_sub_iff_lt.mpr h]
      unfold consecutive
      omega
    · rw [Fin.sub_val_of_le h]
      unfold consecutive
      omega
  rw [SimpleGraph.cycleGraph_adj', key, key, or_comm]

private theorem least_rank {k : ℕ} (hk : 0 < k) (g : Input) (f : Fin k → V) :
    ∃ i, ∀ j, rank g (f i) ≤ rank g (f j) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun j => rank g (f j))
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  exact ⟨i, fun j => hi j (Finset.mem_univ _)⟩

private theorem strong {α : Type} (g : Input) (G : SimpleGraph α) (f : α → V)
    (h : ∀ x y, G.Adj x y ↔ x ≠ y ∧ adj g (f x) (f y)) : IsStronglyChordal G := by
  constructor
  · rintro k hk ⟨e⟩
    obtain ⟨i, hi⟩ := least_rank (by omega : 0 < k) g (fun j => f (e j))
    obtain ⟨l, r, hl, hr⟩ := around i
    have hc (j) (hj : (SimpleGraph.cycleGraph k).Adj j i) : clique (f (e j)) :=
      neighbour_top ((h _ _).mp (e.map_adj_iff.mpr hj)).2 (hi j)
    have cl := hc l ((cycle_step hk _ _).mpr (.inl hl))
    have cr := hc r ((cycle_step hk _ _).mpr (.inr hr))
    have hne : l ≠ r := by unfold consecutive at *; omega
    have hadj := e.map_adj_iff.mp ((h (e l) (e r)).mpr ⟨e.injective.ne hne,
      by simp [adj, cl, cr]⟩)
    rw [cycle_step hk] at hadj
    unfold consecutive at *
    omega
  · intro v c hc he hk
    let u (i : Fin c.length) := c.getVert i
    let w (i : Fin c.length) := f (u i)
    have step {i j : Fin c.length} (hij : consecutive i j) : G.Adj (u i) (u j) := by
      have ha := c.adj_getVert_succ i.isLt
      unfold u
      rcases hij with hij | ⟨hi, hj⟩
      · rwa [hij] at ha
      · rw [hi, SimpleGraph.Walk.getVert_length] at ha
        simpa [hj] using ha
    have corner {i j k l : Fin c.length} (hij : consecutive i j) (hjk : consecutive j k)
        (hkl : consecutive k l) (ha : adj g (w i) (w l)) : HasOddChord c := by
      have hd : i.val + 3 = l.val ∨ l.val + c.length = i.val + 3 := by
        unfold consecutive at *
        omega
      have hne : u i ≠ u l := by
        intro eq
        have : i.val = l.val := hc.getVert_injOn'
          (by change i.val ≤ c.length - 1; omega) (by change l.val ≤ c.length - 1; omega) eq
        omega
      have ha' := (h _ _).mpr ⟨hne, ha⟩
      rcases hd with hd | hd
      · exact ⟨i, l, by omega, l.isLt, ⟨1, by omega⟩, by omega, by omega, ha'⟩
      · obtain ⟨m, hm⟩ := he
        exact ⟨l, i, by omega, i.isLt, ⟨m - 2, by omega⟩, by omega, by omega, ha'.symm⟩
    obtain ⟨i, hi⟩ := least_rank (by omega : 0 < c.length) g w
    obtain ⟨l, r, hl, hr⟩ := around i
    obtain ⟨a, _, ha, _⟩ := around l
    obtain ⟨_, b, _, hb⟩ := around r
    have edge {i j : Fin c.length} (he : G.Adj (u i) (u j)) : adj g (w i) (w j) :=
      ((h _ _).mp he).2
    rcases le_total (weight (w l)) (weight (w r)) with hle | hle
    · apply corner ha hl hr
      rw [adj_swap]
      exact shortcut (edge (step hl)) (edge (step hr).symm) (edge (step ha).symm)
        (hi l) (hi r) (hi a) hle
    · exact corner hl hr hb (shortcut (edge (step hr).symm) (edge (step hl)) (edge (step hb))
        (hi r) (hi l) (hi b) hle)

/-! ### Encoding the named vertices by consecutive natural numbers -/

open HamiltonianPathUndirected

private def number (g : Input) : Port → ℕ
  | node u => u
  | a e => g.n + 3 * e
  | mid e => g.n + 3 * e + 1
  | b e => g.n + 3 * e + 2

private def label (g : Input) : V → ℕ
  | first => 0
  | last => 1
  | cap => 2
  | pin i => 6 * number g i + 3
  | left i => 6 * number g i + 4
  | centre i => 6 * number g i + 5
  | right i => 6 * number g i + 6
  | anchor i => 6 * number g i + 7
  | exitV i => 6 * number g i + 8

private def size (g : Input) := 6 * (g.n + 3 * g.m) + 3

private def keep (g : Input) (e : V × V) :=
  decide (label g e.1 < label g e.2) && adj g e.1 e.2

private def target (g : Input) : HamiltonianPathUndirectedInstance :=
  (size g, (((vertices g).product (vertices g)).filter (keep g)).map
    (Prod.map (label g) (label g)))

private theorem vlength (g : Input) : (vertices g).length = size g := by
  have len (l : List Port) : (l.flatMap block).length = 6 * l.length := by
    induction l with
    | nil => rfl
    | cons p l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
                     change 6 + _ = _; omega
  have len' (l : List ℕ) : (l.flatMap triple).length = 3 * l.length := by
    induction l with
    | nil => rfl
    | cons p l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
                     change 3 + _ = _; omega
  simp [vertices, len, ports, len', size, Nat.mul_add]

private theorem bound {g : Input} {v : V} (hv : v ∈ vertices g) : label g v < size g := by
  have h (i : Port) (hi : i ∈ ports g) : number g i < g.n + 3 * g.m := by
    cases i <;> simp [number, mem_ports] at hi ⊢ <;> omega
  cases v <;> simp only [vertex_mem, label, size] at hv ⊢
  all_goals first | omega | have := h _ hv; omega

private theorem inj {g : Input} {x y : V} (hx : x ∈ vertices g) (hy : y ∈ vertices g)
    (he : label g x = label g y) : x = y := by
  have hi {i j : Port} (hu : i ∈ ports g) (hv : j ∈ ports g) (h : number g i = number g j) :
      i = j := by
    cases i <;> cases j <;> simp [number, mem_ports] at hu hv h ⊢ <;> omega
  cases x <;> cases y <;> simp only [vertex_mem, label] at hx hy he <;>
    first | rfl | omega | rw [hi hx hy (by omega)]

private theorem naming (g : Input) : ∃ f : Fin (size g) → V, ∀ i,
    f i ∈ vertices g ∧ label g (f i) = i.val := by
  have h : ((vertices g).map (label g)).Perm (List.range (size g)) := by
    have hd := (vertices_nodup g).map_on (f := label g) (fun _ hx _ hy => inj hx hy)
    refine (hd.subperm ?_).perm_of_length_le (by simp [vlength])
    intro y hy
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    exact List.mem_range.mpr (bound hv)
  exact Classical.axiomOfChoice fun i : Fin (size g) =>
    List.mem_map.mp (h.mem_iff.mpr (List.mem_range.mpr i.isLt))

private theorem mem_target (g : Input) (i j : ℕ) : (i, j) ∈ (target g).2 ↔
    ∃ x ∈ vertices g, ∃ y ∈ vertices g, label g x = i ∧ label g y = j ∧ i < j ∧ adj g x y := by
  simp only [target, List.mem_map, Prod.exists, List.mem_filter,
    keep, Bool.and_eq_true, decide_eq_true_eq, Prod.map_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨x, y, ⟨hxy, he⟩, rfl, rfl⟩
    obtain ⟨hx, hy⟩ := List.mem_product.mp hxy
    exact ⟨x, hx, y, hy, rfl, rfl, he⟩
  · rintro ⟨x, hx, y, hy, rfl, rfl, he⟩
    exact ⟨x, y, ⟨List.mem_product.mpr ⟨hx, hy⟩, he⟩, rfl, rfl⟩

private theorem plain (g : Input) : HamiltonianPathUndirected.WellFormed (target g) := by
  have hd := vertices_nodup g
  refine ⟨Nat.zero_lt_succ _, ((hd.product hd).filter (keep g)).map_on ?_, ?_⟩
  · rintro ⟨x, y⟩ h ⟨u, v⟩ h' he
    obtain ⟨hx, hy⟩ := List.mem_product.mp (List.mem_filter.mp h).1
    obtain ⟨hu, hv⟩ := List.mem_product.mp (List.mem_filter.mp h').1
    exact Prod.ext (inj hx hu (congrArg Prod.fst he)) (inj hy hv (congrArg Prod.snd he))
  · rintro ⟨i, j⟩ h
    obtain ⟨x, hx, y, hy, rfl, rfl, hlt, _⟩ := (mem_target g i j).mp h
    refine ⟨bound hx, bound hy, hlt.ne, fun hn => ?_⟩
    obtain ⟨_, _, _, _, _, _, hgt, _⟩ := (mem_target g _ _).mp hn
    exact hlt.asymm hgt

private theorem graph_adj {g : Input} {f : Fin (size g) → V}
    (hf : ∀ i, f i ∈ vertices g ∧ label g (f i) = i.val) (i j : Fin (size g)) :
    (Graph (target g)).Adj i j ↔ i ≠ j ∧ adj g (f i) (f j) := by
  have key (u v : Fin (size g)) : (u.val, v.val) ∈ (target g).2 ↔
      u.val < v.val ∧ adj g (f u) (f v) := by
    rw [mem_target]
    refine ⟨?_, fun h => ⟨_, (hf u).1, _, (hf v).1, (hf u).2, (hf v).2, h⟩⟩
    rintro ⟨x, hx, y, hy, he, he', h⟩
    rwa [inj hx (hf u).1 (he.trans (hf u).2.symm), inj hy (hf v).1 (he'.trans (hf v).2.symm)] at h
  change (i ≠ j ∧ ((i.val, j.val) ∈ (target g).2 ∨ (j.val, i.val) ∈ (target g).2)) ↔ _
  rw [key, key, adj_swap g (f j), ← or_and_right]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, lt_or_gt_of_ne (Fin.val_ne_of_ne h.1), h.2⟩⟩

private theorem good (g : Input) : StronglyChordalSplitHamiltonianPath.WellFormed (target g) := by
  obtain ⟨f, hf⟩ := naming g
  refine ⟨plain g, ?_, strong g _ f (graph_adj hf)⟩
  refine ⟨Finset.univ.filter fun i => clique (f i), ?_, ?_⟩
  · intro i hi j hj hij
    exact (graph_adj hf i j).mpr ⟨hij, by simp at hi hj; simp [adj, hi, hj]⟩
  · intro i hci j hcj _ hadj
    have hi : clique (f i) = false := by simpa using hci
    have hj : clique (f j) = false := by simpa using hcj
    have he : cross g (f i) (f j) ∨ cross g (f j) (f i) := by
      simpa [adj, hi, hj] using ((graph_adj hf i j).mp hadj).2
    rcases he with h | h
    · exact Bool.noConfusion (hi.symm.trans (cross_sides h).1)
    · exact Bool.noConfusion (hj.symm.trans (cross_sides h).1)

private theorem feasible (g : Input) :
    HamiltonianPathUndirectedFeasible (target g) ↔ Spanning g := by
  obtain ⟨f, hf⟩ := naming g
  have hinj : Function.Injective f := fun i j h => Fin.ext (by rw [← (hf i).2, ← (hf j).2, h])
  have hi (v : V) (hv : v ∈ vertices g) : f ⟨label g v, bound hv⟩ = v :=
    inj (hf _).1 hv (hf _).2
  constructor
  · rintro ⟨p, hd, _, hm, hc⟩
    change List (Fin (size g)) at p
    refine ⟨p.map f, (List.perm_ext_iff_of_nodup (hd.map hinj) (vertices_nodup g)).mpr ?_, ?_⟩
    · intro v
      rw [List.mem_map]
      exact ⟨by rintro ⟨i, _, rfl⟩; exact (hf i).1, fun h => ⟨_, hm _, hi _ h⟩⟩
    · rw [List.isChain_map, List.isChain_iff_getElem]
      exact fun j hj => ((graph_adj hf _ _).mp (hc j hj)).2
  · rintro ⟨p, hp, hc⟩
    have hv (v) (h : v ∈ p) := bound (hp.mem_iff.mp h)
    let q : List (Fin (size g)) := p.attach.map fun v => ⟨label g v.val, hv _ v.property⟩
    have he : q.map f = p := by
      have eq (v : {x // x ∈ p}) : f ⟨label g v.val, hv _ v.property⟩ = v.val :=
        hi _ (hp.mem_iff.mp v.property)
      simp only [q, List.map_map, Function.comp_def, eq]
      simp
    have hd := hp.symm.nodup (vertices_nodup g)
    rw [← he] at hd hc
    have hn := List.Nodup.of_map _ hd
    refine ⟨q, hn, ?_, ?_, ?_⟩
    · change q.length = size g
      rw [← List.length_map (f := f), he, hp.length_eq, vlength]
    · intro i
      obtain ⟨j, hj, heq⟩ := List.mem_map.mp (show f i ∈ q.map f by
        rw [he, hp.mem_iff]; exact (hf i).1)
      exact hinj heq ▸ hj
    · rw [List.isChain_map, List.isChain_iff_getElem] at hc
      intro j hj
      exact (graph_adj hf _ _).mpr ⟨fun h => by have := hn.getElem_inj_iff.mp h; omega, hc _ hj⟩

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

private theorem target_iff {g : Input} {es : List (ℕ × ℕ)} (hr : represents g es) :
    stronglyChordalSplitHamiltonianPathDec (bitEncode (target g)) = true ↔
      ∃ p, IsHamPath g.n es g.s g.t p := by
  rw [stronglyChordalSplitHamiltonianPathDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq, good, true_and, feasible]
  exact ⟨fun h => unroute hr (contract h), fun ⟨_, h⟩ => expand (route hr h)⟩

/-! ### Comparing unary bounds

`Cslib.Complexity.Karp.UnaryGraph` supplies `Unary`, its arithmetic operations and the
polynomial-time enumeration theorem `polyRange` used for the vertices below.
-/

open MetaMathlibExt Computability
open Cslib.Complexity.Karp.UnaryGraph (Unary polyRange)
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool

private theorem unary_eq {a b : Bits → ℕ} (ha : Unary a) (hb : Unary b) :
    IsPolyTime fun s => decide (a s = b s) := by
  simpa only [BinaryNatEncoding.bitEncode_nat, decode_encodeNat] using polyNatEq ha.binary hb.binary

private theorem unary_lt {a b : Bits → ℕ} (ha : Unary a) (hb : Unary b) :
    IsPolyTime fun s => decide (a s < b s) := by
  simpa only [BinaryNatEncoding.bitEncode_nat, decode_encodeNat] using polyNatLt ha.binary hb.binary

/-! ### Parsing the unary directed-path instance -/

-- An input zero terminates a counter. Replace each one by the two bits for a
-- framed true payload bit, so that frameAt reads the counters by index.
private def frames := scan (fun (_ : Unit) (b : Bool) =>
  ((), if b then [true, true] else [false])) (fun _ => []) ()

private def readNum (s : Bits) (i : ℕ) := (frameAt (bitEncode i) (frames s)).length

-- Emit one mark for every second terminator following the three header counters.
private def mark (q : Fin 5) (b : Bool) : Fin 5 × Bits :=
  if b then (q, []) else match q with
  | 0 => (1, [])
  | 1 => (2, [])
  | 2 => (3, [])
  | 3 => (4, [])
  | 4 => (3, [true])

private def marks := scan mark (fun _ => []) 0

private def parse (s : Bits) : Input where
  s := readNum s 0
  t := readNum s 1
  n := readNum s 2
  m := (marks s).length
  src e := readNum s (3 + 2 * e)
  dst e := readNum s (4 + 2 * e)

private def payload (k : ℕ) := List.replicate k true

private def counters (es : List (ℕ × ℕ)) := es.flatMap fun e => [payload e.1, payload e.2]

private theorem frames_encode (s t n : ℕ) (es : List (ℕ × ℕ)) :
    frames (Path.encodeP s t n es) =
      ((payload s :: payload t :: payload n :: counters es).map delimit).flatten := by
  have cons (i : ℕ) (r : Bits) :
      frames (payload i ++ false :: r) = delimit (payload i) ++ frames r := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change true :: true :: frames (payload i ++ false :: r) =
        true :: true :: (delimit (payload i) ++ frames r)
      rw [ih]
  have edges : frames (edgeBits es) = ((counters es).map delimit).flatten := by
    induction es with
    | nil => rfl
    | cons e l ih =>
      have he : edgeBits (e :: l) =
          payload e.1 ++ false :: (payload e.2 ++ false :: edgeBits l) := by
        simp [edgeBits, payload, List.append_assoc]
      rw [he, cons, cons, ih]
      rfl
  change frames (payload s ++ false :: (payload t ++ false ::
    (payload n ++ false :: edgeBits es))) = _
  rw [cons, cons, cons, edges]
  rfl

private theorem marks_encode (s t n : ℕ) (es : List (ℕ × ℕ)) :
    (marks (Path.encodeP s t n es)).length = es.length := by
  have skip (q : Fin 5) (i : ℕ) (r : Bits) :
      scan mark (fun _ => []) q (List.replicate i true ++ false :: r) =
        (mark q false).2 ++ scan mark (fun _ => []) (mark q false).1 r := by
    induction i with
    | zero => rfl
    | succ i ih => exact ih
  have edges : (scan mark (fun _ => []) 3 (edgeBits es)).length = es.length := by
    induction es with
    | nil => rfl
    | cons e l ih =>
      have he : edgeBits (e :: l) = List.replicate e.1 true ++ false ::
          (List.replicate e.2 true ++ false :: edgeBits l) := by simp [edgeBits, List.append_assoc]
      rw [he, skip, skip]
      exact congrArg Nat.succ ih
  rw [marks, Path.encodeP, encodeE_eq, skip, skip, skip]
  exact edges

private theorem read_encode (s t n : ℕ) (es : List (ℕ × ℕ)) (i : ℕ) :
    readNum (Path.encodeP s t n es) i =
      ((payload s :: payload t :: payload n :: counters es).getD i []).length := by
  simp only [readNum, frames_encode, frameAt, undelimitBlocks_flatten_delimit,
    BinaryNatEncoding.bitEncode_nat, decode_encodeNat]

private theorem parse_represents (s t n : ℕ) (es : List (ℕ × ℕ)) :
    represents (parse (Path.encodeP s t n es)) es := by
  have index (e : ℕ) (he : e < es.length) :
      (counters es).getD (2 * e) [] = payload es[e].1 ∧
      (counters es).getD (2 * e + 1) [] = payload es[e].2 := by
    induction es generalizing e with
    | nil => simp at he
    | cons x l ih =>
      cases e with
      | zero => exact ⟨rfl, rfl⟩
      | succ e =>
        rw [Nat.mul_succ]
        exact ih e (by simpa using he)
  have get (i : ℕ) (hi : i < es.length) :
      readNum (Path.encodeP s t n es) (3 + 2 * i) = es[i].1 ∧
      readNum (Path.encodeP s t n es) (4 + 2 * i) = es[i].2 := by
    rw [read_encode, read_encode, Nat.add_comm 3, Nat.add_comm 4]
    change ((counters es).getD (2 * i) []).length = _ ∧
      ((counters es).getD (2 * i + 1) []).length = _
    rw [(index i hi).1, (index i hi).2]
    simp [payload]
  intro u v
  simp only [parse, marks_encode]
  constructor
  · intro h
    obtain ⟨i, hi, hh⟩ := List.getElem_of_mem h
    exact ⟨i, hi, by rw [(get i hi).1, hh], by rw [(get i hi).2, hh]⟩
  · rintro ⟨i, hi, rfl, rfl⟩
    rw [(get i hi).1, (get i hi).2]
    exact List.getElem_mem _

private theorem unary_read {s : Bits → Bits} (hs : IsPolyTime s) {i : Bits → ℕ} (hi : Unary i) :
    Unary fun y => readNum (s y) (i y) :=
  Unary.length (polyFrameAt hi.binary (hs.comp (polyScan _ _ _)))

private theorem unary_marks {s : Bits → Bits} (hs : IsPolyTime s) :
    Unary fun y => (parse (s y)).m := Unary.length (hs.comp (polyScan mark (fun _ => []) 0))

/-! ### Printing the increasing edges

Each loop visits one constructor at a time. Thus a vertex argument has a fixed tag and a
unary index, even inside the nested loop where the outer index is part of the context.
-/

private inductive PortArg : (Bits → Port) → Prop where
  | node {i} (h : Unary i) : PortArg fun y => Port.node (i y)
  | a {i} (h : Unary i) : PortArg fun y => Port.a (i y)
  | mid {i} (h : Unary i) : PortArg fun y => Port.mid (i y)
  | b {i} (h : Unary i) : PortArg fun y => Port.b (i y)

private inductive VertexArg : (Bits → V) → Prop where
  | first : VertexArg fun _ => V.first
  | last : VertexArg fun _ => V.last
  | cap : VertexArg fun _ => V.cap
  | pin {p} (h : PortArg p) : VertexArg fun y => V.pin (p y)
  | left {p} (h : PortArg p) : VertexArg fun y => V.left (p y)
  | centre {p} (h : PortArg p) : VertexArg fun y => V.centre (p y)
  | right {p} (h : PortArg p) : VertexArg fun y => V.right (p y)
  | anchor {p} (h : PortArg p) : VertexArg fun y => V.anchor (p y)
  | exitV {p} (h : PortArg p) : VertexArg fun y => V.exitV (p y)

private theorem PortArg.lift {p} (h : PortArg p) : PortArg fun y => p (afterFrame y) := by
  cases h <;> constructor <;> apply Unary.lift <;> assumption

private theorem VertexArg.lift {p} (h : VertexArg p) : VertexArg fun y => p (afterFrame y) := by
  cases h <;> constructor <;> apply PortArg.lift <;> assumption

private theorem polyPortEq {p q} (hp : PortArg p) (hq : PortArg q) :
    IsPolyTime fun y => decide (p y = q y) := by
  cases hp <;> cases hq <;>
    simp only [node.injEq, a.injEq, mid.injEq, b.injEq, reduceCtorEq, decide_false] <;>
    first | exact PolyTime.const _ | apply unary_eq <;> assumption

private theorem polyLink {s : Bits → Bits} (hs : IsPolyTime s) {p q} (hp : PortArg p)
    (hq : PortArg q) : IsPolyTime fun y => link (parse (s y)) (p y) (q y) := by
  have ht : Unary (fun y => (parse (s y)).t) := unary_read hs (.const 1)
  have hsrc {i} (hi : Unary i) : Unary (fun y => (parse (s y)).src (i y)) :=
    unary_read hs ((Unary.const 3).add ((Unary.const 2).mul hi))
  have hdst {i} (hi : Unary i) : Unary (fun y => (parse (s y)).dst (i y)) :=
    unary_read hs ((Unary.const 4).add ((Unary.const 2).mul hi))
  cases hp <;> cases hq <;> simp only [link] <;>
    first
    | exact PolyTime.const _
    | apply unary_eq <;> first | assumption | apply hdst; assumption
    | apply combine Bool.or <;> apply unary_eq <;> first | assumption | apply hsrc; assumption

private theorem polyCross {s : Bits → Bits} (hs : IsPolyTime s) {x y} (hx : VertexArg x)
    (hy : VertexArg y) : IsPolyTime fun z => cross (parse (s z)) (x z) (y z) := by
  have hterm {p} (hp : PortArg p) : IsPolyTime fun z => terminal (parse (s z)) (p z) := by
    cases hp with
    | node h => exact unary_eq h (unary_read hs (.const 1))
    | _ => exact PolyTime.const _
  have hstart : PortArg fun z => node (parse (s z)).s := .node (unary_read hs (.const 0))
  cases hx <;> cases hy <;> first
    | exact PolyTime.const _
    | apply polyPortEq <;> assumption
    | apply hterm; assumption
    | apply polyLink hs <;> assumption

private theorem polyAdj {s : Bits → Bits} (hs : IsPolyTime s) {x y} (hx : VertexArg x)
    (hy : VertexArg y) : IsPolyTime fun z => adj (parse (s z)) (x z) (y z) := by
  have h {v} (hv : VertexArg v) : IsPolyTime fun z => clique (v z) := by
    cases hv <;> exact PolyTime.const _
  exact combine Bool.or (combine Bool.or (combine Bool.and (h hx) (h hy))
    (polyCross hs hx hy)) (polyCross hs hy hx)

private theorem polyLabel {s : Bits → Bits} (hs : IsPolyTime s) {x} (hx : VertexArg x) :
    Unary fun y => label (parse (s y)) (x y) := by
  have hn := unary_read hs (Unary.const 2)
  have h {p} (hp : PortArg p) : Unary fun y => number (parse (s y)) (p y) := by
    cases hp with
    | node hi => exact hi
    | a hi => exact hn.add ((Unary.const 3).mul hi)
    | mid hi => exact (hn.add ((Unary.const 3).mul hi)).add (.const 1)
    | b hi => exact (hn.add ((Unary.const 3).mul hi)).add (.const 2)
  cases hx <;> simp only [label] <;> first
    | exact Unary.const _
    | apply Unary.add _ (Unary.const _); apply Unary.mul (Unary.const 6); apply h; assumption

private theorem polyVertices {s : Bits → Bits} (hs : IsPolyTime s) {body : Bits → V → Bits}
    (h : ∀ v, VertexArg v → IsPolyTime (fun y => body (afterFrame y) (v y))) :
    IsPolyTime fun x => (vertices (parse (s x))).flatMap (body x) := by
  have hc (v : V) (hv : VertexArg fun _ => v) : IsPolyTime fun y => body y v := by
    simpa only [Function.comp_def, afterFrame_delimit] using
      (polyPack (PolyTime.const []) PolyTime.polyId).comp (h _ hv)
  have hb {p} (hp : PortArg p) : IsPolyTime fun y =>
      (block (p y)).flatMap (body (afterFrame y)) :=
    polyAppend (h _ (.pin hp)) (polyAppend (h _ (.left hp)) (polyAppend (h _ (.centre hp))
      (polyAppend (h _ (.right hp)) (polyAppend (h _ (.anchor hp))
        (polyAppend (h _ (.exitV hp)) (PolyTime.const []))))))
  have hv := Unary.length polyFirstFrame
  have hn : Unary (fun y => (parse (s y)).n) := unary_read hs (.const 2)
  simp only [vertices, ports, List.flatMap_cons, List.flatMap_append, List.flatMap_map,
    List.flatMap_assoc]
  apply polyAppend (hc first .first)
  apply polyAppend (hc last .last)
  apply polyAppend (hc cap .cap)
  apply polyAppend
  · apply polyRange hn
    exact hb (.node hv)
  · apply polyRange (unary_marks hs)
    exact polyAppend (hb (.a hv)) (polyAppend (hb (.mid hv)) (polyAppend (hb (.b hv))
      (PolyTime.const [])))

private def emit (g : Input) (x y : V) : Bits :=
  if keep g (x, y) then delimit (bitEncode (label g x, label g y)) else []

private theorem encode_edges (g : Input) : bitEncode (target g).2 =
    (vertices g).flatMap (fun x => (vertices g).flatMap (emit g x)) := by
  have key (l : List (V × V)) : bitEncode ((l.filter (keep g)).map (Prod.map (label g) (label g))) =
      l.flatMap (fun e => emit g e.1 e.2) := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      rw [List.filter_cons, List.flatMap_cons]
      unfold emit
      split
      · rw [List.map_cons, Cslib.Complexity.DenseSAT.Converter.bitEncode_cons, ih]; rfl
      · exact ih
  change bitEncode ((((vertices g).product (vertices g)).filter (keep g)).map _) = _
  rw [key]
  simp only [List.product, List.flatMap_assoc, List.flatMap_map]

private def convertPath (x : Bits) := bitEncode (target (parse x))

private theorem convert_poly : IsPolyTime convertPath := by
  have hn := unary_read PolyTime.polyId (Unary.const 2)
  have hm := (Unary.const 3).mul (unary_marks PolyTime.polyId)
  have hsize : Unary (fun x => size (parse x)) :=
    ((Unary.const 6).mul (hn.add hm)).add (.const 3)
  change IsPolyTime fun x => delimit (bitEncode (size (parse x))) ++ bitEncode (target (parse x)).2
  apply polyPack hsize.binary
  simp_rw [encode_edges]
  apply polyVertices PolyTime.polyId
  intro u hu
  apply polyVertices polyAfterFrame
  intro v hv
  have hs := polyAfterFrame.comp polyAfterFrame
  have hi := polyLabel hs hu.lift
  have hj := polyLabel hs hv
  exact polyIte (combine Bool.and (unary_lt hi hj) (polyAdj hs hu.lift hv))
    ((polyPack hi.binary hj.binary).comp polyDelimit) (PolyTime.const [])

private theorem convert_correct (s t n : ℕ) (es : List (ℕ × ℕ)) :
    hamPathDec (Path.encodeP s t n es) =
      stronglyChordalSplitHamiltonianPathDec (convertPath (Path.encodeP s t n es)) := by
  rw [Bool.eq_iff_iff, hamPathDec_encodeP, convertPath, target_iff (parse_represents s t n es)]
  simp only [parse, read_encode]
  change (∃ p, IsHamPath n es s t p) ↔
    ∃ p, IsHamPath (payload n).length es (payload s).length (payload t).length p
  simp [payload]

/-- **SAT reduces to HAMILTONIAN PATH on strongly chordal split graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

Source: [H. Müller, *Hamiltonian circuits in chordal bipartite graphs*
(abstract)][muller1996hamiltonian] (not read; unverified) for the restricted problem;
[M. R. Garey and D. S. Johnson, *Computers and Intractability*
(problem GT39)][garey1979computers] (not read; unverified) for the unrestricted problem.
The reduction is derived here. -/
public theorem satDec_polyManyOneRed_stronglyChordalSplitHamiltonianPath :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec stronglyChordalSplitHamiltonianPathDec := by
  refine ⟨convertPath ∘ reduceHam, isPolyTime_reduceHam.comp convert_poly, fun x => ?_⟩
  rw [satDec_eq_hamPathDec_reduceHam, Function.comp_apply]
  unfold reduceHam
  split <;> exact convert_correct _ _ _ _

end MetaMathlibExt.Complexity.NPComplete.StronglyChordalSplitHamiltonianPath
