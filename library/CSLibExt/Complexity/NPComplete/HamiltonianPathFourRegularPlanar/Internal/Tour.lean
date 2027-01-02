/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianPathFourRegularPlanar.Internal.Root
public import CSLibExt.Complexity.NPComplete.LineGraphHamiltonianPathDefs
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle

/-!
# From a Hamiltonian path to a Hamiltonian circuit

A Hamiltonian path of the line graph of the expanded graph is an order of the edges of the expanded
graph in which consecutive edges share an end. We show that the cubic graph is Hamiltonian if there
is such an order (`IsRoot.hamiltonian_of_path`).

The order starts in one block and ends in the other one (`IsRoot.exists_middle`). The entries in
between describe a closed trail in the cubic graph that visits every vertex (`exists_walk`), and
such a trail is a Hamiltonian circuit (`hamiltonian_of_trail`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathFourRegularPlanar.Internal

open Cslib.Complexity.Karp (edgeGraph)
open LineGraphHamiltonianPath (ShareEndpoint)

/-! ### Closed trails in graphs of maximum degree three -/

section Trail

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

-- The edges of a walk at the vertex `x`.
private theorem countP_edges {u v : V} (p : G.Walk u v) (x : V) : p.edges.countP (x ∈ ·) =
    p.support.dropLast.count x + p.support.tail.count x := by
  induction p with
  | nil => simp
  | @cons u w v h p ih =>
    have h₁ : p.support.count x = p.support.tail.count x + if w = x then 1 else 0 := by
      conv_lhs => rw [← p.cons_tail_support, List.count_cons]
      simp only [beq_iff_eq]
    rw [SimpleGraph.Walk.edges_cons, List.countP_cons, ih, SimpleGraph.Walk.support_cons,
      List.dropLast_cons_of_ne_nil p.support_ne_nil, List.count_cons, List.tail_cons, h₁]
    have := h.ne
    simp only [Sym2.mem_iff, decide_eq_true_eq, beq_iff_eq, @eq_comm _ x]
    split_ifs <;> simp_all <;> omega

-- A closed trail uses at most two edges at every vertex, so it visits no vertex twice.
private theorem hamiltonian_of_trail [Fintype V] [DecidableRel G.Adj] {v : V} (p : G.Walk v v)
    (hp : p.edges.Nodup) (hs : ∀ w, w ∈ p.support) (h3 : 3 ≤ Fintype.card V)
    (hd : ∀ w, G.degree w ≤ 3) : G.IsHamiltonian := by
  have count_le (x : V) : p.support.tail.count x ≤ 1 := by
    have h₁ : p.support.dropLast.count x = p.support.tail.count x := by
      have h₂ := congrArg (List.count x) (List.dropLast_append_getLast p.support_ne_nil)
      have h₃ := congrArg (List.count x) p.cons_tail_support
      rw [List.count_append, SimpleGraph.Walk.getLast_support] at h₂
      rw [List.count_cons] at h₃
      simp only [List.count_cons, List.count_nil] at h₂
      omega
    have h₂ : p.edges.countP (x ∈ ·) ≤ 3 := by
      refine le_trans ?_ (hd x)
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hp.filter _),
        ← SimpleGraph.card_incidenceFinset_eq_degree]
      refine Finset.card_le_card fun e he => ?_
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he
      exact SimpleGraph.mem_incidenceFinset.2 ⟨p.edges_subset_edgeSet he.1, he.2⟩
    have := countP_edges p x
    omega
  have hn : p.support.tail.Nodup := List.nodup_iff_count_le_one.2 count_le
  have hne : ¬p.Nil := by
    intro h
    have : ∀ w, w = v := fun w => by simpa [SimpleGraph.Walk.nil_iff_support_eq.1 h] using hs w
    have := Fintype.card_le_one_iff.2 fun a b => (this a).trans (this b).symm
    omega
  have hm (w : V) : w ∈ p.support.tail := by
    rcases (p.mem_support_iff).1 (hs w) with rfl | h
    · exact p.end_mem_tail_support hne
    · exact h
  refine .of_cyclic_list G p.support p.support_ne_nil (by simp) p.isChain_adj_support hn hm ?_
  have := Fintype.card_le_of_surjective (fun i : Fin p.support.tail.length => p.support.tail[i])
    fun w => by
      obtain ⟨i, hi, h⟩ := List.getElem_of_mem (hm w)
      exact ⟨⟨i, hi⟩, h⟩
  rw [Fintype.card_fin, List.length_tail] at this
  omega

-- Suppose that the entries of a list have labels in `V`, or are edges of `G` without a label, so
-- that neighbors have the same label or one is an edge at the label of the other. Then the list
-- describes a walk between the first and the last label.
omit [DecidableEq V] in
private theorem exists_walk {X : Type*} {R : X → X → Prop} {lab : X → Option V} {ext : X → Sym2 V}
    (h₁ : ∀ x y v w, R x y → lab x = some v → lab y = some w → v = w)
    (h₂ : ∀ x y, R x y → lab x = none → lab y ≠ none)
    (h₃ : ∀ x y v, R x y ∨ R y x → lab x = some v → lab y = none → v ∈ ext y)
    {v w : V} (l : List X) (h₄ : ∀ x ∈ l, lab x = none → ext x ∈ G.edgeSet) (hc : l.IsChain R)
    (hv : ∃ x ∈ l.head?, lab x = some v) (hw : ∃ x ∈ l.getLast?, lab x = some w) :
    ∃ p : G.Walk v w, p.edges.Sublist ((l.filter (lab · = none)).map ext) ∧
      ∀ x ∈ l, ∀ u, lab x = some u → u ∈ p.support := by
  induction hn : l.length using Nat.strong_induction_on generalizing l v with
  | ind n ih =>
    subst hn
    match l with
    | [] => simp at hv
    | [x] =>
      obtain rfl : v = w := by simp_all
      refine ⟨.nil, by simp, fun y hy u hu => ?_⟩
      simp_all
    | x :: y :: l =>
      have hx : lab x = some v := by simpa using hv
      obtain ⟨hxy, hc'⟩ := List.isChain_cons_cons.1 hc
      cases hy : lab y with
      | some v' =>
        obtain rfl := h₁ x y v v' hxy hx hy
        obtain ⟨p, hp, hs⟩ := ih (y :: l).length (by simp) (y :: l)
          (fun t ht => h₄ t (List.mem_cons_of_mem _ ht)) hc' (by simpa) (by simpa using hw) rfl
        refine ⟨p, by simpa [hx] using hp, fun z hz u hu => ?_⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · obtain rfl : v = u := by simpa [hx] using hu
          exact p.start_mem_support
        · exact hs z hz u hu
      | none =>
        match l with
        | [] => simp [hy] at hw
        | z :: l =>
          obtain ⟨hyz, hc''⟩ := List.isChain_cons_cons.1 hc'
          obtain ⟨v', hz⟩ := Option.ne_none_iff_exists'.1 (h₂ y z hyz hy)
          obtain ⟨p, hp, hs⟩ := ih (z :: l).length (by simp) (z :: l)
            (fun t ht => h₄ t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))) hc'' (by simpa)
            (by simpa using hw) rfl
          have hv₁ := h₃ x y v (.inl hxy) hx hy
          have hv₂ := h₃ z y v' (.inr hyz) hz hy
          by_cases hvv : v = v'
          · subst hvv
            refine ⟨p, ?_, fun t ht u hu => ?_⟩
            · simp only [List.filter_cons, hx, hy, reduceCtorEq, decide_false, decide_true,
                ↓reduceIte, Bool.false_eq_true, List.map_cons]
              simpa [List.filter_cons] using hp.cons _
            · simp only [List.mem_cons] at ht
              rcases ht with rfl | rfl | ht
              · obtain rfl : v = u := by simpa [hx] using hu
                exact p.start_mem_support
              · simp [hy] at hu
              · exact hs t (by simpa using ht) u hu
          · have he : ext y = s(v, v') := (Sym2.mem_and_mem_iff hvv).1 ⟨hv₁, hv₂⟩
            have hG : G.Adj v v' := by have := h₄ y (by simp) hy; rwa [he] at this
            refine ⟨.cons hG p, ?_, fun t ht u hu => ?_⟩
            · simp only [List.filter_cons, hx, hy, reduceCtorEq, decide_false, decide_true,
                ↓reduceIte, Bool.false_eq_true, List.map_cons, SimpleGraph.Walk.edges_cons, he]
              refine List.Sublist.cons_cons _ ?_
              simpa [List.filter_cons] using hp
            · simp only [List.mem_cons] at ht
              rw [SimpleGraph.Walk.support_cons, List.mem_cons]
              rcases ht with rfl | rfl | ht
              · obtain rfl : v = u := by simpa [hx] using hu
                exact .inl rfl
              · simp [hy] at hu
              · exact .inr (hs t (by simpa using ht) u hu)

end Trail

/-! ### From a path to a circuit -/

-- A property that neighbors share, except at one entry, is constant before and after this entry.
private theorem const_of_chain {α : Type*} {S : α → α → Prop} {l p q : List α} {c : α}
    {P : α → Prop} (hl : l = p ++ c :: q) (hn : l.Nodup) (hc : l.IsChain S)
    (hP : ∀ x ∈ l, ∀ y ∈ l, x ≠ c → y ≠ c → S x y → (P x ↔ P y)) :
    ((∀ x ∈ p, P x) ∨ ∀ x ∈ p, ¬P x) ∧ ((∀ x ∈ q, P x) ∨ ∀ x ∈ q, ¬P x) := by
  have key (l' : List α) (h : l'.IsChain S) (hs : ∀ x ∈ l', x ∈ l ∧ x ≠ c) :
      (∀ x ∈ l', P x) ∨ ∀ x ∈ l', ¬P x := by
    induction l' with
    | nil => exact .inl (by simp)
    | cons x l' ih =>
      cases l' with
      | nil => simpa using em (P x)
      | cons y l' =>
        obtain ⟨h₁, h₂⟩ := List.isChain_cons_cons.1 h
        have h₃ := hP x (hs x (by simp)).1 y (hs y (by simp)).1 (hs x (by simp)).2
          (hs y (by simp)).2 h₁
        refine (ih h₂ fun z hz => hs z (List.mem_cons_of_mem _ hz)).imp (fun h₄ => ?_) fun h₄ => ?_
        · exact List.forall_mem_cons.2 ⟨h₃.2 (h₄ y (by simp)), h₄⟩
        · exact List.forall_mem_cons.2 ⟨fun h₅ => h₄ y (by simp) (h₃.1 h₅), h₄⟩
  subst hl
  obtain ⟨-, h₂, h₃⟩ := List.nodup_append.1 hn
  obtain ⟨h₄, h₅, -⟩ := List.isChain_append.1 hc
  refine ⟨key p h₄ fun x hx => ⟨by simp [hx], h₃ x hx c (by simp)⟩,
    key q h₅.tail fun x hx => ⟨by simp [hx], ?_⟩⟩
  rintro rfl
  exact (List.nodup_cons.1 h₂).1 hx

private theorem gadget_classify {a b g : ℕ} : ∀ e ∈ gadget a b g, e.2 ≤ g + 1 ∨
    (e.1 = g ∧ e.2 = g + 2) ∨ (g + 2 ≤ e.1 ∧ e.2 ≤ g + 6) ∨ (e.1 = g + 1 ∧ e.2 = g + 7) ∨
      g + 7 ≤ e.1 := by
  simp only [gadget, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true,
    true_and, true_or, or_true]
  omega

variable {n : ℕ} {es : List (ℕ × ℕ)} {a b : ℕ} {r : List (ℕ × ℕ)} (hr : IsRoot es a b r)

include hr

-- An edge of the expanded graph is old or one of the first three edges of the gadget, or it lies in
-- a block, or it leads to a block.
private theorem IsRoot.classify {e : ℕ × ℕ} (he : e ∈ r) : e.1 < e.2 ∧ (e.2 ≤ 2 * es.length + 1 ∨
    (e.1 = 2 * es.length ∧ e.2 = 2 * es.length + 2) ∨
    (2 * es.length + 2 ≤ e.1 ∧ e.2 ≤ 2 * es.length + 6) ∨
    (e.1 = 2 * es.length + 1 ∧ e.2 = 2 * es.length + 7) ∨ 2 * es.length + 7 ≤ e.1) := by
  refine ⟨hr.lt_of_mem he, ?_⟩
  rcases (hr.mem e).1 he with h | h | h
  · have := mem_old.1 h
    omega
  · have := (mem_triangles.1 h.1).2.1
    omega
  · exact gadget_classify e h

-- A Hamiltonian path starts in one block and ends in the other one.
private theorem IsRoot.exists_middle {l : List (ℕ × ℕ)} (hp : l.Perm r)
    (hc : l.IsChain ShareEndpoint) : ∃ q : List (ℕ × ℕ), q.Nodup ∧
      (∀ e, e ∈ q ↔ e ∈ r ∧ e.2 ≤ 2 * es.length + 1) ∧
      ((2 * es.length, 2 * es.length + 2) :: q ++
        [(2 * es.length + 1, 2 * es.length + 7)]).IsChain ShareEndpoint := by
  have mem {e} (he : e ∈ gadget a b (2 * es.length)) : e ∈ r := (hr.mem e).2 (.inr (.inr he))
  have m₁ : (2 * es.length, 2 * es.length + 2) ∈ r := mem (by simp [gadget])
  have m₂ : (2 * es.length + 1, 2 * es.length + 7) ∈ r := mem (by simp [gadget])
  have m₃ : (2 * es.length + 2, 2 * es.length + 3) ∈ r := mem (by simp [gadget])
  have m₄ : (2 * es.length + 7, 2 * es.length + 8) ∈ r := mem (by simp [gadget])
  let P (e : ℕ × ℕ) : Prop := 2 * es.length + 2 ≤ e.1 ∧ e.2 ≤ 2 * es.length + 6
  let Q (e : ℕ × ℕ) : Prop := 2 * es.length + 7 ≤ e.1
  have hP : ∀ x ∈ r, ∀ y ∈ r, x ≠ (2 * es.length, 2 * es.length + 2) →
      y ≠ (2 * es.length, 2 * es.length + 2) → ShareEndpoint x y → (P x ↔ P y) := by
    intro x hx y hy h₁ h₂ h₃
    have := hr.classify hx
    have := hr.classify hy
    rw [ne_eq, Prod.ext_iff] at h₁ h₂
    simp only [P, ShareEndpoint] at *
    omega
  have hQ : ∀ x ∈ r, ∀ y ∈ r, x ≠ (2 * es.length + 1, 2 * es.length + 7) →
      y ≠ (2 * es.length + 1, 2 * es.length + 7) → ShareEndpoint x y → (Q x ↔ Q y) := by
    intro x hx y hy h₁ h₂ h₃
    have := hr.classify hx
    have := hr.classify hy
    rw [ne_eq, Prod.ext_iff] at h₁ h₂
    simp only [Q, ShareEndpoint] at *
    omega
  -- we may assume that the first block comes first
  wlog hl : ∃ p q, l = p ++ (2 * es.length, 2 * es.length + 2) :: q ∧ (∀ x ∈ p, P x) ∧
      ∀ x ∈ q, ¬P x generalizing l
  · refine this (l.reverse_perm.trans hp) (List.isChain_reverse.2 (hc.imp fun x y h => ?_)) ?_
    · simp only [ShareEndpoint] at h ⊢
      omega
    · obtain ⟨p, q, hpq⟩ := List.append_of_mem (hp.mem_iff.2 m₁)
      have h₁ := const_of_chain hpq (hp.nodup_iff.2 hr.nodup) hc fun x hx y hy =>
        hP x (hp.mem_iff.1 hx) y (hp.mem_iff.1 hy)
      have h₂ := hp.mem_iff.2 m₃
      have h₃ := hp.mem_iff.2 m₄
      have h₄ : P (2 * es.length + 2, 2 * es.length + 3) := by simp only [P]; omega
      have h₅ : ¬P (2 * es.length + 7, 2 * es.length + 8) := by simp only [P]; omega
      rw [hpq, List.mem_append, List.mem_cons, Prod.mk.injEq] at h₂ h₃
      have h₆ : (2 * es.length + 2, 2 * es.length + 3) ∈ p ∨
          (2 * es.length + 2, 2 * es.length + 3) ∈ q := by
        rcases h₂ with h | h | h
        exacts [.inl h, by omega, .inr h]
      have h₇ : (2 * es.length + 7, 2 * es.length + 8) ∈ p ∨
          (2 * es.length + 7, 2 * es.length + 8) ∈ q := by
        rcases h₃ with h | h | h
        exacts [.inl h, by omega, .inr h]
      rcases h₁ with ⟨h₈ | h₈, h₉ | h₉⟩
      · exact absurd (h₇.elim (h₈ _) (h₉ _)) h₅
      · exact absurd ⟨p, q, hpq, h₈, h₉⟩ hl
      · refine ⟨q.reverse, p.reverse, by simp [hpq], fun x hx => h₉ x (List.mem_reverse.1 hx),
          fun x hx => h₈ x (List.mem_reverse.1 hx)⟩
      · exact absurd h₄ (h₆.elim (h₈ _) (h₉ _))
  obtain ⟨p, q, rfl, h₁, h₂⟩ := hl
  have hn := hp.nodup_iff.2 hr.nodup
  -- split again at the edge that leads to the second block
  have h₃ : (2 * es.length + 1, 2 * es.length + 7) ∈ q := by
    have h₃ := hp.mem_iff.2 m₂
    rw [List.mem_append, List.mem_cons, Prod.mk.injEq] at h₃
    rcases h₃ with h | h | h
    · have := (h₁ _ h).1
      dsimp only at this
      omega
    · omega
    · exact h
  obtain ⟨q₁, q₂, rfl⟩ := List.append_of_mem h₃
  have h₄ : p ++ (2 * es.length, 2 * es.length + 2) :: (q₁ ++
      (2 * es.length + 1, 2 * es.length + 7) :: q₂) =
        (p ++ (2 * es.length, 2 * es.length + 2) :: q₁) ++
          (2 * es.length + 1, 2 * es.length + 7) :: q₂ := by simp
  have h₅ := const_of_chain h₄ hn hc fun x hx y hy => hQ x (hp.mem_iff.1 hx) y (hp.mem_iff.1 hy)
  have h₆ : ∀ x ∈ p ++ (2 * es.length, 2 * es.length + 2) :: q₁, ¬Q x := by
    refine h₅.1.resolve_left fun h => ?_
    have := h _ (List.mem_append_right _ List.mem_cons_self)
    simp only [Q] at this
    omega
  have h₇ : ∀ x ∈ q₂, Q x := by
    refine h₅.2.resolve_right fun h => ?_
    have h₇ := hp.mem_iff.2 m₄
    rw [h₄, List.mem_append, List.mem_cons, Prod.mk.injEq] at h₇
    have h₈ : Q (2 * es.length + 7, 2 * es.length + 8) := by simp only [Q]; omega
    rcases h₇ with h' | h' | h'
    exacts [h₆ _ h' h₈, by omega, h _ h' h₈]
  refine ⟨q₁, ?_, fun e => ⟨fun he => ?_, fun ⟨he, he'⟩ => ?_⟩, ?_⟩
  · exact (List.nodup_append.1 (List.nodup_cons.1 (List.nodup_append.1 hn).2.1).2).1
  · have he' : e ∈ r := hp.mem_iff.1 (by simp [he])
    refine ⟨he', ?_⟩
    have h₈ := hr.classify he'
    have h₉ : ¬P e := h₂ e (by simp [he])
    have h₁₀ : ¬Q e := h₆ e (by simp [he])
    have h₁₁ : e ≠ (2 * es.length, 2 * es.length + 2) := by
      rintro rfl
      exact (List.nodup_cons.1 (List.nodup_append.1 hn).2.1).1 (by simp [he])
    have h₁₂ : e ≠ (2 * es.length + 1, 2 * es.length + 7) := by
      rintro rfl
      rw [h₄] at hn
      exact (List.nodup_append.1 hn).2.2 _ (by simp [he]) _ List.mem_cons_self rfl
    rw [ne_eq, Prod.ext_iff] at h₁₁ h₁₂
    simp only [P, Q] at h₉ h₁₀
    omega
  · have h₈ := hp.mem_iff.2 he
    have h₉ := hr.lt_of_mem he
    rw [h₄, List.mem_append, List.mem_append, List.mem_cons, List.mem_cons, Prod.ext_iff,
      Prod.ext_iff] at h₈
    rcases h₈ with (h | h | h) | h | h
    · have := (h₁ _ h).1
      omega
    · omega
    · exact h
    · omega
    · have := h₇ _ h
      simp only [Q] at this
      omega
  · exact hc.infix ⟨p, q₂, by simp⟩

-- If the edges of the expanded graph of a simple cubic graph have an order in which consecutive
-- edges share an end, then the cubic graph is Hamiltonian.
open Classical in
public theorem IsRoot.hamiltonian_of_path (hw : Simple n es)
    (h3 : (edgeGraph n es).IsRegularOfDegree 3) {l : List (ℕ × ℕ)} (hp : l.Perm r)
    (hc : l.IsChain ShareEndpoint) : (edgeGraph n es).IsHamiltonian := by
  obtain ⟨q, hn, hq, hc⟩ := hr.exists_middle hp hc
  have hab := mem_triangles.1 hr.special
  have ha : a < 2 * es.length := hab.1.trans hab.2.1
  let v₀ : Fin n := ⟨start es a, start_lt hw ha⟩
  let vx : ℕ → Fin n := vertex hw v₀
  have vx_lt {d} (hd : d < 2 * es.length) : (vx d : ℕ) = start es d := vertex_lt hw hd
  have vx_ge {d} (hd : 2 * es.length ≤ d) : vx d = v₀ := vertex_ge hw hd
  -- the edges of the triangle at a vertex are labeled with this vertex, and the first three edges
  -- of the gadget with the start of `a` and `b`
  let lab (e : ℕ × ℕ) : Option (Fin n) := if vx e.1 = vx e.2 then some (vx e.1) else none
  let ext (e : ℕ × ℕ) : Sym2 (Fin n) := s(vx e.1, vx e.2)
  have lab_some {e v} (h : lab e = some v) : vx e.1 = v ∧ vx e.2 = v := by
    simp only [lab] at h
    split_ifs at h with h'
    obtain rfl := Option.some.inj h
    exact ⟨rfl, h'.symm⟩
  have lab_none {e} (h : lab e = none) : vx e.1 ≠ vx e.2 := by
    simpa [lab] using h
  -- the entries without a label are the old edges
  have old {e} (he : e ∈ q) (h : lab e = none) : e.1 < es.length ∧ e.2 = es.length + e.1 := by
    refine mem_old.1 (((hr.mem e).1 ((hq e).1 he).1).resolve_right ?_)
    rintro (⟨h', -⟩ | h')
    · obtain ⟨h₁, h₂, h₃⟩ := mem_triangles.1 h'
      exact lab_none h (Fin.ext (by rw [vx_lt (h₁.trans h₂), vx_lt h₂, h₃]))
    · obtain ⟨h₁, h₂⟩ := gadget_ends e h'
      refine lab_none h ((vx_ge h₂).symm ▸ ?_)
      rcases h₁ with h₁ | h₁ | h₁
      · rw [h₁]
        exact Fin.ext (vx_lt ha)
      · rw [h₁]
        exact Fin.ext ((vx_lt hab.2.1).trans hab.2.2.symm)
      · exact vx_ge h₁
  let R (x y : ℕ × ℕ) : Prop := ShareEndpoint x y ∧ x ∈ q ∧ y ∈ q ∧ x ≠ y
  have hR : q.IsChain R := by
    have h := (List.isChain_append.1 hc).1.tail
    rw [List.tail_cons, List.isChain_iff_getElem] at h
    refine List.isChain_iff_getElem.2 fun i hi => ⟨h i hi, List.getElem_mem _, List.getElem_mem _,
      fun h' => ?_⟩
    have := hn.getElem_inj_iff.1 h'
    omega
  have common {x y v} (h : ShareEndpoint x y ∨ ShareEndpoint y x) (hx : lab x = some v) :
      vx y.1 = v ∨ vx y.2 = v := by
    obtain ⟨h₁, h₂⟩ := lab_some hx
    rcases h with (h | h | h | h) | h | h | h | h <;> replace h := congrArg vx h
    exacts [.inl (h.symm.trans h₁), .inr (h.symm.trans h₁), .inl (h.symm.trans h₂),
      .inr (h.symm.trans h₂), .inl (h.trans h₁), .inl (h.trans h₂), .inr (h.trans h₁),
      .inr (h.trans h₂)]
  have hq₀ : (a, 2 * es.length) ∈ q :=
    (hq _).2 ⟨(hr.mem _).2 (.inr (.inr (by simp [gadget]))), by dsimp only; omega⟩
  -- the entries next to the two blocks belong to the gadget
  have new {e} (he : e ∈ q) (h : 2 * es.length ≤ e.2) : lab e = some v₀ := by
    cases h' : lab e with
    | none => have := old he h'; omega
    | some v => rw [← (lab_some h').2, vx_ge h]
  obtain ⟨p, hp₁, hp₂⟩ : ∃ p : (edgeGraph n es).Walk v₀ v₀,
      p.edges.Sublist ((q.filter (lab · = none)).map ext) ∧
        ∀ x ∈ q, ∀ u, lab x = some u → u ∈ p.support := by
    refine exists_walk (R := R) ?_ ?_ ?_ q ?_ hR ?_ ?_
    · intro x y v w h hx hy
      rcases common (.inl h.1) hx with h' | h'
      · exact h'.symm.trans (lab_some hy).1
      · exact h'.symm.trans (lab_some hy).2
    · intro x y ⟨h, hx, hy, hne⟩ hx' hy'
      have h₁ := old hx hx'
      have h₂ := old hy hy'
      refine hne (Prod.ext ?_ ?_) <;> simp only [ShareEndpoint] at h <;> omega
    · intro x y v h hx hy
      exact Sym2.mem_iff.2 ((common (h.imp And.left And.left) hx).imp Eq.symm Eq.symm)
    · intro e he h
      obtain ⟨h₁, h₂⟩ := old he h
      refine (adj_iff hw).2 ⟨e.1, by omega, (vx_lt (by omega)).symm, ?_⟩
      rw [vx_lt (by omega), op, ite_eq_left h₁, h₂]
    · obtain ⟨x, q', rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hq₀)
      refine ⟨x, rfl, new (by simp) ?_⟩
      have h₁ := (List.isChain_cons_cons.1 hc).1
      have h₂ := hr.lt_of_mem ((hq x).1 (by simp)).1
      have h₃ := ((hq x).1 (by simp)).2
      simp only [ShareEndpoint] at h₁
      omega
    · obtain ⟨q', x, rfl⟩ := q.eq_nil_or_concat'.resolve_left (List.ne_nil_of_mem hq₀)
      refine ⟨x, by simp, new (by simp) ?_⟩
      rw [← List.cons_append] at hc
      have h₁ := (List.isChain_append.1 hc).2.2 x List.getLast?_concat _ rfl
      have h₂ := hr.lt_of_mem ((hq x).1 (by simp)).1
      have h₃ := ((hq x).1 (by simp)).2
      simp only [ShareEndpoint] at h₁
      omega
  refine hamiltonian_of_trail p (hp₁.nodup ?_) (fun w => ?_) ?_ fun w => (h3 w).le
  · refine (hn.filter _).map_on fun x hx y hy h => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at hx hy
    obtain ⟨h₁, h₂⟩ := old hx.1 hx.2
    obtain ⟨h₃, h₄⟩ := old hy.1 hy.2
    have o₁ : op es x.1 = x.2 := by rw [op, ite_eq_left h₁, h₂]
    have o₂ : op es y.1 = y.2 := by rw [op, ite_eq_left h₃, h₄]
    rcases Sym2.eq_iff.1 h with ⟨h₅, h₆⟩ | ⟨h₅, h₆⟩ <;>
      rw [Fin.ext_iff, vx_lt (by omega), vx_lt (by omega)] at h₅ h₆
    · have := dart_inj hw (d := x.1) (d' := y.1) (by omega) (by omega) h₅ (by rwa [o₁, o₂])
      exact Prod.ext this (by omega)
    · have := dart_inj hw (d := x.1) (d' := y.2) (by omega) (by omega) h₅
        (by rwa [o₁, ← o₂, op_op (by omega)])
      omega
  · by_cases hw₀ : w = v₀
    · exact hw₀ ▸ p.start_mem_support
    obtain ⟨u, hu⟩ := exists_darts hw h3
    -- an edge of the triangle at `w` that leads from `d` to `d'`
    have key (d d' : ℕ) (hd : ∃ i, u w i = d) (hd' : ∃ i, u w i = d') (h : d < d') :
        w ∈ p.support := by
      obtain ⟨h₁, h₂⟩ := ((hu w).2 d).2 hd
      obtain ⟨h₃, h₄⟩ := ((hu w).2 d').2 hd'
      refine hp₂ (d, d') ((hq _).2 ⟨(hr.mem _).2 (.inr (.inl ⟨mem_triangles.2
        ⟨h, h₃, h₂.trans h₄.symm⟩, fun h' => hw₀ (Fin.ext ?_)⟩)), by dsimp only; omega⟩) w ?_
      · rw [← h₂, (Prod.mk.inj h').1]
      · have h₅ : vx d = w := Fin.ext ((vx_lt h₁).trans h₂)
        have h₆ : vx d' = w := Fin.ext ((vx_lt h₃).trans h₄)
        simp only [lab, h₅, h₆, ↓reduceIte]
    rcases lt_or_gt_of_ne ((hu w).1.ne (by decide : (0 : Fin 3) ≠ 1)) with h | h
    · exact key _ _ ⟨0, rfl⟩ ⟨1, rfl⟩ h
    · exact key _ _ ⟨1, rfl⟩ ⟨0, rfl⟩ h
  · have := (edgeGraph n es).degree_lt_card_verts v₀
    rw [h3 v₀] at this
    exact this.le

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathFourRegularPlanar.Internal
