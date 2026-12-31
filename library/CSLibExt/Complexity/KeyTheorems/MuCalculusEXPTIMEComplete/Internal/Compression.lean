/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
import Mathlib.Data.List.Shortlex
import Mathlib.Order.Lattice.Nat

/-!
# Compressing well-founded ranks to bounded natural numbers

Let maps `next · k` act on a set whose points `x` carry a label from a finite set and a rank `r x p`
in a well-order for each of finitely many `p`. Then points can be chosen, with ranks in the natural
numbers below an explicit bound, such that the maps still act on them with the right labels
(`exists_finite_ranks`). At a chosen point both `≤` and `<` between ranks are preserved. Across a
map only inequalities of the form `r (next x k) p' ≤ r x p` are preserved.
-/

public section

namespace MetaMathlibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete.Internal

open Relation

/-! ### Closed walks -/

section Walks

variable {V : Type*} {E : V → V → Prop} {v : V}

/-- The points on closed walks through `v`. -/
private def Cyc (E : V → V → Prop) (v u : V) : Prop :=
  ReflTransGen E v u ∧ ReflTransGen E u v

/-- A property that passes along the edges between points on closed walks through `v` holds at all
of these points if it holds at one of them. -/
private theorem Cyc.of_edges {P : V → Prop}
    (h : ∀ u u', Cyc E v u → Cyc E v u' → E u u' → P u → P u') {u₁ u₂ : V} (h₁ : Cyc E v u₁)
    (h₂ : Cyc E v u₂) (hP : P u₁) : P u₂ := by
  have key : ∀ u, ReflTransGen E u₁ u → ReflTransGen E u v → P u := by
    intro u hu
    induction hu with
    | refl => exact fun _ => hP
    | tail hu hE ih =>
      exact fun hv => h _ _ ⟨h₁.1.trans hu, .head hE hv⟩ ⟨h₁.1.trans (hu.tail hE), hv⟩ hE
        (ih (.head hE hv))
  exact key u₂ (h₁.2.trans h₂.1) h₂.2

/-- A quantity that does not grow along the edges between points on closed walks through `v` is
constant on these points. -/
private theorem Cyc.const {B : Type*} [PartialOrder B] {f : V → B}
    (h : ∀ u u', Cyc E v u → Cyc E v u' → E u u' → f u' ≤ f u) {u₁ u₂ : V} (h₁ : Cyc E v u₁)
    (h₂ : Cyc E v u₂) : f u₁ = f u₂ :=
  le_antisymm
    (Cyc.of_edges (P := (f · ≤ f u₂)) (fun u u' hu hu' hE => (h u u' hu hu' hE).trans) h₂ h₁ le_rfl)
    (Cyc.of_edges (P := (f · ≤ f u₁)) (fun u u' hu hu' hE => (h u u' hu hu' hE).trans) h₁ h₂ le_rfl)

end Walks

/-! ### Renewing a list of ranks -/

section Renew

variable {A : Type*} [LinearOrder A]

/-- The list `l` of ranks is renewed to a list of the ranks in `U`: from the front to the back,
every entry is replaced by the largest unused rank in `U` that is at most as large, and dropped if
none exists; all unused ranks in `U` are appended. -/
private noncomputable def renew : List A → Finset A → List A
  | [], U => U.toList
  | a :: l, U =>
    if h : (U.filter (· ≤ a)).Nonempty then
      (U.filter (· ≤ a)).max' h :: renew l (U.erase ((U.filter (· ≤ a)).max' h))
    else renew l U

private theorem renew_cons_of_nonempty {a : A} {l : List A} {U : Finset A}
    (h : (U.filter (· ≤ a)).Nonempty) : ∃ b ∈ U, b ≤ a ∧ (∀ c ∈ U, c ≤ a → c ≤ b) ∧
      renew (a :: l) U = b :: renew l (U.erase b) := by
  have hm := Finset.mem_filter.mp (Finset.max'_mem _ h)
  exact ⟨_, hm.1, hm.2, fun c hc hca => Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hc, hca⟩), by
    rw [renew, dite_eq_left h]⟩

private theorem renew_cons_of_empty {a : A} {l : List A} {U : Finset A}
    (h : ¬ (U.filter (· ≤ a)).Nonempty) : renew (a :: l) U = renew l U := by
  rw [renew, dite_eq_right h]

private theorem mem_renew {l : List A} : ∀ {U : Finset A} {b : A}, b ∈ renew l U ↔ b ∈ U := by
  induction l with
  | nil => simp [renew]
  | cons a l ih =>
    intro U b
    by_cases h : (U.filter (· ≤ a)).Nonempty
    · obtain ⟨c, hc, -, -, he⟩ := renew_cons_of_nonempty (l := l) h
      rw [he, List.mem_cons, ih, Finset.mem_erase]
      by_cases hb : b = c <;> simp [hb, hc]
    · rw [renew_cons_of_empty h, ih]

private theorem nodup_renew {l : List A} : ∀ {U : Finset A}, (renew l U).Nodup := by
  induction l with
  | nil => intro U; exact U.nodup_toList
  | cons a l ih =>
    intro U
    by_cases h : (U.filter (· ≤ a)).Nonempty
    · obtain ⟨c, hc, -, -, he⟩ := renew_cons_of_nonempty (l := l) h
      rw [he, List.nodup_cons, mem_renew]
      exact ⟨Finset.notMem_erase c U, ih⟩
    · rw [renew_cons_of_empty h]
      exact ih

/-- A first part of the list whose ranks are all in `U` is kept. -/
private theorem renew_append {l₁ l₂ : List A} : ∀ {U : Finset A}, l₁.Nodup → (∀ a ∈ l₁, a ∈ U) →
    renew (l₁ ++ l₂) U = l₁ ++ renew l₂ (U \ l₁.toFinset) := by
  induction l₁ with
  | nil => intro U _ _; simp
  | cons a l₁ ih =>
    intro U hn hU
    have ha : a ∈ U := hU a List.mem_cons_self
    obtain ⟨b, hb, hba, hmax, he⟩ := renew_cons_of_nonempty (l := l₁ ++ l₂)
      (U := U) (a := a) ⟨a, Finset.mem_filter.mpr ⟨ha, le_rfl⟩⟩
    obtain rfl : b = a := le_antisymm hba (hmax a ha le_rfl)
    rw [List.nodup_cons] at hn
    rw [List.cons_append, he, ih hn.2 fun c hc => Finset.mem_erase.mpr
      ⟨by rintro rfl; exact hn.1 hc, hU c (List.mem_cons_of_mem _ hc)⟩, List.toFinset_cons,
      Finset.sdiff_insert, Finset.erase_sdiff_comm, List.cons_append]

/-- The rank `a` is at most as large as the entry `i` of `l`. -/
private def LeAt (a : A) (l : List A) (i : ℕ) : Prop := ∃ h : i < l.length, a ≤ l[i]

/-- The rank `a` is smaller than the entry `i` of `l`. -/
private def LtAt (a : A) (l : List A) (i : ℕ) : Prop := ∃ h : i < l.length, a < l[i]

/-- If a rank `c` in `U` is at most as large as entry `i` of the list, then it is at most as large
as entry `i` or an earlier entry of the renewed list, and as an earlier one if the first entry is
dropped. -/
private theorem exists_leAt_renew {l : List A} : ∀ {U : Finset A} {c : A} {i : ℕ}, c ∈ U →
    LeAt c l i → ∃ e ≤ i, LeAt c (renew l U) e ∧
      ((∃ a ∈ l.head?, ∀ b ∈ U, ¬ b ≤ a) → e < i) := by
  induction l with
  | nil => rintro U c i - ⟨h, -⟩; simp at h
  | cons a l ih =>
    rintro U c i hc ⟨hi, hci⟩
    by_cases h : (U.filter (· ≤ a)).Nonempty
    · obtain ⟨b, hb, hba, hmax, he⟩ := renew_cons_of_nonempty (l := l) h
      have hh : ¬ ∃ a' ∈ (a :: l).head?, ∀ b ∈ U, ¬ b ≤ a' := by
        rintro ⟨a', ha', h'⟩
        obtain rfl : a = a' := by simpa using ha'
        exact h' b hb hba
      rw [he]
      by_cases hcb : c ≤ b
      · exact ⟨0, i.zero_le, ⟨by simp, by simpa using hcb⟩, fun h => absurd h hh⟩
      · cases i with
        | zero => exact absurd (hmax c hc (by simpa using hci)) hcb
        | succ i =>
          obtain ⟨e, he₁, ⟨he₂, he₃⟩, -⟩ := ih (U := U.erase b) (c := c) (i := i)
            (Finset.mem_erase.mpr ⟨fun h => hcb h.le, hc⟩) ⟨by simpa using hi, by simpa using hci⟩
          exact ⟨e + 1, by omega, ⟨by simpa using he₂, by simpa using he₃⟩, fun h => absurd h hh⟩
    · rw [renew_cons_of_empty h]
      cases i with
      | zero => exact absurd ⟨c, Finset.mem_filter.mpr ⟨hc, by simpa using hci⟩⟩ h
      | succ i =>
        obtain ⟨e, he₁, he₂, -⟩ := ih (U := U) (c := c) (i := i) hc
          ⟨by simpa using hi, by simpa using hci⟩
        exact ⟨e, by omega, he₂, fun _ => by omega⟩

end Renew

/-! ### Patterns -/

section Patterns

variable {X P Λ A : Type*} [LinearOrder A] [Fintype P] {lab : X → Λ} {r : X → P → A}

/-- The list `l` lists the ranks of the point `x`, without repetition. -/
private def Lists (r : X → P → A) (x : X) (l : List A) : Prop :=
  l.Nodup ∧ ∀ a, a ∈ l ↔ ∃ p, r x p = a

/-- The ranks of a point. -/
private noncomputable def ranks (r : X → P → A) (x : X) : Finset A := Finset.univ.image (r x)

private theorem mem_ranks {x : X} {a : A} : a ∈ ranks r x ↔ ∃ p, r x p = a := by simp [ranks]

private theorem Lists.length_le {x : X} {l : List A} (h : Lists r x l) :
    l.length ≤ Fintype.card P := by
  classical
  calc l.length = l.toFinset.card := (List.toFinset_card_of_nodup h.1).symm
    _ ≤ (ranks r x).card := Finset.card_le_card fun a ha =>
        mem_ranks.mpr ((h.2 a).mp (List.mem_toFinset.mp ha))
    _ ≤ Fintype.card P := Finset.card_image_le

private theorem lists_renew (x : X) (l : List A) : Lists r x (renew l (ranks r x)) :=
  ⟨nodup_renew, fun _ => mem_renew.trans mem_ranks⟩

/-- The possible patterns of a point and a list of its ranks. -/
private abbrev Pattern (Λ P : Type*) [Fintype P] :=
  Λ × Fin (Fintype.card P + 1) × (P → Fin (Fintype.card P) → Prop × Prop)

/-- The pattern of the point `x` and a list `l` of its ranks: the label, the length of the list, and
the comparisons between the ranks and the entries of the list. -/
private def pattern (lab : X → Λ) (r : X → P → A) (x : X) (l : List A) : Pattern Λ P :=
  (lab x, Fin.ofNat _ l.length, fun p i => (LeAt (r x p) l i, LtAt (r x p) l i))

private theorem pattern_eq {x x' : X} {l l' : List A} (h : Lists r x l) (h' : Lists r x' l')
    (he : pattern lab r x l = pattern lab r x' l') : lab x = lab x' ∧ l.length = l'.length ∧
      ∀ p i, (LeAt (r x p) l i ↔ LeAt (r x' p) l' i) ∧ (LtAt (r x p) l i ↔ LtAt (r x' p) l' i) := by
  have h₁ := h.length_le
  have h₂ := h'.length_le
  simp only [pattern, Prod.mk.injEq] at he
  obtain ⟨he₁, he₂, he₃⟩ := he
  refine ⟨he₁, ?_, fun p i => ?_⟩
  · have := congrArg Fin.val he₂
    simpa [Fin.ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le h₁),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le h₂)] using this
  · by_cases hi : i < Fintype.card P
    · have := congrFun (congrFun he₃ p) ⟨i, hi⟩
      simp only [Prod.mk.injEq] at this
      exact ⟨iff_of_eq this.1, iff_of_eq this.2⟩
    · constructor <;> constructor <;> rintro ⟨hi', -⟩ <;> omega

private theorem leAt_of_prefix {c l : List A} (h : c <+: l) {i : ℕ} (hi : i < c.length) {b : A} :
    LeAt b l i ↔ b ≤ c[i] := by
  rw [h.getElem hi]
  exact ⟨fun ⟨_, h⟩ => h, fun h' => ⟨_, h'⟩⟩

private theorem ltAt_of_prefix {c l : List A} (h : c <+: l) {i : ℕ} (hi : i < c.length) {b : A} :
    LtAt b l i ↔ b < c[i] := by
  rw [h.getElem hi]
  exact ⟨fun ⟨_, h⟩ => h, fun h' => ⟨_, h'⟩⟩

private theorem leAt_append {c l : List A} {i : ℕ} {b : A} :
    LeAt b (c ++ l) (c.length + i) ↔ LeAt b l i := by
  simp [LeAt]

/-! ### Representatives -/

variable {K Q : Type*} {next : X → K → X} {succ : Q → K → Q} {pt : Q → X} {ls : Q → List A}

/-- The inequalities to be kept: `≤` between two ranks of a chosen point `x`, and those of the form
`r (next x k) p' ≤ r x p` across a map. -/
private def Edge (r : X → P → A) (next : X → K → X) (succ : Q → K → Q) (pt : Q → X)
    (u u' : Q × P) : Prop :=
  (u'.1 = u.1 ∧ r (pt u.1) u'.2 ≤ r (pt u.1) u.2) ∨
    ∃ k, u'.1 = succ u.1 k ∧ r (next (pt u.1) k) u'.2 ≤ r (pt u.1) u.2

/-- If every chosen point comes with the least list of ranks with its pattern, then no closed walk
contains a strict drop between two ranks of one chosen point. -/
private theorem no_strict_cycle (hls : ∀ q, Lists r (pt q) (ls q))
    (hsucc : ∀ q k, pattern lab r (next (pt q) k) (renew (ls q) (ranks r (next (pt q) k))) =
      pattern lab r (pt (succ q k)) (ls (succ q k)))
    (hmin : ∀ q k, ¬ List.Shortlex (· < ·) (renew (ls q) (ranks r (next (pt q) k)))
      (ls (succ q k)))
    {v a b : Q × P} (ha : Cyc (Edge r next succ pt) v a) (hb : Cyc (Edge r next succ pt) v b)
    (hab : b.1 = a.1) (hlt : r (pt a.1) b.2 < r (pt a.1) a.2) : False := by
  classical
  set E := Edge r next succ pt with hE
  have hv : Cyc E v v := ⟨.refl, .refl⟩
  -- The renewed list of an image compares with the ranks as the list of the next chosen point does.
  have trans (q : Q) (k : K) := pattern_eq (lists_renew (next (pt q) k) (ls q)) (hls _) (hsucc q k)
  -- The lists of the points on closed walks have a common first part of every length.
  suffices H : ∀ j : ℕ, ∃ c : List A, c.length = j ∧ (∀ u, Cyc E v u → c <+: ls u.1) ∧
      ∀ u u' k, Cyc E v u → Cyc E v u' → u'.1 = succ u.1 k →
        r (next (pt u.1) k) u'.2 ≤ r (pt u.1) u.2 →
          c <+: renew (ls u.1) (ranks r (next (pt u.1) k)) by
    obtain ⟨c, hc, hc', -⟩ := H (Fintype.card P + 1)
    have := (hc' v hv).length_le.trans (hls v.1).length_le
    omega
  intro j
  induction j with
  | zero => exact ⟨[], rfl, fun _ _ => List.nil_prefix, fun _ _ _ _ _ _ _ => List.nil_prefix⟩
  | succ j ih =>
    obtain ⟨c, hcj, hc, hc'⟩ := ih
    by_cases hA : ∃ u, Cyc E v u ∧ r (pt u.1) u.2 ∈ c
    · -- A rank that lies in the common part cannot drop: nothing can lead back to it.
      exfalso
      obtain ⟨u₀, hu₀, h₀⟩ := hA
      obtain ⟨i₀, hi₀, he₀⟩ := List.mem_iff_getElem.mp h₀
      set w := r (pt u₀.1) u₀.2
      have h₁ : r (pt a.1) a.2 ≤ w := by
        refine Cyc.of_edges (P := fun u => r (pt u.1) u.2 ≤ w) ?_ hu₀ ha le_rfl
        rintro u u' hu hu' (⟨hq, h⟩ | ⟨k, hq, h⟩) hw
        · simp only [hq]
          exact h.trans hw
        · have h₂ := (leAt_of_prefix (hc' u u' k hu hu' hq h) hi₀).mpr (he₀ ▸ h.trans hw)
          have h₃ := ((trans u.1 k).2.2 _ _).1.mp h₂
          rw [← hq, leAt_of_prefix (hc u' hu') hi₀, he₀] at h₃
          exact h₃
      have h₂ : r (pt u₀.1) u₀.2 < w := by
        refine Cyc.of_edges (P := fun u => r (pt u.1) u.2 < w) ?_ hb hu₀
          (by simpa only [hab] using hlt.trans_le h₁)
        rintro u u' hu hu' (⟨hq, h⟩ | ⟨k, hq, h⟩) hw
        · simp only [hq]
          exact h.trans_lt hw
        · have h₂ := (ltAt_of_prefix (hc' u u' k hu hu' hq h) hi₀).mpr (he₀ ▸ h.trans_lt hw)
          have h₃ := ((trans u.1 k).2.2 _ _).2.mp h₂
          rw [← hq, ltAt_of_prefix (hc u' hu') hi₀, he₀] at h₃
          exact h₃
      exact lt_irrefl _ h₂
    · -- Otherwise the entry after the common part is never dropped and never grows.
      have hA (u : Q × P) (hu : Cyc E v u) : r (pt u.1) u.2 ∉ c := fun h => hA ⟨u, hu, h⟩
      have hnd : c.Nodup := (hls v.1).1.sublist (hc v hv).sublist
      let t (q : Q) : List A := (ls q).drop c.length
      have ht (u : Q × P) (hu : Cyc E v u) : ls u.1 = c ++ t u.1 := by
        obtain ⟨l, hl⟩ := hc u hu
        simp [t, ← hl]
      -- The first entry after the common part that is at least as large as the rank.
      let O (u : Q × P) : ℕ := sInf {i | LeAt (r (pt u.1) u.2) (t u.1) i}
      have hO (u : Q × P) (hu : Cyc E v u) : LeAt (r (pt u.1) u.2) (t u.1) (O u) := by
        have h : r (pt u.1) u.2 ∈ ls u.1 := ((hls u.1).2 _).mpr ⟨_, rfl⟩
        rw [ht u hu, List.mem_append] at h
        obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (h.resolve_left (hA u hu))
        have h : {i | LeAt (r (pt u.1) u.2) (t u.1) i}.Nonempty := ⟨i, hi, he.ge⟩
        exact Nat.sInf_mem h
      -- It does not move back along the edges, and moves forward if an entry before it is dropped.
      have step (u u' : Q × P) (k : K) (hu : Cyc E v u) (hu' : Cyc E v u') (hq : u'.1 = succ u.1 k)
          (h : r (next (pt u.1) k) u'.2 ≤ r (pt u.1) u.2) :
          renew (ls u.1) (ranks r (next (pt u.1) k)) =
            c ++ renew (t u.1) (ranks r (next (pt u.1) k) \ c.toFinset) ∧ O u' ≤ O u ∧
          ((∃ a ∈ (t u.1).head?, ∀ b ∈ ranks r (next (pt u.1) k) \ c.toFinset, ¬ b ≤ a) →
            O u' < O u) := by
        have hp := hc' u u' k hu hu' hq h
        have he : renew (ls u.1) (ranks r (next (pt u.1) k)) =
            c ++ renew (t u.1) (ranks r (next (pt u.1) k) \ c.toFinset) := by
          conv_lhs => rw [ht u hu]
          exact renew_append hnd fun a ha => mem_renew.mp (hp.subset ha)
        have hmem : r (next (pt u.1) k) u'.2 ∈ ranks r (next (pt u.1) k) \ c.toFinset := by
          refine Finset.mem_sdiff.mpr ⟨mem_ranks.mpr ⟨_, rfl⟩, fun hmem => hA u' hu' ?_⟩
          obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hmem)
          have h₁ := ((trans u.1 k).2.2 u'.2 i).1.mp ((leAt_of_prefix hp hi).mpr hie.ge)
          have h₂ := mt ((trans u.1 k).2.2 u'.2 i).2.mpr
            (mt (ltAt_of_prefix hp hi).mp hie.le.not_gt)
          rw [← hq, leAt_of_prefix (hc u' hu') hi] at h₁
          rw [← hq, ltAt_of_prefix (hc u' hu') hi] at h₂
          exact (le_antisymm h₁ (not_lt.mp h₂)) ▸ List.getElem_mem hi
        obtain ⟨hi, hi'⟩ := hO u hu
        obtain ⟨e, he₁, he₂, he₃⟩ := exists_leAt_renew hmem ⟨hi, h.trans hi'⟩
        have h₁ : LeAt (r (pt u'.1) u'.2) (t u'.1) e := by
          rw [← leAt_append (c := c), ← he, ((trans u.1 k).2.2 _ _).1, ← hq, ht u' hu',
            leAt_append] at he₂
          exact he₂
        have h₂ : O u' ≤ e := Nat.sInf_le h₁
        exact ⟨he, h₂.trans he₁, fun hd => h₂.trans_lt (he₃ hd)⟩
      have hconst {u u' : Q × P} (hu : Cyc E v u) (hu' : Cyc E v u') : O u = O u' := by
        refine Cyc.const (fun u u' hu hu' h => ?_) hu hu'
        rcases h with ⟨hq, h⟩ | ⟨k, hq, h⟩
        · obtain ⟨hi, hi'⟩ := hO u hu
          refine Nat.sInf_le ?_
          simp only [Set.mem_ofPred_eq, hq]
          exact ⟨hi, h.trans hi'⟩
        · exact (step u u' k hu hu' hq h).2.1
      -- So the first entry after the common part is replaced by one that is no larger.
      have mod (u u' : Q × P) (k : K) (hu : Cyc E v u) (hu' : Cyc E v u') (hq : u'.1 = succ u.1 k)
          (h : r (next (pt u.1) k) u'.2 ≤ r (pt u.1) u.2) :
          ∃ a ∈ (t u.1).head?, ∃ b ≤ a, ∃ l, renew (ls u.1) (ranks r (next (pt u.1) k)) =
            c ++ b :: l ∧ ∃ a' ∈ (t u'.1).head?, a' ≤ b := by
        obtain ⟨he, -, hd⟩ := step u u' k hu hu' hq h
        have hd := mt hd (hconst hu hu').le.not_gt
        obtain ⟨hi, -⟩ := hO u hu
        obtain ⟨hi', -⟩ := hO u' hu'
        obtain ⟨a, l, hl⟩ := List.exists_cons_of_length_pos (Nat.zero_lt_of_lt hi)
        obtain ⟨a', l', hl'⟩ := List.exists_cons_of_length_pos (Nat.zero_lt_of_lt hi')
        simp only [hl, List.head?_cons, Option.mem_some_iff, exists_eq_left', not_forall,
          not_not] at hd
        obtain ⟨b, hb, hba⟩ := hd
        obtain ⟨w, hw, hwa, -, hr⟩ := renew_cons_of_nonempty (l := l)
          ⟨b, Finset.mem_filter.mpr ⟨hb, hba⟩⟩
        rw [hl, hr] at he
        refine ⟨a, by simp [hl], w, hwa, _, he, a', by simp [hl'], not_lt.mp fun hlt => ?_⟩
        refine hmin u.1 k (.of_lex (trans u.1 k).2.1 ?_)
        rw [← hq, he, ht u' hu', hl']
        exact List.Lex.append_left _ (.rel hlt) _
      obtain ⟨hi, -⟩ := hO v hv
      obtain ⟨a₀, l₀, hl₀⟩ := List.exists_cons_of_length_pos (Nat.zero_lt_of_lt hi)
      have pass (a₁ : A) {u u' : Q × P} (hu : Cyc E v u) (hu' : Cyc E v u')
          (h : ∃ a ∈ (t u.1).head?, a ≤ a₁) : ∃ a ∈ (t u'.1).head?, a ≤ a₁ := by
        refine Cyc.of_edges (P := fun u : Q × P => ∃ a ∈ (t u.1).head?, a ≤ a₁) ?_ hu hu' h
        rintro u u' hu hu' (⟨hq, h⟩ | ⟨k, hq, h⟩) ⟨a, ha, hle⟩
        · exact ⟨a, by simpa only [hq] using ha, hle⟩
        · obtain ⟨a, ha', b, hb, l, -, a', ha'', hb'⟩ := mod u u' k hu hu' hq h
          obtain rfl := Option.mem_unique ha ha'
          exact ⟨a', ha'', hb'.trans (hb.trans hle)⟩
      have head (u : Q × P) (hu : Cyc E v u) : a₀ ∈ (t u.1).head? := by
        obtain ⟨a, ha, h₁⟩ := pass a₀ hv hu ⟨a₀, by simp [hl₀], le_rfl⟩
        obtain ⟨a', ha', h₂⟩ := pass a hu hv ⟨a, ha, le_rfl⟩
        obtain rfl : a₀ = a' := by simpa [hl₀] using ha'
        exact le_antisymm h₁ h₂ ▸ ha
      refine ⟨c ++ [a₀], by simp [hcj], fun u hu => ?_, fun u u' k hu hu' hq h => ?_⟩
      · obtain ⟨l, hl⟩ := List.head?_eq_some_iff.mp (head u hu)
        exact ⟨l, by rw [ht u hu, hl]; simp⟩
      · obtain ⟨a, ha, b, hb, l, he, a', ha', hb'⟩ := mod u u' k hu hu' hq h
        obtain rfl := Option.mem_unique ha (head u hu)
        obtain rfl := Option.mem_unique ha' (head u' hu')
        obtain rfl := le_antisymm hb hb'
        exact ⟨l, by rw [he]; simp⟩

-- Well-founded ranks compress to bounded natural numbers. Let the points `x` of a set carry a label
-- from a finite set and a rank `r x p` in a well-order for each `p` in a finite set, and let
-- `next · k` be maps of the set. Then there are chosen points `pt q`, maps `succ · k` of their
-- indices and ranks `ρ q p` in the natural numbers such that every label occurs at a chosen point,
-- `pt (succ q k)` has the label of `next (pt q) k`, and the ranks `ρ` are bounded by an explicit
-- number. At a chosen point both `≤` and `<` between ranks are preserved. Across a map only
-- inequalities of the form `r (next x k) p' ≤ r x p` are preserved, for chosen points `x`.
theorem exists_finite_ranks.{u, v} {X K A : Type*} {P : Type u} {Λ : Type v} [LinearOrder A]
    [WellFoundedLT A] [Fintype P] [Finite Λ] (lab : X → Λ) (r : X → P → A) (next : X → K → X) :
    ∃ (Q : Type (max u v)) (pt : Q → X) (succ : Q → K → Q) (ρ : Q → P → ℕ),
      (∀ x, ∃ q, lab (pt q) = lab x) ∧ (∀ q k, lab (pt (succ q k)) = lab (next (pt q) k)) ∧
      (∀ q p, ρ q p ≤ Nat.card Λ * ((Fintype.card P + 1) * 4 ^ (Fintype.card P * Fintype.card P)) *
        Fintype.card P) ∧
      (∀ q p p', r (pt q) p' ≤ r (pt q) p → ρ q p' ≤ ρ q p) ∧
      (∀ q p p', r (pt q) p' < r (pt q) p → ρ q p' < ρ q p) ∧
      ∀ q k p p', r (next (pt q) k) p' ≤ r (pt q) p → ρ (succ q k) p' ≤ ρ q p := by
  classical
  let Q := {q : Pattern Λ P // ∃ x l, Lists r x l ∧ pattern lab r x l = q}
  have wf : WellFounded (List.Shortlex ((· < ·) : A → A → Prop)) := List.Shortlex.wf wellFounded_lt
  have rep (q : Q) : ∃ x l, Lists r x l ∧ pattern lab r x l = q.1 ∧
      ∀ x' l', Lists r x' l' → pattern lab r x' l' = q.1 → ¬ List.Shortlex (· < ·) l' l := by
    have h : {l | ∃ x, Lists r x l ∧ pattern lab r x l = q.1}.Nonempty := by
      obtain ⟨x, l, h⟩ := q.2
      exact ⟨l, x, h⟩
    obtain ⟨x, h₁, h₂⟩ := wf.min_mem _ h
    exact ⟨x, _, h₁, h₂, fun x' l' h₁ h₂ => wf.not_lt_min _ (Set.mem_ofPred.mpr ⟨x', h₁, h₂⟩)⟩
  choose pt ls hls hpat hmin using rep
  let succ (q : Q) (k : K) : Q := ⟨pattern lab r (next (pt q) k) (renew (ls q)
    (ranks r (next (pt q) k))), _, _, lists_renew _ _, rfl⟩
  let E := Edge r next succ pt
  have cycle {v a b : Q × P} (ha : Cyc E v a) (hb : Cyc E v b) (hab : b.1 = a.1)
      (hlt : r (pt a.1) b.2 < r (pt a.1) a.2) : False :=
    no_strict_cycle hls (fun q k => (hpat (succ q k)).symm)
      (fun q k => hmin (succ q k) _ _ (lists_renew _ _) rfl) ha hb hab hlt
  -- The rank counts what can be reached by a walk that passes to a smaller rank.
  let below (v : Q × P) : Set (Q × P) := {u | ∃ a b, ReflTransGen E v a ∧ b.1 = a.1 ∧
    r (pt a.1) b.2 < r (pt a.1) a.2 ∧ ReflTransGen E b u}
  have mono {v v' : Q × P} (h : E v v') : (below v').ncard ≤ (below v).ncard :=
    Set.ncard_le_ncard (fun u ⟨a, b, h₁, h₂⟩ => ⟨a, b, .head h h₁, h₂⟩) (Set.toFinite _)
  refine ⟨Q, pt, succ, fun q p => (below (q, p)).ncard, fun x => ?_, fun q k => ?_, fun q p => ?_,
    fun q p p' h => mono (.inl ⟨rfl, h⟩), fun q p p' h => ?_, fun q k p p' h =>
      mono (.inr ⟨k, rfl, h⟩)⟩
  · let q : Q := ⟨_, x, _, lists_renew x [], rfl⟩
    exact ⟨q, (pattern_eq (hls q) (lists_renew x []) (hpat q)).1⟩
  · exact (pattern_eq (hls _) (lists_renew _ _) (hpat (succ q k))).1
  · refine (Set.ncard_le_card _).trans ?_
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := P)]
    refine Nat.mul_le_mul_right _ ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans ?_)
    simp only [Pattern, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_prod, Fintype.card_prop, ← pow_mul]
    exact le_rfl
  · have hE : E (q, p) (q, p') := .inl ⟨rfl, h.le⟩
    have hs : below (q, p') ⊆ below (q, p) := fun u ⟨a, b, h₁, h₂⟩ => ⟨a, b, .head hE h₁, h₂⟩
    refine Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset hs).mpr
      ⟨(q, p'), ⟨(q, p), (q, p'), .refl, rfl, h, .refl⟩, ?_⟩) (Set.toFinite _)
    rintro ⟨a, b, h₁, h₂, h₃, h₄⟩
    have hab : E a b := .inl ⟨h₂, h₃.le⟩
    exact cycle ⟨h₁, .head hab h₄⟩ ⟨h₁.tail hab, h₄⟩ h₂ h₃

end Patterns

end MetaMathlibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete.Internal
