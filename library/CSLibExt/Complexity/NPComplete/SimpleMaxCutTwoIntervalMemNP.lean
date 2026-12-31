/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutTwoIntervalDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Order.Interval.Set.Basic

/-!
# SIMPLE MAX CUT on 2-interval graphs belongs to NP

This module proves `simpleMaxCutTwoInterval_mem_NP`. The verifier and the proof are derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutTwoInterval

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MaxCut (MaxCutInstance MaxCutFeasible)
open IntervalNumberAtMostK (IsMultipleIntervalGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

-- A certificate for `(n, E, K)` gives crossing edges `D`, the sides of each edge's endpoints
-- in `C`, and rows `L` giving two closed intervals for each endpoint of an edge of `E`.
private abbrev Edge := ℕ × ℕ

-- A vertex and its two intervals `[a, b]` and `[c, d]`.
private abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ

-- Crossing edges, their endpoint sides, vertex rows.
private abbrev Cert := List Edge × List Edge × List Row

/-! ### The decoded check -/

-- Each crossing edge marks one endpoint on side 1. No endpoint on side 0 may be marked.
private def marked (p : Edge × Edge) : ℕ := if p.2.1 = 1 then p.1.1 else p.1.2

private def cutFits (D C : List Edge) : Bool :=
  let S := (D.zip C).map marked
  decide (D.length = C.length) && (D.zip C).all fun p =>
    decide (p.2 = (1, 0)) && !decide (p.1.2 ∈ S) ||
    decide (p.2 = (0, 1)) && !decide (p.1.1 ∈ S)

-- The closed intervals `[a, b]` and `[c, d]` meet.
private def hit (a b c d : ℕ) : Bool := !decide (d < a) && !decide (b < c)

private def lo (x : Row) (j : Fin 2) : ℕ := if j = 0 then x.2.1 else x.2.2.2.1

private def hi (x : Row) (j : Fin 2) : ℕ := if j = 0 then x.2.2.1 else x.2.2.2.2

-- Some interval of `x` meets some interval of `y`.
private def touch (x y : Row) : Bool :=
  hit x.2.1 x.2.2.1 y.2.1 y.2.2.1 || hit x.2.1 x.2.2.1 y.2.2.2.1 y.2.2.2.2 ||
    hit x.2.2.2.1 x.2.2.2.2 y.2.1 y.2.2.1 || hit x.2.2.2.1 x.2.2.2.2 y.2.2.2.1 y.2.2.2.2

private def rowFits (E : List Edge) (L : List Row) (x : Row) : Bool :=
  !decide (x.2.2.1 < x.2.1) && !decide (x.2.2.2.2 < x.2.2.2.1) &&
    L.all fun y => decide (y.1 = x.1) ||
      (touch x y == (decide ((x.1, y.1) ∈ E) || decide ((y.1, x.1) ∈ E)))

private def hasRow (L : List Row) (e : Edge) : Bool :=
  L.any (fun x => decide (x.1 = e.1)) && L.any (fun x => decide (x.1 = e.2))

private def check (n K : ℕ) (E D C : List Edge) (L : List Row) : Bool :=
  decide (E.dedup = E) && E.all (fun e => decide (e.1 < n) && decide (e.2 < n) &&
    !decide (e.1 = e.2) && !decide ((e.2, e.1) ∈ E)) &&
    decide (D.dedup = D) && D.all (fun d => decide (d ∈ E)) && cutFits D C &&
    decide (0 < K) && decide (K < D.length + 1) && E.all (hasRow L) && L.all (rowFits E L)

private theorem check_iff (n K : ℕ) (E D C : List Edge) (L : List Row) :
    check n K E D C L = true ↔ MaxCut.WellFormed (n, E, K) ∧ D.Nodup ∧ D ⊆ E ∧
      cutFits D C = true ∧ 0 < K ∧ K ≤ D.length ∧ (∀ e ∈ E, hasRow L e = true) ∧
      ∀ x ∈ L, rowFits E L x = true := by
  simp only [check, MaxCut.WellFormed, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true, List.dedup_eq_self,
    List.subset_def, Nat.lt_succ_iff, and_assoc, ne_eq]

private theorem touch_iff (x y : Row) :
    touch x y = true ↔ ∃ j k, lo x j ≤ hi y k ∧ lo y k ≤ hi x j := by
  simp only [touch, hit, Fin.exists_fin_two, lo, hi, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  simp only [Fin.isValue, ite_true, show ((1 : Fin 2) = 0) = False from by decide, ite_false]
  tauto

/-! ### Soundness -/

private theorem cut_sound {n K : ℕ} {E D C : List Edge} (hw : MaxCut.WellFormed (n, E, K))
    (hnd : D.Nodup) (hsub : D ⊆ E) (hc : cutFits D C = true) (hK : K ≤ D.length) :
    MaxCutFeasible (n, E, K) := by
  simp only [cutFits, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not] at hc
  obtain ⟨hlen, hs⟩ := hc
  refine ⟨(Finset.range n).filter (fun v => v ∈ (D.zip C).map marked), fun v hv => ?_,
    E.filter (fun e => decide (e ∈ D)), List.filter_sublist, ?_, fun e he => ?_⟩
  · exact Finset.mem_range.mp (Finset.mem_filter.mp hv).1
  · refine hK.trans (hnd.length_le_of_subset fun d hd => ?_)
    exact List.mem_filter.mpr ⟨hsub hd, decide_eq_true hd⟩
  · obtain ⟨heE, heD⟩ := List.mem_filter.mp he
    obtain ⟨hu, hv, -⟩ := hw.2 e heE
    have hd := of_decide_eq_true heD
    rw [← List.map_fst_zip hlen.le] at hd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
    have hm := List.mem_map_of_mem (f := marked) hp
    simp only [Finset.mem_filter, Finset.mem_range, hu, hv, true_and]
    rcases hs p hp with ⟨h, hno⟩ | ⟨h, hno⟩
    · exact Or.inl ⟨by simpa only [marked, h, ite_true] using hm, hno⟩
    · exact Or.inr ⟨hno, by simpa [marked, h] using hm⟩

-- Every row ends below `far L`.
private def far (L : List Row) : ℕ := (L.map fun x => x.2.2.1 + x.2.2.2.2).sum + 1

private theorem lt_far {L : List Row} {x : Row} (hx : x ∈ L) :
    x.2.2.1 < far L ∧ x.2.2.2.2 < far L := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun x : Row => x.2.2.1 + x.2.2.2.2) hx)
  unfold far
  omega

-- The row of `v` if it has one, else the point `far L + v` twice.
private def model (L : List Row) (v : ℕ) : Row :=
  (L.find? fun x => decide (x.1 = v)).getD (v, far L + v, far L + v, far L + v, far L + v)

private theorem union_meet {a b c d : Fin 2 → ℝ} (hab : ∀ j, a j ≤ b j) (hcd : ∀ j, c j ≤ d j) :
    ((⋃ j, Set.Icc (a j) (b j)) ∩ (⋃ k, Set.Icc (c k) (d k))).Nonempty ↔
      ∃ j k, a j ≤ d k ∧ c k ≤ b j := by
  constructor
  · rintro ⟨x, hx, hy⟩
    simp only [Set.mem_iUnion, Set.mem_Icc] at hx hy
    obtain ⟨j, h₁, h₂⟩ := hx
    obtain ⟨k, h₃, h₄⟩ := hy
    exact ⟨j, k, h₁.trans h₄, h₃.trans h₂⟩
  · rintro ⟨j, k, h₁, h₂⟩
    refine ⟨max (a j) (c k), ?_, ?_⟩ <;> simp only [Set.mem_iUnion, Set.mem_Icc]
    · exact ⟨j, le_max_left _ _, max_le (hab j) h₂⟩
    · exact ⟨k, le_max_right _ _, max_le h₁ (hcd k)⟩

private theorem two_interval_of_rows {n : ℕ} {E : List Edge} {L : List Row}
    (hc : ∀ e ∈ E, hasRow L e = true) (hr : ∀ x ∈ L, rowFits E L x = true) :
    IsMultipleIntervalGraph 2 (Cslib.Complexity.Karp.edgeGraph n E) := by
  have hfit (x : Row) (hx : x ∈ L) : (∀ j, lo x j ≤ hi x j) ∧ ∀ y ∈ L, y.1 ≠ x.1 →
      (touch x y = true ↔ (x.1, y.1) ∈ E ∨ (y.1, x.1) ∈ E) := by
    have h := hr x hx
    simp only [rowFits, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
      List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
    refine ⟨fun j => ?_, fun y hy hne => ?_⟩
    · by_cases hj : j = 0 <;> simp [lo, hi, hj, h₁, h₂]
    · rw [(h₃ y hy).resolve_left hne, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  -- A vertex without a row is no edge endpoint.
  have hlone (v : ℕ) (hfv : L.find? (fun x => decide (x.1 = v)) = none) (w : ℕ) :
      ¬ ((v, w) ∈ E ∨ (w, v) ∈ E) := by
    have hno (e : Edge) (he : e ∈ E) (h : e.1 = v ∨ e.2 = v) : False := by
      have := hc e he
      simp only [hasRow, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at this
      rcases h with rfl | rfl
      · obtain ⟨x, hx, hxv⟩ := this.1
        exact List.find?_eq_none.mp hfv x hx (decide_eq_true hxv)
      · obtain ⟨x, hx, hxv⟩ := this.2
        exact List.find?_eq_none.mp hfv x hx (decide_eq_true hxv)
    rintro (h | h)
    · exact hno _ h (Or.inl rfl)
    · exact hno _ h (Or.inr rfl)
  have hsome {v : ℕ} {x : Row} (h : L.find? (fun x => decide (x.1 = v)) = some x) :
      x ∈ L ∧ x.1 = v ∧ model L v = x :=
    ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h, by simp [model, h]⟩
  have hpoint {v : ℕ} (h : L.find? (fun x => decide (x.1 = v)) = none) :
      model L v = (v, far L + v, far L + v, far L + v, far L + v) := by
    simp [model, h]
  have hlohi (v : ℕ) (j : Fin 2) : lo (model L v) j ≤ hi (model L v) j := by
    cases h : L.find? (fun x => decide (x.1 = v)) with
    | none => rw [hpoint h]; by_cases hj : j = 0 <;> simp [lo, hi, hj]
    | some x => rw [(hsome h).2.2]; exact (hfit x (hsome h).1).1 j
  refine ⟨fun v j => (lo (model L v) j : ℝ), fun v j => (hi (model L v) j : ℝ),
    fun v j => Nat.cast_le.mpr (hlohi v j), fun u v huv => ?_⟩
  have hne : (u : ℕ) ≠ v := fun h => huv (Fin.ext h)
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq, huv,
    not_false_eq_true, true_and]
  rw [union_meet (fun j => Nat.cast_le.mpr (hlohi u j)) (fun j => Nat.cast_le.mpr (hlohi v j))]
  simp only [Nat.cast_le]
  rw [← touch_iff]
  cases hfu : L.find? (fun x => decide (x.1 = (u : ℕ))) with
  | none =>
    refine iff_of_false (hlone u hfu v) ?_
    rw [touch_iff, hpoint hfu]
    rintro ⟨j, k, h₁, h₂⟩
    cases hfv : L.find? (fun x => decide (x.1 = (v : ℕ))) with
    | none =>
      rw [hpoint hfv] at h₁ h₂
      by_cases hj : j = 0 <;> by_cases hk : k = 0 <;> simp [lo, hi, hj, hk] at h₁ h₂ <;> omega
    | some y =>
      obtain ⟨hy, -, hm⟩ := hsome hfv
      rw [hm] at h₁
      have := lt_far hy
      by_cases hj : j = 0 <;> by_cases hk : k = 0 <;> simp [lo, hi, hj, hk] at h₁ <;> omega
  | some x =>
    obtain ⟨hx, hxu, hmx⟩ := hsome hfu
    cases hfv : L.find? (fun x => decide (x.1 = (v : ℕ))) with
    | none =>
      refine iff_of_false (fun h => hlone v hfv u h.symm) ?_
      rw [touch_iff, hpoint hfv, hmx]
      rintro ⟨j, k, h₁, h₂⟩
      have := lt_far hx
      by_cases hj : j = 0 <;> by_cases hk : k = 0 <;> simp [lo, hi, hj, hk] at h₂ <;> omega
    | some y =>
      obtain ⟨hy, hyv, hmy⟩ := hsome hfv
      rw [hmx, hmy]
      have := (hfit x hx).2 y hy (by rw [hxu, hyv]; exact fun h => hne h.symm)
      rw [hxu, hyv] at this
      exact this.symm

private theorem sound {n K : ℕ} {E D C : List Edge} {L : List Row}
    (h : check n K E D C L = true) :
    WellFormed (n, E, K) ∧ SimpleMaxCutTwoIntervalFeasible (n, E, K) := by
  obtain ⟨hw, hnd, hsub, hcut, hK, hKD, hc, hr⟩ := (check_iff n K E D C L).1 h
  exact ⟨⟨hw, two_interval_of_rows hc hr, hK, hKD.trans (hnd.length_le_of_subset hsub)⟩,
    cut_sound hw hnd hsub hcut hKD⟩

/-! ### Completeness -/

private theorem flatMap_pairs_length (E : List Edge) :
    (E.flatMap fun e => [e.1, e.2]).length = 2 * E.length := by
  simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
    List.sum_replicate, smul_eq_mul]
  omega

private theorem complete_math {n K : ℕ} {E : List Edge} (hw : WellFormed (n, E, K))
    (hf : SimpleMaxCutTwoIntervalFeasible (n, E, K)) :
    ∃ (D C : List Edge) (R : List Row), check n K E D C R = true ∧
      D.Sublist E ∧ C.length = D.length ∧
      (∀ c ∈ C, c.1 < 2 ∧ c.2 < 2) ∧ R.length = 2 * E.length ∧
      ∀ z ∈ R, z.1 < n ∧ z.2.1 < 8 * E.length + 1 ∧ z.2.2.1 < 8 * E.length + 1 ∧
        z.2.2.2.1 < 8 * E.length + 1 ∧ z.2.2.2.2 < 8 * E.length + 1 := by
  classical
  obtain ⟨⟨hnd, hE⟩, hint, hK1, -⟩ := hw
  obtain ⟨l, r, hlr, hadj⟩ := hint
  obtain ⟨S, -, cut, hsub, hKc, hcross⟩ := hf
  dsimp only at hnd hE hK1 hKc
  let sides : Edge → Edge := fun e => if e.1 ∈ S then (1, 0) else (0, 1)
  have hcut : cutFits cut (cut.map sides) = true := by
    have hz : cut.zip (cut.map sides) = cut.map fun e => (e, sides e) := by
      simpa using (List.zip_map' (l := cut) (f := id) (g := sides))
    have hmark : ∀ v ∈ (cut.zip (cut.map sides)).map marked, v ∈ S := by
      rw [hz, List.forall_mem_map, List.forall_mem_map]
      intro e he
      rcases hcross e he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [marked, sides, h₁, h₂]
    simp only [cutFits, List.length_map, decide_true, Bool.true_and, List.all_eq_true,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not]
    intro p hp
    rw [hz] at hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    rcases hcross e he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨ite_eq_left h₁, fun h => h₂ (hmark _ h)⟩
    · exact Or.inr ⟨ite_eq_right h₁, fun h => h₁ (hmark _ h)⟩
  -- The model, read on natural vertex numbers.
  let support : List ℕ := E.flatMap fun e => [e.1, e.2]
  have hsupp {u : ℕ} (hu : u ∈ support) : u < n := by
    obtain ⟨e, he, hue⟩ := List.mem_flatMap.mp hu
    rcases List.mem_pair.mp hue with rfl | rfl
    exacts [(hE e he).1, (hE e he).2.1]
  let lv : ℕ → Fin 2 → ℝ := fun u j => if h : u < n then l ⟨u, h⟩ j else 0
  let rv : ℕ → Fin 2 → ℝ := fun u j => if h : u < n then r ⟨u, h⟩ j else 0
  let vals : List ℝ := support.flatMap fun u => [lv u 0, rv u 0, lv u 1, rv u 1]
  let V : Finset ℝ := vals.toFinset
  let pos : ℝ → ℕ := fun t => if h : t ∈ V then ((V.orderIsoOfFin rfl).symm ⟨t, h⟩ : ℕ) else 0
  have pos_le_iff {t s : ℝ} (ht : t ∈ V) (hs : s ∈ V) : pos t ≤ pos s ↔ t ≤ s := by
    simp only [pos, ht, hs, dite_true]
    rw [← Fin.le_iff_val_le_val, OrderIso.le_iff_le, Subtype.mk_le_mk]
  have pos_lt (t : ℝ) : pos t < V.card + 1 := by
    simp only [pos]
    split
    · exact Nat.lt_succ_of_lt (Fin.isLt _)
    · omega
  have hVcard : V.card ≤ 8 * E.length := by
    have h₁ := List.toFinset_card_le vals
    have h₂ : vals.length = 4 * support.length := by
      simp only [vals, List.length_flatMap, List.length_cons, List.length_nil]
      clear * -
      induction support with
      | nil => rfl
      | cons u us ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; ring
    have h₃ : support.length = 2 * E.length := flatMap_pairs_length E
    change vals.toFinset.card ≤ _
    omega
  have hmem {u : ℕ} (hu : u ∈ support) (j : Fin 2) : lv u j ∈ V ∧ rv u j ∈ V := by
    have h (t : ℝ) (ht : t ∈ [lv u 0, rv u 0, lv u 1, rv u 1]) : t ∈ V :=
      List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨u, hu, ht⟩)
    fin_cases j
    · exact ⟨h _ (by simp), h _ (by simp)⟩
    · exact ⟨h _ (by simp), h _ (by simp)⟩
  let row : ℕ → Row := fun u => (u, pos (lv u 0), pos (rv u 0), pos (lv u 1), pos (rv u 1))
  have hlo (u : ℕ) (j : Fin 2) : lo (row u) j = pos (lv u j) := by fin_cases j <;> rfl
  have hhi (u : ℕ) (j : Fin 2) : hi (row u) j = pos (rv u j) := by fin_cases j <;> rfl
  let R : List Row := support.map row
  refine ⟨cut, cut.map sides, R, ?_, hsub, List.length_map _, ?_, ?_, ?_⟩
  · rw [check_iff]
    refine ⟨⟨hnd, hE⟩, hsub.nodup hnd, hsub.subset, hcut, hK1, hKc, ?_, ?_⟩
    · intro e he
      simp only [hasRow, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, R,
        List.mem_map]
      exact ⟨⟨_, ⟨e.1, List.mem_flatMap.mpr ⟨e, he, by simp⟩, rfl⟩, rfl⟩,
        ⟨_, ⟨e.2, List.mem_flatMap.mpr ⟨e, he, by simp⟩, rfl⟩, rfl⟩⟩
    · intro x hx
      simp only [R, List.mem_map] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      have hun := hsupp hu
      have hord (j : Fin 2) : lo (row u) j ≤ hi (row u) j := by
        rw [hlo, hhi, pos_le_iff (hmem hu j).1 (hmem hu j).2]
        simp only [lv, rv, hun, dite_true]
        exact hlr _ _
      simp only [rowFits, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
        List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
      refine ⟨⟨hord 0, hord 1⟩, fun y hy => ?_⟩
      simp only [R, List.mem_map] at hy
      obtain ⟨v, hv, rfl⟩ := hy
      have hvn := hsupp hv
      by_cases huv : v = u
      · left; exact huv
      refine Or.inr ?_
      have hne : (⟨u, hun⟩ : Fin n) ≠ ⟨v, hvn⟩ := fun h => huv (Fin.mk.inj h).symm
      have hA := hadj _ _ hne
      simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq, hne,
        not_false_eq_true, true_and] at hA
      rw [union_meet (hlr _) (hlr _)] at hA
      rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, touch_iff]
      change _ ↔ (u, v) ∈ E ∨ (v, u) ∈ E
      rw [hA]
      refine exists_congr fun j => exists_congr fun k => ?_
      rw [hlo, hhi, hlo, hhi, pos_le_iff (hmem hu j).1 (hmem hv k).2,
        pos_le_iff (hmem hv k).1 (hmem hu j).2]
      simp only [lv, rv, hun, hvn, dite_true]
  · rw [List.forall_mem_map]
    intro e _
    unfold sides
    split <;> decide
  · simp only [R, List.length_map]
    exact flatMap_pairs_length E
  · intro z hz
    simp only [R, List.mem_map] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    have := pos_lt (lv u 0)
    have := pos_lt (rv u 0)
    have := pos_lt (lv u 1)
    have := pos_lt (rv u 1)
    exact ⟨hsupp hu, by simp only [row]; omega, by simp only [row]; omega,
      by simp only [row]; omega, by simp only [row]; omega⟩

/-! ### Polynomial-time checks -/

private def accepts (i : MaxCutInstance) (w : Cert) : Bool :=
  check i.1 i.2.2 i.2.1 w.1 w.2.1 w.2.2

attribute [local fun_prop] PolyRaw.zip

private theorem checkPoly : PolyRaw (fun z : MaxCutInstance × Cert => accepts z.1 z.2) := by
  unfold accepts check cutFits
  delta marked hasRow rowFits
  simp only [touch, hit, Bool.beq_eq_decide_eq]
  fun_prop

/-! ### Encoding length of the witness constructed by `complete_math` -/

private theorem short {n K : ℕ} {E D C : List Edge} {L : List Row} (hD : D.Sublist E)
    (hC : C.length = D.length) (hC' : ∀ c ∈ C, c.1 < 2 ∧ c.2 < 2) (hL : L.length = 2 * E.length)
    (hL' : ∀ ρ ∈ L, ρ.1 < n ∧ ρ.2.1 < 8 * E.length + 1 ∧ ρ.2.2.1 < 8 * E.length + 1 ∧
      ρ.2.2.2.1 < 8 * E.length + 1 ∧ ρ.2.2.2.2 < 8 * E.length + 1) :
    (bitEncode (D, C, L)).length ≤ 64 * (bitEncode (n, E, K)).length ^ 2 := by
  let m := (bitEncode (n, E, K)).length
  have hm : 2 * n.size + 2 * (bitEncode E).length + 2 ≤ m := by
    simp only [m, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have he := length_le_length_bitEncode E
  have bD := length_bitEncode_sublist hD
  have bC := length_bitEncode_list_le (l := C) (m := 4) fun c hc => by
    obtain ⟨ha, hb⟩ := hC' c hc
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    have := size_le_self c.1
    have := size_le_self c.2
    omega
  -- In a row from `complete_math`, the four ranks contribute at most `7 * (8 * E.length)`
  -- bits before delimiters: the first three lengths count twice and the last counts once.
  have bL := length_bitEncode_list_le (l := L) (m := 28 * m) fun ρ hρ => by
    obtain ⟨hv, h₁, h₂, h₃, h₄⟩ := hL' ρ hρ
    have := Nat.size_le_size hv.le
    have := size_le_self ρ.2.1
    have := size_le_self ρ.2.2.1
    have := size_le_self ρ.2.2.2.1
    have := size_le_self ρ.2.2.2.2
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have hrows := bL.trans (Nat.mul_le_mul_right _ (show L.length ≤ m by omega))
  change (bitEncode (D, C, L)).length ≤ 64 * m ^ 2
  simp only [length_bitEncode_prod]
  nlinarith [hD.length_le]

/-- **SIMPLE MAX CUT on 2-interval graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem simpleMaxCutTwoInterval_mem_NP :
    simpleMaxCutTwoIntervalDec ∈ Cslib.Complexity.NP := by
  classical
  have cN := polyCanonical_nat
  have dN := polyDecodable_nat
  have cE := polyCanonical_list (polyCanonical_prod cN cN)
  have dE := polyDecodable_list (polyDecodable_prod dN dN)
  have cR : PolyCanonical Row := polyCanonical_prod cN
    (polyCanonical_prod cN (polyCanonical_prod cN (polyCanonical_prod cN cN)))
  have dR : PolyDecodable Row := polyDecodable_prod dN
    (polyDecodable_prod dN (polyDecodable_prod dN (polyDecodable_prod dN dN)))
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ SimpleMaxCutTwoIntervalFeasible i)
    (polyCanonical_prod cN (polyCanonical_prod cE cN))
    (polyDecodable_prod dN (polyDecodable_prod dE dN))
    (polyCanonical_prod cE (polyCanonical_prod cE (polyCanonical_list cR)))
    (polyDecodable_prod dE (polyDecodable_prod dE (polyDecodable_list dR)))
    (fun x => ?_) checkPoly (fun _ _ hw => sound hw) (Polynomial.C 64 * Polynomial.X ^ 2)
    (fun ⟨n, E, K⟩ hg => ?_)
  · cases hx : bitDecode (α := MaxCutInstance) x <;> simp [simpleMaxCutTwoIntervalDec, hx]
  · obtain ⟨D, C, L, hok, h₁, h₂, h₃, h₄, h₅⟩ := complete_math hg.1 hg.2
    exact ⟨(D, C, L), hok, by simpa using short (K := K) h₁ h₂ h₃ h₄ h₅⟩

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutTwoInterval
