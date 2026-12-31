/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TreewidthDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fintype.Basic
import CSLibExt.Complexity.NPComplete.TreewidthRankedBags
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# TREEWIDTH belongs to NP

This module proves `MetaMathlibExt.Complexity.NPComplete.Treewidth.treewidth_mem_NP`.

The verifier checks the edge list for well-formedness and reads a list of ranked bags. Each
row records a vertex, its rank and the earlier vertices of its bag. Rows for the same vertex
must agree on the rank and the set of earlier vertices. A vertex with no row gets an empty
set of earlier vertices. The verifier only loops over the supplied lists, never up to the
vertex count or the width bound.

For a well-formed instance with a decomposition of width at most the bound, `certificate`
constructs one row per vertex touching an edge. It removes isolated vertices from the bags
and, when a nonempty set of earlier vertices needs a parent, skips isolated ancestors.
Thus the number of rows and the length of each list of earlier vertices are at most twice
the number of edges. The vertex labels and ranks fit in the bit length of the vertex count.

That TREEWIDTH lies in NP is standard: a tree decomposition of width at most the bound is a
certificate that can be checked in polynomial time. The ranked-bag certificate above is a
compact form of such a decomposition.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Treewidth

open Classical in
/-- TREEWIDTH as a decision problem over bitstrings. -/
noncomputable def treewidthDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := TreewidthInstance) x with
  | some i => decide (WellFormed i ∧ TreewidthFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod)

section Helpers

/-- A row: a vertex, its rank and the earlier vertices of its bag. -/
private abbrev Row := ℕ × ℕ × List ℕ

/-- The tests on one row `r` of the row list `R`. -/
private def RowOK (n k : ℕ) (R : List Row) (r : Row) : Prop :=
  r.1 < n ∧ r.2.2.length ≤ k ∧
    (∀ s ∈ R, r.1 = s.1 → r.2.1 = s.2.1 ∧ ∀ a ∈ r.2.2, a ∈ s.2.2) ∧
    (r.2.2.length ≤ 0 ∨ ∃ p ∈ R, p.2.1 < r.2.1 ∧ ∀ a ∈ r.2.2, a = p.1 ∨ a ∈ p.2.2)

/-- The edge `e` is recorded in the row of one of its endpoints. -/
private def Covered (R : List Row) (e : ℕ × ℕ) : Prop :=
  ∃ r ∈ R, (r.1 = e.1 ∧ e.2 ∈ r.2.2) ∨ (r.1 = e.2 ∧ e.1 ∈ r.2.2)

private def Accept (i : TreewidthInstance) (R : List Row) : Prop :=
  WellFormed i ∧ (∀ r ∈ R, RowOK i.1 i.2.2 R r) ∧ ∀ e ∈ i.2.1, Covered R e

private theorem edge_adj {n : ℕ} {E : List (ℕ × ℕ)} {u v : Fin n} :
    (Cslib.Complexity.Karp.edgeGraph n E).Adj u v ↔
      u ≠ v ∧ ((u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E) :=
  SimpleGraph.fromRel_adj _ _ _

/-! ### Soundness -/

private theorem accept_sound {n k : ℕ} {E : List (ℕ × ℕ)} {R : List Row}
    (h : Accept (n, E, k) R) : WellFormed (n, E, k) ∧ TreewidthFeasible (n, E, k) := by
  classical
  obtain ⟨hw, hrows, hcov⟩ := h
  dsimp only at hrows hcov
  refine ⟨hw, ?_⟩
  let owns (v : Fin n) (r : Row) : Prop := r ∈ R ∧ r.1 = v.val
  let d (v : Fin n) : ℕ := if h : ∃ r, owns v r then (Classical.choose h).2.1 else 0
  let B (v : Fin n) : Finset (Fin n) :=
    Finset.univ.filter fun w => ∃ r, owns v r ∧ w.val ∈ r.2.2
  have agree {v : Fin n} {r s : Row} (hr : owns v r) (hs : owns v s) :=
    (hrows s hs.1).2.2.1 r hr.1 (hs.2.trans hr.2.symm)
  have hd {v : Fin n} {r : Row} (hr : owns v r) : d v = r.2.1 := by
    have h : ∃ r, owns v r := ⟨r, hr⟩
    simp only [d, h, ↓reduceDIte]
    exact (agree hr (Classical.choose_spec h)).1
  have hB {v : Fin n} {r : Row} (hr : owns v r) {w : Fin n} (hw : w ∈ B v) : w.val ∈ r.2.2 := by
    obtain ⟨s, hs, hws⟩ := (Finset.mem_filter.mp hw).2
    exact (agree hr hs).2 _ hws
  have mem {v w : Fin n} {r : Row} (hr : r ∈ R) (hv : r.1 = v.val) (hw : w.val ∈ r.2.2) :
      w ∈ B v :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, ⟨hr, hv⟩, hw⟩
  refine treewidthAtMost_of_rankedBags d B ?_ ?_ ?_
  · intro v
    by_cases h : ∃ r, owns v r
    · obtain ⟨r, hr⟩ := h
      have hs : (B v).map Fin.valEmbedding ⊆ r.2.2.toFinset := by
        intro a ha
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp ha
        exact List.mem_toFinset.mpr (hB hr hw)
      have hcard := Finset.card_le_card hs
      rw [Finset.card_map] at hcard
      exact hcard.trans ((List.toFinset_card_le _).trans (hrows r hr.1).2.1)
    · have h0 : B v = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun w hw => ?_
        obtain ⟨r, hr, -⟩ := (Finset.mem_filter.mp hw).2
        exact h ⟨r, hr⟩
      simp [h0]
  · intro u v huv
    rcases (edge_adj.mp huv).2 with he | he
    · obtain ⟨r, hr, h | h⟩ := hcov _ he
      · exact Or.inl (mem hr h.1 h.2)
      · exact Or.inr (mem hr h.1 h.2)
    · obtain ⟨r, hr, h | h⟩ := hcov _ he
      · exact Or.inr (mem hr h.1 h.2)
      · exact Or.inl (mem hr h.1 h.2)
  · intro v
    rcases (B v).eq_empty_or_nonempty with h0 | ⟨w, hw⟩
    · exact Or.inl h0
    obtain ⟨r, hr, hwr⟩ := (Finset.mem_filter.mp hw).2
    rcases (hrows r hr.1).2.2.2 with h0 | ⟨p, hp, hlt, hsub⟩
    · have := List.length_pos_of_mem hwr
      omega
    let q : Fin n := ⟨p.1, (hrows p hp).1⟩
    refine Or.inr ⟨q, ?_, fun x hx => ?_⟩
    · rw [hd (r := p) ⟨hp, rfl⟩, hd hr]
      exact hlt
    · rcases hsub _ (hB hr hx) with e | e
      · exact Finset.mem_insert.mpr (Or.inl (Fin.ext e))
      · exact Finset.mem_insert_of_mem (mem hp rfl e)

/-! ### Completeness -/

/-- In ranked bags, a set of marked vertices covered by a vertex and its set is also covered by
a marked vertex of no larger rank and its set. -/
private theorem descend {n : ℕ} (d : Fin n → ℕ) (B : Fin n → Finset (Fin n))
    (hp : ∀ u, B u = ∅ ∨ ∃ p, d p < d u ∧ B u ⊆ insert p (B p)) (S X : Finset (Fin n))
    (hX : X.Nonempty) (hXS : X ⊆ S) :
    ∀ w, X ⊆ insert w (B w) → ∃ p ∈ S, d p ≤ d w ∧ X ⊆ insert p (B p) := by
  suffices h : ∀ m w, d w = m → X ⊆ insert w (B w) →
      ∃ p ∈ S, d p ≤ d w ∧ X ⊆ insert p (B p) from fun w => h _ w rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro w hm hw
    by_cases hwS : w ∈ S
    · exact ⟨w, hwS, le_rfl, hw⟩
    have hsub : X ⊆ B w := fun x hx =>
      (Finset.mem_insert.mp (hw hx)).resolve_left fun e => hwS (e ▸ hXS hx)
    rcases hp w with h0 | ⟨q, hq, hwq⟩
    · obtain ⟨x, hx⟩ := hX
      have := hsub hx
      simp [h0] at this
    obtain ⟨p, hpS, hpq, hXp⟩ := ih (d q) (hm ▸ hq) q rfl (hsub.trans hwq)
    exact ⟨p, hpS, hpq.trans hq.le, hXp⟩

private theorem certificate {n k : ℕ} {E : List (ℕ × ℕ)} (hw : WellFormed (n, E, k))
    (hf : TreewidthFeasible (n, E, k)) :
    ∃ R : List Row, Accept (n, E, k) R ∧ R.length ≤ 2 * E.length ∧
      ∀ r ∈ R, r.1 < n ∧ r.2.1 ≤ n ∧ r.2.2.length ≤ 2 * E.length ∧ ∀ a ∈ r.2.2, a < n := by
  classical
  obtain ⟨d, B, hd, hk, hedge, hpar⟩ := TreewidthAtMost.rankedBags hf
  let S : Finset (Fin n) := Finset.univ.filter fun v => ∃ e ∈ E, e.1 = v.val ∨ e.2 = v.val
  let B' (u : Fin n) : Finset (Fin n) := (B u).filter (· ∈ S)
  have hBS (u : Fin n) : B' u ⊆ S := fun x hx => (Finset.mem_filter.mp hx).2
  have hS : S.card ≤ 2 * E.length := by
    have hsub : S.map Fin.valEmbedding ⊆ (E.map Prod.fst ++ E.map Prod.snd).toFinset := by
      intro a ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨e, he, h | h⟩ := (Finset.mem_filter.mp hv).2
      · exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, h⟩))
      · exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, h⟩))
    have h := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
    simpa [two_mul] using h
  have hpar' (u : Fin n) : B' u = ∅ ∨ ∃ p ∈ S, d p < d u ∧ B' u ⊆ insert p (B' p) := by
    rcases (B' u).eq_empty_or_nonempty with h0 | hne
    · exact Or.inl h0
    rcases hpar u with h0 | ⟨w, hwu, hsub⟩
    · obtain ⟨x, hx⟩ := hne
      simp [B', h0] at hx
    obtain ⟨p, hpS, hpw, hXp⟩ :=
      descend d B hpar S (B' u) hne (hBS u) w ((Finset.filter_subset _ _).trans hsub)
    refine Or.inr ⟨p, hpS, hpw.trans_lt hwu, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp (hXp hx) with e | e
    · exact Finset.mem_insert.mpr (Or.inl e)
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨e, hBS u hx⟩)
  let L (v : Fin n) : List ℕ := (B' v).toList.map Fin.val
  have hL {v w : Fin n} (h : w ∈ B' v) : w.val ∈ L v :=
    List.mem_map.mpr ⟨w, Finset.mem_toList.mpr h, rfl⟩
  have hLlen (v : Fin n) : (L v).length = (B' v).card := by simp [L]
  let row (v : Fin n) : Row := (v.val, d v, L v)
  let R := S.toList.map row
  have hR {v : Fin n} (hv : v ∈ S) : row v ∈ R :=
    List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hv, rfl⟩
  refine ⟨R, ⟨hw, ?_, ?_⟩, by simpa [R] using hS, ?_⟩
  · intro r hr
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
    refine ⟨v.isLt, ?_, ?_, ?_⟩
    · exact (hLlen v).le.trans ((Finset.card_filter_le _ _).trans (hk v))
    · intro s hs hvs
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp hs
      obtain rfl : v = w := Fin.ext hvs
      exact ⟨rfl, fun a ha => ha⟩
    · rcases hpar' v with h0 | ⟨p, hpS, hlt, hsub⟩
      · left
        simp [row, hLlen, h0]
      refine Or.inr ⟨row p, hR hpS, hlt, fun a ha => ?_⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      rcases Finset.mem_insert.mp (hsub (Finset.mem_toList.mp hx)) with e | e
      · exact Or.inl (congrArg Fin.val e)
      · exact Or.inr (hL e)
  · intro e he
    obtain ⟨h₁, h₂, hne, -⟩ := hw.2 e he
    let u : Fin n := ⟨e.1, h₁⟩
    let v : Fin n := ⟨e.2, h₂⟩
    have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, Or.inl rfl⟩
    have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, Or.inr rfl⟩
    have hadj : (Cslib.Complexity.Karp.edgeGraph n E).Adj u v :=
      edge_adj.mpr ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
    rcases hedge u v hadj with h | h
    · exact ⟨row u, hR huS, Or.inl ⟨rfl, hL (Finset.mem_filter.mpr ⟨h, hvS⟩)⟩⟩
    · exact ⟨row v, hR hvS, Or.inr ⟨rfl, hL (Finset.mem_filter.mpr ⟨h, huS⟩)⟩⟩
  · intro r hr
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
    refine ⟨v.isLt, hd v, ?_, ?_⟩
    · exact (hLlen v).le.trans ((Finset.card_le_card (hBS v)).trans hS)
    · intro a ha
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact x.isLt

private theorem complete {n k : ℕ} {E : List (ℕ × ℕ)} (hw : WellFormed (n, E, k))
    (hf : TreewidthFeasible (n, E, k)) :
    let N := (bitEncode (n, E, k)).length
    ∃ R : List Row, Accept (n, E, k) R ∧
      (bitEncode R).length ≤ N * (2 * (N + (N + N * N)) + 1) := by
  intro N
  obtain ⟨R, hacc, hR, hrows⟩ := certificate hw hf
  refine ⟨R, hacc, ?_⟩
  have bounds : 2 * E.length ≤ N ∧ 2 * (bitEncode n).length + 1 ≤ N := by
    have := PolyRaw.length_le_encode_list E
    simp only [N, length_bitEncode_prod]
    omega
  have small (a : ℕ) (ha : a ≤ n) : (bitEncode a).length ≤ (bitEncode n).length := by
    simpa only [BinaryNatEncoding.length_bitEncode] using Nat.size_le_size ha
  have hrow (r : Row) (hr : r ∈ R) : (bitEncode r).length ≤ N + (N + N * N) := by
    obtain ⟨hr₁, hr₂, hr₃, hr₄⟩ := hrows r hr
    have hl := length_bitEncode_list_le (l := r.2.2) fun a ha => small a (hr₄ a ha).le
    have hm := hl.trans (Nat.mul_le_mul (hr₃.trans bounds.1) bounds.2)
    have ha := small _ hr₁.le
    have hb := small _ hr₂
    rw [length_bitEncode_prod r, length_bitEncode_prod r.2]
    omega
  exact (length_bitEncode_list_le hrow).trans (Nat.mul_le_mul_right _ (hR.trans bounds.1))

/-! ### Polynomial-time tests on decoded data -/

attribute [local fun_prop] PolyRaw.le

open Classical in
private theorem acceptTest : PolyRaw (fun z : TreewidthInstance × List Row =>
    decide (Accept z.1 z.2)) := by
  simp only [Accept, WellFormed, RowOK, Covered, ← List.dedup_eq_self, ne_eq,
    Bool.decide_and, Bool.decide_or, decide_not, List.decide_forall_mem, List.decide_exists_mem,
    decide_implies, dite_eq_ite]
  fun_prop

end Helpers

/-- **TREEWIDTH belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem treewidth_mem_NP :
    treewidthDec ∈ Cslib.Complexity.NP
    := by
  classical
  have c := polyCanonical_nat
  have d := polyDecodable_nat
  have ce := polyCanonical_list (polyCanonical_prod c c)
  have de := polyDecodable_list (polyDecodable_prod d d)
  have cr := polyCanonical_prod c (polyCanonical_prod c (polyCanonical_list c))
  have dr := polyDecodable_prod d (polyDecodable_prod d (polyDecodable_list d))
  let X : Polynomial ℕ := Polynomial.X
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ TreewidthFeasible i)
    (polyCanonical_prod c (polyCanonical_prod ce c))
    (polyDecodable_prod d (polyDecodable_prod de d))
    (polyCanonical_list cr) (polyDecodable_list dr) (fun x => ?_) acceptTest
    (fun _ _ h => accept_sound (of_decide_eq_true h)) (X * (2 * (X + (X + X * X)) + 1))
    (fun i hg => ?_)
  · cases hx : bitDecode (α := TreewidthInstance) x <;> simp [treewidthDec, hx]
  · obtain ⟨R, ha, hlen⟩ := complete hg.1 hg.2
    exact ⟨R, decide_eq_true ha, by simpa [X] using hlen⟩

end MetaMathlibExt.Complexity.NPComplete.Treewidth
