/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoDirRecognitionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Finset.Sort

/-!
# Recognition of 2-DIR graphs belongs to NP

An axis segment is the product of its closed coordinate intervals, exactly one of which
has positive length. Ranking the endpoints on each axis preserves these lengths being
positive or zero, and all intersections, including contacts and parallel overlaps.

The certificate need only cover edge endpoints. We check every pair of records, so we can
use any record for each vertex, then add missing vertices at fresh heights. Neither the
certificate nor the running time needs a term linear in the binary-encoded vertex count.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoDirRecognition

open GeometricTravelingSalesman (point toInt)
open BitstringEncoding Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Edges := List (ℕ × ℕ)
private abbrev Box (α : Type) := (α × α) × (α × α)

private def Proper {α : Type} [LT α] (p : Box α) : Prop :=
  (p.1.1 < p.1.2 ∧ p.2.1 = p.2.2) ∨ (p.1.1 = p.1.2 ∧ p.2.1 < p.2.2)

private def Hit {α : Type} [LE α] (p q : Box α) : Prop :=
  (p.1.1 ≤ q.1.2 ∧ q.1.1 ≤ p.1.2) ∧ (p.2.1 ≤ q.2.2 ∧ q.2.1 ≤ p.2.2)

/-! ### Closed segments and coordinate intervals -/

private noncomputable def bounds (s : Seg) : Box ℝ :=
  let a := toPoint s.1
  let b := toPoint s.2
  ((min a.1 b.1, max a.1 b.1), (min a.2 b.2, max a.2 b.2))

private theorem bounds_proper {s : Seg} (hs : IsAxisSegment s) : Proper (bounds s) := by
  rcases hs with ⟨hne, hy | hx⟩
  · exact .inl ⟨min_lt_max.mpr (fun h => hne (Prod.ext h hy)), by
      simp only [bounds, hy, min_self, max_self]⟩
  · exact .inr ⟨by simp only [bounds, hx, min_self, max_self],
      min_lt_max.mpr (fun h => hne (Prod.ext hx h))⟩

private theorem points_eq {s : Seg} (hs : IsAxisSegment s) :
    segPoints s = Set.Icc (bounds s).1.1 (bounds s).1.2 ×ˢ
      Set.Icc (bounds s).2.1 (bounds s).2.2 := by
  have interval (a b z : ℝ) : z ∈ Set.Icc (min a b) (max a b) ↔
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = a + t * (b - a) := by
    rw [← segment_eq_Icc', segment_eq_image']
    simp only [Set.mem_image, Set.mem_Icc, smul_eq_mul, and_assoc, eq_comm (b := z)]
  change SimpleGraph.Segment (toPoint s.1) (toPoint s.2) = _
  ext p
  simp only [SimpleGraph.Segment, Set.mem_ofPred_eq, Set.mem_prod, bounds, interval]
  constructor
  · rintro ⟨t, h₀, h₁, hx, hy⟩
    exact ⟨⟨t, h₀, h₁, hx⟩, ⟨t, h₀, h₁, hy⟩⟩
  · rintro ⟨⟨t, ht, ht', hx⟩, ⟨u, hu, hu', hy⟩⟩
    rcases hs.2 with h | h
    · exact ⟨t, ht, ht', hx, by simpa only [h, sub_self, mul_zero] using hy⟩
    · exact ⟨u, hu, hu', by simpa only [h, sub_self, mul_zero] using hx, hy⟩

private theorem meet_iff {s t : Seg} (hs : IsAxisSegment s) (ht : IsAxisSegment t) :
    (segPoints s ∩ segPoints t).Nonempty ↔ Hit (bounds s) (bounds t) := by
  rw [points_eq hs, points_eq ht, Set.prod_inter_prod, Set.prod_nonempty_iff]
  simp only [Set.Icc_inter_Icc, Set.nonempty_Icc, sup_le_iff, le_inf_iff, Hit, bounds,
    min_le_max, true_and, and_true]
  exact and_congr and_comm and_comm

private def asSeg (p : Box ℕ) : Seg :=
  (((p.1.1, 0), (p.2.1, 0)), ((p.1.2, 0), (p.2.2, 0)))

private theorem axis_asSeg {p : Box ℕ} (hp : Proper p) : IsAxisSegment (asSeg p) := by
  simp only [IsAxisSegment, asSeg, toPoint, Function.comp_apply, Prod.map, point, toInt,
    Nat.cast_zero, sub_zero, Int.cast_natCast, ne_eq, Prod.mk.injEq, Nat.cast_inj]
  rcases hp with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact ⟨fun h => hx.ne h.1, .inl hy⟩
  · exact ⟨fun h => hy.ne h.2, .inr hx⟩

private theorem bounds_asSeg {p : Box ℕ} (hp : Proper p) :
    bounds (asSeg p) = (((p.1.1 : ℝ), (p.1.2 : ℝ)), ((p.2.1 : ℝ), (p.2.2 : ℝ))) := by
  have h : p.1.1 ≤ p.1.2 ∧ p.2.1 ≤ p.2.2 := by
    rcases hp with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> exact ⟨hx.le, hy.le⟩
  simp [bounds, toPoint, asSeg, Prod.map, point, toInt, ← Nat.cast_min, ← Nat.cast_max,
    min_eq_left h.1, min_eq_left h.2, max_eq_right h.1, max_eq_right h.2]

/-- A graph on `Fin n` is 2-DIR if its vertices have nondegenerate horizontal or vertical
segments with ordered natural endpoints and two distinct vertices are adjacent exactly when
their segments have a common lattice point. -/
public theorem isTwoDir_of_gridSegments {n : ℕ} {G : SimpleGraph (Fin n)}
    (P : Fin n → (ℕ × ℕ) × (ℕ × ℕ))
    (proper : ∀ v, (P v).1 < (P v).2 ∧
      ((P v).1.1 = (P v).2.1 ∨ (P v).1.2 = (P v).2.2))
    (adj : ∀ u v, u ≠ v → (G.Adj u v ↔
      (Set.Icc (P u).1 (P u).2 ∩ Set.Icc (P v).1 (P v).2).Nonempty)) :
    IsTwoDir G := by
  let p (v : Fin n) : Box ℕ := (((P v).1.1, (P v).2.1), ((P v).1.2, (P v).2.2))
  have hp (v) : Proper (p v) := by
    have h := proper v
    rw [Prod.lt_iff] at h
    dsimp [Proper, p]
    omega
  refine ⟨fun v => asSeg (p v), fun v => axis_asSeg (hp v), fun u v huv => ?_⟩
  rw [adj u v huv, meet_iff (axis_asSeg (hp u)) (axis_asSeg (hp v)),
    bounds_asSeg (hp u), bounds_asSeg (hp v), Set.Icc_inter_Icc, Set.nonempty_Icc,
    sup_le_iff, le_inf_iff, le_inf_iff, and_iff_right (proper u).1.le, and_iff_left (proper v).1.le]
  simp only [Prod.le_def, Hit, p, Nat.cast_le]
  exact and_and_and_comm

/-! ### A sparse table of natural boxes -/

-- A certificate is a list of vertices, each with a box.
private abbrev Cert := List (ℕ × Box ℕ)

private def Valid (es : Edges) (rs : Cert) : Prop :=
  (∀ e ∈ es, e.1 ∈ rs.map Prod.fst ∧ e.2 ∈ rs.map Prod.fst) ∧
  (∀ r ∈ rs, Proper r.2) ∧
  ∀ r ∈ rs, ∀ s ∈ rs,
    (r.1 = s.1 ∨ (r.1, s.1) ∈ es ∨ (s.1, r.1) ∈ es) ↔ Hit r.2 s.2

private theorem sound {n : ℕ} {es : Edges} {rs : Cert} (h : Valid es rs) :
    TwoDirRecognitionFeasible (n, es) := by
  classical
  let top := rs.toFinset.sup fun r => r.2.2.2
  have high (r) (hr : r ∈ rs) : r.2.2.2 ≤ top :=
    Finset.le_sup (f := fun a => a.2.2.2) (List.mem_toFinset.mpr hr)
  let fresh (v : Fin n) : Box ℕ := ((0, 1), (top + 1 + v.val, top + 1 + v.val))
  have pick (v : Fin n) : ∃ p : Box ℕ, Proper p ∧
      ((∃ r ∈ rs, r.1 = v.val ∧ p = r.2) ∨ (v.val ∉ rs.map Prod.fst ∧ p = fresh v)) := by
    by_cases hv : v.val ∈ rs.map Prod.fst
    · obtain ⟨r, hr, he⟩ := List.mem_map.mp hv
      exact ⟨_, h.2.1 r hr, .inl ⟨r, hr, he, rfl⟩⟩
    · exact ⟨fresh v, .inl ⟨Nat.zero_lt_one, rfl⟩, .inr ⟨hv, rfl⟩⟩
  choose p hp hc using pick
  have present {u v : Fin n} (hadj : (Graph (n, es)).Adj u v) :
      u.val ∈ rs.map Prod.fst ∧ v.val ∈ rs.map Prod.fst := by
    rcases hadj.2 with he | he
    · exact h.1 _ he
    · exact (h.1 _ he).symm
  refine ⟨fun v => asSeg (p v), fun v => axis_asSeg (hp v), fun u v huv => ?_⟩
  rw [meet_iff (axis_asSeg (hp u)) (axis_asSeg (hp v)), bounds_asSeg (hp u), bounds_asSeg (hp v)]
  have hne : u.val ≠ v.val := mt Fin.ext huv
  simp only [Hit, Nat.cast_le]
  change _ ↔ Hit (p u) (p v)
  rcases hc u with ⟨r, hr, er, eu⟩ | ⟨hu, eu⟩ <;>
    rcases hc v with ⟨s, hs, es', ev⟩ | ⟨hv, ev⟩ <;> rw [eu, ev]
  · rw [← h.2.2 r hr s hs, er, es', or_iff_right hne]
    exact ⟨fun ha => ha.2, fun ha => ⟨huv, ha⟩⟩
  · exact ⟨fun ha => (hv (present ha).2).elim, fun hh => by
      have := hh.2.2; have := high r hr; dsimp [fresh] at *; omega⟩
  · exact ⟨fun ha => (hu (present ha).1).elim, fun hh => by
      have := hh.2.1; have := high s hs; dsimp [fresh] at *; omega⟩
  · exact ⟨fun ha => (hu (present ha).1).elim, fun hh => by
      have := hh.2; dsimp [fresh] at this; omega⟩

/-! ### Compress each coordinate axis separately -/

-- Rank both ends together: the comparisons across intervals are the intersection tests.
private theorem rankAxis (vs : List ℕ) (p : ℕ → ℝ × ℝ) :
    ∃ q : ℕ → ℕ × ℕ, ∀ v ∈ vs,
      ((q v).1 ≤ 2 * vs.length ∧ (q v).2 ≤ 2 * vs.length) ∧
      ((q v).1 < (q v).2 ↔ (p v).1 < (p v).2) ∧
      ((q v).1 = (q v).2 ↔ (p v).1 = (p v).2) ∧
      ∀ u ∈ vs, (q v).1 ≤ (q u).2 ↔ (p v).1 ≤ (p u).2 := by
  let xs := vs.map (fun v => (p v).1) ++ vs.map (fun v => (p v).2)
  let S := xs.toFinset
  let f := (S.orderIsoOfFin rfl).symm
  have bound : S.card ≤ 2 * vs.length :=
    (List.toFinset_card_le xs).trans (by simp [xs, two_mul])
  have lo (v) (hv : v ∈ vs) : (p v).1 ∈ S :=
    List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩))
  have hi (v) (hv : v ∈ vs) : (p v).2 ∈ S :=
    List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨v, hv, rfl⟩))
  let q (v : ℕ) := if hv : v ∈ vs then
    ((f ⟨_, lo v hv⟩).val, (f ⟨_, hi v hv⟩).val) else (0, 0)
  refine ⟨q, fun v hv => ?_⟩
  rw [show q v = _ from dite_eq_left hv]
  refine ⟨⟨(Fin.isLt _).le.trans bound, (Fin.isLt _).le.trans bound⟩,
    f.lt_iff_lt, ?_, fun u hu => ?_⟩
  · rw [← Fin.ext_iff, f.injective.eq_iff, Subtype.mk.injEq]
  · simp only [q, dite_eq_left hu]
    exact f.le_iff_le

private theorem complete {n : ℕ} {es : Edges}
    (hw : WellFormed (n, es)) (hf : TwoDirRecognitionFeasible (n, es)) :
    ∃ rs, Valid es rs ∧ (bitEncode rs).length ≤ 146 * (bitEncode (n, es)).length ^ 2 := by
  obtain ⟨rep, axis, adj⟩ := hf
  let vs := es.map Prod.fst ++ es.map Prod.snd
  have cov (e) (he : e ∈ es) : e.1 ∈ vs ∧ e.2 ∈ vs :=
    ⟨List.mem_append_left _ (List.mem_map_of_mem he),
      List.mem_append_right _ (List.mem_map_of_mem he)⟩
  have hv (v) (h : v ∈ vs) : v < n := by
    rcases List.mem_append.mp h with h | h <;> obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    · exact (hw.2 e he).1
    · exact (hw.2 e he).2.1
  let b (v : ℕ) : Box ℝ := if h : v < n then bounds (rep ⟨v, h⟩) else 0
  obtain ⟨X, hX⟩ := rankAxis vs fun v => (b v).1
  obtain ⟨Y, hY⟩ := rankAxis vs fun v => (b v).2
  let p (v) : Box ℕ := (X v, Y v)
  let row (v) : ℕ × Box ℕ := (v, p v)
  refine ⟨vs.map row, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [List.map_map, show Prod.fst ∘ row = id from rfl, List.map_id]
    exact cov
  · intro r hr
    obtain ⟨v, hm, rfl⟩ := List.mem_map.mp hr
    obtain ⟨-, xl, xe, -⟩ := hX v hm
    obtain ⟨-, yl, ye, -⟩ := hY v hm
    simp only [Proper, row, p, xl, xe, yl, ye, b, dite_eq_left (hv v hm)]
    exact bounds_proper (axis ⟨v, hv v hm⟩)
  · intro r hr s hs
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hs
    simp only [Hit, row, p, (hX u hu).2.2.2 v hv', (hX v hv').2.2.2 u hu,
      (hY u hu).2.2.2 v hv', (hY v hv').2.2.2 u hu, b,
      dite_eq_left (hv u hu), dite_eq_left (hv v hv')]
    by_cases he : u = v
    · subst v
      simp [bounds]
    · let a : Fin n := ⟨u, hv u hu⟩
      let d : Fin n := ⟨v, hv v hv'⟩
      have had : a ≠ d := fun h => he (congrArg Fin.val h)
      rw [or_iff_right he]
      exact (show ((u, v) ∈ es ∨ (v, u) ∈ es) ↔ (Graph (n, es)).Adj a d from
        ⟨fun h => ⟨had, h⟩, fun h => h.2⟩).trans
          ((adj a d had).trans (meet_iff (axis a) (axis d)))
  · have hl : vs.length = 2 * es.length := by
      rw [List.length_append, List.length_map, List.length_map, two_mul]
    have he := length_le_length_bitEncode es
    obtain ⟨N, hN⟩ : ∃ N, (bitEncode (n, es)).length = N := ⟨_, rfl⟩
    rw [hN]
    rw [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode] at hN
    dsimp only at hN
    have rows : ∀ r ∈ vs.map row, (bitEncode r).length ≤ 36 * N := by
      intro r hr
      obtain ⟨v, hm, rfl⟩ := List.mem_map.mp hr
      obtain ⟨⟨a, b⟩, -⟩ := hX v hm
      obtain ⟨⟨c, d⟩, -⟩ := hY v hm
      have hs := Nat.size_le_size (hv v hm).le
      have h₁ := size_le_self (X v).1
      have h₂ := size_le_self (X v).2
      have h₃ := size_le_self (Y v).1
      have h₄ := size_le_self (Y v).2
      simp only [row, p, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    refine (length_bitEncode_list_le rows).trans ?_
    rw [List.length_map]
    exact (Nat.mul_le_mul_right _ (show vs.length ≤ 2 * N by omega)).trans (by nlinarith)

/-! ### Membership in NP -/

-- The verifier's check on a decoded instance and a decoded certificate.
private def Check (i : TwoDirRecognitionInstance) (rs : Cert) : Prop :=
  WellFormed i ∧ Valid i.2 rs

private instance instDecidableCheck (i : TwoDirRecognitionInstance) (rs : Cert) :
    Decidable (Check i rs) := by
  unfold Check WellFormed Valid Proper Hit
  infer_instance

attribute [local fun_prop] PolyRaw.le in
private theorem polyCheck :
    PolyRaw fun q : TwoDirRecognitionInstance × Cert => decide (Check q.1 q.2) := by
  simp only [Check, WellFormed, Valid, Proper, Hit, ← List.dedup_eq_self, ne_eq,
    ← decide_eq_decide, Bool.decide_and, Bool.decide_or, decide_not, List.decide_forall_mem]
  fun_prop

/-- **RECOGNITION OF 2-DIR GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem twoDirRecognition_mem_NP :
    twoDirRecognitionDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have cp := polyCanonical_prod cn cn
  have dn := polyDecodable_nat
  have dp := polyDecodable_prod dn dn
  refine mem_NP_of_polyRaw (polyCanonical_prod cn (polyCanonical_list cp))
    (polyDecodable_prod dn (polyDecodable_list dp))
    (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cp cp)))
    (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dp dp)))
    (P := fun i => WellFormed i ∧ TwoDirRecognitionFeasible i) (fun x => ?_) polyCheck
    (fun _ _ h => (of_decide_eq_true h).imp_right sound) (146 * Polynomial.X ^ 2)
    fun i h => ?_
  · cases h : bitDecode (α := TwoDirRecognitionInstance) x <;> simp [twoDirRecognitionDec, h]
  · obtain ⟨rs, hv, hl⟩ := complete h.1 h.2
    exact ⟨rs, decide_eq_true ⟨h.1, hv⟩, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.TwoDirRecognition
