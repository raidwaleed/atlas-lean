/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PathwidthDefs
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.PathwidthLayout

/-!
# PATHWIDTH belongs to NP

A certificate lists a vertex, a slot in `0, …, K` and a nonempty closed interval of bag
indices below the vertex count in each row. Repeated rows for a vertex must agree on its
interval. Each edge must have rows for both endpoints with intersecting intervals. Distinct
vertices with intersecting intervals must use different slots. Isolated vertices need no row.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Pathwidth

open PathwidthChordalGraphs (PathwidthChordalGraphsInstance PathwidthChordalGraphsFeasible Graph)

@[expose] public section

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n` (no
duplicate edges in either orientation, no self-loops, endpoints in range), and `0 < K`. -/
def WellFormed (i : PathwidthChordalGraphsInstance) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    0 < i.2.2

open Classical in
/-- PATHWIDTH as a decision problem over bitstrings. -/
noncomputable def pathwidthDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := PathwidthChordalGraphsInstance) x with
  | some i => decide (WellFormed i ∧ PathwidthChordalGraphsFeasible i)
  | none => false

end

open MetaMathlibExt BitstringEncoding Finset
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev Row := ℕ × ℕ × ℕ × ℕ

private def fits (n k : ℕ) (r : Row) : Bool :=
  !decide (k < r.2.1) && !decide (r.2.2.2 < r.2.2.1) && decide (r.2.2.2 < n)

private def meet (a b : ℕ × ℕ) : Bool := !decide (b.2 < a.1) && !decide (a.2 < b.1)

private def compatible (r s : Row) : Bool :=
  if decide (r.1 = s.1) then
    decide (r.2.2.1 = s.2.2.1) && decide (r.2.2.2 = s.2.2.2)
  else !(decide (r.2.1 = s.2.1) && meet r.2.2 s.2.2)

private def covers (e : ℕ × ℕ) (r s : Row) : Bool :=
  decide (r.1 = e.1) && decide (s.1 = e.2) && meet r.2.2 s.2.2

private instance instDecidableWellFormed (i : PathwidthChordalGraphsInstance) :
    Decidable (WellFormed i) := inferInstanceAs (Decidable (_ ∧ _))

-- The verifier on a decoded instance and a decoded certificate.
private def check (i : PathwidthChordalGraphsInstance) (rs : List Row) : Bool :=
  decide (WellFormed i) && rs.all (fits i.1 i.2.2) && (rs.all fun r => rs.all (compatible r)) &&
    i.2.1.all fun e => rs.any fun r => rs.any (covers e r)

private theorem meet_iff (a b : ℕ × ℕ) : meet a b = true ↔ a.1 ≤ b.2 ∧ b.1 ≤ a.2 := by
  simp [meet]

private theorem fits_iff (n k : ℕ) (r : Row) : fits n k r = true ↔
    r.2.1 ≤ k ∧ r.2.2.1 ≤ r.2.2.2 ∧ r.2.2.2 < n := by
  simp [fits, and_assoc]

private theorem sound {i : PathwidthChordalGraphsInstance} {rs : List Row}
    (h : check i rs = true) : WellFormed i ∧ PathwidthChordalGraphsFeasible i := by
  classical
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, fits_iff, covers,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨hw, hf⟩, hc⟩, he⟩ := h
  -- Choose a single row for each vertex; repetitions have identical intervals.
  have select (v : Fin i.1) : ∃ r : Row, r.1 = v.val ∧
      (r ∈ rs ∨ r = (v.val, 0, i.1 + v.val, i.1 + v.val)) ∧
      ∀ s ∈ rs, s.1 = v.val → r.2.2 = s.2.2 := by
    by_cases hv : ∃ r ∈ rs, r.1 = v.val
    · obtain ⟨r, hr, hrv⟩ := hv
      refine ⟨r, hrv, .inl hr, fun s hs hsv => ?_⟩
      have := hc r hr s hs
      simpa [compatible, hrv, hsv, Prod.ext_iff] using this
    · exact ⟨_, rfl, .inr rfl, fun s hs hsv => (hv ⟨s, hs, hsv⟩).elim⟩
  choose row label mem agree using select
  let I (v : Fin i.1) := (row v).2.2
  have bounds (v) : (row v).2.1 ≤ i.2.2 ∧ (I v).1 ≤ (I v).2 ∧ (I v).2 < i.1 + i.1 := by
    unfold I
    rcases mem v with hr | hr
    · obtain ⟨a, b, c⟩ := hf _ hr
      exact ⟨a, b, by omega⟩
    · rw [hr]
      exact ⟨Nat.zero_le _, le_rfl, Nat.add_lt_add_left v.isLt _⟩
  let X (t : Fin (i.1 + i.1)) := univ.filter fun v => (I v).1 ≤ t.val ∧ t.val ≤ (I v).2
  have hit (v t) : v ∈ X t ↔ (I v).1 ≤ t.val ∧ t.val ≤ (I v).2 := by simp [X]
  have both (u v : Fin i.1) (huv : (u.val, v.val) ∈ i.2.1) : ∃ t, u ∈ X t ∧ v ∈ X t := by
    obtain ⟨r, hr, s, hs, ⟨hu, hv⟩, hm⟩ := he _ huv
    have hmeet : meet (I u) (I v) = true := by
      unfold I
      rwa [agree _ _ hr hu, agree _ _ hs hv]
    obtain ⟨a, b⟩ := (meet_iff ..).mp hmeet
    obtain ⟨-, c, d⟩ := bounds u
    obtain ⟨-, f, -⟩ := bounds v
    exact ⟨⟨max (I u).1 (I v).1, (max_le c b).trans_lt d⟩,
      (hit ..).mpr ⟨le_max_left .., max_le c b⟩, (hit ..).mpr ⟨le_max_right .., max_le a f⟩⟩
  refine ⟨hw, _, X, ⟨fun v => ⟨⟨_, (bounds v).2.2⟩, (hit ..).mpr ⟨(bounds v).2.1, le_rfl⟩⟩,
    ?_, ?_⟩, ?_⟩
  · intro u v huv
    change _ ∧ ((u.val, v.val) ∈ i.2.1 ∨ (v.val, u.val) ∈ i.2.1) at huv
    rcases huv.2 with h | h
    · exact both u v h
    · obtain ⟨t, hv, hu⟩ := both v u h
      exact ⟨t, hu, hv⟩
  · intro v t₁ t₂ t₃ h₁ h₂ h₃ h₄
    exact (hit ..).mpr ⟨((hit ..).mp h₃).1.trans h₁, le_trans h₂ ((hit ..).mp h₄).2⟩
  · intro t
    rw [← card_range (i.2.2 + 1)]
    refine card_le_card_of_injOn (fun v => (row v).2.1)
      (fun v _ => mem_range.mpr (Nat.lt_succ_of_le (bounds v).1)) ?_
    intro u hu v hv heq
    have h₁ := (hit u t).mp hu
    have h₂ := (hit v t).mp hv
    unfold I at h₁ h₂
    rcases mem u with a | a <;> rcases mem v with b | b
    · by_contra hne
      have hl : (row u).1 ≠ (row v).1 := by rw [label, label]; exact Fin.val_injective.ne hne
      have hm := (meet_iff ..).mpr ⟨h₁.1.trans h₂.2, h₂.1.trans h₁.2⟩
      simpa [compatible, hl, heq, hm] using hc _ a _ b
    · rw [b] at h₂
      have := (hf _ a).2.2
      dsimp only at h₂
      omega
    · rw [a] at h₁
      have := (hf _ b).2.2
      dsimp only at h₁
      omega
    · rw [a] at h₁
      rw [b] at h₂
      dsimp only at h₁ h₂
      omega

-- Greedily color a layout. The last vertex needs to avoid at most k earlier slots.
private theorem slots {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (e : Fin n ≃ Fin n) (small : ∀ j, (G.layoutFrontier e j).card ≤ k) (S : Finset (Fin n)) :
    ∃ c : Fin n → Fin (k + 1), ∀ x ∈ S, ∀ y ∈ S, x ∈ G.layoutFrontier e (e y) → c x ≠ c y := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ne
    · exact ⟨fun _ => 0, by simp⟩
    obtain ⟨v, hv, last⟩ := exists_max_image S e ne
    obtain ⟨c, hc⟩ := ih _ (erase_ssubset hv)
    have hlt : ((G.layoutFrontier e (e v)).image c).card < (univ : Finset (Fin (k + 1))).card := by
      rw [card_fin]
      exact Nat.lt_succ_of_le (card_image_le.trans (small _))
    obtain ⟨a, -, ha⟩ := exists_mem_notMem_of_card_lt_card hlt
    refine ⟨fun x => if x = v then a else c x, fun x hx y hy hxy => ?_⟩
    have earlier : e x < e y := by
      simp only [SimpleGraph.layoutFrontier, mem_filter] at hxy
      exact hxy.2.1
    have hne : x ≠ v := fun heq => (earlier.trans_le (last _ hy)).ne (congrArg e heq)
    simp only [hne, ↓reduceIte]
    split
    · subst y
      exact fun h => ha (mem_image.mpr ⟨x, hxy, h⟩)
    · exact hc x (mem_erase.mpr ⟨hne, hx⟩) y (mem_erase.mpr ⟨by assumption, hy⟩) hxy

private theorem complete {i : PathwidthChordalGraphsInstance} (hw : WellFormed i)
    (hf : PathwidthChordalGraphsFeasible i) :
    ∃ rs, check i rs = true ∧ (bitEncode rs).length ≤ 5 * (bitEncode i).length ^ 2 := by
  classical
  have layout := SimpleGraph.hasPathwidthAtMost_iff_layout.mp
    (show (Graph i).HasPathwidthAtMost i.2.2 from hf)
  rw [Fintype.card_fin] at layout
  obtain ⟨e, small⟩ := layout
  obtain ⟨c, hc⟩ := slots e small univ
  -- The last point of an interval is the latest position in the closed neighborhood.
  have latest (v : Fin i.1) : ∃ w, (w = v ∨ (Graph i).Adj v w) ∧
      ∀ z, z = v ∨ (Graph i).Adj v z → e z ≤ e w := by
    let S := univ.filter fun z => z = v ∨ (Graph i).Adj v z
    have mem (z) : z ∈ S ↔ z = v ∨ (Graph i).Adj v z := by simp [S]
    obtain ⟨w, hw, hm⟩ := exists_max_image S e ⟨v, (mem _).mpr (.inl rfl)⟩
    exact ⟨w, (mem _).mp hw, fun z hz => hm _ ((mem _).mpr hz)⟩
  choose last near hlast using latest
  let mk (v : Fin i.1) : Row := (v.val, (c v).val, (e v).val, (e (last v)).val)
  have earlier (x y) (h : e x < e y) (h' : e y ≤ e (last x)) : c x ≠ c y := by
    apply hc x (mem_univ _) y (mem_univ _)
    simp only [SimpleGraph.layoutFrontier, mem_filter]
    refine ⟨mem_univ _, h, last x, ?_, h'⟩
    exact (near x).resolve_left fun heq => (h.trans_le h').ne (congrArg e heq.symm)
  have compat (x y) : compatible (mk x) (mk y) = true := by
    by_cases h : x = y
    · simp [compatible, h]
    have hne := Fin.val_injective.ne h
    simp only [compatible, mk, hne, decide_false, Bool.false_eq_true, ↓reduceIte,
      Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true, decide_eq_true_eq, meet_iff]
    rintro ⟨heq, a, b⟩
    rcases lt_or_gt_of_ne (e.injective.ne h) with lt | gt
    · exact earlier x y lt b (Fin.ext heq)
    · exact earlier y x gt a (Fin.ext heq.symm)
  let left (a : {a // a ∈ i.2.1}) : Fin i.1 := ⟨a.val.1, (hw.1.2 _ a.property).1⟩
  let right (a : {a // a ∈ i.2.1}) : Fin i.1 := ⟨a.val.2, (hw.1.2 _ a.property).2.1⟩
  let vs := i.2.1.attach.map left ++ i.2.1.attach.map right
  refine ⟨vs.map mk, ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, List.all_eq_true, List.forall_mem_map, fits_iff,
      List.any_eq_true, covers, decide_eq_true_eq, meet_iff]
    refine ⟨⟨⟨hw, fun v _ => ⟨Nat.le_of_lt_succ (c v).isLt, hlast v v (.inl rfl),
      (e (last v)).isLt⟩⟩, fun x _ y _ => compat x y⟩, fun a ha => ?_⟩
    let p : {a // a ∈ i.2.1} := ⟨a, ha⟩
    have hadj : (Graph i).Adj (left p) (right p) :=
      ⟨fun h => (hw.1.2 _ ha).2.2.1 (congrArg Fin.val h), .inl ha⟩
    have hp := List.mem_attach i.2.1 p
    refine ⟨mk (left p), List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem hp)),
      mk (right p), List.mem_map_of_mem (List.mem_append_right _ (List.mem_map_of_mem hp)),
      ⟨rfl, rfl⟩, hlast _ _ (.inr hadj.symm), hlast _ _ (.inr hadj)⟩
  · have hrow : ∀ r ∈ vs.map mk, (bitEncode r).length ≤ 5 * i.1.size + 2 * i.2.2.size + 3 := by
      intro r hr
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
      have size (x : Fin i.1) := Nat.size_le_size x.isLt.le
      have := size v
      have := size (e v)
      have := size (e (last v))
      have := Nat.size_le_size (Nat.le_of_lt_succ (c v).isLt)
      simp only [mk, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    have hE := length_le_length_bitEncode i.2.1
    have hl : (vs.map mk).length = 2 * i.2.1.length := by simp [vs, two_mul]
    have hi := length_bitEncode_prod i
    rw [length_bitEncode_prod i.2] at hi
    simp only [BinaryNatEncoding.length_bitEncode] at hi
    calc
      _ ≤ _ := length_bitEncode_list_le hrow
      _ ≤ (bitEncode i).length * (5 * (bitEncode i).length) :=
        Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring

/-- **PATHWIDTH belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem pathwidth_mem_NP :
    pathwidthDec ∈ Cslib.Complexity.NP := by
  have hV : PolyRaw fun z : PathwidthChordalGraphsInstance × List Row => check z.1 z.2 := by
    unfold check WellFormed fits compatible covers meet
    simp only [← List.dedup_eq_self, ne_eq, Bool.decide_and, decide_not, List.decide_forall_mem]
    fun_prop
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ PathwidthChordalGraphsFeasible i)
    ?canonI ?decI ?canonC ?decC (fun x => ?_) hV (fun _ _ => sound) (5 * Polynomial.X ^ 2) ?_
  case canonI | canonC =>
    repeat' first | exact polyCanonical_nat | apply polyCanonical_prod | apply polyCanonical_list
  case decI | decC =>
    repeat' first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  · cases h : bitDecode (α := PathwidthChordalGraphsInstance) x <;> simp [pathwidthDec, h]
  · rintro i ⟨hw, hf⟩
    simpa using complete hw hf

end MetaMathlibExt.Complexity.NPComplete.Pathwidth
