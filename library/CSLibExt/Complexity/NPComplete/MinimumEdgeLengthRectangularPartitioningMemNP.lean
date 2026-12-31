/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioningDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.List.Perm.Subperm

/-!
# Minimum edge length rectangular partitioning belongs to NP

The certificate lists boxes by their inclusive opposite corners. Rather than scan a possibly
enormous coordinate range, we start at each lower corner and check closure under right and
upward steps within the box. We compute the edge length on the rectangles obtained from the
distinct boxes. A yes-instance with canonical encoding of length $n$ has an accepted certificate
of encoded length at most $n(2n+1)$: take the distinct boxes of the nonempty rectangles in a
feasible partition. Their corners are cells of the figure and their lower corners are distinct.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev Cell := ℕ × ℕ
private abbrev Box := Cell × Cell
private abbrev Input := MinimumEdgeLengthRectangularPartitioningInstance

/-! ### A bounded predicate on the certificate -/

private def Inside (b : Box) (c : Cell) : Prop :=
  b.1.1 ≤ c.1 ∧ c.1 ≤ b.2.1 ∧ b.1.2 ≤ c.2 ∧ c.2 ≤ b.2.2

private def ClosedBox (P : List Cell) (b : Box) : Prop :=
  b.1 ∈ P ∧ ∀ c ∈ P, Inside b c →
    (c.1 < b.2.1 → (c.1 + 1, c.2) ∈ P) ∧ (c.2 < b.2.2 → (c.1, c.2 + 1) ∈ P)

private def Valid (P : List Cell) (bs : List Box) : Prop :=
  (∀ b ∈ bs, ClosedBox P b) ∧
  (∀ c ∈ P, ∃ b ∈ bs, Inside b c) ∧
  (∀ c ∈ P, ∀ b ∈ bs, ∀ d ∈ bs, Inside b c → Inside d c → b = d)

private theorem corner_iff (P : List Cell) : NoCornerContact P ↔
    ∀ c ∈ P, ∀ d ∈ P, c.1 + 1 = d.1 → c.2 + 1 = d.2 ∨ d.2 + 1 = c.2 →
      (c.1, d.2) ∈ P ∨ (d.1, c.2) ∈ P := by
  constructor
  · rintro h ⟨x, y⟩ hc ⟨u, v⟩ hd hx hy
    dsimp only at hx hy ⊢
    subst u
    rcases hy with rfl | rfl
    · exact ((h x y).1 ⟨hc, hd⟩).symm
    · exact (h x v).2 ⟨hd, hc⟩
  · intro h x y
    constructor
    · exact fun ⟨hc, hd⟩ => (h _ hc _ hd rfl (.inl rfl)).symm
    · exact fun ⟨hd, hc⟩ => h _ hc _ hd rfl (.inr rfl)

/-! ### Geometry of the two representations -/

private abbrev Rect := ℕ × ℕ × ℕ × ℕ

private def rect (b : Box) : Rect :=
  (b.1.1, b.1.2, b.2.1 + 1 - b.1.1, b.2.2 + 1 - b.1.2)

private theorem in_rect (b : Box) (c : Cell) : inRect (rect b) c ↔ Inside b c := by
  unfold rect inRect Inside
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem closed_inside {P : List Cell} {b : Box} (h : ClosedBox P b)
    (c : Cell) (hc : Inside b c) : c ∈ P := by
  obtain ⟨x, y⟩ := c
  simp only [Inside] at hc
  obtain ⟨hx, hx', hy, hy'⟩ := hc
  induction y, hy using Nat.le_induction with
  | base =>
    induction x, hx using Nat.le_induction with
    | base => exact h.1
    | succ x hx ih =>
      exact (h.2 (x, b.1.2) (ih (by omega)) (by simp only [Inside]; omega)).1 (by dsimp; omega)
  | succ y hy ih =>
    exact (h.2 (x, y) (ih (by omega)) (by simp only [Inside]; omega)).2 (by dsimp; omega)

private theorem valid_partition {P : List Cell} {bs : List Box} (h : Valid P bs) :
    IsRectPartition P (bs.dedup.map rect) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr c hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
    exact closed_inside (h.1 b (List.mem_dedup.mp hb)) c ((in_rect _ _).mp hc)
  · rw [List.pairwise_map]
    apply (List.nodup_dedup bs).pairwise_of_forall_ne
    intro b hb d hd hne c hc
    have h₁ := (in_rect _ _).mp hc.1
    have h₂ := (in_rect _ _).mp hc.2
    have hb' := List.mem_dedup.mp hb
    exact hne (h.2.2 c (closed_inside (h.1 b hb') c h₁) b hb' d (List.mem_dedup.mp hd) h₁ h₂)
  · intro c hc
    obtain ⟨b, hb, hi⟩ := h.2.1 c hc
    exact ⟨rect b, List.mem_map_of_mem (List.mem_dedup.mpr hb), (in_rect _ _).mpr hi⟩

private def live (r : Rect) : Bool := decide (0 < r.2.2.1 ∧ 0 < r.2.2.2)

private def bounds (r : Rect) : Box :=
  ((r.1, r.2.1), (r.1 + r.2.2.1 - 1, r.2.1 + r.2.2.2 - 1))

private def boxes (rs : List Rect) : List Box := (rs.filter live).map bounds

private theorem inside_bounds {r : Rect} (h : live r) (c : Cell) :
    Inside (bounds r) c ↔ inRect r c := by
  simp only [Inside, bounds, live, inRect, Bool.and_eq_true, decide_eq_true_eq] at *
  omega

private theorem bounds_mem {rs : List Rect} {r : Rect} {c : Cell} (hr : r ∈ rs) (hc : inRect r c) :
    bounds r ∈ boxes rs ∧ Inside (bounds r) c := by
  have hl : live r := by
    simp only [live, inRect, Bool.and_eq_true, decide_eq_true_eq] at *
    omega
  exact ⟨List.mem_map_of_mem (List.mem_filter.mpr ⟨hr, hl⟩), (inside_bounds hl c).mpr hc⟩

private theorem corners_mem {P : List Cell} {rs : List Rect} (h : IsRectPartition P rs)
    {b : Box} (hb : b ∈ boxes rs) : b.1 ∈ P ∧ b.2 ∈ P ∧ Inside b b.1 := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
  obtain ⟨hm, hl⟩ := List.mem_filter.mp hr
  have hl' := hl
  simp only [live, decide_eq_true_eq] at hl'
  have lo : Inside (bounds r) (bounds r).1 := by simp only [Inside, bounds]; omega
  have hi : Inside (bounds r) (bounds r).2 := by simp only [Inside, bounds]; omega
  exact ⟨h.1 r hm _ ((inside_bounds hl _).mp lo), h.1 r hm _ ((inside_bounds hl _).mp hi), lo⟩

private theorem boxes_valid {P : List Cell} {rs : List Rect} (h : IsRectPartition P rs) :
    Valid P (boxes rs) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    refine ⟨(corners_mem h hb).1, ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
    obtain ⟨hm, hl⟩ := List.mem_filter.mp hr
    intro c _ hi
    unfold Inside at hi
    constructor
    · intro hx
      exact h.1 r hm _ ((inside_bounds hl _).mp (by simp only [Inside]; omega))
    · intro hy
      exact h.1 r hm _ ((inside_bounds hl _).mp (by simp only [Inside]; omega))
  · intro c hc
    obtain ⟨r, hr, hi⟩ := h.2.2 c hc
    exact ⟨_, bounds_mem hr hi⟩
  · intro c _ b hb d hd hi hj
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hd
    obtain ⟨hm, hl⟩ := List.mem_filter.mp hr
    obtain ⟨hn, hk⟩ := List.mem_filter.mp hs
    have : Std.Symm RectDisjoint := ⟨fun _ _ hd c hc => hd c hc.symm⟩
    by_cases he : r = s
    · exact congrArg bounds he
    · exact (h.2.1.forall hm hn he c ⟨(inside_bounds hl _).mp hi,
        (inside_bounds hk _).mp hj⟩).elim

private theorem edgeLength_boxes (P : List Cell) (rs : List Rect) :
    edgeLength P ((boxes rs).dedup.map rect) = edgeLength P rs := by
  have same (c d : Cell) :
      ((boxes rs).dedup.map rect).any (fun r => inRect r c && inRect r d) =
        rs.any (fun r => inRect r c && inRect r d) := by
    rw [List.any_map, Bool.eq_iff_iff]
    simp only [List.any_eq_true, Function.comp_apply, Bool.and_eq_true, List.mem_dedup, in_rect]
    constructor
    · rintro ⟨b, hb, hc, hd⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      obtain ⟨hm, hl⟩ := List.mem_filter.mp hr
      exact ⟨r, hm, (inside_bounds hl _).mp hc, (inside_bounds hl _).mp hd⟩
    · rintro ⟨r, hr, hc, hd⟩
      exact ⟨bounds r, (bounds_mem hr hc).1, (bounds_mem hr hc).2, (bounds_mem hr hd).2⟩
  simp only [edgeLength, same]

/-! ### Bounding the witness constructed from a partition -/

private theorem box_count {P : List Cell} {rs : List Rect} (h : IsRectPartition P rs) :
    (boxes rs).dedup.length ≤ P.length := by
  have hn : ((boxes rs).dedup.map Prod.fst).Nodup := by
    apply (List.nodup_dedup _).map_on
    intro b hb d hd he
    have h₁ := corners_mem h (List.mem_dedup.mp hb)
    have h₂ := corners_mem h (List.mem_dedup.mp hd)
    exact (boxes_valid h).2.2 b.1 h₁.1 b (List.mem_dedup.mp hb) d (List.mem_dedup.mp hd)
      h₁.2.2 (he.symm ▸ h₂.2.2)
  rw [← List.length_map (f := Prod.fst)]
  apply List.Subperm.length_le (hn.subperm _)
  intro c hc
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
  exact (corners_mem h (List.mem_dedup.mp hb)).1

private theorem short_witness {i : Input} {rs : List Rect} (hp : IsRectPartition i.1 rs) :
    (bitEncode (boxes rs).dedup).length ≤
      (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  have hi := length_bitEncode_prod i
  refine (length_bitEncode_list_le (m := (bitEncode i).length) ?_).trans
    (Nat.mul_le_mul_right _ ((box_count hp).trans ?_))
  · intro b hb
    obtain ⟨hx, hy, -⟩ := corners_mem hp (List.mem_dedup.mp hb)
    have h₁ := length_bitEncode_le_of_mem hx
    have h₂ := length_bitEncode_le_of_mem hy
    rw [length_bitEncode_prod b]
    omega
  · have := length_le_length_bitEncode i.1
    omega

/-! ### The polynomial-time verifier and the decision problem -/

private def Accept (i : Input) (bs : List Box) : Prop :=
  WellFormed i ∧ Valid i.1 bs ∧ edgeLength i.1 (bs.dedup.map rect) ≤ i.2

attribute [local fun_prop] PolyRaw.le

open Classical in
private theorem polyAccept : PolyRaw (fun z : Input × List Box => decide (Accept z.1 z.2)) := by
  simp only [Accept, WellFormed, corner_iff, ← List.dedup_eq_self, Valid, ClosedBox, Inside,
    List.decide_forall_mem, List.decide_exists_mem, Bool.decide_and, Bool.decide_or,
    or_imp, decide_implies, dite_eq_ite, edgeLength, inRect]
  unfold rect
  fun_prop

/-- **MINIMUM EDGE LENGTH RECTANGULAR PARTITIONING belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem minimumEdgeLengthRectangularPartitioning_mem_NP :
    minimumEdgeLengthRectangularPartitioningDec ∈ Cslib.Complexity.NP := by
  classical
  have cell := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have cellDec := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ MinimumEdgeLengthRectangularPartitioningFeasible i)
    (polyCanonical_prod (polyCanonical_list cell) polyCanonical_nat)
    (polyDecodable_prod (polyDecodable_list cellDec) polyDecodable_nat)
    (polyCanonical_list (polyCanonical_prod cell cell))
    (polyDecodable_list (polyDecodable_prod cellDec cellDec)) ?_ polyAccept ?_
    (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) ?_
  · intro x
    cases hx : bitDecode (α := Input) x <;> simp [minimumEdgeLengthRectangularPartitioningDec, hx]
  · intro i bs h
    obtain ⟨hw, hv, hk⟩ := of_decide_eq_true h
    exact ⟨hw, _, valid_partition hv, hk⟩
  · rintro i ⟨hw, rs, hp, hk⟩
    refine ⟨(boxes rs).dedup, decide_eq_true ?_, by simpa using short_witness (i := i) hp⟩
    refine ⟨hw, ?_, ?_⟩
    · simpa only [Valid, List.mem_dedup] using boxes_valid hp
    · rwa [List.dedup_idem, edgeLength_boxes]

end MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning
