/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BoxicityTwoDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GridIntersectionGraphRecognitionHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.Fin.Basic
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to BOXICITY AT MOST 2

BOXICITY AT MOST 2 asks whether a graph is the intersection graph of axis-parallel rectangles in the
plane, one per vertex. This module proves `satDec_polyManyOneRed_boxicityTwo`: SAT reduces to
BOXICITY AT MOST 2 by a polynomial-time many-one reduction. The NP-hardness of this problem is a
published result of J. Kratochvíl (Discrete Applied Mathematics 52 (1994), 233-252). It is
formalized here; the formalization makes no claim of independence or priority.

The reduction starts from GRID INTERSECTION GRAPH RECOGNITION: given a bipartite graph, are there
pairwise disjoint horizontal segments for the vertices of one part and pairwise disjoint vertical
segments for those of the other part, such that vertices of different parts are adjacent exactly
when their segments meet? It replaces every vertex by two nonadjacent copies and every edge by the
four edges between copies of its ends.

* **From segments to rectangles.** Refine the grid so that every row and every column becomes two,
  and draw every segment twice, once in each of its two rows or columns. These degenerate rectangles
  represent the new graph.
* **From rectangles to segments.** The rectangles of the two copies of a vertex are disjoint, so
  their projections to one of the axes are disjoint. The rectangles of both copies of a neighbour
  meet both of them, so their projections to this axis cover the gap in between and overlap; hence
  their projections to the other axis are disjoint. Take for every vertex the side of its first
  rectangle that faces the second one. For adjacent vertices these sides are perpendicular and
  cross, and for nonadjacent vertices they do not meet, since the rectangles do not. A side with the
  wrong direction for its part of the graph is reflected in the diagonal and moved away from the
  others. This is done to both ends of an edge or to neither, so it keeps every crossing and adds
  none.

## References

* [J. Kratochvíl, *A special planar satisfiability problem and a consequence of its
  NP-completeness* (abstract, pp. 233-252)][kratochvil1994planar] (not read; unverified):
  NP-completeness of recognizing graphs of boxicity at most 2.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BoxicityTwo

open BitstringEncoding Cslib.Complexity.PolynomialEncoding
open GridIntersectionGraphRecognition (GridIntersectionGraphRecognitionFeasible
  gridIntersectionGraphRecognitionDec satDec_polyManyOneRed_gridIntersectionGraphRecognition)

-- An instance `(a, b, E)`: a bipartite graph with parts of `a` and `b` vertices and edge list `E`.
private abbrev Bipartite :=
  GridIntersectionGraphRecognition.GridIntersectionGraphRecognitionInstance

/-! ### Doubling the vertices -/

-- The edges between the copies of the ends of `e`, in a graph with parts of `a` and `b` vertices.
-- The copies of the vertex `u` of the first part are `u * 2` and `u * 2 + 1`, and those of the
-- vertex `w` of the second part are `a * 2 + w * 2` and `a * 2 + w * 2 + 1`. An edge that is out of
-- range becomes a loop, so that a malformed graph stays malformed.
private def copies (a b : ℕ) (e : ℕ × ℕ) : List (ℕ × ℕ) :=
  if e.1 < a ∧ e.2 < b then
    [(e.1 * 2, a * 2 + e.2 * 2), (e.1 * 2, a * 2 + e.2 * 2 + 1),
      (e.1 * 2 + 1, a * 2 + e.2 * 2), (e.1 * 2 + 1, a * 2 + e.2 * 2 + 1)]
  else [(0, 0)]

-- The graph with two nonadjacent copies of every vertex.
private def double (i : Bipartite) : BoxicityTwoInstance :=
  (i.1 * 2 + i.2.1 * 2, i.2.2.flatMap (copies i.1 i.2.1))

private theorem mem_copies {a b : ℕ} {e : ℕ × ℕ} (he : e.1 < a ∧ e.2 < b) (p q : ℕ) :
    (p, q) ∈ copies a b e ↔ a * 2 ≤ q ∧ (p / 2, (q - a * 2) / 2) = e := by
  simp only [copies, ite_eq_left he, List.mem_cons, Prod.ext_iff, List.not_mem_nil, or_false]
  omega

private theorem mem_double {i : Bipartite} (h : ∀ e ∈ i.2.2, e.1 < i.1 ∧ e.2 < i.2.1) (p q : ℕ) :
    (p, q) ∈ (double i).2 ↔ i.1 * 2 ≤ q ∧ (p / 2, (q - i.1 * 2) / 2) ∈ i.2.2 := by
  rw [double, List.mem_flatMap]
  constructor
  · rintro ⟨e, he, hm⟩
    obtain ⟨hq, rfl⟩ := (mem_copies (h e he) p q).mp hm
    exact ⟨hq, he⟩
  · rintro ⟨hq, he⟩
    exact ⟨_, he, (mem_copies (h _ he) p q).mpr ⟨hq, rfl⟩⟩

private theorem wellFormed_double (i : Bipartite) :
    WellFormed (double i) ↔ GridIntersectionGraphRecognition.WellFormed i := by
  constructor
  · rintro ⟨nd, h⟩
    refine ⟨(List.nodup_flatMap.mp nd).2.imp fun {e f} hd hef => ?_, fun e he => ?_⟩
    · subst hef
      obtain ⟨x, hx⟩ : ∃ x, x ∈ copies i.1 i.2.1 e := by
        unfold copies
        split <;> exact ⟨_, List.mem_cons_self⟩
      exact hd hx hx
    · by_contra hn
      exact (h (0, 0) (List.mem_flatMap.mpr ⟨e, he, by simp [copies, hn]⟩)).2.2.1 rfl
  · rintro ⟨nd, h⟩
    refine ⟨List.nodup_flatMap.mpr ⟨fun e he => by simp [copies, h e he],
      nd.imp_of_mem fun {e f} he hf hne => ?_⟩, ?_⟩
    · rintro ⟨p, q⟩ h₁ h₂
      exact hne (((mem_copies (h e he) p q).mp h₁).2.symm.trans
        ((mem_copies (h f hf) p q).mp h₂).2)
    · rintro ⟨p, q⟩ hm
      rw [mem_double h] at hm
      have hpq := h _ hm.2
      rw [mem_double h]
      dsimp only [double] at hpq ⊢
      exact ⟨by omega, by omega, by omega, fun hs => by omega⟩

-- The number of copy `k` of the vertex `u` of the first part, here `.inl (u, k)`, or of the vertex
-- `w` of the second part, here `.inr (w, k)`.
private def number (i : Bipartite) :
    (Fin i.1 × Fin 2) ⊕ (Fin i.2.1 × Fin 2) ≃ Fin (double i).1 :=
  (finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv

private theorem adj_number {i : Bipartite} (h : ∀ e ∈ i.2.2, e.1 < i.1 ∧ e.2 < i.2.1)
    (s t : (Fin i.1 × Fin 2) ⊕ (Fin i.2.1 × Fin 2)) :
    (Graph (double i)).Adj (number i s) (number i t) ↔
      match s, t with
      | .inl (u, _), .inr (w, _) | .inr (w, _), .inl (u, _) => (u.val, w.val) ∈ i.2.2
      | _, _ => False := by
  have left (u : Fin i.1) (k : Fin 2) : (number i (.inl (u, k))).val = k + 2 * u := rfl
  have right (w : Fin i.2.1) (k : Fin 2) :
      (number i (.inr (w, k))).val = i.1 * 2 + (k + 2 * w) := rfl
  have low (u : Fin i.1) (k : Fin 2) : ¬i.1 * 2 ≤ k + 2 * u := by omega
  have half (u : ℕ) (k : Fin 2) : (k + 2 * u) / 2 = u := by omega
  have high (w : Fin i.2.1) (k : Fin 2) (n : ℕ) : ((i.1 * 2 + (k + 2 * w)) / 2, n) ∉ i.2.2 :=
    fun he => by
      have := (h _ he).1
      dsimp only at this
      omega
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, (number i).injective.ne_iff,
    mem_double h, mem_double h]
  rcases s with ⟨u, k⟩ | ⟨w, k⟩ <;> rcases t with ⟨u', l⟩ | ⟨w', l⟩ <;>
    simp [left, right, low, half, high]

/-! ### Boxes with natural coordinates -/

-- A closed interval, given by its endpoints.
private abbrev Interval := ℕ × ℕ

-- A rectangle, given by its projections to the horizontal and to the vertical axis.
private abbrev Box := Interval × Interval

-- Two nonempty closed intervals have a common point.
private abbrev meet (I J : Interval) : Prop := I.1 ≤ J.2 ∧ J.1 ≤ I.2

private abbrev Box.Meets (B C : Box) : Prop := meet B.1 C.1 ∧ meet B.2 C.2

-- Rank the reals among the values of `f`.
private theorem exists_rank {ι : Type} [Finite ι] (f : ι → ℝ) :
    ∃ r : ℝ → ℕ, ∀ x i, r x ≤ r (f i) ↔ x ≤ f i := by
  have fin (x : ℝ) : (Set.range f ∩ Set.Iio x).Finite := (Set.finite_range f).inter_of_left _
  refine ⟨fun x => (Set.range f ∩ Set.Iio x).ncard, fun x i => ⟨fun h => ?_, fun h =>
    Set.ncard_le_ncard (Set.inter_subset_inter_right _ (Set.Iio_subset_Iio h)) (fin _)⟩⟩
  by_contra! hx
  refine h.not_gt (Set.ncard_lt_ncard ⟨Set.inter_subset_inter_right _
    (Set.Iio_subset_Iio hx.le), fun hs => ?_⟩ (fin _))
  exact lt_irrefl (f i) (hs ⟨⟨i, rfl⟩, hx⟩).2

-- Whether two rectangles meet depends only on the order of their coordinates, so coordinates in `ℕ`
-- suffice. Here `n` names the vertices of the graph.
private theorem feasible_iff (g : BoxicityTwoInstance) {V : Type} (n : V ≃ Fin g.1) :
    BoxicityTwoFeasible g ↔ ∃ B : V → Box,
      (∀ v, (B v).1.1 ≤ (B v).1.2 ∧ (B v).2.1 ≤ (B v).2.2) ∧
        ∀ u v, u ≠ v → ((Graph g).Adj (n u) (n v) ↔ (B u).Meets (B v)) := by
  have inter {a b c d : ℝ × ℝ} (h : a ≤ b) (h' : c ≤ d) :
      (Set.Icc a b ∩ Set.Icc c d).Nonempty ↔ a ≤ d ∧ c ≤ b := by
    rw [Set.Icc_inter_Icc, Set.nonempty_Icc, sup_le_iff, le_inf_iff, le_inf_iff]
    tauto
  constructor
  · rintro ⟨lo, hi, le, h⟩
    obtain ⟨r, hr⟩ := exists_rank fun v => (hi v).1
    obtain ⟨s, hs⟩ := exists_rank fun v => (hi v).2
    refine ⟨fun v => ((r (lo (n v)).1, r (hi (n v)).1), s (lo (n v)).2, s (hi (n v)).2),
      fun v => ⟨(hr _ _).mpr (le _).1, (hs _ _).mpr (le _).2⟩, fun u v huv => ?_⟩
    rw [h _ _ (n.injective.ne huv), inter (le _) (le _), Prod.le_def, Prod.le_def, Box.Meets,
      meet, meet, hr, hr, hs, hs]
    tauto
  · rintro ⟨B, le, h⟩
    let lo (v : V) : ℝ × ℝ := ((B v).1.1, (B v).2.1)
    let hi (v : V) : ℝ × ℝ := ((B v).1.2, (B v).2.2)
    have lo_le (u v : V) : lo u ≤ hi v ↔ (B u).1.1 ≤ (B v).1.2 ∧ (B u).2.1 ≤ (B v).2.2 := by
      simp only [lo, hi, Prod.le_def, Nat.cast_le]
    refine ⟨lo ∘ n.symm, hi ∘ n.symm, fun v => (lo_le _ _).mpr (le _), fun u v huv => ?_⟩
    have := h _ _ (n.symm.injective.ne huv)
    rw [n.apply_symm_apply, n.apply_symm_apply] at this
    simp only [this, Function.comp_apply, inter ((lo_le _ _).mpr (le _)) ((lo_le _ _).mpr (le _)),
      lo_le]
    tauto

/-! ### From segments to boxes -/

-- Copy `k` of the horizontal segment `s = (y, x₁, x₂)` on the refined grid, where the row or column
-- `c` has become the two rows or columns `2 * c` and `2 * c + 1`.
private def strip (s : ℕ × ℕ × ℕ) (k : Fin 2) : Box :=
  ((2 * s.2.1, 2 * s.2.2 + 1), 2 * s.1 + k, 2 * s.1 + k)

private theorem boxes_of_segments {i : Bipartite}
    (hi : GridIntersectionGraphRecognition.WellFormed i)
    (hf : GridIntersectionGraphRecognitionFeasible i) : BoxicityTwoFeasible (double i) := by
  obtain ⟨h, v, hh, hv, hd, vd, he⟩ := hf
  refine (feasible_iff _ (number i)).mpr
    ⟨Sum.elim (fun p => strip (h p.1) p.2) fun p => (strip (v p.1) p.2).swap, ?_, ?_⟩
  · rintro (⟨u, k⟩ | ⟨w, k⟩) <;> dsimp only [Sum.elim_inl, Sum.elim_inr, strip, Prod.swap]
    · have := hh u
      omega
    · have := hv w
      omega
  · rintro (⟨u, k⟩ | ⟨w, k⟩) (⟨u', l⟩ | ⟨w', l⟩) hne <;> rw [adj_number hi.2] <;>
      dsimp only [Sum.elim_inl, Sum.elim_inr, strip, Prod.swap, Box.Meets, meet]
    · have := hd u u'
      by_cases hu : u = u' <;> simp [hu, Fin.ext_iff] at * <;> omega
    · rw [he]
      omega
    · rw [he]
      omega
    · have := vd w w'
      by_cases hw : w = w' <;> simp [hw, Fin.ext_iff] at * <;> omega

/-! ### From boxes to segments -/

-- The endpoint of `I` that faces `J`, for disjoint intervals `I` and `J`.
private def facing (I J : Interval) : ℕ := if I.2 < J.1 then I.2 else I.1

-- The horizontal segment of a vertex whose copies have the disjoint boxes `B 0` and `B 1`, with
-- coordinates below `N`. If the vertical projections are disjoint, it is the horizontal side of
-- `B 0` that faces `B 1`. Otherwise it is the vertical side of `B 0` that faces `B 1`, reflected in
-- the diagonal and moved by `N` in both directions.
private def segment (N : ℕ) (B : Fin 2 → Box) : ℕ × ℕ × ℕ :=
  if meet (B 0).2 (B 1).2 then
    (N + facing (B 0).1 (B 1).1, N + (B 0).2.1, N + (B 0).2.2)
  else (facing (B 0).2 (B 1).2, (B 0).1)

-- The box is nonempty and has coordinates below `N`.
private abbrev Box.Fits (N : ℕ) (B : Box) : Prop :=
  (B.1.1 ≤ B.1.2 ∧ B.1.2 < N) ∧ B.2.1 ≤ B.2.2 ∧ B.2.2 < N

private theorem segment_le {N : ℕ} {B : Fin 2 → Box} (h : (B 0).Fits N) :
    (segment N B).2.1 ≤ (segment N B).2.2 := by
  unfold segment
  split <;> dsimp only <;> omega

private theorem segment_disjoint {N : ℕ} {B C : Fin 2 → Box} (hB : (B 0).Fits N)
    (hC : (C 0).Fits N) (h : ¬(B 0).Meets (C 0)) :
    (segment N B).1 ≠ (segment N C).1 ∨ (segment N B).2.2 < (segment N C).2.1 ∨
      (segment N C).2.2 < (segment N B).2.1 := by
  unfold segment facing
  split_ifs <;> dsimp only <;> omega

-- Let `B` and `C` be the boxes of the copies of a vertex of the first part and of a vertex of the
-- second part, and let `E` say that these vertices are adjacent. Then `E` holds exactly when their
-- segments cross. The second segment is vertical: it is the horizontal segment of the boxes with
-- the two axes exchanged.
private theorem segment_cross {N : ℕ} {B C : Fin 2 → Box} (hB : ∀ k, (B k).Fits N)
    (hC : ∀ k, (C k).Fits N) (b : ¬(B 0).Meets (B 1)) (c : ¬(C 0).Meets (C 1)) {E : Prop}
    (h : ∀ k l, E ↔ (B k).Meets (C l)) :
    let s := segment N B
    let t := segment N fun k => (C k).swap
    E ↔ s.2.1 ≤ t.1 ∧ t.1 ≤ s.2.2 ∧ t.2.1 ≤ s.1 ∧ s.1 ≤ t.2.2 := by
  simp only [Fin.forall_fin_two] at hB hC h
  unfold segment facing
  by_cases hE : E <;> simp only [hE, true_iff, false_iff] at * <;> split_ifs <;>
    dsimp only [Prod.swap] at * <;> omega

private theorem segments_of_boxes {i : Bipartite}
    (hi : GridIntersectionGraphRecognition.WellFormed i)
    (hf : BoxicityTwoFeasible (double i)) : GridIntersectionGraphRecognitionFeasible i := by
  obtain ⟨B, le, h⟩ := (feasible_iff _ (number i)).mp hf
  simp only [adj_number hi.2] at h
  obtain ⟨N, fits⟩ : ∃ N, ∀ v, (B v).Fits N := by
    obtain ⟨N, hN⟩ := (Set.finite_range fun v => max (B v).1.2 (B v).2.2).bddAbove
    refine ⟨N + 1, fun v => ?_⟩
    have := hN ⟨v, rfl⟩
    have := le v
    dsimp only at *
    omega
  exact ⟨fun u => segment N fun k => B (.inl (u, k)),
    fun w => segment N fun k => (B (.inr (w, k))).swap,
    fun u => segment_le (fits _), fun w => segment_le (fits _).symm,
    fun u u' hne => segment_disjoint (fits _) (fits _)
      (h (.inl (u, 0)) (.inl (u', 0)) (by simpa using hne)).mpr,
    fun w w' hne => segment_disjoint (fits _).symm (fits _).symm fun hm =>
      (h (.inr (w, 0)) (.inr (w', 0)) (by simpa using hne)).mpr hm.symm,
    fun u w => segment_cross (fun _ => fits _) (fun _ => fits _)
      (h (.inl (u, 0)) (.inl (u, 1)) (by simp)).mpr (h (.inr (w, 0)) (.inr (w, 1)) (by simp)).mpr
      fun k l => h (.inl (u, k)) (.inr (w, l)) (by simp)⟩

/-! ### The reduction -/

private theorem double_correct (i : Bipartite) :
    GridIntersectionGraphRecognition.WellFormed i ∧ GridIntersectionGraphRecognitionFeasible i ↔
      WellFormed (double i) ∧ BoxicityTwoFeasible (double i) := by
  rw [wellFormed_double]
  exact and_congr_right fun hi => ⟨boxes_of_segments hi, segments_of_boxes hi⟩

private theorem poly_double : PolyRaw double := by
  unfold double copies
  fun_prop

-- A bit string that does not decode to a bipartite graph goes to an ill-formed graph with a loop.
private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode x).elim (0, [(0, 0)]) double)

private theorem reduce_correct (x : List Bool) :
    gridIntersectionGraphRecognitionDec x = boxicityTwoDec (reduce x) := by
  rw [gridIntersectionGraphRecognitionDec, boxicityTwoDec, reduce, bitDecode_bitEncode]
  cases bitDecode (α := Bipartite) x with
  | none => simp [WellFormed]
  | some i => exact decide_eq_decide.mpr (double_correct i)

/-- **SAT reduces to BOXICITY AT MOST 2.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Kratochvíl (1994). -/
public theorem satDec_polyManyOneRed_boxicityTwo :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec boxicityTwoDec :=
  satDec_polyManyOneRed_gridIntersectionGraphRecognition.trans
    ⟨reduce, (PolyRaw.decodeElim
      (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
        (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))))
      (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_prod
        FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_list
          (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat))))
      poly_double _).comp KeyTheorems.PHCollapse.polyEncode, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.BoxicityTwo
