/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaxCutUnitDiskGraphsDecision
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Enum

/-!
# MAX CUT on unit disk graphs belongs to NP

A certificate lists the vertices on one side of a cut. The verifier checks that the instance is
well formed, comparing the squared distances between the rational centers in natural numbers, that
the certificate lists only vertices, and that at least `K` listed edges cross the cut.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open PlanarKMeans (RatCode point)

/-! ### Comparing centers in natural numbers, as in `MinBisectionUnitDiskGraphsMemNP` -/

-- For positive denominators, the numerator of `|a.val - b.val|` over the denominator `a.2 * b.2`.
private def gap (a b : RatCode) : ℕ :=
  (a.1.1 * b.2 + b.1.2 * a.2 - (a.1.2 * b.2 + b.1.1 * a.2)) +
    (a.1.2 * b.2 + b.1.1 * a.2 - (a.1.1 * b.2 + b.1.2 * a.2))

private theorem cast_gap_sq (u v : ℕ) :
    ((u - v : ℕ) + (v - u : ℕ) : ℝ) ^ 2 = ((u : ℝ) - v) ^ 2 := by
  rcases le_total u v with h | h <;> rw [Nat.sub_eq_zero_of_le h] <;> push_cast [h] <;> ring

-- For positive denominators, `num p q / den p q` is the squared distance between two centers.
private def num (p q : RatCode × RatCode) : ℕ :=
  (gap p.1 q.1 * (p.2.2 * q.2.2)) ^ 2 + (gap p.2 q.2 * (p.1.2 * q.1.2)) ^ 2

private def den (p q : RatCode × RatCode) : ℕ := (p.1.2 * q.1.2 * (p.2.2 * q.2.2)) ^ 2

-- For positive denominators: the positions `x.2` and `y.2` agree, or the centers `x.1` and `y.1`
-- differ and an edge joins the positions exactly when the distance is at most `1`.
private abbrev PairOK (E : List (ℕ × ℕ)) (x y : (RatCode × RatCode) × ℕ) : Prop :=
  x.2 = y.2 ∨ 0 < num x.1 y.1 ∧
    (((x.2, y.2) ∈ E ∨ (y.2, x.2) ∈ E) ↔ num x.1 y.1 ≤ den x.1 y.1)

private theorem pairOK_iff {E : List (ℕ × ℕ)} {a b : ℕ} {p q : RatCode × RatCode}
    (hp : 0 < p.1.2 ∧ 0 < p.2.2) (hq : 0 < q.1.2 ∧ 0 < q.2.2) :
    PairOK E (p, a) (q, b) ↔ a = b ∨ (p.1.val, p.2.val) ≠ (q.1.val, q.2.val) ∧
      (((a, b) ∈ E ∨ (b, a) ∈ E) ↔
        dist (point p) (point q) ≤ 1 ∨ dist (point q) (point p) ≤ 1) := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hp, hq
  have hd : (0 : ℝ) < den p q := by unfold den; positivity
  have he : dist (point p) (point q) ^ 2 = num p q / den p q := by
    simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, point, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.dist_eq, sq_abs, num, den, gap, RatCode.val]
    push_cast
    simp only [mul_pow, cast_gap_sq]
    push_cast
    field_simp
    ring
  rw [show (p.1.val, p.2.val) ≠ (q.1.val, q.2.val) ↔ point p ≠ point q by simp [point],
    dist_comm (point q), or_self, ← dist_ne_zero, ← sq_pos_iff, ← sq_le_one_iff₀ dist_nonneg, he,
    div_le_one hd, lt_div_iff₀ hd, zero_mul, Nat.cast_le, Nat.cast_pos]

private theorem geometry_iff {P : List (RatCode × RatCode)} {E : List (ℕ × ℕ)}
    (hP : ∀ p ∈ P, 0 < p.1.2 ∧ 0 < p.2.2) :
    (∀ x ∈ P.zipIdx, ∀ y ∈ P.zipIdx, PairOK E x y) ↔
      (P.map fun p => (p.1.val, p.2.val)).Nodup ∧
        Cslib.Complexity.Karp.edgeGraph P.length E = UnitDiskDominatingSet.unitDiskGraph P := by
  have h (a : ℕ) (ha : a < P.length) (b : ℕ) (hb : b < P.length) :=
    pairOK_iff (E := E) (a := a) (b := b) (hP _ (List.getElem_mem ha)) (hP _ (List.getElem_mem hb))
  simp only [List.forall_mem_zipIdx', h, List.nodup_iff_injective_getElem, Function.Injective,
    SimpleGraph.ext_iff, funext_iff, Fin.forall_iff, List.length_map, List.getElem_map,
    Fin.mk.injEq, eq_iff_iff, Cslib.Complexity.Karp.edgeGraph,
    UnitDiskDominatingSet.unitDiskGraph, SimpleGraph.fromRel_adj, Fin.getElem_fin, ne_eq]
  exact ⟨fun H => ⟨fun a ha b hb e => (H a ha b hb).resolve_right fun k => k.1 e,
      fun a ha b hb => and_congr_right fun n => ((H a ha b hb).resolve_left n).2⟩,
    fun H a ha b hb => or_iff_not_imp_left.mpr fun n =>
      ⟨fun e => n (H.1 a ha b hb e), (and_congr_right_iff.mp (H.2 a ha b hb)) n⟩⟩

/-! ### The verifier -/

private abbrev Check (i : MaxCutUnitDiskGraphsInstance) (S : List ℕ) : Prop :=
  (∀ p ∈ i.1, 0 < p.1.2 ∧ 0 < p.2.2) ∧ 0 < i.2.2 ∧ i.2.1.Nodup ∧
    (∀ e ∈ i.2.1, e.1 < i.1.length ∧ e.2 < i.1.length ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    (∀ x ∈ i.1.zipIdx, ∀ y ∈ i.1.zipIdx, PairOK i.2.1 x y) ∧ (∀ v ∈ S, v < i.1.length) ∧
    i.2.2 ≤ (i.2.1.filter fun e => decide (e.1 ∈ S ∧ e.2 ∉ S ∨ e.1 ∉ S ∧ e.2 ∈ S)).length

private theorem sound {i : MaxCutUnitDiskGraphsInstance} {S : List ℕ} (h : Check i S) :
    WellFormed i ∧ MaxCutUnitDiskGraphsFeasible i := by
  obtain ⟨hP, hK, hE, hw, hg, hS, hc⟩ := h
  obtain ⟨hn, hg⟩ := (geometry_iff hP).mp hg
  exact ⟨⟨hP, hn, ⟨hE, hw⟩, hg, hK⟩, S.toFinset, fun v hv => hS v (List.mem_toFinset.mp hv), _,
    List.filter_sublist, hc, fun e he => by simpa using List.of_mem_filter he⟩

private theorem complete {i : MaxCutUnitDiskGraphsInstance} (hw : WellFormed i)
    (hf : MaxCutUnitDiskGraphsFeasible i) : ∃ S, Check i S ∧
      (bitEncode S).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨hP, hn, ⟨hE, hw⟩, hg, hK⟩ := hw
  obtain ⟨S, hS, C, hsub, hC, hc⟩ := hf
  have hm : i.1.length ≤ (bitEncode i).length := decoded_fst_list_length_le (bitDecode_bitEncode i)
  refine ⟨S.toList, ⟨hP, hK, hE, hw, (geometry_iff hP).mpr ⟨hn, hg⟩,
    fun v hv => hS v (Finset.mem_toList.mp hv), hC.trans ((hsub.filter _).length_le.trans'
      (congrArg List.length (List.filter_eq_self.mpr fun e he => ?_)).ge)⟩,
    bounded_nat_list_encode_length_le _ _ ?_ fun v hv =>
      (hS v (Finset.mem_toList.mp hv)).trans_le hm⟩
  · simpa using hc e he
  · simpa using Finset.card_le_card (t := Finset.range (bitEncode i).length) fun v hv =>
      Finset.mem_range.mpr ((hS v hv).trans_le hm)

attribute [local fun_prop] PolyRaw.le in
private theorem polyCheck : PolyRaw fun z : MaxCutUnitDiskGraphsInstance × List ℕ =>
    decide (Check z.1 z.2) := by
  simp only [num, den, gap, sq, ← List.dedup_eq_self, ne_eq, Bool.decide_and, Bool.decide_or,
    decide_not, Bool.decide_iff_dist, beq_eq_decide, List.decide_forall_mem]
  fun_prop

/-- **MAX CUT on unit disk graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem maxCutUnitDiskGraphs_mem_NP :
    maxCutUnitDiskGraphsDec ∈ Cslib.Complexity.NP := by
  have ce := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have de := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have cr := polyCanonical_prod ce polyCanonical_nat
  have dr := polyDecodable_prod de polyDecodable_nat
  refine mem_NP_of_polyRaw (α := MaxCutUnitDiskGraphsInstance) (β := List ℕ)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cr cr))
      (polyCanonical_prod (polyCanonical_list ce) polyCanonical_nat))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dr dr))
      (polyDecodable_prod (polyDecodable_list de) polyDecodable_nat))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    (P := fun i => WellFormed i ∧ MaxCutUnitDiskGraphsFeasible i) (fun x => ?_) polyCheck
    (fun _ _ h => sound (of_decide_eq_true h)) (Polynomial.X * (2 * Polynomial.X + 1)) fun i h => ?_
  · cases h : bitDecode (α := MaxCutUnitDiskGraphsInstance) x <;> simp [maxCutUnitDiskGraphsDec, h]
  · obtain ⟨S, hS, hl⟩ := complete h.1 h.2
    exact ⟨S, decide_eq_true hS, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs
