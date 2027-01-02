/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinBisectionUnitDiskGraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MINIMUM BISECTION on unit disk graphs belongs to NP

The certificate lists just the smaller side of the bisection. The input contains a center for
each vertex, so this list is short even for an edgeless graph. The verifier checks all pairs
of centers by binary arithmetic and counts the crossing edges by filtering the edge list.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinBisectionUnitDiskGraphs

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open PlanarKMeans (RatCode point)
open MaxCutUnitDiskGraphs (MaxCutUnitDiskGraphsInstance toMaxCut WellFormed)
open MinBisection (MinBisectionFeasible)

private abbrev Center := RatCode × RatCode
private abbrev Edge := ℕ × ℕ

/-! ### Comparing centers without rounding -/

-- Keep the positive and negative terms separate when squaring a difference.
private def sqDiff (a b : RatCode) : RatCode :=
  let u := a.1.1 * b.2 + b.1.2 * a.2
  let v := a.1.2 * b.2 + b.1.1 * a.2
  ((u * u + v * v, 2 * u * v), (a.2 * b.2) ^ 2)

private def sqDist (p q : Center) : RatCode :=
  let x := sqDiff p.1 q.1
  let y := sqDiff p.2 q.2
  ((x.1.1 * y.2 + y.1.1 * x.2, x.1.2 * y.2 + y.1.2 * x.2), x.2 * y.2)

private theorem sqDiff_val {a b : RatCode} (ha : 0 < a.2) (hb : 0 < b.2) :
    ((sqDiff a b).val : ℝ) = ((a.val : ℝ) - b.val) ^ 2 := by
  simp only [sqDiff, RatCode.val]
  push_cast
  field_simp
  ring

private abbrev Positive (p : Center) : Prop := 0 < p.1.2 ∧ 0 < p.2.2

private theorem sqDist_val {p q : Center} (hp : Positive p) (hq : Positive q) :
    0 < (sqDist p q).2 ∧ ((sqDist p q).val : ℝ) = dist (point p) (point q) ^ 2 := by
  obtain ⟨hp₁, hp₂⟩ := hp
  obtain ⟨hq₁, hq₂⟩ := hq
  have hx : 0 < (sqDiff p.1 q.1).2 := by unfold sqDiff; positivity
  have hy : 0 < (sqDiff p.2 q.2).2 := by unfold sqDiff; positivity
  refine ⟨Nat.mul_pos hx hy, ?_⟩
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Fin.sum_univ_two, point, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.dist_eq, sq_abs]
  rw [← sqDiff_val hp₁ hq₁, ← sqDiff_val hp₂ hq₂]
  simp only [sqDist, RatCode.val]
  push_cast
  field_simp
  ring

-- For distinct indices require a positive squared distance, and an edge exactly up to distance 1.
private abbrev PairOK (E : List Edge) (a b : ℕ) (p q : Center) : Prop :=
  let d := sqDist p q
  a ≠ b → d.1.2 < d.1.1 ∧ ((a, b) ∈ E ∨ (b, a) ∈ E ↔ d.1.1 ≤ d.1.2 + d.2)

private theorem pairOK_iff {E : List Edge} {a b : ℕ} {p q : Center}
    (hp : Positive p) (hq : Positive q) :
    PairOK E a b p q ↔ (a ≠ b → (p.1.val, p.2.val) ≠ (q.1.val, q.2.val) ∧
      ((a, b) ∈ E ∨ (b, a) ∈ E ↔ dist (point p) (point q) ≤ 1)) := by
  obtain ⟨hd, he⟩ := sqDist_val hp hq
  have hd' : (0 : ℝ) < (sqDist p q).2 := by exact_mod_cast hd
  have hn : (p.1.val, p.2.val) ≠ (q.1.val, q.2.val) ↔ point p ≠ point q := by simp [point]
  rw [hn, ← dist_ne_zero (x := point p), ← sq_pos_iff, ← sq_le_one_iff₀ dist_nonneg, ← he]
  simp only [PairOK, RatCode.val]
  push_cast
  rw [lt_div_iff₀ hd', div_le_one hd', zero_mul, sub_pos, sub_le_iff_le_add',
    Nat.cast_lt, ← Nat.cast_add, Nat.cast_le]

private abbrev Geometry (P : List Center) (E : List Edge) : Prop :=
  ∀ a ∈ List.range P.length, ∀ b ∈ List.range P.length,
    PairOK E a b (P.getD a default) (P.getD b default)

private theorem geometry_iff {P : List Center} {E : List Edge} (hp : ∀ p ∈ P, Positive p) :
    Geometry P E ↔ (P.map fun p => (p.1.val, p.2.val)).Nodup ∧
      Cslib.Complexity.Karp.edgeGraph P.length E = UnitDiskDominatingSet.unitDiskGraph P := by
  have pair {a b : ℕ} (ha : a < P.length) (hb : b < P.length) :
      PairOK E a b (P.getD a default) (P.getD b default) ↔ (a ≠ b →
        (P[a].1.val, P[a].2.val) ≠ (P[b].1.val, P[b].2.val) ∧
        ((a, b) ∈ E ∨ (b, a) ∈ E ↔ dist (point P[a]) (point P[b]) ≤ 1)) := by
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
    exact pairOK_iff (hp _ (List.getElem_mem ha)) (hp _ (List.getElem_mem hb))
  have graph : Cslib.Complexity.Karp.edgeGraph P.length E = UnitDiskDominatingSet.unitDiskGraph P ↔
      ∀ (a : ℕ) (ha : a < P.length) (b : ℕ) (hb : b < P.length), a ≠ b →
        ((a, b) ∈ E ∨ (b, a) ∈ E ↔ dist (point P[a]) (point P[b]) ≤ 1) := by
    simp only [SimpleGraph.ext_iff, funext_iff, Fin.forall_iff, eq_iff_iff,
      Cslib.Complexity.Karp.edgeGraph, UnitDiskDominatingSet.unitDiskGraph, SimpleGraph.fromRel_adj,
      Fin.getElem_fin, ne_eq, Fin.mk.injEq]
    refine forall_congr' fun a => forall_congr' fun ha => forall_congr' fun b =>
      forall_congr' fun hb => ?_
    rw [dist_comm (point P[b]) (point P[a]), or_self]
    tauto
  simp only [Geometry, List.mem_range]
  rw [graph, List.nodup_iff_pairwise_ne, List.pairwise_map, List.pairwise_iff_getElem]
  constructor
  · intro h
    exact ⟨fun a b ha hb hab => ((pair ha hb).mp (h a ha b hb) hab.ne).1,
      fun a ha b hb hab => ((pair ha hb).mp (h a ha b hb) hab).2⟩
  · rintro ⟨hn, hg⟩ a ha b hb
    apply (pair ha hb).mpr
    intro hab
    refine ⟨?_, hg a ha b hb hab⟩
    rcases hab.lt_or_gt with h | h
    · exact hn a b ha hb h
    · exact (hn b a hb ha h).symm

/-! ### From a list of vertices to a bisection -/

private def crosses (S : List ℕ) (e : Edge) : Bool :=
  decide ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))

/-- For a list of vertices `S`, at most `K` entries of the edge list have exactly one endpoint
in `S` if and only if no sublist of `K + 1` entries consists entirely of such edges. -/
public theorem cut_iff (S : List ℕ) (E : List (ℕ × ℕ)) (K : ℕ) :
    (E.filter fun e => decide ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))).length ≤ K ↔
      ¬ ∃ cut : List (ℕ × ℕ), cut.Sublist E ∧ cut.length = K + 1 ∧
        ∀ e ∈ cut, (e.1 ∈ S.toFinset ∧ e.2 ∉ S.toFinset) ∨
          (e.1 ∉ S.toFinset ∧ e.2 ∈ S.toFinset) := by
  change (E.filter (crosses S)).length ≤ K ↔ _
  have h (e : Edge) : crosses S e = true ↔ (e.1 ∈ S.toFinset ∧ e.2 ∉ S.toFinset) ∨
      (e.1 ∉ S.toFinset ∧ e.2 ∈ S.toFinset) := by simp [crosses]
  constructor
  · rintro hk ⟨cut, hs, hl, hc⟩
    have he := List.filter_eq_self.mpr (fun e he => (h e).mpr (hc e he))
    have := (hs.filter (crosses S)).length_le
    rw [he, hl] at this
    omega
  · intro hc
    by_contra! hk
    refine hc ⟨(E.filter (crosses S)).take (K + 1),
      (List.take_sublist _ _).trans List.filter_sublist, by rw [List.length_take, min_eq_left hk],
      fun e he => (h e).mp (List.mem_filter.mp (List.mem_of_mem_take he)).2⟩

/-! ### The check on decoded values -/

-- The check on an instance `(P, E, K)` and a list `S`: positive denominators, `Geometry`, a
-- well-formed edge list and `0 < K`, which together say that the instance is well formed, and then
-- that `S` consists of `⌊|P| / 2⌋` distinct vertices and at most `K` entries of `E` cross it.
private def check (z : MaxCutUnitDiskGraphsInstance × List ℕ) : Bool :=
  decide ((∀ p ∈ z.1.1, Positive p) ∧ Geometry z.1.1 z.1.2.1 ∧ z.1.2.1.Nodup ∧
    (∀ e ∈ z.1.2.1, e.1 < z.1.1.length ∧ e.2 < z.1.1.length ∧ e.1 ≠ e.2 ∧
      (e.2, e.1) ∉ z.1.2.1) ∧ 0 < z.1.2.2 ∧ z.2.Nodup ∧ (∀ v ∈ z.2, v < z.1.1.length) ∧
    z.2.length = z.1.1.length / 2 ∧ (z.1.2.1.filter (crosses z.2)).length ≤ z.1.2.2)

private theorem check_iff {i : MaxCutUnitDiskGraphsInstance} {S : List ℕ} :
    check (i, S) = true ↔ WellFormed i ∧ S.Nodup ∧ (∀ v ∈ S, v < i.1.length) ∧
      S.length = i.1.length / 2 ∧ (i.2.1.filter (crosses S)).length ≤ i.2.2 := by
  rw [check, decide_eq_true_eq, WellFormed, and_assoc]
  refine and_congr_right fun hp => ?_
  rw [geometry_iff hp]
  simp only [MaxCut.WellFormed, toMaxCut]
  tauto

private theorem polyCheck : PolyRaw check := by
  unfold check Geometry PairOK sqDist sqDiff crosses
  simp only [Bool.decide_and, Bool.decide_or, List.decide_forall_mem, ← List.dedup_eq_self,
    ne_eq, decide_not, Bool.decide_iff_dist, Bool.beq_eq_decide_eq, ← Nat.not_lt, sq,
    Decidable.imp_iff_not_or, Decidable.not_not]
  fun_prop

/-- **MINIMUM BISECTION on unit disk graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem minBisectionUnitDiskGraphs_mem_NP :
    minBisectionUnitDiskGraphsDec ∈ Cslib.Complexity.NP := by
  have cp := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have cr := polyCanonical_prod cp polyCanonical_nat
  have dp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have dr := polyDecodable_prod dp polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MinBisectionFeasible (toMaxCut i))
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cr cr))
      (polyCanonical_prod (polyCanonical_list cp) polyCanonical_nat))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dr dr))
      (polyDecodable_prod (polyDecodable_list dp) polyDecodable_nat))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat) ?_ polyCheck ?_
    (Polynomial.X * (2 * Polynomial.X + 1)) ?_
  · intro x
    cases hx : bitDecode (α := MaxCutUnitDiskGraphsInstance) x <;>
      simp [minBisectionUnitDiskGraphsDec, hx]
  · intro i S hs
    obtain ⟨hw, hn, hb, hl, hc⟩ := check_iff.mp hs
    exact ⟨hw, S.toFinset, fun v hv => hb v (List.mem_toFinset.mp hv),
      (List.toFinset_card_of_nodup hn).trans hl, (cut_iff S _ _).mp hc⟩
  · rintro i ⟨hw, S, hb, hl, hc⟩
    change S.card = i.1.length / 2 at hl
    refine ⟨S.toList, check_iff.mpr ⟨hw, S.nodup_toList, fun v hv => hb v (Finset.mem_toList.mp hv),
      S.length_toList.trans hl, (cut_iff _ _ _).mpr (by rwa [Finset.toList_toFinset])⟩, ?_⟩
    have hn : i.1.length ≤ (bitEncode i).length :=
      decoded_fst_list_length_le (bitDecode_bitEncode i)
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_one]
    apply bounded_nat_list_encode_length_le
    · rw [Finset.length_toList, hl]
      omega
    · exact fun v hv => (hb v (Finset.mem_toList.mp hv)).trans_le hn

end MetaMathlibExt.Complexity.NPComplete.MinBisectionUnitDiskGraphs
