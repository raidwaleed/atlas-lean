/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BBalancedCut
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# QUOTIENT CUT belongs to NP

A certificate is a list of bits, read as the set of the vertices whose bit is `true`. The verifier
tests on decoded values that the instance is well formed, that this set and the other vertices both
have positive weight, and that the cost is at most the binary bound times each weight. No division
or rounding is needed. A well-formed instance lists one weight per vertex, so the membership bits
of a cut have an encoding of at most three times the length of the canonical encoding of the
instance, even though the vertex count is given in binary.
-/

namespace MetaMathlibExt.Complexity.NPComplete.QuotientCut

@[expose] public section

/-- An instance: the vertex count `n`, the vertex weights, the edges `(u, v, c(e))`, and the
bound `K`. -/
abbrev QuotientCutInstance := ℕ × List ℕ × List (ℕ × ℕ × ℕ) × ℕ

/-- The same graph, weights, costs and bound as a `b`-balanced-cut instance, with `b = 1/2`. -/
def toBBalancedCut (i : QuotientCutInstance) : BBalancedCut.BBalancedCutInstance :=
  (i.1, i.2.1, i.2.2.1, (1, 2), i.2.2.2)

/-- Well-formedness of an instance (`BBalancedCut.WellFormed`): one weight per vertex; every
edge joins two different vertices below `n`, with at most one edge per unordered pair; and
`0 < K`. -/
def WellFormed (i : QuotientCutInstance) : Prop :=
  BBalancedCut.WellFormed (toBBalancedCut i)

/-- Some cut `C ⊆ V` has `min {w(C), w(V − C)} > 0` and quotient at most `K`. -/
def QuotientCutFeasible (i : QuotientCutInstance) : Prop :=
  ∃ C : Finset ℕ, (∀ v ∈ C, v < i.1) ∧
    0 < min (BBalancedCut.weight (toBBalancedCut i) C)
      (BBalancedCut.weight (toBBalancedCut i) (Finset.range i.1 \ C)) ∧
    BBalancedCut.cutCost (toBBalancedCut i) C ≤
      i.2.2.2 * min (BBalancedCut.weight (toBBalancedCut i) C)
        (BBalancedCut.weight (toBBalancedCut i) (Finset.range i.1 \ C))

open Classical in
/-- QUOTIENT CUT as a decision problem over bitstrings. -/
noncomputable def quotientCutDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := QuotientCutInstance) x with
  | some i => decide (WellFormed i ∧ QuotientCutFeasible i)
  | none => false

end

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

/-- The set of the vertices `v < n` whose bit `bs.getD v false` is `true`. -/
private def cutOf (n : ℕ) (bs : List Bool) : Finset ℕ :=
  (Finset.range n).filter fun v => bs.getD v false = true

/-- The test of a certificate `bs` against an instance `i`: the instance is well formed, the set
`cutOf i.1 bs` and the set of the other vertices below `i.1` have positive weight, and the cost of
this cut is at most the bound times the smaller weight. -/
private def Check (i : QuotientCutInstance) (bs : List Bool) : Prop :=
  WellFormed i ∧
    0 < min (BBalancedCut.weight (toBBalancedCut i) (cutOf i.1 bs))
      (BBalancedCut.weight (toBBalancedCut i) (Finset.range i.1 \ cutOf i.1 bs)) ∧
    BBalancedCut.cutCost (toBBalancedCut i) (cutOf i.1 bs) ≤
      i.2.2.2 * min (BBalancedCut.weight (toBBalancedCut i) (cutOf i.1 bs))
        (BBalancedCut.weight (toBBalancedCut i) (Finset.range i.1 \ cutOf i.1 bs))

private instance (i : QuotientCutInstance) (bs : List Bool) : Decidable (Check i bs) := by
  unfold Check WellFormed BBalancedCut.WellFormed
  infer_instance

/-- The test `Check` is a raw polynomial-time map on pairs of an instance and a certificate. -/
private theorem polyRaw_check :
    PolyRaw fun z : QuotientCutInstance × List Bool => decide (Check z.1 z.2) := by
  have h : PolyRaw fun z : QuotientCutInstance × List Bool =>
      decide (z.1.2.1.length = z.1.1) && decide (z.1.2.2.1.dedup = z.1.2.2.1) &&
      z.1.2.2.1.all (fun e => decide (e.1 < z.1.1) && decide (e.2.1 < z.1.1) &&
        !decide (e.1 = e.2.1)) &&
      z.1.2.2.1.all (fun e => z.1.2.2.1.all fun f =>
        !(decide (e.1 = f.1) && decide (e.2.1 = f.2.1) ||
          decide (e.1 = f.2.1) && decide (e.2.1 = f.1)) || decide (e = f)) &&
      decide (0 < z.1.2.2.2) && [true, false].all fun b =>
        let w := ((List.range z.1.2.1.length).map fun v =>
          if z.2.getD v false = b then z.1.2.1.getD v 0 else 0).sum
        decide (0 < w) && decide (((z.1.2.2.1.filter fun e =>
          !decide ((decide (e.1 < z.1.1) && z.2.getD e.1 false) =
            (decide (e.2.1 < z.1.1) && z.2.getD e.2.1 false))).map fun e => e.2.2).sum ≤
              z.1.2.2.2 * w) := by
    fun_prop
  refine h.congr fun ⟨⟨n, ws, es, k⟩, bs⟩ => ?_
  rw [Bool.eq_iff_iff]
  by_cases hn : ws.length = n
  · subst hn
    have hmem (v : ℕ) : decide (v ∈ cutOf ws.length bs) =
        (decide (v < ws.length) && bs.getD v false) := by
      rw [Bool.eq_iff_iff]
      simp [cutOf]
    have hsum (f : ℕ → ℕ) : ((List.range ws.length).map f).sum =
        ∑ v ∈ Finset.range ws.length, f v := rfl
    have hcompl : Finset.range ws.length \ cutOf ws.length bs =
        (Finset.range ws.length).filter fun v => bs.getD v false = false := by
      simp [cutOf, ← Finset.filter_not]
    simp only [Check, WellFormed, BBalancedCut.WellFormed, toBBalancedCut, BBalancedCut.weight,
      BBalancedCut.cutCost, hmem, hcompl, hsum, ← Nat.mul_min_mul_left, lt_min_iff, le_min_iff,
      List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.dedup_eq_self, Bool.not_eq_true', decide_eq_false_iff_not,
      Bool.or_eq_true, or_iff_not_imp_left, Bool.not_eq_false, decide_not, ne_eq, and_assoc]
    simp only [cutOf, Finset.sum_filter]
    tauto
  · simp [Check, WellFormed, BBalancedCut.WellFormed, toBBalancedCut, hn]

/-- If every element of `C` is below `n`, then `C` is the set `cutOf n bs` of the list `bs` of its
membership bits at the vertices below `n`. -/
private theorem cutOf_map_range {n : ℕ} {C : Finset ℕ} (hC : ∀ v ∈ C, v < n) :
    cutOf n ((List.range n).map fun v => decide (v ∈ C)) = C := by
  ext v
  by_cases hv : v < n
  · simp [cutOf, hv]
  · simpa [cutOf, hv] using fun h => hv (hC v h)

/-- **QUOTIENT CUT belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem quotientCut_mem_NP :
    quotientCutDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cn))) cn)))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dn))) dn)))
    (polyCanonical_list polyCanonical_bool) (polyDecodable_list polyDecodable_bool)
    (P := fun i => WellFormed i ∧ QuotientCutFeasible i) (fun x => ?_) polyRaw_check
    (fun i bs h => ?_) (3 * Polynomial.X) fun i ⟨hw, C, hC, h⟩ => ?_
  · unfold quotientCutDec
    cases bitDecode (α := QuotientCutInstance) x <;> simp
  · obtain ⟨hw, h⟩ := of_decide_eq_true h
    exact ⟨hw, _, fun v hv => Finset.mem_range.1 (Finset.mem_filter.1 hv).1, h⟩
  · refine ⟨(List.range i.1).map fun v => decide (v ∈ C), decide_eq_true ?_, ?_⟩
    · rw [Check, cutOf_map_range hC]
      exact ⟨hw, h⟩
    · have h₁ := PolyRaw.length_le_encode_list i.2.1
      have h₂ := PolyRaw.length_encode_fst_le i.2
      have h₃ := PolyRaw.length_encode_snd_le i
      have hn : i.2.1.length = i.1 := hw.1
      simp only [length_bitEncode_bits, List.length_map, List.length_range, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_X]
      omega

end MetaMathlibExt.Complexity.NPComplete.QuotientCut
