/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMaximumLatenessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.OfFn

/-!
# NP membership for two-processor no-wait flow-shop maximum lateness

The verifier pairs each job with a row giving its tag, start, transfer and finish times, and
both sides of its lateness inequality. Strictly increasing tags distinguish even identical jobs
when checking for overlap on each machine. For nonnegative integer start and transfer times
satisfying the no-wait and lateness constraints, the list of rows we construct takes at most
`n * (30 * n + 15)` bits, where `n` is the length of the canonical instance encoding.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMaximumLateness

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Instance := TwoProcessorNoWaitFlowShopMaximumLatenessInstance
private abbrev Triple := ℕ × ℕ × ℕ
private abbrev Entry := ℕ × Triple × ℕ × ℕ

/-- Check the no-wait transfer, completion and lateness of one job. -/
private def timely (y : ℕ × ℕ) (job : Triple) (e : Entry) : Bool :=
  let (p, q, d) := job
  let (_, (s, t, f), l, r) := e
  decide (s + p = t) && decide (t + q = f) && decide (f + y.2 = l) &&
    decide (d + y.1 = r) && !decide (r < l)

/-- For unequal tags check both machines for non-overlap, independently of which job goes
first on each. Equal tags pass this check unconditionally. -/
private def compatible (a b : Entry) : Bool :=
  let (j, (s, t, f), _) := a
  let (k, (u, v, g), _) := b
  decide (j = k) || ((!decide (u < t) || !decide (s < v)) &&
    (!decide (v < f) || !decide (t < g)))

private def check (z : Instance × List Entry) : Bool :=
  decide (z.1.1.length = z.2.length) &&
    (z.1.1.zip z.2).all (fun p => timely z.1.2 p.1 p.2) &&
    decide (z.2.Pairwise fun a b => decide (a.1 < b.1) = true) &&
    z.2.all (fun a => z.2.all (compatible a))

attribute [local fun_prop] PolyRaw.zip PolyRaw.listPairwise in
private theorem polyCheck : PolyRaw check := by
  unfold check timely compatible
  fun_prop

private theorem sound {i : Instance} {es : List Entry} (h : check (i, es) = true) :
    TwoProcessorNoWaitFlowShopMaximumLatenessFeasible i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hlen, htime⟩, htags⟩, hpair⟩ := h
  let row (j : Job i) := es.get (Fin.cast hlen j)
  have times (j : Job i) :
      (row j).2.1.1 + time₁ i j = (row j).2.1.2.1 ∧
      (row j).2.1.2.1 + time₂ i j = (row j).2.1.2.2 ∧
      (row j).2.1.2.2 + i.2.2 ≤ dueDate i j + i.2.1 := by
    have hj : j.val < (i.1.zip es).length := by simp [← hlen]
    have ht := htime _ (List.getElem_mem hj)
    rw [List.getElem_zip] at ht
    simp only [timely, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt] at ht
    obtain ⟨⟨⟨⟨hstart, hfinish⟩, hleft⟩, hright⟩, hle⟩ := ht
    exact ⟨hstart, hfinish, hleft.trans_le (hle.trans_eq hright.symm)⟩
  have ordered := List.pairwise_iff_get.mp htags
  have separate (j k : Job i) (hne : j ≠ k) := by
    have ht : (row j).1 ≠ (row k).1 := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact ne_of_lt (ordered (Fin.cast hlen j) (Fin.cast hlen k) hlt)
      · exact ne_of_gt (ordered (Fin.cast hlen k) (Fin.cast hlen j) hlt)
    have ha := hpair (row j) (List.get_mem _ _) (row k) (List.get_mem _ _)
    simp only [compatible, Bool.or_eq_true, decide_eq_true_eq, ht, false_or, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at ha
    exact ha
  refine ⟨fun j => (row j).2.1.1, fun j => (row j).2.1.2.1, ?_, ?_,
    fun j => (times j).1.symm, fun j => ?_⟩
  · intro j k hne
    rw [(times j).1, (times k).1]
    exact (separate j k hne).1
  · intro j k hne
    rw [(times j).2.1, (times k).2.1]
    exact (separate j k hne).2
  · rw [(times j).2.1]
    exact (times j).2.2

private def record (i : Instance) (s t : Job i → ℕ) (j : Job i) : Entry :=
  let f := t j + time₂ i j
  (j.val, (s j, t j, f), f + i.2.2, dueDate i j + i.2.1)

private theorem complete {i : Instance} {s t : Job i → ℕ}
    (h₁ : ∀ j k, j ≠ k → s j + time₁ i j ≤ s k ∨ s k + time₁ i k ≤ s j)
    (h₂ : ∀ j k, j ≠ k → t j + time₂ i j ≤ t k ∨ t k + time₂ i k ≤ t j)
    (ht : ∀ j, t j = s j + time₁ i j)
    (hl : ∀ j, t j + time₂ i j + i.2.2 ≤ dueDate i j + i.2.1) :
    check (i, List.ofFn (record i s t)) = true := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨List.length_ofFn.symm, ?_⟩, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hp
    rw [List.getElem_zip, List.getElem_ofFn]
    have hn' : n < i.1.length := by simpa using hn
    let j : Job i := ⟨n, hn'⟩
    change timely i.2 (i.1.get j) (record i s t j) = true
    unfold record time₂ dueDate
    simp only [timely, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt, and_true]
    exact ⟨(ht j).symm, hl j⟩
  · exact List.pairwise_ofFn.mpr fun _ _ h => h
  · simp only [List.forall_mem_ofFn_iff]
    intro j k
    unfold record
    simp only [compatible, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    by_cases h : j = k
    · exact Or.inl (congrArg Fin.val h)
    · exact Or.inr ⟨by rw [ht j, ht k]; exact h₁ j k h, h₂ j k h⟩

private theorem short {i : Instance} {s t : Job i → ℕ} (ht : ∀ j, t j = s j + time₁ i j)
    (hl : ∀ j, t j + time₂ i j + i.2.2 ≤ dueDate i j + i.2.1) :
    (bitEncode (List.ofFn (record i s t))).length ≤
      (bitEncode i).length * (30 * (bitEncode i).length + 15) := by
  have hn := (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
  refine (PolyRaw.length_encode_list_le _ (15 * (bitEncode i).length + 7) ?_).trans
    (Nat.mul_le_mul (by simpa using hn) (by omega))
  rw [List.forall_mem_ofFn_iff]
  intro j
  have hr : (dueDate i j + i.2.1).size ≤ (bitEncode i).length := by
    have hd := PolyRaw.length_encode_mem_le (List.get_mem _ j)
    have ha := PolyRaw.length_encode_add_le (dueDate i j) i.2.1
    simp only [dueDate, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode] at hd ha ⊢
    omega
  have hl' := (Nat.size_le_size (hl j)).trans hr
  have hf := (Nat.size_le_size (Nat.le_add_right _ i.2.2)).trans hl'
  have ht' := (Nat.size_le_size (Nat.le_add_right _ (time₂ i j))).trans hf
  have hs := (Nat.size_le_size (show s j ≤ t j by rw [ht]; omega)).trans ht'
  have hj : j.val.size ≤ j.val := Nat.size_le.mpr Nat.lt_two_pow_self
  conv_lhs => simp only [record, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
  omega

/-- **TWO-PROCESSOR NO-WAIT FLOW-SHOP MAXIMUM LATENESS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorNoWaitFlowShopMaximumLateness_mem_NP :
    twoProcessorNoWaitFlowShopMaximumLatenessDec ∈ Cslib.Complexity.NP := by
  have pairC := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have pairD := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have tripleC := polyCanonical_prod polyCanonical_nat pairC
  have tripleD := polyDecodable_prod polyDecodable_nat pairD
  refine mem_NP_of_polyRaw (P := TwoProcessorNoWaitFlowShopMaximumLatenessFeasible)
    (polyCanonical_prod (polyCanonical_list tripleC) pairC)
    (polyDecodable_prod (polyDecodable_list tripleD) pairD)
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat (polyCanonical_prod tripleC pairC)))
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod tripleD pairD)))
    ?_ polyCheck (fun _ _ => sound) (Polynomial.X * (Polynomial.C 30 * Polynomial.X + 15)) ?_
  · classical
    intro x
    cases hx : bitDecode (α := Instance) x <;>
      simp [twoProcessorNoWaitFlowShopMaximumLatenessDec, hx, WellFormed]
  · rintro i ⟨s, t, h₁, h₂, ht, hl⟩
    exact ⟨List.ofFn (record i s t), complete h₁ h₂ ht hl, by simpa using short ht hl⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMaximumLateness
