/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsackDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Algorithms.Lean.Approximation.KnapsackDensity
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Continuous multiple choice knapsack belongs to NP

Suppose the blocks are nonempty and all sizes, values, the capacity and the target are positive.
Fix one choice from each block. Filling in density order, including items too large to fit
whole, does at least as well as any feasible fractional solution on that choice. This fill has
a common denominator `d` equal to one or to the size of the first item that does not fit.

The certificate gives a positive `d` and one pair `(a, b)` of scaled weight and value per block.
A block must contain an item `(s, v)` with `a ≤ d * s` and `b * s ≤ a * v`. Taking the fraction
`a / (d * s)` thus realises at least the promised value. The verifier checks well-formedness and
these block conditions and compares the two column sums with the scaled capacity and target,
without encoding rationals or checking a sorting order.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsack

open MetaMathlibExt BitstringEncoding
open Cslib.Algorithms.Lean.TimeM.Knapsack
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Pair := ℕ × ℕ
private abbrev Cert := ℕ × List Pair

private abbrev compatible (d : ℕ) (e u : Pair) : Prop :=
  e.1 ≤ d * u.1 ∧ e.2 * u.1 ≤ e.1 * u.2

private abbrev validBlock (d : ℕ) (e : Pair) (g : List Pair) : Prop :=
  (∀ u ∈ g, 0 < u.1 ∧ 0 < u.2) ∧ ∃ u ∈ g, compatible d e u

private abbrev validBlocks (d : ℕ) (es : List Pair) (gs : List (List Pair)) : Prop :=
  es.length = gs.length ∧ ∀ p ∈ es.zip gs, validBlock d p.1 p.2

private theorem validBlocks_iff {d : ℕ} {es : List Pair} {gs : List (List Pair)} :
    validBlocks d es gs ↔ List.Forall₂ (validBlock d) es gs := by
  simp only [validBlocks, List.forall₂_iff_zip, Prod.forall]

private abbrev valid (i : ContinuousMultipleChoiceKnapsackInstance) (c : Cert) : Prop :=
  0 < i.2.1 ∧ 0 < i.2.2 ∧ 0 < c.1 ∧ validBlocks c.1 c.2 i.1 ∧
    (c.2.map Prod.fst).sum ≤ c.1 * i.2.1 ∧ c.1 * i.2.2 ≤ (c.2.map Prod.snd).sum

/-! ### Soundness -/

private theorem realise {d : ℕ} (hd : 0 < d) {es : List Pair} {gs : List (List Pair)}
    (h : List.Forall₂ (validBlock d) es gs) :
    (∀ g ∈ gs, g ≠ [] ∧ ∀ u ∈ g, 0 < u.1 ∧ 0 < u.2) ∧
    ∃ us : List Pair, List.Forall₂ (fun u g => u ∈ g) us gs ∧
      ∃ r : List ℚ, r.length = us.length ∧ (∀ q ∈ r, 0 ≤ q ∧ q ≤ 1) ∧
        d * (r.zipWith (fun q u => q * (u.1 : ℚ)) us).sum = ((es.map Prod.fst).sum : ℚ) ∧
        ((es.map Prod.snd).sum : ℚ) ≤ d * (r.zipWith (fun q u => q * (u.2 : ℚ)) us).sum := by
  induction h with
  | nil => exact ⟨by simp, [], .nil, [], by simp⟩
  | @cons e g es gs h _ ih =>
    obtain ⟨hp, u, hu, ha, hb⟩ := h
    obtain ⟨hw, us, hsel, r, hl, hr, hs, hv⟩ := ih
    have hs₀ := (hp u hu).1
    let q := (e.1 : ℚ) / (d * (u.1 : ℚ))
    have hq : q ≤ 1 := (div_le_one (by positivity : (0 : ℚ) < d * (u.1 : ℚ))).2
      (by exact_mod_cast ha)
    have hqs : (d : ℚ) * (q * u.1) = e.1 := by unfold q; field_simp
    have hqv : (e.2 : ℚ) ≤ d * (q * u.2) := by
      unfold q
      field_simp
      exact_mod_cast hb
    refine ⟨?_, u :: us, .cons hu hsel, q :: r, by simp [hl], ?_, ?_, ?_⟩
    · simpa only [List.forall_mem_cons] using And.intro
        (And.intro (List.ne_nil_of_mem hu) hp) hw
    · exact List.forall_mem_cons.mpr ⟨⟨by unfold q; positivity, hq⟩, hr⟩
    · simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons, Nat.cast_add,
        mul_add, hqs, hs]
    · simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons, Nat.cast_add, mul_add]
      exact add_le_add hqv hv

private theorem sound {i : ContinuousMultipleChoiceKnapsackInstance} {c : Cert} (h : valid i c) :
    WellFormed i ∧ ContinuousMultipleChoiceKnapsackFeasible i := by
  obtain ⟨hB, hK, hd, hblocks, hs, hv⟩ := h
  obtain ⟨hw, us, hu, r, hl, hr, hwgt, hval⟩ := realise hd (validBlocks_iff.mp hblocks)
  have hd' : (0 : ℚ) < c.1 := by exact_mod_cast hd
  refine ⟨⟨hw, hB, hK⟩, us, hu, r, hl, hr, (mul_le_mul_iff_right₀ hd').mp ?_,
    (mul_le_mul_iff_right₀ hd').mp ?_⟩
  · rw [hwgt]; exact_mod_cast hs
  · exact le_trans (by exact_mod_cast hv) hval

/-! ### Small denominators -/

private theorem scaleFill (items : List Item) (ord : List (Fin items.length)) (B : ℕ) :
    ∃ d : ℕ, 0 < d ∧ (d = 1 ∨ ∃ u ∈ items, d = u.weight) ∧
      ∀ j, ∃ n ≤ d, (d : ℚ) * fracFill items ℚ ord B j = n := by
  induction ord generalizing B with
  | nil => exact ⟨1, by decide, .inl rfl, fun _ => ⟨0, by decide, by simp [fracFill]⟩⟩
  | cons i ord ih =>
    by_cases hi : (items.get i).weight ≤ B
    · obtain ⟨d, hd, hm, h⟩ := ih (B - (items.get i).weight)
      refine ⟨d, hd, hm, fun j => ?_⟩
      by_cases hj : j = i
      · exact ⟨d, le_rfl, by simp only [fracFill, hi, hj, ↓reduceIte, mul_one]⟩
      · simpa only [fracFill, hi, hj, ↓reduceIte] using h j
    · have hp : 0 < (items.get i).weight := by omega
      refine ⟨(items.get i).weight, hp, .inr ⟨_, List.get_mem items i, rfl⟩, fun j => ?_⟩
      by_cases hj : j = i
      · refine ⟨B, by omega, ?_⟩
        simp only [fracFill, hi, hj, ↓reduceIte]
        field_simp
      · exact ⟨0, Nat.zero_le _, by simp only [fracFill, hi, hj, ↓reduceIte, mul_zero,
          Nat.cast_zero]⟩

private def pairOf (u : Item) : Pair := (u.weight, u.value)

private theorem total_eq (items : List Item) (r : List ℚ) (hl : r.length = items.length)
    (f : Pair → ℕ) :
    (r.zipWith (fun q u => q * (f u : ℚ)) (items.map pairOf)).sum =
      ∑ j : Fin items.length, r.get (j.cast hl.symm) * (f (pairOf (items.get j)) : ℚ) := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [hl]
  · intro j hj hj'
    simp [List.get_eq_getElem]

private theorem small (items : List Item) (gs : List (List Pair)) (B K N : ℕ)
    (hw : WellFormed (gs, B, K)) (hsel : List.Forall₂ (fun u g => u ∈ g) (items.map pairOf) gs)
    (hb : ∀ u ∈ items, u.weight < 2 ^ (N + 1) ∧ u.value < 2 ^ (N + 1))
    (r : List ℚ) (hl : r.length = items.length) (hr : ∀ q ∈ r, 0 ≤ q ∧ q ≤ 1)
    (hs : (r.zipWith (fun q u => q * (u.1 : ℚ)) (items.map pairOf)).sum ≤ (B : ℚ))
    (hv : (K : ℚ) ≤ (r.zipWith (fun q u => q * (u.2 : ℚ)) (items.map pairOf)).sum) :
    ∃ c : Cert, valid (gs, B, K) c ∧ c.1.size ≤ N + 1 ∧
      ∀ e ∈ c.2, e.1.size ≤ 2 * (N + 1) ∧ e.2.size ≤ 2 * (N + 1) := by
  have hlen : items.length = gs.length := by simpa using hsel.length_eq
  have hm (j : Fin items.length) : pairOf (items.get j) ∈ gs.get (j.cast hlen) := by
    simpa [List.get_eq_getElem] using hsel.get (i := j.val) (by simp) (by rw [← hlen]; exact j.isLt)
  have hp : ∀ u ∈ items, 0 < u.weight := by
    intro u hu
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hu
    exact ((hw.1 _ (List.get_mem gs (j.cast hlen))).2 _ (hm j)).1
  let ord := densityOrder items (2 ^ (N + 1))
  have hnd := nodup_densityOrder items (2 ^ (N + 1))
  let y := fun j : Fin items.length => r.get (j.cast hl.symm)
  have hy : FracFeasible items B y := by
    rw [total_eq items r hl Prod.fst] at hs
    exact ⟨fun j => hr _ (List.get_mem _ _), hs⟩
  have ho := fracFill_optimal items ord hnd (pairwise_densityOrder items hp _) B y hy
    (fun j hj => absurd ((mem_densityOrder items _ j).mpr (hb _ (List.get_mem items j)).1.le) hj)
  rw [total_eq items r hl Prod.snd] at hv
  have hval : (K : ℚ) ≤ fracValue items (fracFill items ℚ ord B) := le_trans hv ho
  have hwgt := fracWeight_fracFill_le (K := ℚ) items ord hnd B
  obtain ⟨d, hd, hm', hscale⟩ := scaleFill items ord B
  have hd' : d < 2 ^ (N + 1) := by
    rcases hm' with rfl | ⟨u, hu, rfl⟩
    · exact one_lt_pow₀ (by decide) (by omega)
    · exact (hb _ hu).1
  choose n hn he using hscale
  let entry := fun j : Fin items.length => (n j * (items.get j).weight, n j * (items.get j).value)
  refine ⟨(d, List.ofFn entry), ⟨hw.2.1, hw.2.2, hd, ?_, ?_, ?_⟩, Nat.size_le.mpr hd', ?_⟩
  · apply validBlocks_iff.mpr
    apply List.forall₂_iff_get.mpr
    refine ⟨by simp [hlen], fun k hk hk' => ?_⟩
    let j : Fin items.length := ⟨k, by simpa using hk⟩
    refine ⟨(hw.1 _ (List.get_mem gs ⟨k, hk'⟩)).2, _, hm j, ?_⟩
    rw [List.get_ofFn]
    change n j * (items.get j).weight ≤ d * (items.get j).weight ∧
      n j * (items.get j).value * (items.get j).weight ≤
        n j * (items.get j).weight * (items.get j).value
    exact ⟨Nat.mul_le_mul_right _ (hn j), le_of_eq (by ring)⟩
  · have h := mul_le_mul_of_nonneg_left hwgt (Nat.cast_nonneg (α := ℚ) d)
    simp only [fracWeight, Finset.mul_sum, ← mul_assoc, he] at h
    simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, entry]
    exact_mod_cast h
  · have h := mul_le_mul_of_nonneg_left hval (Nat.cast_nonneg (α := ℚ) d)
    simp only [fracValue, Finset.mul_sum, ← mul_assoc, he] at h
    simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, entry]
    exact_mod_cast h
  · intro e he'
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he'
    obtain ⟨hs', hv'⟩ := hb _ (List.get_mem items j)
    simp only [entry, Nat.size_le, two_mul, pow_add]
    exact ⟨Nat.mul_lt_mul_of_lt_of_lt ((hn j).trans_lt hd') hs',
      Nat.mul_lt_mul_of_lt_of_lt ((hn j).trans_lt hd') hv'⟩

/-! ### A short witness for each yes-instance -/

private theorem certLength (N : ℕ) (c : Cert) (hl : c.2.length ≤ N) (hd : c.1.size ≤ N + 1)
    (hb : ∀ e ∈ c.2, e.1.size ≤ 2 * (N + 1) ∧ e.2.size ≤ 2 * (N + 1)) :
    (bitEncode c).length ≤ 20 * (N + 1) ^ 2 := by
  have h := PolyRaw.length_encode_list_le c.2 (6 * (N + 1) + 1) fun e he => by
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    obtain ⟨h₁, h₂⟩ := hb e he
    omega
  have h' := h.trans (Nat.mul_le_mul_right _ hl)
  rw [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
  nlinarith

private theorem complete {i : ContinuousMultipleChoiceKnapsackInstance} (hw : WellFormed i)
    (hf : ContinuousMultipleChoiceKnapsackFeasible i) :
    ∃ c : Cert, valid i c ∧ (bitEncode c).length ≤ 20 * ((bitEncode i).length + 1) ^ 2 := by
  obtain ⟨gs, B, K⟩ := i
  obtain ⟨us, hsel, r, hl, hr, hs, hv⟩ := hf
  let N := (bitEncode (gs, B, K)).length
  have hgs : (bitEncode gs).length ≤ N := PolyRaw.length_encode_fst_le (gs, B, K)
  let items := us.map fun u => Item.mk u.1 u.2
  have he : items.map pairOf = us := by simp [items, pairOf, Function.comp_def]
  have hb : ∀ u ∈ items, u.weight < 2 ^ (N + 1) ∧ u.value < 2 ^ (N + 1) := by
    intro u hu
    obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hu
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hv'
    have hm : us.get j ∈ gs.get (j.cast hsel.length_eq) :=
      hsel.get j.isLt (by rw [← hsel.length_eq]; exact j.isLt)
    have h := (PolyRaw.length_encode_mem_le hm).trans
      ((PolyRaw.length_encode_mem_le (List.get_mem gs _)).trans hgs)
    rw [BinaryNatEncoding.bitEncode_pair_nat_length] at h
    simp only [← Nat.size_le]
    omega
  obtain ⟨c, hc, hd, hb'⟩ := small items gs B K N hw (by rwa [he]) hb r
    (by simpa [items]) hr (by rwa [he]) (by rwa [he])
  refine ⟨c, hc, certLength N c ?_ hd hb'⟩
  obtain ⟨-, -, -, ⟨hlen, -⟩, -⟩ := hc
  exact hlen.le.trans ((PolyRaw.length_le_encode_list gs).trans hgs)

/-! ### Verification on decoded inputs -/

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.zip

private theorem polyVerify : PolyRaw (fun p : ContinuousMultipleChoiceKnapsackInstance × Cert =>
    decide (valid p.1 p.2)) := by
  simp only [valid, validBlocks, validBlock, compatible, Bool.decide_and, List.decide_forall_mem,
    List.decide_exists_mem]
  fun_prop

/-- **CONTINUOUS MULTIPLE CHOICE KNAPSACK belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem continuousMultipleChoiceKnapsack_mem_NP :
    continuousMultipleChoiceKnapsackDec ∈ Cslib.Complexity.NP := by
  have hp := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hp' := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ ContinuousMultipleChoiceKnapsackFeasible i)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_list hp)) hp)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list hp')) hp')
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list hp))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list hp')) ?_ polyVerify
    (fun _ _ h => sound (of_decide_eq_true h)) (Polynomial.C 20 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    unfold continuousMultipleChoiceKnapsackDec
    cases bitDecode (α := ContinuousMultipleChoiceKnapsackInstance) x <;> simp
  · rintro i ⟨hw, hf⟩
    obtain ⟨c, hc, hl⟩ := complete hw hf
    exact ⟨c, decide_eq_true hc, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsack
