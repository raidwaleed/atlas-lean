/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CosineProductIntegrationDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Partition
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Analysis.SpecialFunctions.Trigonometric.CosineProductIntegral

/-!
# COSINE PRODUCT INTEGRATION (nonzero form) belongs to NP

This module proves `cosineProductIntegrationNonzero_mem_NP`: the decision problem
`cosineProductIntegrationNonzeroDec` belongs to NP.

For integers $a_1, \dots, a_n$, the integral $\int_0^{2\pi} \prod_j \cos(a_j\theta)\,d\theta$ is
nonzero exactly when some set $S$ of positions has $\sum_{j \in S} a_j = \sum_{j \notin S} a_j$
(`MetaMathlibExt.integral_prod_map_cos_intCast_mul_ne_zero_iff`). Changing the sign of an entry
does not change whether such a set exists, so the instance is feasible exactly when PARTITION
accepts $(|a_1|, \dots, |a_n|)$ (`cosineProductIntegrationNonzeroFeasible_iff`).

The verifier checks that each decoded pair has a zero part, so the sum of its parts is the
absolute value of the integer. A Boolean mask with one entry per position selects a sublist of
these absolute values. The verifier checks that twice the selected sum is the total. Every
yes-instance has such a mask, whose encoding uses three bits per position. The shared theorem
`mem_NP_of_polyRaw` handles decoding the instance and the mask.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CosineProductIntegration

/-! ### Feasibility is PARTITION of the absolute values -/

-- Splitting off the first entry: a sublist either skips it or keeps it.
private theorem exists_sublist_cons_iff (a : ℤ) (l : List ℤ) (t : ℤ) :
    (∃ s : List ℤ, s.Sublist (a :: l) ∧ 2 * s.sum - (a :: l).sum = t) ↔
      (∃ s : List ℤ, s.Sublist l ∧ 2 * s.sum - l.sum = t + a) ∨
        ∃ s : List ℤ, s.Sublist l ∧ 2 * s.sum - l.sum = t - a := by
  constructor
  · rintro ⟨s, hs, he⟩
    rcases List.sublist_cons_iff.mp hs with hs | ⟨r, rfl, hr⟩
    · exact Or.inl ⟨s, hs, by simp only [List.sum_cons] at he; omega⟩
    · exact Or.inr ⟨r, hr, by simp only [List.sum_cons] at he; omega⟩
  · rintro (⟨s, hs, he⟩ | ⟨s, hs, he⟩)
    · exact ⟨s, hs.cons a, by simp only [List.sum_cons]; omega⟩
    · exact ⟨a :: s, hs.cons_cons a, by simp only [List.sum_cons]; omega⟩

-- The values `2 * s.sum - l.sum` over the sublists `s` do not change when every entry of `l` is
-- replaced by its absolute value.
private theorem exists_sublist_natAbs_iff (l : List ℤ) (t : ℤ) :
    (∃ s : List ℤ, s.Sublist l ∧ 2 * s.sum - l.sum = t) ↔
      ∃ s : List ℤ, s.Sublist (l.map fun a => (a.natAbs : ℤ)) ∧
        2 * s.sum - (l.map fun a => (a.natAbs : ℤ)).sum = t := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, exists_sublist_cons_iff, exists_sublist_cons_iff, ih, ih]
    rcases le_or_gt 0 a with ha | ha
    · rw [Int.natAbs_of_nonneg ha]
    · rw [show ((a.natAbs : ℕ) : ℤ) = -a by omega, sub_neg_eq_add, ← sub_eq_add_neg, or_comm]

-- A list of integers has a sublist with twice its sum equal to the total exactly when PARTITION
-- accepts the list of the absolute values.
private theorem exists_sublist_iff_partitionFeasible (l : List ℤ) :
    (∃ s : List ℤ, s.Sublist l ∧ 2 * s.sum = l.sum) ↔
      Partition.PartitionFeasible (l.map Int.natAbs) := by
  have h := exists_sublist_natAbs_iff l 0
  simp only [sub_eq_zero] at h
  have hl : (l.map fun a => (a.natAbs : ℤ)) = (l.map Int.natAbs).map (Nat.cast : ℕ → ℤ) := by
    rw [List.map_map]
    rfl
  rw [h, hl, Partition.PartitionFeasible]
  constructor
  · rintro ⟨s, hs, he⟩
    obtain ⟨r, hr, rfl⟩ := List.sublist_map_iff.mp hs
    refine ⟨r, hr, ?_⟩
    rw [← Nat.cast_list_sum, ← Nat.cast_list_sum] at he
    omega
  · rintro ⟨r, hr, he⟩
    refine ⟨r.map Nat.cast, hr.map _, ?_⟩
    rw [← Nat.cast_list_sum, ← Nat.cast_list_sum]
    omega

/-- **COSINE PRODUCT INTEGRATION (nonzero form) as PARTITION of the absolute values.** Let
$(u_1, v_1), \dots, (u_n, v_n)$, $n \ge 0$, be pairs of natural numbers, the $j$-th standing for
the integer $a_j = u_j - v_j$ (both parts may be nonzero). Then
$\int_0^{2\pi} \prod_{j=1}^n \cos(a_j\theta)\,d\theta \neq 0$ if and only if there is a set
$S \subseteq \{1, \dots, n\}$ with $2 \sum_{j \in S} |a_j| = \sum_{j=1}^n |a_j|$.

Source: derived here. -/
public theorem cosineProductIntegrationNonzeroFeasible_iff (i : CosineProductIntegrationInstance) :
    CosineProductIntegrationNonzeroFeasible i ↔
      Partition.PartitionFeasible (i.map fun p => (intOf p).natAbs) := by
  have hi : (fun θ : ℝ => (i.map fun p => Real.cos ((intOf p : ℝ) * θ)).prod) =
      fun θ : ℝ => ((i.map intOf).map fun a : ℤ => Real.cos ((a : ℝ) * θ)).prod := by
    funext θ
    rw [List.map_map]
    rfl
  have ha : (i.map fun p => (intOf p).natAbs) = (i.map intOf).map Int.natAbs := by
    rw [List.map_map]
    rfl
  rw [CosineProductIntegrationNonzeroFeasible, hi,
    MetaMathlibExt.integral_prod_map_cos_intCast_mul_ne_zero_iff, ha]
  exact exists_sublist_iff_partitionFeasible _

/-! ### A verifier on decoded instances -/

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

-- On well-formed inputs at least one part is zero, so their sum is the absolute value.
private def weights (i : CosineProductIntegrationInstance) : List ℕ :=
  i.map fun p => p.1 + p.2

private theorem accepts_iff (x : List Bool) :
    cosineProductIntegrationNonzeroDec x = true ↔
      ∃ i, bitDecode x = some i ∧ WellFormed i ∧ Partition.PartitionFeasible (weights i) := by
  cases h : bitDecode (α := CosineProductIntegrationInstance) x with
  | none => simp [cosineProductIntegrationNonzeroDec, h]
  | some i =>
    simp only [cosineProductIntegrationNonzeroDec, h, decide_eq_true_eq, Option.some.injEq,
      exists_eq_left']
    refine and_congr_right fun hw => ?_
    rw [cosineProductIntegrationNonzeroFeasible_iff]
    have he : (i.map fun p => (intOf p).natAbs) = weights i := by
      refine List.map_congr_left fun p hp => ?_
      rcases hw p hp with h | h <;> simp [intOf, h]
    rw [he]

-- The mask selects positions, not values: equal weights can be chosen independently.
private def selected (l : List ℕ) (b : List Bool) : List ℕ :=
  ((l.zip b).filter Prod.snd).map Prod.fst

private theorem mask_of_sublist {s l : List ℕ} (hs : s.Sublist l) :
    ∃ b : List Bool, l.length = b.length ∧ selected l b = s := by
  induction hs with
  | slnil => exact ⟨[], rfl, rfl⟩
  | cons a _ ih =>
    obtain ⟨b, hl, rfl⟩ := ih
    exact ⟨false :: b, congrArg Nat.succ hl, rfl⟩
  | cons_cons a _ ih =>
    obtain ⟨b, hl, rfl⟩ := ih
    exact ⟨true :: b, congrArg Nat.succ hl, rfl⟩

private def check (z : CosineProductIntegrationInstance × List Bool) : Bool :=
  let l := weights z.1
  z.1.all (fun p => decide (p.1 = 0) || decide (p.2 = 0)) &&
    decide (l.length = z.2.length) && decide ((selected l z.2).sum * 2 = l.sum)

attribute [local fun_prop] PolyRaw.listSum PolyRaw.zip

private theorem polyCheck : PolyRaw check := by
  unfold check selected weights
  fun_prop

/-- **COSINE PRODUCT INTEGRATION (nonzero form) belongs to NP.** A certificate is a sign vector
$\varepsilon \in \{\pm 1\}^n$ with $\sum_i \varepsilon_i a_i = 0$. Writing
$\cos x = (e^{ix} + e^{-ix})/2$ and using $\int_0^{2\pi} \cos(k\theta)\,d\theta = 2\pi\,[k = 0]$
for an integer $k$, the integral equals $2\pi \cdot 2^{-n}$ times the number of such sign
vectors, so it is nonzero exactly when one exists. -/
public theorem cosineProductIntegrationNonzero_mem_NP :
    cosineProductIntegrationNonzeroDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
    (polyCanonical_list polyCanonical_bool) (polyDecodable_list polyDecodable_bool)
    accepts_iff polyCheck ?_ (Polynomial.C 3 * Polynomial.X) ?_
  · intro i b h
    simp only [check, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hw, hl⟩, he⟩ := h
    refine ⟨hw, selected (weights i) b, ?_, he⟩
    have hs := (List.filter_sublist (l := (weights i).zip b) (p := Prod.snd)).map Prod.fst
    rwa [List.map_fst_zip hl.le] at hs
  · rintro i ⟨hw, s, hs, he⟩
    obtain ⟨b, hl, hb⟩ := mask_of_sublist hs
    refine ⟨b, ?_, ?_⟩
    · simp only [check, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨⟨hw, hl⟩, hb ▸ he⟩
    · rw [length_bitEncode_bits, ← hl, weights, List.length_map, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      exact Nat.mul_le_mul_left 3 (PolyRaw.length_le_encode_list i)

end MetaMathlibExt.Complexity.NPComplete.CosineProductIntegration
