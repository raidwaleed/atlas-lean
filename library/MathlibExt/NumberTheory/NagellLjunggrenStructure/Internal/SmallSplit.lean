/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallSplitProduct

noncomputable section
open scoped NumberField
open NumberField Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal
namespace SmallSplit

variable {r X c W l k : ℕ} {L : Type*} [Field L]

-- Candidate exponents for the power sums. Both congruences are checked explicitly.
@[expose] public def select (r : ℕ) (ab : ℕ × ℕ) (i : ℕ) : Bool :=
  let u := (ab.1 * i ^ (r - 2)) % r
  let v := (ab.2 * i ^ (r - 2)) % r
  decide (0 < u ∧ 0 < v ∧ u + v < r ∧ i * u % r = ab.1 % r ∧ i * v % r = ab.2 % r)

-- Indices where the two residues are positive and add without carry.
@[expose] public def halfSet (r : ℕ) (ab : ℕ × ℕ) :=
  (Ico 1 r).filter (fun i => select r ab i)

-- Count the occurrences of an index among the chosen half-sets.
@[expose] public def hits (r : ℕ) (ps : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  (ps.map fun ab => if select r ab i then 1 else 0).sum

-- Check both the individual half-sets and their combined multiplicities.
@[expose] public def check (r k : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  (ps.all fun ab => decide (0 < ab.1 ∧ 0 < ab.2 ∧ ab.1 + ab.2 < r ∧
    (halfSet r ab).card * 2 = r - 1)) &&
  ((List.range r).all fun i => decide (i = 0 ∨ hits r ps i =
    if i = 1 then k else if i = r - 1 then 0 else k / 2))

-- The multiplicities are k at 1, zero at -1 and k/2 at all other nonzero indices.
public lemma certificates (hr : r ∈ [7, 11, 13, 17, 19, 23]) :
    ∃ ps, check r (if r = 23 then 6 else 2) ps = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[(1, 1), (2, 2)], by decide⟩
  · exact ⟨[(1, 2), (3, 3)], by decide⟩
  · exact ⟨[(1, 3), (4, 4)], by decide⟩
  · exact ⟨[(2, 3), (5, 5)], by decide⟩
  · exact ⟨[(3, 4), (5, 7)], by decide⟩
  · exact ⟨[(1, 9), (2, 7), (3, 4), (5, 7), (5, 7), (6, 8)], by decide⟩

-- Multiply the radical identities, collecting the exponents by index.
public lemma combine (f : ℕ → L) (ps : List (ℕ × ℕ))
    (hp : ∀ ab ∈ ps, ∃ U : L, U ^ l = ∏ i ∈ halfSet r ab, f i) :
    ∃ U : L, U ^ l = ∏ i ∈ Ico 1 r, f i ^ hits r ps i := by
  induction ps with
  | nil => exact ⟨1, by simp [hits]⟩
  | cons ab ps ih =>
    obtain ⟨u, hu⟩ := hp ab List.mem_cons_self
    obtain ⟨v, hv⟩ := ih fun cd hcd => hp cd (List.mem_cons_of_mem _ hcd)
    refine ⟨u * v, ?_⟩
    rw [mul_pow, hu, hv, halfSet, prod_filter, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases h : select r ab i = true <;> simp [hits, h, pow_add]

-- Ratio at the i-th conjugate.
@[expose] public def quotient (X : ℕ) (ζ : L) (i : ℕ) :=
  ((X : L) - ζ ^ i) / ((X : L) - (ζ ^ i)⁻¹)

private lemma pair_cancel [CharZero L] (hr : 5 ≤ r) (hx : 2 ≤ X) {ζ : L}
    (hz : IsPrimitiveRoot ζ r) : ∏ i ∈ Ico 2 (r - 1), quotient X ζ i = 1 := by
  have hne (i : ℕ) : (X : L) - ζ ^ i ≠ 0 := by
    intro h
    have hp := congrArg (· ^ r) (sub_eq_zero.mp h)
    rw [pow_right_comm ζ, hz.pow_eq_one, one_pow] at hp
    exact (Nat.one_lt_pow (by omega : r ≠ 0) hx).ne' (by exact_mod_cast hp)
  have hi (i : ℕ) (h : i ∈ Ico 2 (r - 1)) : r - i ∈ Ico 2 (r - 1) := by
    rw [mem_Ico] at h ⊢
    omega
  have hinv (i : ℕ) (h : i ∈ Ico 2 (r - 1)) : r - (r - i) = i :=
    Nat.sub_sub_self (by rw [mem_Ico] at h; omega)
  have heq : (∏ i ∈ Ico 2 (r - 1), ((X : L) - (ζ ^ i)⁻¹)) =
      ∏ i ∈ Ico 2 (r - 1), ((X : L) - ζ ^ i) := by
    refine prod_nbij' (r - ·) (r - ·) hi hi hinv hinv (fun i h => ?_)
    have hle : i ≤ r := by rw [mem_Ico] at h; omega
    rw [eq_inv_of_mul_eq_one_right (show ζ ^ i * ζ ^ (r - i) = 1 by
      rw [← pow_add, Nat.add_sub_of_le hle, hz.pow_eq_one])]
  unfold quotient
  rw [prod_div_distrib, heq, div_self (prod_ne_zero_iff.mpr fun i _ => hne i)]

-- Cancel the conjugate pairs with matching multiplicities.
public lemma table_product [CharZero L] (hr : 5 ≤ r) (hx : 2 ≤ X) {ζ : L}
    (hz : IsPrimitiveRoot ζ r) {ps : List (ℕ × ℕ)} (h : check r k ps = true) :
    ∏ i ∈ Ico 1 r, quotient X ζ i ^ hits r ps i = quotient X ζ 1 ^ k := by
  have hcount (i : ℕ) (hi : 0 < i) (hir : i < r) :
      hits r ps i = if i = 1 then k else if i = r - 1 then 0 else k / 2 := by
    simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact (h.2 i (List.mem_range.mpr hir)).resolve_left hi.ne'
  have hsplit : Ico 1 r = insert 1 (insert (r - 1) (Ico 2 (r - 1))) := by
    ext i
    simp only [mem_Ico, mem_insert]
    omega
  have hfirst : hits r ps 1 = k := by rw [hcount 1 (by omega) (by omega), ite_eq_left rfl]
  have hlast : hits r ps (r - 1) = 0 := by
    rw [hcount _ (by omega) (by omega), ite_eq_right (by omega : r - 1 ≠ 1), ite_eq_left rfl]
  have hmid : (∏ i ∈ Ico 2 (r - 1), quotient X ζ i ^ hits r ps i) = 1 := by
    calc
      _ = ∏ i ∈ Ico 2 (r - 1), quotient X ζ i ^ (k / 2) := by
        refine prod_congr rfl fun i hi => ?_
        rw [mem_Ico] at hi
        rw [hcount i (by omega) (by omega), ite_eq_right (by omega : i ≠ 1),
          ite_eq_right (by omega : i ≠ r - 1)]
      _ = 1 := by rw [prod_pow, pair_cancel hr hx hz, one_pow]
  rw [hsplit, prod_insert (by simp only [mem_insert, mem_Ico]; omega),
    prod_insert (by simp), hmid, hfirst, hlast, pow_zero, mul_one, mul_one]

-- A combination with coprime multiplicity gives a root of the original element.
public lemma extract {x u : L} (hl : 0 < l) (hk : k.Coprime l) (hu : u ^ l = x ^ k) :
    ∃ U : L, U ^ l = x := by
  by_cases h : x = 0
  · exact ⟨0, (zero_pow hl.ne').trans h.symm⟩
  obtain ⟨m, n, hmn⟩ := hk.isCoprime
  have hm : (u ^ m) ^ l = x ^ (m * k) := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm m, zpow_mul, zpow_natCast, hu,
      mul_comm m, zpow_mul, zpow_natCast]
  refine ⟨u ^ m * x ^ n, ?_⟩
  rw [mul_pow, hm, ← zpow_natCast (x ^ n), ← zpow_mul, ← zpow_add₀ h, hmn, zpow_one]

end SmallSplit

open SmallSplit

-- Extraction at the six small conductors, excluding the diagonal and the pair (23,3).
public theorem small_split {r X W c l : ℕ} (hr : r ∈ [7, 11, 13, 17, 19, 23]) (hx : 2 ≤ X)
    (hc : c = 1 ∨ c = r) (hl : l.Prime) (hl3 : 3 ≤ l) (hlr : l ≠ r)
    (hex : r = 23 → l ≠ 3) (he : (X ^ r - 1) / (X - 1) = c * W ^ l)
    (L : Type*) [Field L] [NumberField L] [IsCyclotomicExtension {r} ℚ L]
    {ζ : L} (hz : IsPrimitiveRoot ζ r) :
    ∃ U : L, U ^ l = ((X : L) - ζ) / ((X : L) - ζ⁻¹) := by
  obtain ⟨ps, h⟩ := certificates hr
  have hrp : r.Prime ∧ 5 ≤ r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have : Fact r.Prime := ⟨hrp.1⟩
  have hl2 := (Nat.coprime_primes hl Nat.prime_two).mpr (by omega)
  have hlc := hl2.mul_right ((Nat.coprime_primes hl hrp.1).mpr hlr)
  have hk : (if r = 23 then 6 else 2).Coprime l := by
    split
    · exact (hl2.mul_right ((Nat.coprime_primes hl Nat.prime_three).mpr (hex ‹r = 23›))).symm
    · exact hl2.symm
  rw [← Nat.geomSum_eq hx] at he
  have hrow : ∀ ab ∈ ps, ∃ U : L, U ^ l = ∏ i ∈ halfSet r ab, quotient X ζ i := by
    intro ab hab
    simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨ha, hb, habr, hcard⟩ := h.1 ab hab
    refine half_quotient hrp.2 hc hl hlc he hz ha hb habr _ ?_ hcard
    intro i hi
    obtain ⟨hir, hsel⟩ := mem_filter.mp hi
    obtain ⟨hi1, hi2⟩ := mem_Ico.mp hir
    exact ⟨hi1, hi2, _, _, of_decide_eq_true hsel⟩
  obtain ⟨u, hu⟩ := combine (quotient X ζ) ps hrow
  rw [table_product hrp.2 hx hz h] at hu
  simpa only [quotient, pow_one] using extract hl.pos hk hu

end MetaMathlibExt.NagellLjunggrenStructure.Internal
