/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DecodingOfLinearCodesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.ZMod.Basic

/-!
# DECODING OF LINEAR CODES belongs to NP

A certificate is a list of bits. It denotes the 0-1 vector `x` whose entry `r` is bit `r` of the
list, or `0` when the list has no bit `r` (`vectorOf`). For an instance with rows `a_0, …, a_{n-1}`,
vector `y` and bound `K`, the check asks that the instance is well formed, that at most `K` of the
entries `x_0, …, x_{n-1}` are `1`, and that for every column `j` the number of rows `r` with
`x_r = 1` and `a_{r j} = 1` is odd when `y_j = 1` and even when `y_j = 0`.

* `check_iff`: a certificate passes the check exactly when the instance is well formed and the
  vector `x` of the certificate has at most `K` nonzero entries and satisfies `x ᵥ* A = y`.
* `checkPoly`: the check is a raw polynomial-time test on decoded values.
* `decodingOfLinearCodes_mem_NP`: DECODING OF LINEAR CODES belongs to NP. The certificate built
  from a solution `x` lists one bit for each row, so a yes-instance has an accepted certificate
  whose encoding is at most three times as long as the canonical encoding of the instance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DecodingOfLinearCodes

open Matrix
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- The number of `r < n` for which `p r` is true, as the length of a filtered list. -/
private def countBelow (n : ℕ) (p : ℕ → Bool) : ℕ := ((List.range n).filter p).length

/-- The check of a pair of an instance `(rows, y, K)` and a list `c` of bits: every row has `|y|`
entries, `0 < K`, at most `K` of the bits `r < |rows|` of `c` are `1`, and for every `j < |y|` the
number of rows `r` for which bit `r` of `c` and entry `j` of row `r` are both `1` is odd if entry
`j` of `y` is `1` and even otherwise. A missing bit or entry counts as `0`. -/
private def check (z : DecodingOfLinearCodesInstance × List Bool) : Bool :=
  (z.1.1.all fun row => decide (row.length = z.1.2.1.length)) && decide (0 < z.1.2.2) &&
    decide (countBelow z.1.1.length (fun r => z.2.getD r false) ≤ z.1.2.2) &&
    (List.range z.1.2.1.length).all fun j =>
      decide (countBelow z.1.1.length
          (fun r => z.2.getD r false && (z.1.1.getD r []).getD j false) % 2 =
        if z.1.2.1.getD j false = true then 1 else 0)

attribute [local fun_prop] PolyRaw.le BinaryNatGcd.mod2 in
private theorem checkPoly : PolyRaw check := by
  unfold check countBelow
  fun_prop

/-- The vector in `(ZMod 2)ⁿ` whose entry `r` is bit `r` of `c`, or `0` if `c` has no bit `r`. -/
private def vectorOf (n : ℕ) (c : List Bool) : Fin n → ZMod 2 :=
  fun r => if c.getD r false then 1 else 0

private theorem countBelow_eq (n : ℕ) (p : ℕ → Bool) :
    countBelow n p = (Finset.univ.filter fun r : Fin n => p r = true).card := by
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun r => if p r = true then 1 else 0),
    ← Finset.card_filter]
  rfl

/-- A certificate `c` passes the check against an instance exactly when the instance is well formed
and the vector `x` of `c` (`vectorOf`) has at most `K` nonzero entries and satisfies
`x ᵥ* A = y`. -/
private theorem check_iff (i : DecodingOfLinearCodesInstance) (c : List Bool) :
    check (i, c) = true ↔ WellFormed i ∧ hammingNorm (vectorOf i.1.length c) ≤ i.2.2 ∧
      vectorOf i.1.length c ᵥ* coeffMatrix i = target i := by
  have hw : hammingNorm (vectorOf i.1.length c) =
      countBelow i.1.length fun r => c.getD r false := by
    simp [countBelow_eq, hammingNorm, vectorOf, show (1 : ZMod 2) ≠ 0 by decide]
  have hc (j : Fin i.2.1.length) : (vectorOf i.1.length c ᵥ* coeffMatrix i) j = target i j ↔
      countBelow i.1.length (fun r => c.getD r false && (i.1.getD r []).getD j false) % 2 =
        if i.2.1.getD j false = true then 1 else 0 := by
    have hs : (vectorOf i.1.length c ᵥ* coeffMatrix i) j =
        (countBelow i.1.length fun r => c.getD r false && (i.1.getD r []).getD j false : ℕ) := by
      simp [countBelow_eq, vecMul, dotProduct, vectorOf, coeffMatrix, ← ite_and, and_comm]
    have ht : target i j = ((if i.2.1.getD j false = true then 1 else 0 : ℕ) : ZMod 2) := by
      simp [target]
    rw [hs, ht, ZMod.natCast_eq_natCast_iff']
    split <;> rfl
  simp only [check, WellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, and_assoc, hw, funext_iff, hc, Fin.forall_iff]

/-- **DECODING OF LINEAR CODES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem decodingOfLinearCodes_mem_NP :
    decodingOfLinearCodesDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_list (polyCanonical_list polyCanonical_bool))
      (polyCanonical_prod (polyCanonical_list polyCanonical_bool) polyCanonical_nat))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_bool))
      (polyDecodable_prod (polyDecodable_list polyDecodable_bool) polyDecodable_nat))
    (polyCanonical_list polyCanonical_bool) (polyDecodable_list polyDecodable_bool)
    (P := fun i => WellFormed i ∧ DecodingOfLinearCodesFeasible i) (fun w => ?_) checkPoly
    (fun i c h => ((check_iff i c).mp h).imp_right fun h => ⟨_, h⟩) (3 * Polynomial.X) ?_
  · cases hw : bitDecode (α := DecodingOfLinearCodesInstance) w <;>
      simp [decodingOfLinearCodesDec, hw]
  · rintro i ⟨hw, x, hx⟩
    have hv : vectorOf i.1.length (List.ofFn fun r => decide (x r ≠ 0)) = x := by
      have key : ∀ a : ZMod 2, (if a ≠ 0 then 1 else 0) = a := by decide
      funext r
      simpa [vectorOf] using key (x r)
    refine ⟨List.ofFn fun r => decide (x r ≠ 0), (check_iff _ _).mpr ⟨hw, hv.symm ▸ hx⟩, ?_⟩
    have := PolyRaw.length_le_encode_list i.1
    simp only [length_bitEncode_bits, List.length_ofFn, PolyRaw.encode_prod, List.length_append,
      length_delimit, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    omega

end MetaMathlibExt.Complexity.NPComplete.DecodingOfLinearCodes
