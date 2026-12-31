/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MinimumSumOfSquaresDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MINIMUM SUM OF SQUARES belongs to NP

The certificate gives one part number per item. The sum of squares to be bounded is also the sum,
over all items, of the size of the item times the total size of its part. The verifier computes
it in this form, so it runs over the items only, never over the `K` parts.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumSumOfSquares

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The verifier -/

-- The sum, over the pairs `(size, part)` of the list, of the size times the total size of the part.
private abbrev cost (l : List (ℕ × ℕ)) : ℕ :=
  (l.map fun x => x.1 * (l.map fun y => if y.2 = x.2 then y.1 else 0).sum).sum

-- The instance is well formed, and the certificate `w` lists the part of each item, as a number
-- below `K`, with cost at most `J`.
private abbrev Valid (i : MinimumSumOfSquaresInstance) (w : List ℕ) : Prop :=
  ((∀ a ∈ i.1, 0 < a) ∧ 0 < i.2.1 ∧ i.2.1 ≤ i.1.length ∧ 0 < i.2.2) ∧
    w.length = i.1.length ∧ (∀ k ∈ w, k < i.2.1) ∧ cost (i.1.zip w) ≤ i.2.2

private theorem cost_ofFn (s : List ℕ) {K : ℕ} (f : Fin s.length → Fin K) :
    cost (s.zip (List.ofFn fun j => (f j).val)) = sumOfSquares s f := by
  have hz : s.zip (List.ofFn fun j => (f j).val) = List.ofFn fun j => (s.get j, (f j).val) :=
    List.ext_getElem (by simp) (by simp)
  simp only [hz, cost, List.map_ofFn, List.sum_ofFn, Function.comp_apply, Fin.val_inj,
    sumOfSquares, sq, Finset.sum_mul, ← Finset.sum_filter]
  rw [← Finset.sum_fiberwise Finset.univ f]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.mp hj).2]

private theorem sound {i : MinimumSumOfSquaresInstance} {w : List ℕ} (h : Valid i w) :
    WellFormed i ∧ MinimumSumOfSquaresFeasible i := by
  obtain ⟨hw, hn, hk, hc⟩ := h
  let f : Fin i.1.length → Fin i.2.1 := fun j => ⟨w[j], hk _ (List.getElem_mem _)⟩
  have hf : (List.ofFn fun j => (f j).val) = w := List.ext_getElem (by simp [hn]) (by simp [f])
  exact ⟨hw, f, by rwa [← cost_ofFn, hf]⟩

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.zip in
private theorem polyValid :
    PolyRaw fun p : MinimumSumOfSquaresInstance × List ℕ => decide (Valid p.1 p.2) := by
  simp only [Valid, cost, Bool.decide_and, List.decide_forall_mem]
  fun_prop

/-- **MINIMUM SUM OF SQUARES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumSumOfSquares_mem_NP :
    minimumSumOfSquaresDec ∈ Cslib.Complexity.NP := by
  have c := polyCanonical_list polyCanonical_nat
  have d := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MinimumSumOfSquaresFeasible i)
    (polyCanonical_prod c (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
    (polyDecodable_prod d (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) c d
    (fun x => ?_) polyValid (fun _ _ h => sound (of_decide_eq_true h))
    (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) ?_
  · unfold minimumSumOfSquaresDec
    cases bitDecode (α := MinimumSumOfSquaresInstance) x <;> simp
  · rintro i ⟨hw, f, hf⟩
    have hn := (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
    refine ⟨List.ofFn fun j => (f j).val, decide_eq_true ⟨hw, by simp, ?_, ?_⟩, ?_⟩
    · simp [List.mem_ofFn]
    · rwa [cost_ofFn]
    · simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_one]
      refine bounded_nat_list_encode_length_le _ _ (by simpa using hn) fun a ha => ?_
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact (f j).isLt.trans_le (hw.2.2.1.trans hn)

end MetaMathlibExt.Complexity.NPComplete.MinimumSumOfSquares
