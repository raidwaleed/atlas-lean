/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumCoverageDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# MAXIMUM COVERAGE belongs to NP

For an instance `(n, S, K, M)`, the verifier accepts a list `T` exactly when every subset
in `S` has distinct entries below `n`, `T` lists at most `K` subsets from `S`, and their
union has at least `M` elements. It counts the union by removing duplicates from `T.flatten`.

From an accepted list we can take one copy of each chosen subset in the order of `S`
without losing coverage. Conversely, for a well-formed, feasible instance, the sublist
witnessing feasibility is an accepted certificate whose encoding is no longer than the
canonical encoding of the instance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumCoverage

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_sublist)

private def check (i : MaximumCoverageInstance) (T : List (List ℕ)) : Bool :=
  (i.2.1.all fun s => decide (s.dedup = s) && s.all fun x => decide (x < i.1)) &&
    (T.all fun s => decide (s ∈ i.2.1)) && decide (T.length ≤ i.2.2.1) &&
    decide (i.2.2.2 ≤ T.flatten.dedup.length)

private theorem check_sound {i : MaximumCoverageInstance} {T : List (List ℕ)}
    (h : check i T = true) : WellFormed i ∧ MaximumCoverageFeasible i := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.dedup_eq_self] at h
  obtain ⟨⟨⟨hw, hT⟩, hK⟩, hM⟩ := h
  obtain ⟨U, hp, hU⟩ := List.subperm_of_subset T.nodup_dedup
    (fun s hs => hT s (List.mem_dedup.mp hs))
  have hlen : U.length ≤ T.length := hp.length_eq.le.trans T.dedup_sublist.length_le
  refine ⟨hw, U, hU, hlen.trans hK, T.flatten.dedup, List.nodup_dedup _, hM, fun x hx => ?_⟩
  obtain ⟨s, hs, hxs⟩ := List.mem_flatten.mp (List.mem_dedup.mp hx)
  exact ⟨(hw s (hT s hs)).2 x hxs, s, hp.mem_iff.mpr (List.mem_dedup.mpr hs), hxs⟩

private theorem check_complete {i : MaximumCoverageInstance} (hw : WellFormed i)
    (hf : MaximumCoverageFeasible i) :
    ∃ T, check i T = true ∧ (bitEncode T).length ≤ (bitEncode i).length := by
  obtain ⟨T, hT, hK, C, hC, hM, hcov⟩ := hf
  refine ⟨T, ?_, (length_bitEncode_sublist hT).trans
    ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))⟩
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.dedup_eq_self]
  refine ⟨⟨⟨hw, fun _ hs => hT.subset hs⟩, hK⟩, hM.trans ?_⟩
  exact (List.subperm_of_subset hC fun x hx =>
    List.mem_dedup.mpr (List.mem_flatten.mpr (hcov x hx).2)).length_le

attribute [local fun_prop] PolyRaw.le

/-- **MAXIMUM COVERAGE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem maximumCoverage_mem_NP :
    maximumCoverageDec ∈ Cslib.Complexity.NP := by
  have hcan := polyCanonical_list (polyCanonical_list polyCanonical_nat)
  have hdec := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MaximumCoverageFeasible i)
    (V := fun z => check z.1 z.2)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hcan
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hdec
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    hcan hdec ?_ ?_ (fun _ _ => check_sound) Polynomial.X ?_
  · intro x
    cases hx : bitDecode (α := MaximumCoverageInstance) x <;> simp [maximumCoverageDec, hx]
  · unfold check
    fun_prop
  · rintro i ⟨hw, hf⟩
    rw [Polynomial.eval_X]
    exact check_complete hw hf

end MetaMathlibExt.Complexity.NPComplete.MaximumCoverage
