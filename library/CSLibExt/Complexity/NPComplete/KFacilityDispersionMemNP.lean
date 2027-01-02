/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KFacilityDispersionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Finset.Fin
import Mathlib.Data.List.GetD

/-!
# K-FACILITY DISPERSION belongs to NP

* `kFacilityDispersion_mem_NP`: K-FACILITY DISPERSION belongs to NP.

## Implementation notes

For a decoded instance `(D, k, K)` with `n` rows, the verifier checks that `D` is square,
zero exactly on the diagonal and symmetric, and that it satisfies the triangle inequality.
It also checks `2 ≤ k ≤ n` and `0 < K`. The supplied list must consist of exactly `k` distinct
indices below `n`, with distance at least `K` between any two distinct facilities.

If the canonical encoding of a yes-instance has length `m`, the list constructed from a feasible
set has encoded length at most `m * (2 * m + 1)`. The theorem `mem_NP_of_polyRaw` handles decoding,
including noncanonical inputs.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.KFacilityDispersion

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-- Check that `(D, k, K)` has a square metric matrix, `2 ≤ k ≤ D.length` and `0 < K`, and that
`F` lists exactly `k` distinct row indices at pairwise distance at least `K`. -/
private def facCheck (i : List (List ℕ) × ℕ × ℕ) (F : List ℕ) : Bool :=
  let vertices := List.range i.1.length
  let d (u v : ℕ) := (i.1.getD u []).getD v 0
  decide (2 ≤ i.2.1) && decide (i.2.1 ≤ i.1.length) && decide (0 < i.2.2) &&
    i.1.all (fun row => decide (row.length = i.1.length)) &&
    vertices.all (fun u => vertices.all fun v => decide (d u v = 0 ↔ u = v)) &&
    vertices.all (fun u => vertices.all fun v => decide (d u v = d v u)) &&
    vertices.all (fun u => vertices.all fun v => vertices.all fun w =>
      decide (d u w ≤ d u v + d v w)) &&
    decide F.Nodup && decide (F.length = i.2.1) &&
    F.all (fun f => decide (f < i.1.length)) &&
    F.all fun u => F.all fun v => decide (u = v ∨ i.2.2 ≤ d u v)

/-- The check accepts exactly when the instance is well formed (a square metric matrix with
`2 ≤ k ≤ D.length` and `0 < K`) and `F` lists exactly `k` distinct row indices whose pairwise
distances are at least `K`. -/
private theorem facCheck_iff (i : List (List ℕ) × ℕ × ℕ) (F : List ℕ) :
    facCheck i F = true ↔ WellFormed i ∧ F.Nodup ∧ F.length = i.2.1 ∧
      (∀ f ∈ F, f < i.1.length) ∧
      ∀ u ∈ F, ∀ v ∈ F, u = v ∨ i.2.2 ≤ (i.1.getD u []).getD v 0 := by
  simp only [facCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    and_assoc]
  constructor
  · rintro ⟨hk, hkN, hK, hsq, hdiag, hsymm, htri, hF⟩
    exact ⟨⟨⟨fun r hr s hs => (hsq r hr).trans (hsq s hs).symm, hsq, hdiag, hsymm, htri,
      by omega, hkN, hK⟩, hk⟩, hF⟩
  · rintro ⟨⟨⟨-, hsq, hdiag, hsymm, htri, -, hkN, hK⟩, hk⟩, hF⟩
    exact ⟨hk, hkN, hK, hsq, hdiag, hsymm, htri, hF⟩

attribute [local fun_prop] PolyRaw.le

-- The original SAT-based proof used `MetricKCenter.metricKCenter_mem_NP` and
-- `BanksWinner.polyNodupNatList`. Its credits, before the switch to `mem_NP_of_polyRaw`:
-- The use of `cook_levin_SAT_np_complete` and `satVerifier_verifies` follows `graphVerifier_exists`
-- of `CSLibExt.Complexity.NPComplete.UpgradingSpanningTreeMemNP`, and `hV` follows `polyVerify` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
/-- **K-FACILITY DISPERSION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem kFacilityDispersion_mem_NP :
    kFacilityDispersionDec ∈ Cslib.Complexity.NP := by
  have hV : PolyRaw (fun z : (List (List ℕ) × ℕ × ℕ) × List ℕ => facCheck z.1 z.2) := by
    simp only [facCheck, Bool.decide_iff_dist, Bool.beq_eq_decide_eq, Bool.decide_or,
      ← List.dedup_eq_self]
    fun_prop
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ KFacilityDispersionFeasible i)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_list polyCanonical_nat))
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    ?_ hV ?_ (Polynomial.X * (2 * Polynomial.X + 1)) ?_
  · intro x
    unfold kFacilityDispersionDec
    split <;> simp_all
  · intro i F h
    obtain ⟨hw, hnd, hlen, hmem, hd⟩ := (facCheck_iff i F).mp h
    refine ⟨hw, F.toFinset.attachFin fun f hf => hmem f (List.mem_toFinset.mp hf), ?_, ?_⟩
    · rw [Finset.card_attachFin, List.toFinset_card_of_nodup hnd, hlen]
    · intro u hu v hv hne
      rw [Finset.mem_attachFin, List.mem_toFinset] at hu hv
      exact (hd _ hu _ hv).resolve_left fun he => hne (Fin.ext he)
  · rintro i ⟨hw, S, hS, hd⟩
    have hmem : ∀ f ∈ S.toList.map Fin.val, f < i.1.length := by
      intro f hf
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hf
      exact j.isLt
    have hlen : (S.toList.map Fin.val).length = i.2.1 := by
      rw [List.length_map, Finset.length_toList, hS]
    refine ⟨S.toList.map Fin.val, (facCheck_iff _ _).mpr
      ⟨hw, S.nodup_toList.map Fin.val_injective, hlen, hmem, ?_⟩, ?_⟩
    · intro u hu v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
      by_cases h : a = b
      · exact .inl (congrArg Fin.val h)
      · exact .inr (hd a (Finset.mem_toList.mp ha) b (Finset.mem_toList.mp hb) h)
    · have hn : i.1.length ≤ (bitEncode i).length :=
        decoded_fst_list_length_le (bitDecode_bitEncode i)
      obtain ⟨⟨-, -, -, -, -, -, hkN, -⟩, -⟩ := hw
      simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add,
        Polynomial.eval_ofNat, Polynomial.eval_one]
      exact bounded_nat_list_encode_length_le _ _ (hlen.le.trans (hkN.trans hn))
        fun f hf => (hmem f hf).trans_le hn

end MetaMathlibExt.Complexity.NPComplete.KFacilityDispersion
