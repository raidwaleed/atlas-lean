/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.ConsistentFaultSetDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# CONSISTENT FAULT SET belongs to NP

A certificate is a list `C` of units, read as the faulty ones. The check `Check i C` asks that the
instance `i` is well-formed, that `C` has at most `t` entries, and that every test `((u, v), a)`
agrees with `C`: `u` occurs in `C`, or the outcome `a` is `true` exactly when `v` occurs in `C`.
Units are only compared, never enumerated, since `n` is written in binary.

* `sound`: if `Check i C` holds, then `i` is well-formed and has a consistent fault set of at most
  `t` units, the units below `n` that occur in `C`.
* `complete`: a well-formed instance `i` with a consistent fault set `F` of at most `t` units has a
  certificate `C` with `Check i C` of encoded length at most `|x|²`, where `x` is the canonical
  encoding of `i`: the units of `F` that occur in some test.
* `consistentFaultSet_mem_NP`: CONSISTENT FAULT SET belongs to NP, by the shared theorem
  `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` on verifiers of decoded values.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ConsistentFaultSet

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

variable {i : ConsistentFaultSetInstance}

/-! ### The check on decoded instances -/

/-- The check of a certificate `C`, the units read as faulty, against a decoded instance `i`: `i`
is well-formed, `C` has at most `t` entries, and for every test `((u, v), a)` the unit `u` occurs in
`C`, or `a` is `true` exactly when `v` occurs in `C`. -/
private def Check (i : ConsistentFaultSetInstance) (C : List ℕ) : Prop :=
  WellFormed i ∧ C.length ≤ i.2.2 ∧ ∀ e ∈ i.2.1, e.1.1 ∈ C ∨ e.2 = decide (e.1.2 ∈ C)

private instance instDecidableCheck (i : ConsistentFaultSetInstance) (C : List ℕ) :
    Decidable (Check i C) := by
  unfold Check WellFormed
  infer_instance

/-- **Soundness.** If a certificate `C` passes the check against `i`, then `i` is well-formed and
has a consistent fault set of at most `t` units. -/
private theorem sound {C : List ℕ} (h : Check i C) :
    WellFormed i ∧ ConsistentFaultSetFeasible i := by
  obtain ⟨hw, hC, hag⟩ := h
  refine ⟨hw, Finset.univ.filter fun k : Fin i.1 => k.val ∈ C, ?_, fun e he h1 h2 hu => ?_⟩
  · exact (Finset.card_le_card_of_injOn Fin.val (fun k hk => by simpa using hk)
      Fin.val_injective.injOn).trans ((List.toFinset_card_le C).trans hC)
  · have := (hag e he).resolve_left fun h => hu (by simpa using h)
    simp [this]

/-- **Completeness.** A well-formed instance `i` with a consistent fault set of at most `t` units
has a certificate that passes the check, of encoded length at most `|x|²` for the canonical
encoding `x` of `i`. -/
private theorem complete (hw : WellFormed i) (hf : ConsistentFaultSetFeasible i) :
    ∃ C, Check i C ∧ (bitEncode C).length ≤ (bitEncode i).length ^ 2 := by
  classical
  obtain ⟨F, hF, hc⟩ := hf
  let U := i.2.1.map (·.1.1) ++ i.2.1.map (·.1.2)
  let G := F.filter fun k => k.val ∈ U
  -- A unit of a test occurs in the certificate exactly when it is in `F`.
  have hmem {j : ℕ} (hj : j < i.1) (hU : j ∈ U) :
      j ∈ G.toList.map Fin.val ↔ (⟨j, hj⟩ : Fin i.1) ∈ F := by
    simp only [List.mem_map, Finset.mem_toList, G, Finset.mem_filter]
    exact ⟨by rintro ⟨k, hk, rfl⟩; exact hk.1, fun h => ⟨_, ⟨h, hU⟩, rfl⟩⟩
  refine ⟨G.toList.map Fin.val, ⟨hw, ?_, fun e he => ?_⟩, ?_⟩
  · simpa using (Finset.card_filter_le _ _).trans hF
  · obtain ⟨h1, h2, -⟩ := hw.1 e he
    have := hc e he h1 h2
    simp only [hmem h1 (List.mem_append_left _ (List.mem_map_of_mem he)),
      hmem h2 (List.mem_append_right _ (List.mem_map_of_mem he))]
    by_cases hv : (⟨e.1.2, h2⟩ : Fin i.1) ∈ F <;> grind
  · have hG : G.card ≤ 2 * i.2.1.length := calc
      G.card ≤ U.toFinset.card := Finset.card_le_card_of_injOn Fin.val
        (fun k hk => by simpa using (Finset.mem_filter.1 hk).2) Fin.val_injective.injOn
      _ ≤ U.length := List.toFinset_card_le U
      _ = 2 * i.2.1.length := by simp [U, two_mul]
    have hT := PolyRaw.length_le_encode_list i.2.1
    refine (list_nat_encode_length_le _ i.1.size fun c hc => ?_).trans ?_
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hc
      exact Nat.size_le_size k.isLt.le
    · rw [pow_two, List.length_map, Finset.length_toList]
      simp only [PolyRaw.encode_prod, List.length_append, length_delimit,
        BinaryNatEncoding.length_bitEncode]
      exact Nat.mul_le_mul (by omega) (by omega)

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le in
private theorem polyCheck :
    PolyRaw fun q : ConsistentFaultSetInstance × List ℕ => decide (Check q.1 q.2) := by
  simp only [Check, WellFormed, ← List.dedup_eq_self, ne_eq, Bool.decide_and, Bool.decide_or,
    decide_not, List.decide_forall_mem]
  fun_prop

/-- **CONSISTENT FAULT SET belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem consistentFaultSet_mem_NP :
    consistentFaultSetDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod
      (polyCanonical_prod cn cn) polyCanonical_bool)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod
      (polyDecodable_prod dn dn) polyDecodable_bool)) dn))
    (polyCanonical_list cn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ ConsistentFaultSetFeasible i) (fun x => ?_) polyCheck
    (fun _ _ h => sound (of_decide_eq_true h)) (Polynomial.X ^ 2) fun i h => ?_
  · cases h : bitDecode (α := ConsistentFaultSetInstance) x <;> simp [consistentFaultSetDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.ConsistentFaultSet
