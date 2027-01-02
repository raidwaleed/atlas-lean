/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.EquivalenceDeletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# EQUIVALENCE DELETION belongs to NP

The certificate lists the variables set to true. On a decoded instance `(n, C, K)`, the verifier
checks that `K` is positive and every variable in `C` is below `n`. It filters `C` to the
satisfied equivalences and checks that at most `K` entries were lost, counting repeats separately.

For a well-formed feasible instance, `check_complete` lists just the true variable occurrences
in `C`. This gives an accepted certificate whose encoded length is at most the square of the
canonical input length, even when `n` is large.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EquivalenceDeletion

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Logic.LegacyPL
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- Whether an equivalence `(l₁, l₂)` holds under the assignment setting variables in `T` to true
and all other variables to false. -/
private def equivSatB (T : List ℕ) (e : (ℕ × Bool) × (ℕ × Bool)) : Bool :=
  (decide (e.1.1 ∈ T) == e.1.2) == (decide (e.2.1 ∈ T) == e.2.2)

/-- Check that `(n, C, K)` is well formed and the assignment given by `T` leaves at most `K`
entries of `C` unsatisfied. -/
private def check (i : EquivalenceDeletionInstance) (T : List ℕ) : Bool :=
  decide (0 < i.2.2) &&
    i.2.1.all (fun e => decide (e.1.1 < i.1) && decide (e.2.1 < i.1)) &&
    decide (i.2.1.length ≤ (i.2.1.filter (equivSatB T)).length + i.2.2)

/-- **Soundness.** A passing certificate yields a well-formed feasible instance. -/
private theorem check_sound {i : EquivalenceDeletionInstance} {T : List ℕ}
    (h : check i T = true) : WellFormed i ∧ EquivalenceDeletionFeasible i := by
  obtain ⟨n, C, K⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hKpos, hvars⟩, hlen⟩ := h
  let assign := (List.range n).map fun x => decide (x ∈ T)
  refine ⟨⟨hvars, hKpos⟩, assign, by simp [assign], C.filter (equivSatB T),
    List.filter_sublist, hlen, fun e he => ?_⟩
  obtain ⟨heC, hsat⟩ := List.mem_filter.mp he
  obtain ⟨h₁, h₂⟩ := hvars e heC
  simpa [EquivSatisfied, CNFLiteral.Satisfies, assign, List.getD_eq_getElem?_getD, h₁, h₂,
    equivSatB, beq_iff_eq] using hsat

/-- **Completeness.** Every well-formed feasible instance admits a passing certificate of
encoded length at most the square of the canonical input length. -/
private theorem check_complete {i : EquivalenceDeletionInstance} (hw : WellFormed i)
    (hf : EquivalenceDeletionFeasible i) :
    ∃ T : List ℕ, check i T = true ∧ (bitEncode T).length ≤ (bitEncode i).length ^ 2 := by
  obtain ⟨n, C, K⟩ := i
  obtain ⟨hvars, hKpos⟩ := hw
  obtain ⟨assign, -, kept, hsub, hK, hsat⟩ := hf
  dsimp only at hvars hKpos hsub hK hsat ⊢
  let vars := C.flatMap fun e => [e.1.1, e.2.1]
  let T := vars.filter fun x => assign.getD x false
  refine ⟨T, ?_, ?_⟩
  · have agree (x : ℕ) (hx : x ∈ vars) : decide (x ∈ T) = assign.getD x false := by
      rw [Bool.eq_iff_iff]
      simp [T, hx]
    have hk : kept.filter (equivSatB T) = kept := by
      refine List.filter_eq_self.mpr fun e he => ?_
      have heC := hsub.subset he
      have h₁ := agree e.1.1 (List.mem_flatMap.mpr ⟨e, heC, by simp⟩)
      have h₂ := agree e.2.1 (List.mem_flatMap.mpr ⟨e, heC, by simp⟩)
      simpa [equivSatB, h₁, h₂, beq_iff_eq, EquivSatisfied, CNFLiteral.Satisfies] using hsat e he
    have hlen := (hsub.filter (equivSatB T)).length_le
    rw [hk] at hlen
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨⟨hKpos, hvars⟩, hK.trans (Nat.add_le_add_right hlen K)⟩
  · have hTlen : T.length ≤ 2 * C.length := by
      refine (List.length_filter_le _ _).trans ?_
      simp [vars, List.length_flatMap, Nat.mul_comm]
    have hTlt : ∀ t ∈ T, t < n := by
      intro t ht
      simp only [T, vars, List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
        or_false] at ht
      obtain ⟨⟨e, he, rfl | rfl⟩, -⟩ := ht
      · exact (hvars e he).1
      · exact (hvars e he).2
    refine (list_nat_encode_length_le T n.size fun t ht => Nat.size_le_size (hTlt t ht).le).trans ?_
    have := PolyRaw.length_le_encode_list C
    simp only [PolyRaw.encode_prod, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode, pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)

attribute [local fun_prop] PolyRaw.le

/-- **EQUIVALENCE DELETION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem equivalenceDeletion_mem_NP :
    equivalenceDeletionDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_prod polyCanonical_nat polyCanonical_bool
  have hd := polyDecodable_prod polyDecodable_nat polyDecodable_bool
  refine mem_NP_of_polyRaw
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod hc hc)) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod hd hd)) polyDecodable_nat))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    (P := fun i => WellFormed i ∧ EquivalenceDeletionFeasible i) ?_
    (V := fun z => check z.1 z.2) ?_ (fun _ _ => check_sound) (Polynomial.X ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := EquivalenceDeletionInstance) x <;> simp [equivalenceDeletionDec, hx]
  · unfold check equivSatB
    simp only [Bool.beq_eq_decide_eq]
    fun_prop
  · rintro i ⟨hw, hf⟩
    simpa using check_complete hw hf

end MetaMathlibExt.Complexity.NPComplete.EquivalenceDeletion
