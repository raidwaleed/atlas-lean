/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CoalitionalManipulationBordaDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# NP membership of weighted coalitional manipulation for three-candidate Borda

This module proves `coalitionalManipulationBorda_mem_NP` with the shared verifier theorem
`mem_NP_of_polyRaw`. A certificate for an instance `(S, W, p)` is a list of rankings, one for each
weight in `W`, in the same order. The test `check` asks that the instance is well formed, that there
are as many rankings as weights, each a permutation of the three candidates, and that `p` scores
strictly more than each other candidate in the votes of `S` and the new weighted ballots together.
Scores add up one binary contribution per ballot, so no loop is bounded by a voter's weight.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CoalitionalManipulationBorda

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

-- The check of the manipulators' rankings `z.2` against the decoded instance `z.1 = (S, W, p)`.
private def check (z : CoalitionalManipulationInstance × List (List ℕ)) : Bool :=
  (z.1.1.all fun v => decide (v.1.Perm [0, 1, 2])) && decide (z.1.2.2 < 3) &&
    decide (z.2.length = z.1.2.1.length) && (z.2.all fun v => decide (v.Perm [0, 1, 2])) &&
    (List.range 3).all fun c => decide (c = z.1.2.2) ||
      decide (score bordaVector (z.1.1 ++ z.2.zip z.1.2.1) c <
        score bordaVector (z.1.1 ++ z.2.zip z.1.2.1) z.1.2.2)

attribute [local fun_prop] PolyRaw.listSum PolyRaw.zip in
private theorem polyRaw_check : PolyRaw check := by
  unfold check score points
  simp only [← List.mem_permutations]
  fun_prop

-- The rankings `T` pass the check exactly when the instance is well formed and `T` witnesses that
-- the manipulation is feasible.
private theorem check_iff {i : CoalitionalManipulationInstance} {T : List (List ℕ)} :
    check (i, T) = true ↔ WellFormed i ∧ T.length = i.2.1.length ∧ (∀ v ∈ T, IsRanking v) ∧
      ∀ c < 3, c ≠ i.2.2 → score bordaVector (i.1 ++ T.zip i.2.1) c <
        score bordaVector (i.1 ++ T.zip i.2.1) i.2.2 := by
  simp only [check, WellFormed, IsRanking, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, Bool.or_eq_true, or_iff_not_imp_left, and_assoc, ne_eq]

/-- **CONSTRUCTIVE COALITIONAL WEIGHTED MANIPULATION for Borda with three candidates belongs to
NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem coalitionalManipulationBorda_mem_NP :
    coalitionalManipulationBordaDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_polyRaw (α := CoalitionalManipulationInstance) (β := List (List ℕ))
    ?_ ?_ (polyCanonical_list (polyCanonical_list polyCanonical_nat))
    (polyDecodable_list (polyDecodable_list polyDecodable_nat))
    (P := fun i => WellFormed i ∧ CoalitionalManipulationBordaFeasible i) (fun x => ?_)
    polyRaw_check (fun _ T h => (check_iff.1 h).imp_right fun h => ⟨T, h⟩)
    (Polynomial.C 31 * Polynomial.X) ?_
  · exact polyCanonical_prod (polyCanonical_list (polyCanonical_prod
      (polyCanonical_list polyCanonical_nat) polyCanonical_nat))
      (polyCanonical_prod (polyCanonical_list polyCanonical_nat) polyCanonical_nat)
  · exact polyDecodable_prod (polyDecodable_list (polyDecodable_prod
      (polyDecodable_list polyDecodable_nat) polyDecodable_nat))
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat)
  · cases h : bitDecode (α := CoalitionalManipulationInstance) x <;>
      simp [coalitionalManipulationBordaDec, h]
  · rintro i ⟨hw, T, hT⟩
    refine ⟨T, check_iff.2 ⟨hw, hT⟩, ?_⟩
    -- Each entry of a ranking takes at most 2 bits, so each ranking takes at most 15.
    have h := PolyRaw.length_encode_list_le T 15 fun v hv => by
      have hv := hT.2.1 v hv
      refine (PolyRaw.length_encode_list_le v 2 fun c hc => ?_).trans_eq (by rw [hv.length_eq]; rfl)
      rw [BinaryNatEncoding.length_bitEncode, Nat.size_le]
      have := hv.mem_iff.1 hc
      simp at this
      omega
    have h₁ := PolyRaw.length_le_encode_list i.2.1
    have h₂ := PolyRaw.length_encode_fst_le i.2
    have h₃ := PolyRaw.length_encode_snd_le i
    have h₄ := hT.1
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega

end MetaMathlibExt.Complexity.NPComplete.CoalitionalManipulationBorda
