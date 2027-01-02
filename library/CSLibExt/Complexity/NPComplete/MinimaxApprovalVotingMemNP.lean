/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimaxApprovalVotingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Fintype.Fin

/-!
# MINIMAX APPROVAL VOTING belongs to NP

Use the committee bits themselves as the witness. When there is a ballot, the check compares the
lengths of the witness and of every ballot with the candidate count, counts the ones of the
witness, and counts the positions where it disagrees with each ballot. With no ballots, the binary
candidate count could be exponentially large, so compare the committee size with it instead and
use an empty witness. A yes-instance of canonical encoded length `L` has an accepted witness of
encoded length at most `3 L`. `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` handles
decoding.

Source: derived here for the decision problem in `MinimaxApprovalVotingDefs`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimaxApprovalVoting

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

-- Positions run over the length of the witness, not over the binary candidate count.
private def check (i : MinimaxApprovalVotingInstance) (w : List Bool) : Bool :=
  if i.2.1 = [] then decide (i.2.2.1 ≤ i.1) else
    decide (w.length = i.1) &&
      decide (((List.range w.length).filter fun j => w.getD j false).length = i.2.2.1) &&
      i.2.1.all fun v => decide (v.length = i.1) &&
        decide (((List.range w.length).filter fun j =>
          !decide (w.getD j false = v.getD j false)).length ≤ i.2.2.2)

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck :
    PolyRaw (fun z : MinimaxApprovalVotingInstance × List Bool => check z.1 z.2) := by
  unfold check
  fun_prop

private theorem length_filter_range (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).length = (Finset.univ.filter fun j : Fin n => p j = true).card := by
  rw [← List.countP_eq_length_filter, ← List.map_coe_finRange_eq_range, ← List.ofFn_eq_map,
    List.countP_ofFn]

private theorem check_iff {m k d : ℕ} {vs : List (List Bool)} {w : List Bool} (h : vs ≠ []) :
    check (m, vs, k, d) w = true ↔ w.length = m ∧
      (Finset.univ.filter fun j : Fin m => w.getD j false = true).card = k ∧
      WellFormed (m, vs, k, d) ∧ ∀ v ∈ vs,
        hammingDist (fun j : Fin m => w.getD j false) (fun j => v.getD j false) ≤ d := by
  simp only [check, h, ite_false, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc,
    WellFormed, hammingDist, length_filter_range, forall_and, Bool.not_eq_true',
    decide_eq_false_iff_not, ne_eq]
  exact and_congr_right fun hw => by rw [hw]

/-- **MINIMAX APPROVAL VOTING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimaxApprovalVoting_mem_NP :
    minimaxApprovalVotingDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list polyCanonical_bool
  have hd := polyDecodable_list polyDecodable_bool
  refine mem_NP_of_polyRaw
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list hc)
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list hd)
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    hc hd (P := fun i => WellFormed i ∧ MinimaxApprovalVotingFeasible i) (fun x => ?_) polyCheck
    (fun i w hcheck => ?_) (Polynomial.C 3 * Polynomial.X) ?_
  · cases hx : bitDecode (α := MinimaxApprovalVotingInstance) x <;>
      simp [minimaxApprovalVotingDec, hx]
  · obtain ⟨m, vs, k, d⟩ := i
    by_cases h : vs = []
    · have hk : k ≤ m := by simpa [check, h] using hcheck
      refine ⟨by simp [WellFormed, h], fun j => decide (j.val < k), ?_, by simp [h]⟩
      simpa only [decide_eq_true_eq] using Fin.card_filter_val_lt.trans (min_eq_right hk)
    · obtain ⟨-, hk, hw, hs⟩ := (check_iff h).mp hcheck
      exact ⟨hw, _, hk, hs⟩
  · rintro ⟨m, vs, k, d⟩ ⟨hw, s, hk, hs⟩
    by_cases h : vs = []
    · refine ⟨[], ?_, Nat.zero_le _⟩
      simpa [check, h] using
        hk.symm.trans_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin m))
    · have hget : (fun j : Fin m => (List.ofFn s).getD j false) = s := by ext j; simp
      refine ⟨List.ofFn s, (check_iff h).mpr ⟨List.length_ofFn, ?_, hw, ?_⟩, ?_⟩
      · simpa using hk
      · simpa only [hget] using hs
      · obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ h
        have hlen := PolyRaw.length_encode_list_le (List.ofFn s) 1 fun b _ => by cases b <;> rfl
        have hm := PolyRaw.length_le_encode_list v
        have hi := (PolyRaw.length_encode_mem_le hv).trans
          ((PolyRaw.length_encode_fst_le (vs, k, d)).trans
            (PolyRaw.length_encode_snd_le (m, vs, k, d)))
        rw [hw v hv] at hm
        rw [List.length_ofFn] at hlen
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega

end MetaMathlibExt.Complexity.NPComplete.MinimaxApprovalVoting
