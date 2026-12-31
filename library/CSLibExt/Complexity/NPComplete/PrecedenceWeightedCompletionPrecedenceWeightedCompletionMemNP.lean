/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PrecedenceWeightedCompletionDefs
import CSLibExt.Computability.Complexity.PolyTimeKit.NatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Perm.Subperm

/-!
# SINGLE-MACHINE WEIGHTED COMPLETION WITH PRECEDENCE belongs to NP

The certificate is an order of the jobs. For `n` jobs and a bound `K`, the verifier checks that the
order has length `n` and contains every job index, that both ends of every precedence pair are job
indices and the first one comes earlier in the order, and that the weighted completion time is at
most `K`. The fold that computes this time runs on states of polynomially bounded size, even for
repeated or out-of-range indices.

For a feasible order, the encoding is as long as that of `List.range n`, which can be generated in
polynomial time from the instance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceWeightedCompletion

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (size_add_le)

private abbrev Input := PrecedenceWeightedCompletionInstance

-- Each addition costs at most one extra bit, and a product at most the sizes of its two factors.
private theorem state_size (jobs : List (ℕ × ℕ)) (order : List ℕ) :
    let s := order.foldl (WeightedCompletionStep jobs) (0, 0)
    s.1.size ≤ (bitEncode jobs).length + order.length ∧
      s.2.size ≤ 2 * ((bitEncode jobs).length + order.length) := by
  induction order using List.reverseRecOn with
  | nil => simp
  | append_singleton order j ih =>
    let s := order.foldl (WeightedCompletionStep jobs) (0, 0)
    let job := jobs.getD j (0, 0)
    have hj := PolyRaw.length_encode_getD_le jobs j (0, 0)
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode, Nat.size_zero] at hj
    have ht := size_add_le s.1 job.1
    have hm := size_mul_le job.2 (s.1 + job.1)
    have hs := size_add_le s.2 (job.2 * (s.1 + job.1))
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton, WeightedCompletionStep]
    simp only [s, job] at ht hm hs
    omega

private theorem polyValue :
    PolyRaw (fun z : Input × List ℕ => WeightedCompletion z.1.1 z.2) := by
  unfold WeightedCompletion
  apply PolyRaw.snd_comp
  refine PolyRaw.foldl_ctx (α := Input × List ℕ) (β := ℕ) (γ := ℕ × ℕ)
    (f := fun p => WeightedCompletionStep p.1.1.1 p.2.1 p.2.2)
    (PolyRaw.const (0, 0)) PolyRaw.snd ?_ (Polynomial.C 4 * Polynomial.X + 1) ?_
  · unfold WeightedCompletionStep
    fun_prop
  · rintro ⟨⟨jobs, prec, K⟩, order⟩ j
    change (bitEncode ((order.take j).foldl (WeightedCompletionStep jobs) (0, 0))).length ≤ _
    have h := state_size jobs (order.take j)
    have hl := (List.length_take_le' j order).trans (PolyRaw.length_le_encode_list order)
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one]
    omega

private def check (i : Input) (order : List ℕ) : Bool :=
  decide (order.length = i.1.length) &&
    (List.range i.1.length).all (fun j => decide (j ∈ order)) &&
    i.2.1.all (fun e => decide (e.1 < i.1.length) && decide (e.2 < i.1.length) &&
      decide (order.idxOf e.1 < order.idxOf e.2)) &&
    decide (WeightedCompletion i.1 order ≤ i.2.2)

-- The range has no duplicates, so covering it with exactly as many entries forces a permutation.
-- The two ends of a precedence pair have different positions, so they differ.
private theorem check_iff (i : Input) (order : List ℕ) :
    check i order = true ↔ WellFormed i ∧ order.Perm (List.range i.1.length) ∧
      (∀ e ∈ i.2.1, order.idxOf e.1 < order.idxOf e.2) ∧
      WeightedCompletion i.1 order ≤ i.2.2 := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨hlen, hmem⟩, he⟩, hb⟩
    refine ⟨fun e h => ⟨(he e h).1.1, (he e h).1.2, fun hab => ?_⟩, ?_, fun e h => (he e h).2, hb⟩
    · exact (he e h).2.ne (congrArg order.idxOf hab)
    · exact ((List.nodup_range.subperm fun j hj => hmem j hj).perm_of_length_le
        (by simp [hlen])).symm
  · rintro ⟨hw, hp, he, hb⟩
    exact ⟨⟨⟨by simpa using hp.length_eq, fun _ hj => hp.symm.subset hj⟩,
      fun e h => ⟨⟨(hw e h).1, (hw e h).2.1⟩, he e h⟩⟩, hb⟩

/-- **SINGLE-MACHINE WEIGHTED COMPLETION WITH PRECEDENCE belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem precedenceWeightedCompletion_mem_NP :
    precedenceWeightedCompletionDec ∈ Cslib.Complexity.NP
    := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cl := polyCanonical_list (polyCanonical_prod cn cn)
  have dl := polyDecodable_list (polyDecodable_prod dn dn)
  have hr : PolyRaw (fun i : Input => List.range i.1.length) := by fun_prop
  obtain ⟨q, hq⟩ := hr.length_bound
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ PrecedenceWeightedCompletionFeasible i)
    (V := fun z => check z.1 z.2) (polyCanonical_prod cl (polyCanonical_prod cl cn))
    (polyDecodable_prod dl (polyDecodable_prod dl dn)) (polyCanonical_list cn)
    (polyDecodable_list dn) (fun x => ?_) ?_
    (fun i order h => ((check_iff i order).mp h).imp_right fun h => ⟨order, h⟩) q ?_
  · cases hx : bitDecode (α := Input) x <;> simp [precedenceWeightedCompletionDec, hx]
  · unfold check
    exact PolyRaw.and_comp (by fun_prop) (PolyRaw.le polyValue (by fun_prop))
  · rintro i ⟨hw, order, hp, h⟩
    refine ⟨order, (check_iff i order).mpr ⟨hw, hp, h⟩, ?_⟩
    have hlen : (bitEncode order).length = (bitEncode (List.range i.1.length)).length :=
      ((hp.map bitEncode).map delimit).flatten.length_eq
    exact hlen.le.trans (hq i)

end MetaMathlibExt.Complexity.NPComplete.PrecedenceWeightedCompletion
