/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorFlowShopMaximumLatenessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.OfFn

/-!
# TWO-PROCESSOR FLOW-SHOP MAXIMUM LATENESS belongs to NP

The certificate lists the two starting times of each job in input order. The check compares the
endpoints of the operations, without enumerating time slots. In a schedule of maximum lateness at
most `y` every starting time is at most that job's due date plus the encoded offset `y⁺`, so a
yes-instance whose canonical encoding has length `n` has an accepted certificate of encoded length
at most `n (6 n + 3)`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopMaximumLateness

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Instance := TwoProcessorFlowShopMaximumLatenessInstance

/-- A job's data `(pⱼ₁, pⱼ₂, dⱼ)` with its two starting times. -/
private abbrev Row := (ℕ × ℕ × ℕ) × ℕ × ℕ

/-- The job is completed on `M₁` before it starts on `M₂`, and its lateness is at most the bound
`y⁺ - y⁻`. -/
private def onTime (y : ℕ × ℕ) (r : Row) : Bool :=
  decide (r.2.1 + r.1.1 ≤ r.2.2) && decide (r.2.2 + r.1.2.1 + y.2 ≤ r.1.2.2 + y.1)

/-- The operations of the two jobs do not overlap on `M₁` or on `M₂`. -/
private def apart (p q : Row) : Bool :=
  (decide (p.2.1 + p.1.1 ≤ q.2.1) || decide (q.2.1 + q.1.1 ≤ p.2.1)) &&
    (decide (p.2.2 + p.1.2.1 ≤ q.2.2) || decide (q.2.2 + q.1.2.1 ≤ p.2.2))

/-- The list gives one pair of starting times per job, every job is on time, and no two jobs
overlap. -/
private def check (z : Instance × List (ℕ × ℕ)) : Bool :=
  decide (z.1.1.length = z.2.length) && (z.1.1.zip z.2).all (onTime z.1.2) &&
    decide ((z.1.1.zip z.2).Pairwise fun p q => apart p q = true)

attribute [local fun_prop] PolyRaw.le PolyRaw.listPairwise PolyRaw.zip in
private theorem polyCheck : PolyRaw check := by
  unfold check onTime apart
  fun_prop

private theorem check_ofFn (i : Instance) (s t : Job i → ℕ) :
    check (i, List.ofFn fun j => (s j, t j)) = true ↔
      (∀ j, s j + time₁ i j ≤ t j ∧ t j + time₂ i j + i.2.2 ≤ dueDate i j + i.2.1) ∧
        ∀ j k, j < k → (s j + time₁ i j ≤ s k ∨ s k + time₁ i k ≤ s j) ∧
          (t j + time₂ i j ≤ t k ∨ t k + time₂ i k ≤ t j) := by
  have hz : i.1.zip (List.ofFn fun j => (s j, t j)) =
      List.ofFn fun j => (i.1.get j, s j, t j) :=
    List.ext_getElem (by simp) fun k _ _ => by simp
  simp only [check, hz, List.length_ofFn, decide_true, Bool.true_and, Bool.and_eq_true,
    List.all_eq_true, List.forall_mem_ofFn_iff, decide_eq_true_eq, List.pairwise_ofFn, onTime,
    apart, Bool.or_eq_true, time₁, time₂, dueDate]

private theorem sound (i : Instance) (c : List (ℕ × ℕ)) (h : check (i, c) = true) :
    TwoProcessorFlowShopMaximumLatenessFeasible i := by
  have hl : i.1.length = c.length := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1
  have hc : c = List.ofFn fun j : Job i => ((c.get (j.cast hl)).1, (c.get (j.cast hl)).2) :=
    List.ext_getElem (by simp [hl]) fun k _ _ => by simp
  rw [hc, check_ofFn] at h
  obtain ⟨ht, hp⟩ := h
  refine ⟨_, _, fun j k hjk => ?_, fun j k hjk => ?_, fun j => (ht j).1, fun j => (ht j).2⟩
  · exact hjk.lt_or_gt.elim (fun h => (hp j k h).1) fun h => (hp k j h).1.symm
  · exact hjk.lt_or_gt.elim (fun h => (hp j k h).2) fun h => (hp k j h).2.symm

/-- A feasible instance with an encoding of length `n` has an accepted certificate with an encoding
of length at most `n (6 n + 3)`. -/
private theorem complete (i : Instance) (h : TwoProcessorFlowShopMaximumLatenessFeasible i) :
    ∃ c, check (i, c) = true ∧ (bitEncode c).length ≤
      (Polynomial.X * (Polynomial.C 6 * Polynomial.X + Polynomial.C 3)).eval
        (bitEncode i).length := by
  obtain ⟨s, t, h₁, h₂, hf, hl⟩ := h
  refine ⟨_, (check_ofFn i s t).2 ⟨fun j => ⟨hf j, hl j⟩, fun j k hjk =>
    ⟨h₁ j k hjk.ne, h₂ j k hjk.ne⟩⟩, ?_⟩
  have hi := PolyRaw.length_encode_prod i
  have hn := PolyRaw.length_le_encode_list i.1
  refine (PolyRaw.length_encode_list_le _ (3 * (bitEncode i).length + 1) ?_).trans ?_
  · rw [List.forall_mem_ofFn_iff]
    intro j
    have hd := (PolyRaw.length_encode_snd_le _).trans ((PolyRaw.length_encode_snd_le _).trans
      (PolyRaw.length_encode_mem_le (List.get_mem i.1 j)))
    have hy := PolyRaw.length_encode_fst_le i.2
    have hsum := PolyRaw.length_encode_add_le (dueDate i j) i.2.1
    have hs := PolyRaw.length_encode_nat_mono (Nat.le_of_add_right_le (hf j))
    have ht := PolyRaw.length_encode_nat_mono (Nat.le_of_add_right_le
      (Nat.le_of_add_right_le (hl j)))
    rw [dueDate] at hsum ht
    rw [PolyRaw.length_encode_prod]
    dsimp only
    omega
  · simp only [List.length_ofFn, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C]
    exact Nat.mul_le_mul (by omega) (by omega)

/-- **TWO-PROCESSOR FLOW-SHOP MAXIMUM LATENESS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem twoProcessorFlowShopMaximumLateness_mem_NP :
    twoProcessorFlowShopMaximumLatenessDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have ct := polyCanonical_prod cn cn
  have dt := polyDecodable_prod dn dn
  refine mem_NP_of_polyRaw (P := TwoProcessorFlowShopMaximumLatenessFeasible)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn ct)) ct)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dt)) dt)
    (polyCanonical_list ct) (polyDecodable_list dt) (fun x => ?_) polyCheck sound _ complete
  unfold twoProcessorFlowShopMaximumLatenessDec
  cases bitDecode (α := Instance) x <;> simp [show ∀ i, WellFormed i from fun _ => trivial]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopMaximumLateness
