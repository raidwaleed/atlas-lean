/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorOpenShopMaximumLatenessDefs

import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.OfFn

/-!
# OPEN SHOP O2||Lmax belongs to NP

`twoProcessorOpenShopMaximumLateness_mem_NP` proves membership in NP using the two
binary starting times of each job as a certificate. A yes-instance whose canonical encoding has
length `n` has an accepted certificate of encoded length at most `n (6 n + 3)`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopMaximumLateness

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open TwoProcessorFlowShopMaximumLateness
  (TwoProcessorFlowShopMaximumLatenessInstance Job time₁ time₂ dueDate WellFormed)

local notation "Inst" => TwoProcessorFlowShopMaximumLatenessInstance

private abbrev Times := ℕ × ℕ
private abbrev JobData := ℕ × ℕ × ℕ

private def localDataOK (bound : Times) (j : JobData) (s : Times) : Bool :=
  decide ((s.1 + j.1 ≤ s.2 ∨ s.2 + j.2.1 ≤ s.1) ∧
    s.1 + j.1 + bound.2 ≤ j.2.2 + bound.1 ∧
    s.2 + j.2.1 + bound.2 ≤ j.2.2 + bound.1)

private def apartDataOK (a b : JobData × Times) : Bool :=
  decide ((a.2.1 + a.1.1 ≤ b.2.1 ∨ b.2.1 + b.1.1 ≤ a.2.1) ∧
    (a.2.2 + a.1.2.1 ≤ b.2.2 ∨ b.2.2 + b.1.2.1 ≤ a.2.2))

private theorem apartDataOK_symm {a b : JobData × Times} (h : apartDataOK a b = true) :
    apartDataOK b a = true := by
  simpa only [apartDataOK, decide_eq_true_eq, or_comm] using h

private def check (z : Inst × List Times) : Bool :=
  decide (z.1.1.length = z.2.length) && (z.1.1.zip z.2).all (fun a => localDataOK z.1.2 a.1 a.2) &&
    decide ((z.1.1.zip z.2).Pairwise fun a b => apartDataOK a b = true)

attribute [local fun_prop] PolyRaw.le PolyRaw.listPairwise PolyRaw.zip in
private theorem polyRaw_check : PolyRaw check := by
  unfold check localDataOK apartDataOK
  simp only [Bool.decide_or, Bool.decide_and]
  fun_prop

private theorem sound (i : Inst) (times : List Times) (h : check (i, times) = true) :
    TwoProcessorOpenShopMaximumLatenessFeasible i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hlen, hl⟩, ha⟩ := h
  rw [List.forall_mem_iff_getElem] at hl
  rw [List.pairwise_iff_getElem] at ha
  simp only [List.length_zip, ← hlen, min_self, List.getElem_zip] at hl ha
  let start (j : Job i) : Times := times[j.val]'(hlen ▸ j.isLt)
  have hap (j k : Job i) (hjk : j ≠ k) :
      apartDataOK (i.1.get j, start j) (i.1.get k, start k) = true := by
    rcases lt_or_gt_of_ne hjk with h | h
    · exact ha j k j.isLt k.isLt h
    · exact apartDataOK_symm (ha k j k.isLt j.isLt h)
  have hl' (j : Job i) := hl j j.isLt
  simp only [localDataOK, decide_eq_true_eq] at hl'
  simp only [apartDataOK, decide_eq_true_eq] at hap
  exact ⟨fun j => (start j).1, fun j => (start j).2, fun j k hjk => (hap j k hjk).1,
    fun j k hjk => (hap j k hjk).2, fun j => (hl' j).1, fun j => (hl' j).2⟩

/-- A feasible instance with a canonical encoding of length `n` has a list of starting times that
passes `check` and has an encoding of length at most `n (6 n + 3)`. -/
private theorem complete (i : Inst) (h : TwoProcessorOpenShopMaximumLatenessFeasible i) :
    ∃ times, check (i, times) = true ∧ (bitEncode times).length ≤
      (Polynomial.X * (6 * Polynomial.X + 3)).eval (bitEncode i).length := by
  obtain ⟨s₁, s₂, hm₁, hm₂, ho, hl⟩ := h
  refine ⟨List.ofFn fun j => (s₁ j, s₂ j), ?_, ?_⟩
  · have hz : i.1.zip (List.ofFn fun j => (s₁ j, s₂ j)) =
        List.ofFn fun j => (i.1.get j, s₁ j, s₂ j) :=
      List.ext_getElem (by simp) fun _ _ _ => by simp
    simp only [check, hz, List.length_ofFn, decide_true, Bool.true_and, Bool.and_eq_true,
      List.all_eq_true, List.forall_mem_ofFn_iff, List.pairwise_ofFn, localDataOK, apartDataOK,
      decide_eq_true_eq]
    exact ⟨fun j => ⟨ho j, hl j⟩, fun j k hjk => ⟨hm₁ j k hjk.ne, hm₂ j k hjk.ne⟩⟩
  · have hi := PolyRaw.length_encode_prod i
    have hy := PolyRaw.length_encode_fst_le i.2
    have hn := PolyRaw.length_le_encode_list i.1
    have hrow (j : Job i) :
        (bitEncode (s₁ j, s₂ j)).length ≤ 3 * (bitEncode i).length + 1 := by
      have hd : (bitEncode (dueDate i j)).length ≤ (bitEncode i.1).length :=
        (PolyRaw.length_encode_snd_le _).trans ((PolyRaw.length_encode_snd_le _).trans
          (PolyRaw.length_encode_mem_le (List.get_mem i.1 j)))
      have hs := PolyRaw.length_encode_add_le (dueDate i j) i.2.1
      obtain ⟨h₁, h₂⟩ := hl j
      have h₁ := PolyRaw.length_encode_nat_mono (show s₁ j ≤ dueDate i j + i.2.1 by omega)
      have h₂ := PolyRaw.length_encode_nat_mono (show s₂ j ≤ dueDate i j + i.2.1 by omega)
      simp only [PolyRaw.length_encode_prod (s₁ j, s₂ j)]
      omega
    refine (PolyRaw.length_encode_list_le _ _ (List.forall_mem_ofFn_iff.2 hrow)).trans ?_
    simp only [List.length_ofFn, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    exact Nat.mul_le_mul (by omega) (by omega)

/-- **OPEN SHOP O2||Lmax belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem twoProcessorOpenShopMaximumLateness_mem_NP :
    twoProcessorOpenShopMaximumLatenessDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have ct := polyCanonical_prod cn cn
  have dt := polyDecodable_prod dn dn
  refine mem_NP_of_polyRaw (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn ct)) ct)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dt)) dt)
    (polyCanonical_list ct) (polyDecodable_list dt) (fun x => ?_) polyRaw_check sound _ complete
  cases hx : bitDecode (α := Inst) x <;>
    simp [twoProcessorOpenShopMaximumLatenessDec, WellFormed, hx]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopMaximumLateness
