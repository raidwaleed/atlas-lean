/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoMachineOpenShopReleaseDatesDefs

import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Two-machine open-shop scheduling with release dates belongs to NP

* `twoMachineOpenShopReleaseDates_mem_NP`
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopReleaseDates

open TwoMachineFlowShopReleaseDates (TwoMachineFlowShopReleaseDatesInstance WellFormed)
open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

-- A certificate lists, for each machine, the start times of the jobs. Missing entries read as `0`.
private def start (T : List (List ℕ)) (p j : ℕ) : ℕ := (T.getD p []).getD j 0

private def finish (J T : List (List ℕ)) (p j : ℕ) : ℕ := start T p j + (J.getD j []).getD p 0

-- `check (i, T)` tests that `i` is well-formed and that the times read from `T` meet the bound and
-- the release dates, with no overlap on a machine or within a job.
private def check (z : TwoMachineFlowShopReleaseDatesInstance × List (List ℕ)) : Bool :=
  decide (z.1.1.1 = 2) && z.1.1.2.1.all (fun job => decide (job.length = 2)) &&
    decide (z.1.2.length = z.1.1.2.1.length) &&
    (List.range 2).all fun p => (List.range z.1.1.2.1.length).all fun j =>
      decide (finish z.1.1.2.1 z.2 p j ≤ z.1.1.2.2) && decide (z.1.2.getD j 0 ≤ start z.2 p j) &&
      (List.range z.1.1.2.1.length).all (fun k => decide (j = k) ||
        decide (finish z.1.1.2.1 z.2 p j ≤ start z.2 p k) ||
        decide (finish z.1.1.2.1 z.2 p k ≤ start z.2 p j)) &&
      (List.range 2).all fun q => decide (p = q) ||
        decide (finish z.1.1.2.1 z.2 p j ≤ start z.2 q j) ||
        decide (finish z.1.1.2.1 z.2 q j ≤ start z.2 p j)

attribute [local fun_prop] PolyRaw.le in
private theorem polyRaw_check : PolyRaw check := by
  unfold check finish start
  fun_prop

private theorem check_iff {J T : List (List ℕ)} {d : ℕ} {R : List ℕ}
    {σ : Fin 2 → Fin J.length → ℕ} (hσ : ∀ (p : Fin 2) (j : Fin J.length), start T p j = σ p j) :
    check (((2, J, d), R), T) = true ↔ WellFormed ((2, J, d), R) ∧
      (∀ p j, σ p j + FlowShopScheduling.len (2, J, d) p j ≤ d) ∧
      (∀ p j k, j ≠ k → σ p j + FlowShopScheduling.len (2, J, d) p j ≤ σ p k ∨
        σ p k + FlowShopScheduling.len (2, J, d) p k ≤ σ p j) ∧
      (∀ j p q, p ≠ q → σ p j + FlowShopScheduling.len (2, J, d) p j ≤ σ q j ∨
        σ q j + FlowShopScheduling.len (2, J, d) q j ≤ σ p j) ∧
      ∀ (p : Fin 2) (j : Fin J.length), R.getD j 0 ≤ σ p j := by
  simp only [← hσ, check, finish, FlowShopScheduling.len, WellFormed, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Fin.forall_iff, ne_eq,
    Fin.mk.injEq, or_assoc, ← or_iff_not_imp_left, and_assoc]
  grind

/-- **OPEN SHOP O2|r_i|Cmax belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem twoMachineOpenShopReleaseDates_mem_NP :
    twoMachineOpenShopReleaseDatesDec ∈ Cslib.Complexity.NP
    := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cl := polyCanonical_list cn
  have dl := polyDecodable_list dn
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ TwoMachineOpenShopReleaseDatesFeasible i)
    (polyCanonical_prod (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cl) cn)) cl)
    (polyDecodable_prod (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dl) dn)) dl)
    (polyCanonical_list cl) (polyDecodable_list dl) (fun x => ?_) polyRaw_check ?_
    (2 * (2 * (Polynomial.X * (2 * Polynomial.X + 1)) + 1)) ?_
  · cases hx : bitDecode (α := TwoMachineFlowShopReleaseDatesInstance) x <;>
      simp [twoMachineOpenShopReleaseDatesDec, hx]
  · rintro ⟨⟨m, J, d⟩, R⟩ T h
    obtain rfl : m = 2 := by
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1.1
    obtain ⟨hw, hs⟩ := (check_iff (σ := fun p j => start T p j) fun _ _ => rfl).mp h
    exact ⟨hw, _, hs⟩
  · rintro ⟨⟨m, J, d⟩, R⟩ ⟨hw, σ, hs⟩
    obtain rfl : m = 2 := hw.1
    refine ⟨List.ofFn fun p => List.ofFn (σ p),
      (check_iff (by simp [start, Fin.forall_fin_two])).mpr ⟨hw, hs⟩, ?_⟩
    have hJ := PolyRaw.length_le_encode_list J
    have hrow (p : Fin 2) : (bitEncode (List.ofFn (σ p))).length ≤
        J.length * (2 * (bitEncode d).length + 1) := by
      simpa using PolyRaw.length_encode_list_le (List.ofFn (σ p)) (bitEncode d).length
        (List.forall_mem_ofFn_iff.mpr fun j =>
          PolyRaw.length_encode_nat_mono (le_of_add_le_left (hs.1 p j)))
    refine (PolyRaw.length_encode_list_le _ _ (List.forall_mem_ofFn_iff.mpr hrow)).trans ?_
    simp only [List.length_ofFn, PolyRaw.length_encode_prod, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
    gcongr <;> omega

end MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopReleaseDates
