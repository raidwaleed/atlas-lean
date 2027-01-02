/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SingleServerUnitSetupTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# Single-server scheduling with unit setups and a total completion bound belongs to NP

The certificate lists, in input order, the machine and the setup start of each job. The verifier
checks that the instance has a machine, that there is one entry per job and each listed machine
exists, that the completion times add up to at most the bound, and that every two jobs have
different setup starts and, on the same machine, disjoint intervals from setup start to
completion. Neither machine numbers nor times need to be enumerated.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleServerUnitSetupTotalCompletion

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Instance := SingleServerUnitSetupTotalCompletionInstance

-- A job with its certificate entry is `(p, μ, t)`: processing time `p`, machine `μ` and setup
-- start `t`. Two jobs need different setup starts and, on the same machine, disjoint intervals
-- `[t, t + 1 + p)`.
private def compatible (a b : ℕ × ℕ × ℕ) : Bool :=
  !decide (a.2.2 = b.2.2) && (!decide (a.2.1 = b.2.1) ||
    (decide (a.2.2 + 1 + a.1 ≤ b.2.2) || decide (b.2.2 + 1 + b.1 ≤ a.2.2)))

-- The certificate lists the pair `(μ, t)` of the machine and the setup start of each job.
private def check (i : Instance) (w : List (ℕ × ℕ)) : Bool :=
  decide (0 < i.1) && decide (w.length = i.2.1.length) && w.all (fun r => decide (r.1 < i.1)) &&
    decide ((i.2.1.zip w).Pairwise fun a b => compatible a b = true) &&
    decide (((i.2.1.zip w).map fun q => q.2.2 + 1 + q.1).sum ≤ i.2.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listPairwise PolyRaw.listSum PolyRaw.zip in
private theorem polyCheck : PolyRaw fun z : Instance × List (ℕ × ℕ) => check z.1 z.2 := by
  unfold check compatible
  fun_prop

-- A certificate with one entry per job passes the check exactly when the instance is well formed,
-- the listed machines exist and the entries give a schedule within the bound.
private theorem check_ofFn {i : Instance} {r : Fin i.2.1.length → ℕ × ℕ} :
    check i (List.ofFn r) = true ↔ WellFormed i ∧ (∀ j, (r j).1 < i.1) ∧
      (∀ j k, j ≠ k → (r j).2 ≠ (r k).2) ∧
      (∀ j k, j ≠ k → (r j).1 = (r k).1 →
        (r j).2 + 1 + i.2.1.get j ≤ (r k).2 ∨ (r k).2 + 1 + i.2.1.get k ≤ (r j).2) ∧
      ∑ j, ((r j).2 + 1 + i.2.1.get j) ≤ i.2.2 := by
  have hz : i.2.1.zip (List.ofFn r) = List.ofFn fun j => (i.2.1.get j, r j) :=
    List.ext_getElem (by simp) (by simp)
  have : Std.Symm fun a b => compatible a b = true := ⟨fun a b h => by
    simp only [compatible, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq] at h ⊢
    omega⟩
  simp only [check, hz, List.length_ofFn, List.pairwise_ofFn, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.forall_mem_ofFn_iff, and_true, WellFormed, and_assoc,
    ← Std.Symm.pairwise_on (r := fun a b => compatible a b = true)]
  simp only [Pairwise, Function.onFun, compatible, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, ← imp_iff_not_or, imp_and,
    forall_and, and_assoc, ne_eq]

open PolyRaw in
-- If all machines `μ j` exist and the total completion time is at most `K`, then every setup start
-- is at most `K`, and the list of machines and setup starts has an encoding of at most
-- `n (2 n + 1)` bits, where `n` is the length of the encoding of the instance.
private theorem length_certificate_le {i : Instance} (μ : Fin i.2.1.length → Fin i.1)
    {t : Fin i.2.1.length → ℕ} (hK : ∑ j, (t j + 1 + i.2.1.get j) ≤ i.2.2) :
    (bitEncode (List.ofFn fun j => ((μ j).val, t j))).length ≤
      (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  have hn := (length_le_encode_list i.2.1).trans
    ((length_encode_fst_le i.2).trans (length_encode_snd_le i))
  refine (length_encode_list_le _ (bitEncode i).length fun x hx => ?_).trans
    (Nat.mul_le_mul_right _ (List.length_ofFn.trans_le hn))
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
  have hj := (Finset.single_le_sum (f := fun j => t j + 1 + i.2.1.get j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hK
  have ht := length_encode_nat_mono (show t j ≤ i.2.2 by omega)
  have hm := length_encode_nat_mono (μ j).isLt.le
  have hi := length_encode_prod i
  have hi' := length_encode_snd_le i.2
  simp only [length_encode_prod]
  omega

/-- **PARALLEL MACHINES WITH A SINGLE SERVER, unit setups, total completion time
(`P;S1|s_i=1|ΣC_i`) belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem singleServerUnitSetupTotalCompletion_mem_NP :
    singleServerUnitSetupTotalCompletionDec ∈ Cslib.Complexity.NP := by
  have c := polyCanonical_nat
  have d := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod c (polyCanonical_prod (polyCanonical_list c) c))
    (polyDecodable_prod d (polyDecodable_prod (polyDecodable_list d) d))
    (polyCanonical_list (polyCanonical_prod c c)) (polyDecodable_list (polyDecodable_prod d d))
    (P := fun i => WellFormed i ∧ SingleServerUnitSetupTotalCompletionFeasible i)
    (fun x => ?_) polyCheck (fun i w h => ?_) (Polynomial.X * (2 * Polynomial.X + 1))
    fun i ⟨hw, μ, t, hs, hm, hK⟩ => ?_
  · cases hx : bitDecode (α := Instance) x <;>
      simp [singleServerUnitSetupTotalCompletionDec, hx]
  · have hl : w.length = i.2.1.length := by
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1.1.2
    obtain ⟨r, rfl⟩ : ∃ r : Fin i.2.1.length → ℕ × ℕ, List.ofFn r = w :=
      hl ▸ ⟨w.get, List.ofFn_get w⟩
    obtain ⟨hw, hr, hs, hm, hK⟩ := check_ofFn.mp h
    exact ⟨hw, fun j => ⟨(r j).1, hr j⟩, fun j => (r j).2, hs,
      fun j k hne he => hm j k hne (congrArg Fin.val he), hK⟩
  · exact ⟨List.ofFn fun j => ((μ j).val, t j), check_ofFn.mpr ⟨hw, fun j => (μ j).isLt, hs,
      fun j k hne he => hm j k hne (Fin.ext he), hK⟩, by simpa using length_certificate_le μ hK⟩

end MetaMathlibExt.Complexity.NPComplete.SingleServerUnitSetupTotalCompletion
