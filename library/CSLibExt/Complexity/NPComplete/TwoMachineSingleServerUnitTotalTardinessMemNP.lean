/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoMachineSingleServerUnitTotalTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Unit jobs with a single setup server: total tardiness is in NP

A certificate lists the machine and the setup start of every job. The check compares every two
jobs and adds up the tardiness. In a schedule that meets the cost bound, each completion time is
at most the corresponding due date plus the bound, so there is no need to move jobs or to
enumerate the time horizon.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitTotalTardiness

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open TwoMachineSingleServerUnitWeightedTardiness (IsSingleServerSchedule)

private abbrev Instance := TwoMachineSingleServerUnitTotalTardinessInstance

-- A job with its certificate entry is `((s, d), (m, t))`: setup time `s`, due date `d`, machine `m`
-- and setup start `t`. Two jobs must have disjoint setups `[t, t + s)` and, on the same machine,
-- disjoint intervals `[t, t + s + 1)`.
private def compatible (a b : (ℕ × ℕ) × ℕ × ℕ) : Bool :=
  (decide (a.1.1 = 0) || decide (b.1.1 = 0) || decide (a.2.2 + a.1.1 ≤ b.2.2) ||
    decide (b.2.2 + b.1.1 ≤ a.2.2)) &&
  (!decide (a.2.1 = b.2.1) || decide (a.2.2 + a.1.1 < b.2.2) || decide (b.2.2 + b.1.1 < a.2.2))

-- The certificate lists the pair `(m, t)` of the machine and the setup start of each job.
private def check (i : Instance) (w : List (ℕ × ℕ)) : Bool :=
  decide (w.length = i.1.length) && w.all (fun r => decide (r.1 < 2)) &&
    decide ((i.1.zip w).Pairwise fun a b => compatible a b = true) &&
    decide (((i.1.zip w).map fun p => p.2.2 + p.1.1 + 1 - p.1.2).sum ≤ i.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listPairwise PolyRaw.listSum PolyRaw.zip in
private theorem polyCheck : PolyRaw fun z : Instance × List (ℕ × ℕ) => check z.1 z.2 := by
  unfold check compatible
  fun_prop

private theorem compatible_iff (a b : (ℕ × ℕ) × ℕ × ℕ) : compatible a b = true ↔
    Disjoint (Finset.Ico a.2.2 (a.2.2 + a.1.1)) (Finset.Ico b.2.2 (b.2.2 + b.1.1)) ∧
      (a.2.1 = b.2.1 → Disjoint (Finset.Ico a.2.2 (a.2.2 + a.1.1 + 1))
        (Finset.Ico b.2.2 (b.2.2 + b.1.1 + 1))) := by
  simp only [compatible, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, ← Finset.disjoint_coe, Finset.coe_Ico,
    Set.Ico_disjoint_Ico]
  omega

-- A certificate with one entry per job passes the check exactly when its machines exist and it
-- gives a schedule within the cost bound.
private theorem check_iff {i : Instance} {r : Fin i.1.length → ℕ × ℕ} :
    check i (List.ofFn r) = true ↔ ∃ h : ∀ j, (r j).1 < 2,
      IsSingleServerSchedule 2 (fun j => (i.1.get j).1) (fun _ => 1) (fun j => ⟨(r j).1, h j⟩)
        (fun j => (r j).2) ∧ ∑ j, ((r j).2 + (i.1.get j).1 + 1 - (i.1.get j).2) ≤ i.2 := by
  have hz : i.1.zip (List.ofFn r) = List.ofFn fun j => (i.1.get j, r j) :=
    List.ext_getElem (by simp) (by simp)
  have : Std.Symm fun a b => compatible a b = true := ⟨fun a b h => by
    simp only [compatible_iff] at h ⊢
    exact ⟨h.1.symm, fun e => (h.2 e.symm).symm⟩⟩
  simp only [check, hz, List.length_ofFn, List.pairwise_ofFn, List.map_ofFn, List.sum_ofFn,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.forall_mem_ofFn_iff, true_and,
    ← Std.Symm.pairwise_on (r := fun a b => compatible a b = true), and_assoc]
  exact ⟨fun ⟨hm, hp, hK⟩ => ⟨hm, ⟨fun j k hne => ((compatible_iff _ _).mp (hp hne)).1,
      fun j k hne e => ((compatible_iff _ _).mp (hp hne)).2 (congrArg Fin.val e)⟩, hK⟩,
    fun ⟨hm, hs, hK⟩ => ⟨hm, fun j k hne => (compatible_iff _ _).mpr
      ⟨hs.1 j k hne, fun e => hs.2 j k hne (Fin.ext e)⟩, hK⟩⟩

open PolyRaw in
-- If the total tardiness is at most `K`, then every setup starts at most `K` after the due date
-- of its job, so the list of machines and setup starts has an encoding of at most `n (2 n + 7)`
-- bits, where `n` is the length of the encoding of the instance.
private theorem length_certificate_le {i : Instance} (μ : Fin i.1.length → Fin 2)
    {t : Fin i.1.length → ℕ} (hK : ∑ j, (t j + (i.1.get j).1 + 1 - (i.1.get j).2) ≤ i.2) :
    (bitEncode (List.ofFn fun j => ((μ j).val, t j))).length ≤
      (bitEncode i).length * (2 * (bitEncode i).length + 7) := by
  have hn := (length_le_encode_list i.1).trans (length_encode_fst_le i)
  refine (length_encode_list_le _ ((bitEncode i).length + 3) fun x hx => ?_).trans
    (Nat.mul_le_mul (List.length_ofFn.trans_le hn) (by omega))
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
  have ht : t j ≤ i.2 + (i.1.get j).2 := by
    have := (Finset.single_le_sum (f := fun j => t j + (i.1.get j).1 + 1 - (i.1.get j).2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hK
    omega
  have hs := (length_encode_nat_mono ht).trans (length_encode_add_le _ _)
  have hj := (length_encode_snd_le _).trans (length_encode_mem_le (i.1.get_mem j))
  have hm : (bitEncode (μ j).val).length ≤ 1 :=
    length_encode_nat_mono (Nat.le_of_lt_succ (μ j).isLt)
  have hi := length_encode_prod i
  simp only [length_encode_prod]
  omega

/-- **TWO PARALLEL MACHINES WITH A SINGLE SERVER, unit processing times, total tardiness
(`P2;S1|p_i=1|ΣT_i`) belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem twoMachineSingleServerUnitTotalTardiness_mem_NP :
    twoMachineSingleServerUnitTotalTardinessDec ∈ Cslib.Complexity.NP := by
  have c := polyCanonical_nat
  have d := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod c c)) c)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod d d)) d)
    (polyCanonical_list (polyCanonical_prod c c)) (polyDecodable_list (polyDecodable_prod d d))
    (P := TwoMachineSingleServerUnitTotalTardinessFeasible) (fun x => ?_) polyCheck
    (fun i w h => ?_) (Polynomial.X * (2 * Polynomial.X + 7)) fun i h => ?_
  · cases hx : bitDecode (α := Instance) x <;>
      simp [twoMachineSingleServerUnitTotalTardinessDec, hx]
  · have hl : w.length = i.1.length := by
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1.1
    obtain ⟨r, rfl⟩ : ∃ r : Fin i.1.length → ℕ × ℕ, List.ofFn r = w :=
      hl ▸ ⟨w.get, List.ofFn_get w⟩
    obtain ⟨_, hr⟩ := check_iff.mp h
    exact ⟨_, _, hr⟩
  · obtain ⟨μ, t, hs, hK⟩ := h
    exact ⟨List.ofFn fun j => ((μ j).val, t j), check_iff.mpr ⟨fun j => (μ j).isLt, hs, hK⟩,
      by simpa using length_certificate_le μ hK⟩

end MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitTotalTardiness
