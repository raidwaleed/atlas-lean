/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoMachineSingleServerEqualProcessingMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Forall2
import Mathlib.Order.Interval.Set.Disjoint

/-!
# A certificate for two machines with one setup server and equal processing times

Each job has a row with a positive tag, three times (start, end of setup and completion)
and a machine bit. The verifier checks the times against the setup and processing times
and the deadline. For each pair of rows in list order it checks that the tags increase,
that the setups are disjoint and that jobs on the same machine do not overlap.
An empty setup may lie inside another setup.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerEqualProcessingMakespan

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Row := ℕ × ℕ × ℕ × ℕ × Bool

private def tag (r : Row) := r.1
private def start (r : Row) := r.2.1
private def loaded (r : Row) := r.2.2.1
private def finish (r : Row) := r.2.2.2.1
private def side (r : Row) := r.2.2.2.2
private def machine (r : Row) : Fin 2 := if side r then 1 else 0

private abbrev Matches (p k s : ℕ) (r : Row) : Prop :=
  0 < tag r ∧ start r + s = loaded r ∧ start r + s + p = finish r ∧ finish r ≤ k

private def apart (a b c d : ℕ) : Bool := decide (min b d ≤ max a c)

private def compatible (r q : Row) : Bool :=
  decide (tag r < tag q) && apart (start r) (loaded r) (start q) (loaded q) &&
    (!decide (side r = side q) || apart (start r) (finish r) (start q) (finish q))

private def verify (z : TwoMachineSingleServerEqualProcessingMakespanInstance × List Row) : Bool :=
  decide (0 < z.1.1) && decide (z.1.2.1.length = z.2.length) &&
    (z.1.2.1.zip z.2).all (fun sr => decide (Matches z.1.1 z.1.2.2 sr.1 sr.2)) &&
    decide (z.2.Pairwise fun r q => compatible r q = true)

attribute [local fun_prop] PolyRaw.le PolyRaw.zip PolyRaw.listPairwise in
private theorem polyVerify : PolyRaw verify := by
  unfold verify Matches compatible apart tag start loaded finish side
  simp only [min_def, max_def]
  fun_prop

private theorem apart_iff (a b c d : ℕ) : apart a b c d = true ↔
    Disjoint (Finset.Ico a b) (Finset.Ico c d) := by
  rw [apart, decide_eq_true_eq, ← Finset.disjoint_coe, Finset.coe_Ico, Finset.coe_Ico,
    Set.Ico_disjoint_Ico]

private theorem compatible_iff (r q : Row) : compatible r q = true ↔
    tag r < tag q ∧ Disjoint (Finset.Ico (start r) (loaded r)) (Finset.Ico (start q) (loaded q)) ∧
    (machine r = machine q → Disjoint (Finset.Ico (start r) (finish r))
      (Finset.Ico (start q) (finish q))) := by
  simp only [compatible, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, apart_iff, machine]
  cases side r <;> cases side q <;> simp [and_assoc]

private theorem verify_iff (i : TwoMachineSingleServerEqualProcessingMakespanInstance)
    (rs : List Row) : verify (i, rs) = true ↔
      WellFormed i ∧ List.Forall₂ (Matches i.1 i.2.2) i.2.1 rs ∧
        rs.Pairwise (fun r q => compatible r q = true) := by
  simp only [verify, WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Prod.forall, List.forall₂_iff_zip, and_assoc]

private theorem sound (i : TwoMachineSingleServerEqualProcessingMakespanInstance) (rs : List Row)
    (hv : verify (i, rs) = true) :
    WellFormed i ∧ TwoMachineSingleServerEqualProcessingMakespanFeasible i := by
  obtain ⟨hp, hjobs, hpairs⟩ := (verify_iff i rs).mp hv
  let index := Fin.cast hjobs.length_eq
  let row := fun j => rs.get (index j)
  have hj (j) : Matches i.1 i.2.2 (i.2.1.get j) (row j) :=
    hjobs.get j.isLt (index j).isLt
  have hsep (j k) (hlt : j < k) := (compatible_iff (row j) (row k)).mp
    (List.pairwise_iff_get.mp hpairs (index j) (index k) hlt)
  refine ⟨hp, fun j => machine (row j), fun j => start (row j), ⟨?_, ?_⟩, ?_⟩
  · intro j k hne
    rw [(hj j).2.1, (hj k).2.1]
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hsep j k h).2.1
    · exact (hsep k j h).2.1.symm
  · intro j k hne heq
    rw [(hj j).2.2.1, (hj k).2.2.1]
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hsep j k h).2.2 heq
    · exact ((hsep k j h).2.2 heq.symm).symm
  · exact fun j => (hj j).2.2.1.trans_le (hj j).2.2.2

private def scheduleRow (i : TwoMachineSingleServerEqualProcessingMakespanInstance)
    (μ : Fin i.2.1.length → Fin 2) (t : Fin i.2.1.length → ℕ) (j : Fin i.2.1.length) : Row :=
  let u := t j + i.2.1.get j
  (j.val + 1, t j, u, u + i.1, decide (μ j = 1))

private theorem complete (i : TwoMachineSingleServerEqualProcessingMakespanInstance)
    (h : WellFormed i ∧ TwoMachineSingleServerEqualProcessingMakespanFeasible i) :
    ∃ rs : List Row, verify (i, rs) = true ∧
      (bitEncode rs).length ≤ (bitEncode i).length * (2 * (8 * (bitEncode i).length + 5) + 1) := by
  obtain ⟨hp, μ, t, ⟨hs, hm⟩, hd⟩ := h
  let row := scheduleRow i μ t
  let rs := List.ofFn row
  refine ⟨rs, (verify_iff i rs).mpr ⟨hp, ?_, ?_⟩, ?_⟩
  · refine List.forall₂_of_length_eq_of_get (by simp [rs]) ?_
    intro n hn hr
    simpa only [Matches, rs, List.get_eq_getElem, List.getElem_ofFn, row, scheduleRow,
      tag, start, loaded, finish, Nat.succ_pos, true_and, eq_self] using hd ⟨n, hn⟩
  · refine List.pairwise_ofFn.mpr ?_
    intro j l hjl
    have side_eq (m : Fin 2) : (if decide (m = 1) then (1 : Fin 2) else 0) = m := by
      revert m
      decide
    rw [compatible_iff]
    refine ⟨Nat.succ_lt_succ hjl, hs j l hjl.ne, ?_⟩
    simpa only [row, scheduleRow, machine, side, start, finish, side_eq] using hm j l hjl.ne
  · have hn := (PolyRaw.length_le_encode_list i.2.1).trans
      ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
    have hk := (PolyRaw.length_encode_snd_le i.2).trans (PolyRaw.length_encode_snd_le i)
    rw [BinaryNatEncoding.length_bitEncode] at hk
    refine (PolyRaw.length_encode_list_le rs (8 * (bitEncode i).length + 5) ?_).trans
      (Nat.mul_le_mul_right _ (by simpa [rs] using hn))
    intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    have ht := Nat.size_le_size (show t j ≤ i.2.2 by have := hd j; omega)
    have hu := Nat.size_le_size (show t j + i.2.1.get j ≤ i.2.2 by have := hd j; omega)
    have hv := Nat.size_le_size (hd j)
    have hj : (j.val + 1).size ≤ (bitEncode i).length :=
      (Nat.size_le.mpr Nat.lt_two_pow_self).trans (Nat.le_trans j.isLt hn)
    conv_lhs =>
      simp only [row, scheduleRow, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode,
        PolyRaw.encode_bool, List.length_cons, List.length_nil]
    omega

/-- **TWO PARALLEL MACHINES WITH A SINGLE SERVER, equal processing times, makespan
(`P2;S1|p_i=p|C_max`) belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem twoMachineSingleServerEqualProcessingMakespan_mem_NP :
    twoMachineSingleServerEqualProcessingMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  have hc := polyCanonical_nat
  have hd := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod hc (polyCanonical_prod (polyCanonical_list hc) hc))
    (polyDecodable_prod hd (polyDecodable_prod (polyDecodable_list hd) hd))
    (polyCanonical_list (polyCanonical_prod hc (polyCanonical_prod hc
      (polyCanonical_prod hc (polyCanonical_prod hc polyCanonical_bool)))))
    (polyDecodable_list (polyDecodable_prod hd (polyDecodable_prod hd
      (polyDecodable_prod hd (polyDecodable_prod hd polyDecodable_bool)))))
    ?_ polyVerify sound (Polynomial.X * (Polynomial.C 2 *
      (Polynomial.C 8 * Polynomial.X + Polynomial.C 5) + 1)) ?_
  · intro x
    cases hx : bitDecode (α := TwoMachineSingleServerEqualProcessingMakespanInstance) x <;>
      simp [twoMachineSingleServerEqualProcessingMakespanDec, hx]
  · intro i hi
    simpa using complete i hi

end MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerEqualProcessingMakespan
