/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FixedStartTwoMachineTypesCostDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Fixed starts and two machine types: membership in NP

The certificate gives two machine counts and rows `(job index, machine number)`, numbering
slow machines first. Positive costs bound the *sum* of the counts by the budget. Thus even
without removing idle machines, each machine number has a binary representation no longer
than the budget's. The verifier never enumerates the machines.

Rows need not be sorted or unique. We require a row for job zero if it exists, and for the
successor of each listed job if that successor exists. This covers every job by induction.
Since we check compatibility across all rows for distinct jobs, choosing any one row per job
then gives a schedule. In particular, identical input tasks still have distinct indices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FixedStartTwoMachineTypesCost

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Input := FixedStartTwoMachineTypesCostInstance
private abbrev Cert := ℕ × ℕ × List (ℕ × ℕ)

/-! ### The verifier -/

private def covered (i : Input) (rs : List (ℕ × ℕ)) (j : ℕ) : Bool :=
  !decide (j < i.1.length) || rs.any fun a => decide (j = a.1)

private def start (i : Input) (a : ℕ × ℕ) := (i.1.getD a.1 (0, 0, 0)).1

private def finish (i : Input) (ms : ℕ) (a : ℕ × ℕ) :=
  let times := (i.1.getD a.1 (0, 0, 0)).2
  start i a + if a.2 < ms then times.1 else times.2

private def compatible (i : Input) (ms : ℕ) (a b : ℕ × ℕ) : Bool :=
  decide (a.1 = b.1) || !decide (a.2 = b.2) ||
    decide (finish i ms a ≤ start i b) || decide (finish i ms b ≤ start i a)

private def verify (z : Input × Cert) : Bool :=
  let i := z.1
  let ms := z.2.1
  let mf := z.2.2.1
  let rs := z.2.2.2
  (i.1.all fun t => decide (0 < t.2.2 ∧ t.2.2 < t.2.1)) &&
    decide (0 < i.2.1 ∧ i.2.1 < i.2.2.1) &&
    decide (ms * i.2.1 + mf * i.2.2.1 ≤ i.2.2.2) && covered i rs 0 &&
    rs.all fun a => decide (a.2 < ms + mf) && covered i rs (a.1 + 1) &&
      rs.all (compatible i ms a)

attribute [local fun_prop] PolyRaw.le

private theorem polyVerify : PolyRaw verify := by
  unfold verify compatible finish start covered
  fun_prop

private theorem verify_iff (i : Input) (ms mf : ℕ) (rs : List (ℕ × ℕ)) :
    verify (i, ms, mf, rs) = true ↔
      WellFormed i ∧ ms * i.2.1 + mf * i.2.2.1 ≤ i.2.2.2 ∧
      (0 < i.1.length → ∃ a ∈ rs, 0 = a.1) ∧
      ∀ a ∈ rs, a.2 < ms + mf ∧ (a.1 + 1 < i.1.length → ∃ b ∈ rs, a.1 + 1 = b.1) ∧
        ∀ b ∈ rs, compatible i ms a b = true := by
  simp only [verify, covered, WellFormed, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    and_assoc, or_iff_not_imp_left, not_not]

private def entry {n ms mf : ℕ} (j : Fin n) (u : Fin ms ⊕ Fin mf) : ℕ × ℕ :=
  (j.val, (finSumFinEquiv u).val)

private theorem compatible_iff {i : Input} {ms mf : ℕ} (j k : Fin i.1.length)
    (u v : Fin ms ⊕ Fin mf) :
    compatible i ms (entry j u) (entry k v) = true ↔
      (j ≠ k → u = v → release i j + duration i j u ≤ release i k ∨
        release i k + duration i k v ≤ release i j) := by
  have hs (j : Fin i.1.length) (u : Fin ms ⊕ Fin mf) : start i (entry j u) = release i j := by
    simp [start, entry, release]
  have hf (j : Fin i.1.length) (u : Fin ms ⊕ Fin mf) :
      finish i ms (entry j u) = release i j + duration i j u := by
    rw [finish, hs]
    cases u with
    | inl s => simp [entry, duration, s.isLt]
    | inr f => simp [entry, duration]
  simp only [compatible, hs, hf, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq]
  simp only [entry, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq, or_assoc]
  tauto

/-! ### Reading a successful check -/

private theorem sound (i : Input) (w : Cert) (h : verify (i, w) = true) :
    WellFormed i ∧ FixedStartTwoMachineTypesCostFeasible i := by
  obtain ⟨ms, mf, rs⟩ := w
  obtain ⟨hw, hc, hzero, rows⟩ := (verify_iff i ms mf rs).mp h
  have cover (n : ℕ) (hn : n < i.1.length) : ∃ a ∈ rs, n = a.1 := by
    induction n with
    | zero => exact hzero hn
    | succ n ih =>
      obtain ⟨a, ha, rfl⟩ := ih (by omega)
      exact (rows a ha).2.1 hn
  choose r hr hj using fun j : Fin i.1.length => cover j.val j.isLt
  let σ (j : Fin i.1.length) : Fin ms ⊕ Fin mf :=
    finSumFinEquiv.symm ⟨(r j).2, (rows _ (hr j)).1⟩
  have he (j) : entry j (σ j) = r j := Prod.ext (hj j) (by simp [entry, σ])
  refine ⟨hw, ms, mf, σ, hc, fun j k => ?_⟩
  rw [← compatible_iff, he, he]
  exact (rows _ (hr j)).2.2 _ (hr k)

/-! ### A short certificate from a schedule -/

private def witness {n ms mf : ℕ} (σ : Fin n → Fin ms ⊕ Fin mf) : Cert :=
  (ms, mf, List.ofFn fun j => entry j (σ j))

private theorem complete {i : Input} (hw : WellFormed i)
    {ms mf : ℕ} (σ : Fin i.1.length → Fin ms ⊕ Fin mf)
    (hc : ms * i.2.1 + mf * i.2.2.1 ≤ i.2.2.2)
    (hd : ∀ j k, j ≠ k → σ j = σ k → release i j + duration i j (σ j) ≤ release i k ∨
      release i k + duration i k (σ k) ≤ release i j) : verify (i, witness σ) = true := by
  have cover (n) (hn : n < i.1.length) : ∃ a ∈ List.ofFn (fun j => entry j (σ j)), n = a.1 :=
    ⟨_, List.mem_ofFn.mpr ⟨⟨n, hn⟩, rfl⟩, rfl⟩
  rw [witness, verify_iff]
  simp only [List.forall_mem_ofFn_iff]
  exact ⟨hw, hc, cover 0, fun j => ⟨(finSumFinEquiv (σ j)).isLt, cover _, fun k =>
    (compatible_iff j k (σ j) (σ k)).mpr (hd j k)⟩⟩

private theorem witness_bound {i : Input} (hw : WellFormed i)
    {ms mf : ℕ} (σ : Fin i.1.length → Fin ms ⊕ Fin mf)
    (hc : ms * i.2.1 + mf * i.2.2.1 ≤ i.2.2.2) :
    (bitEncode (witness σ)).length ≤ 9 * ((bitEncode i).length + 1) ^ 2 := by
  let n := (bitEncode i).length
  have hn : i.1.length ≤ n :=
    (PolyRaw.length_le_encode_list _).trans (PolyRaw.length_encode_fst_le i)
  have hcount : ms + mf ≤ i.2.2.2 :=
    (Nat.add_le_add (Nat.le_mul_of_pos_right ms hw.2.1)
      (Nat.le_mul_of_pos_right mf (hw.2.1.trans hw.2.2))).trans hc
  have hsize : (bitEncode (ms + mf)).length ≤ n :=
    (PolyRaw.length_encode_nat_mono hcount).trans ((PolyRaw.length_encode_snd_le i.2.2).trans
      ((PolyRaw.length_encode_snd_le i.2).trans (PolyRaw.length_encode_snd_le i)))
  have hrows : (bitEncode (List.ofFn fun j => entry j (σ j))).length ≤ n * (9 * (n + 1)) := by
    refine (PolyRaw.length_encode_list_le _ (3 * n + 1) ?_).trans ?_
    · rw [List.forall_mem_ofFn_iff]
      intro j
      have hj : (bitEncode j.val).length ≤ n := by
        rw [BinaryNatEncoding.length_bitEncode]
        exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (j.isLt.le.trans hn)
      have hm := (PolyRaw.length_encode_nat_mono (finSumFinEquiv (σ j)).isLt.le).trans hsize
      simp only [entry, PolyRaw.length_encode_prod]
      omega
    · rw [List.length_ofFn]
      exact Nat.mul_le_mul hn (by omega)
  have hs := (PolyRaw.length_encode_nat_mono (Nat.le_add_right ms mf)).trans hsize
  have hf := (PolyRaw.length_encode_nat_mono (Nat.le_add_left mf ms)).trans hsize
  change _ ≤ 9 * (n + 1) ^ 2
  simp only [witness, PolyRaw.length_encode_prod]
  rw [sq, Nat.mul_left_comm 9, Nat.add_mul n 1, one_mul]
  omega

/-- **SCHEDULING TO MINIMIZE MACHINE COST (two machine types, fixed start times) belongs to NP.**
A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem fixedStartTwoMachineTypesCost_mem_NP :
    fixedStartTwoMachineTypesCostDec ∈ Cslib.Complexity.NP := by
  have c₂ := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have c₃ := polyCanonical_prod polyCanonical_nat c₂
  have d₂ := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have d₃ := polyDecodable_prod polyDecodable_nat d₂
  refine mem_NP_of_polyRaw (polyCanonical_prod (polyCanonical_list c₃) c₃)
    (polyDecodable_prod (polyDecodable_list d₃) d₃)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list c₂)))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list d₂)))
    (P := fun i => WellFormed i ∧ FixedStartTwoMachineTypesCostFeasible i) ?_ polyVerify sound
    (Polynomial.C 9 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := Input) x <;> simp [fixedStartTwoMachineTypesCostDec, hx]
  · rintro i ⟨hw, ms, mf, σ, hc, hd⟩
    exact ⟨witness σ, complete hw σ hc hd, by simpa using witness_bound hw σ hc⟩

end MetaMathlibExt.Complexity.NPComplete.FixedStartTwoMachineTypesCost
