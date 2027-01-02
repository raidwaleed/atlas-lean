/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SerialBatchingTotalTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.PartitionMembership
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# SERIAL-BATCHING TOTAL TARDINESS belongs to NP

A certificate lists every job `(p, d)` together with the start time of its batch, so that the
start itself serves as the batch index: distinct occupied batches have strictly increasing starts,
because the setup time is positive. The check recomputes the completion time of a job as its start
plus the setup time plus the processing times of all jobs with the same start.

* `check_table`: the check accepts the certificate that lists the jobs with the start times `f`
  exactly when the setup time is positive, every batch completes before a batch with a later start
  begins, and the total tardiness is at most the bound.
* `polyCheck`: the check is a raw polynomial-time map of the instance and the certificate.
* `serialBatchingTotalTardiness_mem_NP`: SERIAL-BATCHING TOTAL TARDINESS belongs to NP. A
  yes-instance of encoded length `ℓ` has an accepted certificate of encoded length at most
  `ℓ (4 ℓ + 1)`.

The module also relates lists of equal length to functions on `Fin n`, and gives general facts on
encoded lists and numbers: a binary sum, a lockstep test of two lists, and length bounds.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SerialBatchingTotalTardiness

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

/-! ### Lists as functions on `Fin n` -/

/-- A list of length `n` lists the values of a function on `Fin n` in order. -/
theorem asTable {α : Type} {n : ℕ} {xs : List α} (h : xs.length = n) :
    ∃ f : Fin n → α, xs = List.ofFn f := by
  subst n
  exact ⟨xs.get, (List.ofFn_get xs).symm⟩

/-- Two lists tabulated over `Fin n` are related by `List.Forall₂ P` exactly when their
entries satisfy `P` at each index. -/
theorem table_iff {α β : Type} {n : ℕ} {f : Fin n → α} {g : Fin n → β}
    {P : α → β → Prop} : List.Forall₂ P (List.ofFn f) (List.ofFn g) ↔ ∀ j, P (f j) (g j) := by
  rw [List.forall₂_iff_get]
  simp only [List.get_eq_getElem, List.getElem_ofFn, List.length_ofFn, true_and]
  exact ⟨fun h j => h _ j.isLt j.isLt, fun h j hj _ => h ⟨j, hj⟩⟩

/-! ### Encoded lists and numbers -/

/-- The bit strings used by the raw frame checks. -/
abbrev Bits := List Bool

-- The target in the PARTITION reduction is exactly the sum of the input list.
def total (x : Bits) := firstFrame (Partition.reduceToSubsetSum x)

theorem total_eq {x : Bits} {ns : List ℕ} (hx : bitDecode x = some ns) :
    decodeNat (total x) = ns.sum := by
  simp [total, Partition.reduceToSubsetSum, hx, Cslib.Complexity.Karp.encodeSS, decode_encodeNat]

/-- If both lists decode and `P c` on any two decodable payloads tests `Q` on their values,
the lockstep frame check accepts exactly when `List.Forall₂ Q` holds of the decoded lists. -/
theorem all2_iff {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {P : Bits → Bits → Bits → Bool} {Q : α → β → Prop} {c x y : Bits} {as : List α} {bs : List β}
    (hx : bitDecode x = some as) (hy : bitDecode y = some bs)
    (h : ∀ a b u v, bitDecode a = some u → bitDecode b = some v → (P c a b = true ↔ Q u v)) :
    all2 P c x y = true ↔ List.Forall₂ Q as bs := by
  classical
  rw [all2_decode (Q := fun u v => decide (Q u v)) hx hy (fun a b u v ha hb => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, h a b u v ha hb])]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall,
    List.forall₂_iff_zip]

theorem polyTotal : IsPolyTime total :=
  Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame

theorem table_length {α : Type} [BitstringEncoding α] {n m : ℕ} (f : Fin n → α)
    (h : ∀ j, (bitEncode (f j)).length ≤ m) :
    (bitEncode (List.ofFn f)).length ≤ n * (2 * m + 1) := by
  simpa using PolyRaw.length_encode_list_le _ m (List.forall_mem_ofFn_iff.mpr h)

theorem binary_bound {x : Bits} {n : ℕ} (h : bitDecode x = some n) :
    n.size ≤ x.length + 1 := by
  have he : decodeNat x = n := Option.some.inj h
  rw [← he, ← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le x

/-! ### The check on decoded instances -/

-- A job `(p, d)` with the start time of its batch.
private abbrev Row := (ℕ × ℕ) × ℕ

-- The completion time of the batch of `r` for setup time `s`: its start, the setup, and the
-- processing times of the rows with the same start.
private def finish (s : ℕ) (rows : List Row) (r : Row) : ℕ :=
  r.2 + s + (rows.map fun q => if q.2 = r.2 then q.1.1 else 0).sum

-- The setup time is positive, the rows list the jobs of the instance in order, a batch completes
-- before a later one starts, and the total tardiness is at most the bound.
private def check (i : SerialBatchingTotalTardinessInstance) (rows : List Row) : Bool :=
  decide (0 < i.1) && decide (rows.map Prod.fst = i.2.1) &&
    rows.all (fun r => rows.all fun q => !decide (r.2 < q.2) || decide (finish i.1 rows r ≤ q.2)) &&
    decide ((rows.map fun r => finish i.1 rows r - r.1.2).sum ≤ i.2.2)

private theorem polyCheck :
    PolyRaw fun z : SerialBatchingTotalTardinessInstance × List Row => check z.1 z.2 := by
  simp only [check, finish]
  fun_prop

-- The certificate of the start times `f`.
private def table (i : SerialBatchingTotalTardinessInstance) (f : Fin (numJobs i) → ℕ) : List Row :=
  List.ofFn fun j => (i.2.1.get j, f j)

-- The check on a certificate that lists the jobs of the instance. The start times serve as batch
-- indices, so batch `k` starts at time `k`.
private theorem check_table {i : SerialBatchingTotalTardinessInstance}
    {f : Fin (numJobs i) → ℕ} : check i (table i f) = true ↔
      WellFormed i ∧ IsBatchSchedule i f id ∧ ∑ j, (completion i f id j - due i j) ≤ i.2.2 := by
  have hf (j) : finish i.1 (table i f) (i.2.1.get j, f j) = completion i f id j := by
    simp [finish, table, List.map_ofFn, List.sum_ofFn, completion, batchCompletion,
      Finset.sum_filter, proc]
  have hj : (table i f).map Prod.fst = i.2.1 := by
    rw [table, List.map_ofFn]
    exact List.ofFn_get _
  have ht : ((table i f).map fun r => finish i.1 (table i f) r - r.1.2).sum =
      ∑ j, (completion i f id j - due i j) := by
    conv_lhs => rw [table, List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_congr rfl fun j _ => congrArg (· - due i j) (hf j)
  simp only [check, hj, ht, Bool.and_eq_true, decide_eq_true_eq, and_true, and_assoc]
  have hm (P : Row → Prop) : (∀ r ∈ table i f, P r) ↔ ∀ j, P (i.2.1.get j, f j) :=
    List.forall_mem_ofFn_iff
  simp only [List.all_eq_true, hm, hf, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, ← imp_iff_not_or]
  rfl

private theorem sound {i : SerialBatchingTotalTardinessInstance} {rows : List Row}
    (h : check i rows = true) : WellFormed i ∧ SerialBatchingTotalTardinessFeasible i := by
  have hj : rows.map Prod.fst = i.2.1 := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.2
  obtain ⟨r, rfl⟩ := asTable (n := numJobs i) (xs := rows) (by rw [numJobs, ← hj, List.length_map])
  have hr : List.ofFn r = table i fun j => (r j).2 := by
    rw [List.map_ofFn] at hj
    refine congrArg List.ofFn (funext fun j => Prod.ext ?_ rfl)
    exact congrFun (List.ofFn_injective (hj.trans (List.ofFn_get _).symm)) j
  obtain ⟨hw, hs, ht⟩ := check_table.mp (hr ▸ h)
  exact ⟨hw, _, id, hs, ht⟩

-- If the setup time is positive and the batches `b` with starts `S` form a schedule of total
-- tardiness at most the bound, then the certificate of the starts `S (b j)` is accepted and short.
private theorem complete {i : SerialBatchingTotalTardinessInstance} {b : Fin (numJobs i) → ℕ}
    {S : ℕ → ℕ} (hw : WellFormed i) (hs : IsBatchSchedule i b S)
    (ht : ∑ j, (completion i b S j - due i j) ≤ i.2.2) :
    check i (table i (S ∘ b)) = true ∧
      (bitEncode (table i (S ∘ b))).length ≤
        (bitEncode i).length * (4 * (bitEncode i).length + 1) := by
  have strict (j k) (h : b j < b k) : S (b j) < S (b k) := by
    have := hs j k h
    unfold WellFormed at hw
    unfold batchCompletion at this
    omega
  have same (j k) : S (b k) = S (b j) ↔ b k = b j :=
    ⟨fun h => le_antisymm (le_of_not_gt fun hlt => (strict j k hlt).ne' h)
      (le_of_not_gt fun hlt => (strict k j hlt).ne h), congrArg S⟩
  have hc (j) : completion i (S ∘ b) id j = completion i b S j := by
    simp only [completion, batchCompletion, Function.comp_apply, id_eq, same]
  refine ⟨check_table.mpr ⟨hw, fun j k h => ?_, by simpa only [hc] using ht⟩, ?_⟩
  · refine (hc j).trans_le (hs j k (lt_of_not_ge fun hle => ?_))
    exact hle.lt_or_eq.elim (fun hlt => (strict k j hlt).not_gt h) fun heq =>
      h.ne ((same k j).mpr heq.symm)
  · have hn := PolyRaw.length_le_encode_list i.2.1
    have hi : (bitEncode i).length =
        2 * i.1.size + 1 + (2 * (bitEncode i.2.1).length + 1 + i.2.2.size) := by
      simp [PolyRaw.encode_prod]
    refine (PolyRaw.length_encode_list_le _ (2 * (bitEncode i).length) fun r hr => ?_).trans
      (Nat.mul_le_mul (by simp [table]; omega) (by omega))
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    have hj := PolyRaw.length_encode_mem_le (List.get_mem i.2.1 j)
    have hd := PolyRaw.length_encode_snd_le (i.2.1.get j)
    have hsum := PolyRaw.length_encode_add_le i.2.2 (i.2.1.get j).2
    have hle : completion i b S j - due i j ≤ i.2.2 :=
      (Finset.single_le_sum (f := fun k => completion i b S k - due i k)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans ht
    have hstart : S (b j) ≤ i.2.2 + (i.2.1.get j).2 := by
      unfold completion batchCompletion due at hle
      omega
    have hS := PolyRaw.length_encode_nat_mono hstart
    rw [PolyRaw.length_encode_prod]
    simp only [BinaryNatEncoding.length_bitEncode, Function.comp_apply] at *
    omega

/-- **SERIAL-BATCHING TOTAL TARDINESS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem serialBatchingTotalTardiness_mem_NP :
    serialBatchingTotalTardinessDec ∈ Cslib.Complexity.NP := by
  classical
  have hj := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hj' := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ SerialBatchingTotalTardinessFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list hj)
      polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list hj')
      polyDecodable_nat))
    (polyCanonical_list (polyCanonical_prod hj polyCanonical_nat))
    (polyDecodable_list (polyDecodable_prod hj' polyDecodable_nat)) (fun x => ?_) polyCheck
    (fun _ _ => sound) (Polynomial.X * (4 * Polynomial.X + 1)) ?_
  · unfold serialBatchingTotalTardinessDec
    cases bitDecode (α := SerialBatchingTotalTardinessInstance) x <;> simp
  · rintro i ⟨hw, b, S, hs, ht⟩
    exact ⟨table i (S ∘ b), by simpa using complete hw hs ht⟩

end MetaMathlibExt.Complexity.NPComplete.SerialBatchingTotalTardiness
