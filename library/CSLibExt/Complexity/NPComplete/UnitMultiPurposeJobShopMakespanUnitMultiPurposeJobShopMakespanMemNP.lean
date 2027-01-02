/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitMultiPurposeJobShopMakespanDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# Unit multi-purpose job shop makespan belongs to NP

`unitMultiPurposeJobShopMakespan_mem_NP` uses one row per job. Strictly increasing
row labels distinguish even identical jobs. Within a row the start times increase,
and rows with different labels must use disjoint sets of time-machine pairs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitMultiPurposeJobShopMakespan

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

section Helpers

private abbrev Slot := ℕ × ℕ
private abbrev Row := ℕ × List Slot
private abbrev Cert := List Row
private abbrev Inst := UnitMultiPurposeJobShopInstance

private def Valid (K : ℕ) (ms : List ℕ) (s : Slot) : Prop :=
  ((∀ m ∈ ms, 1 ≤ m ∧ m ≤ 3) ∧ s.2 ∈ ms) ∧ s.1 < K

private def Fits (K : ℕ) (job : List (List ℕ)) (r : Row) : Prop :=
  (job ≠ [] ∧ StrictMono (fun k => (r.2.get k).1)) ∧ List.Forall₂ (Valid K) job r.2

private def Good (i : Inst) (w : Cert) : Prop :=
  ((i.1 = 3 ∧ StrictMono (fun j => (w.get j).1)) ∧ List.Forall₂ (Fits i.2.2) i.2.1 w) ∧
    ∀ r ∈ w, ∀ s ∈ w, r.1 = s.1 ∨ ∀ t ∈ r.2, ∀ u ∈ s.2, t ≠ u

private def rising {α : Type} (l : List (ℕ × α)) : Bool :=
  decide (l.Pairwise fun a b => decide (a.1 < b.1) = true)

private def slotOK (K : ℕ) (ms : List ℕ) (s : Slot) : Bool :=
  (ms.all fun m => decide (1 ≤ m ∧ m ≤ 3)) && decide (s.2 ∈ ms) && decide (s.1 < K)

private def rowOK (K : ℕ) (job : List (List ℕ)) (r : Row) : Bool :=
  (!decide (job = []) && rising r.2) &&
    (decide (job.length = r.2.length) && (job.zip r.2).all fun p => slotOK K p.1 p.2)

private def check (z : Inst × Cert) : Bool :=
  (decide (z.1.1 = 3) && rising z.2) &&
    (decide (z.1.2.1.length = z.2.length) &&
      (z.1.2.1.zip z.2).all fun p => rowOK z.1.2.2 p.1 p.2) &&
    z.2.all fun r => z.2.all fun s => decide (r.1 = s.1) ||
      r.2.all fun t => s.2.all fun u => !decide (t = u)

attribute [local fun_prop] PolyRaw.le PolyRaw.zip PolyRaw.listPairwise

private theorem polyCheck : PolyRaw check := by
  unfold check rowOK slotOK rising
  fun_prop

private theorem check_iff (i : Inst) (w : Cert) : check (i, w) = true ↔ Good i w := by
  simp only [check, rowOK, slotOK, rising, Good, Fits, Valid, List.forall₂_iff_zip,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true, Prod.forall, List.pairwise_iff_get, StrictMono, ne_eq]

private theorem sound {i : Inst} {w : Cert} (h : Good i w) :
    WellFormed i ∧ UnitMultiPurposeJobShopMakespanFeasible i := by
  obtain ⟨⟨⟨hm, labels⟩, rows⟩, disj⟩ := h
  let idx := Fin.cast rows.length_eq
  have fit (j : Fin i.2.1.length) : Fits i.2.2 (i.2.1.get j) (w.get (idx j)) :=
    rows.get j.isLt (idx j).isLt
  let pos (j : Fin i.2.1.length) := Fin.cast (fit j).2.length_eq
  let slot (t : Operation i) := (w.get (idx t.1)).2.get (pos t.1 t.2)
  have valid (t : Operation i) : Valid i.2.2 (eligible i t) (slot t) :=
    (fit t.1).2.get t.2.isLt (pos t.1 t.2).isLt
  refine ⟨⟨hm, ?_, ?_, ?_⟩, fun t => (slot t).2, fun t => (slot t).1,
    ⟨fun t => (valid t).1.2, ?_, ?_⟩, fun j k _ => (valid ⟨j, k⟩).2⟩
  · exact List.forall_mem_iff_get.mpr fun j => (fit j).1.1
  · refine List.forall_mem_iff_get.mpr fun j => List.forall_mem_iff_get.mpr fun k => ?_
    exact List.ne_nil_of_mem (valid ⟨j, k⟩).1.2
  · rw [hm]
    exact List.forall_mem_iff_get.mpr fun j =>
      List.forall_mem_iff_get.mpr fun k => (valid ⟨j, k⟩).1.1
  · rintro ⟨j, k⟩ ⟨l, p⟩ he ht
    rcases disj _ (List.get_mem w (idx j)) _ (List.get_mem w (idx l)) with eq | ne
    · have h₁ := labels.injective eq
      have h₂ : (idx j).val = (idx l).val := congrArg Fin.val h₁
      have hj : j = l := Fin.ext h₂
      subst l
      have hk := (fit j).1.2.injective (a₁ := pos j k) (a₂ := pos j p) ht
      have h₃ : (pos j k).val = (pos j p).val := congrArg Fin.val hk
      have : k = p := Fin.ext h₃
      rw [this]
    · exact (ne _ (List.get_mem _ (pos j k)) _ (List.get_mem _ (pos l p))
        (Prod.ext ht he)).elim
  · intro j k p hp
    exact (fit j).1.2 (show pos j k < pos j p from Fin.lt_def.mpr (by
      change k.val < p.val
      omega))

private def certificate {i : Inst} (μ σ : Operation i → ℕ) : Cert :=
  List.ofFn fun j : Fin i.2.1.length =>
    (j.val, List.ofFn fun k => (σ ⟨j, k⟩, μ ⟨j, k⟩))

private theorem times {i : Inst} {μ σ : Operation i → ℕ} (hs : IsUnitMPMSchedule i μ σ)
    (j : Fin i.2.1.length) : StrictMono (fun k => σ ⟨j, k⟩) := by
  intro k p h
  have aux (d : ℕ) (l : Fin (i.2.1.get j).length) (hl : l.val = k.val + d + 1) :
      σ ⟨j, k⟩ < σ ⟨j, l⟩ := by
    induction d generalizing l with
    | zero => exact hs.2.2 j k l hl
    | succ d ih =>
      let m : Fin (i.2.1.get j).length := ⟨k.val + d + 1, by omega⟩
      exact lt_trans (ih m rfl) (hs.2.2 j m l (by simp [m, hl, Nat.add_assoc]))
  exact aux (p.val - k.val - 1) p (by omega)

private theorem start_lt {i : Inst} {μ σ : Operation i → ℕ} (hs : IsUnitMPMSchedule i μ σ)
    (last : ∀ j (k : Fin (i.2.1.get j).length), k.val + 1 = (i.2.1.get j).length →
      σ ⟨j, k⟩ + 1 ≤ i.2.2) (t : Operation i) : σ t < i.2.2 := by
  obtain ⟨j, k⟩ := t
  have hk := k.isLt
  let l : Fin (i.2.1.get j).length := ⟨(i.2.1.get j).length - 1, by omega⟩
  exact lt_of_le_of_lt ((times hs j).monotone (show k ≤ l from
    Fin.le_def.mpr (show k.val ≤ (i.2.1.get j).length - 1 by omega)))
    (last j l (show (i.2.1.get j).length - 1 + 1 = (i.2.1.get j).length by omega))

private theorem complete {i : Inst} (hw : WellFormed i) {μ σ : Operation i → ℕ}
    (hs : IsUnitMPMSchedule i μ σ)
    (last : ∀ j (k : Fin (i.2.1.get j).length), k.val + 1 = (i.2.1.get j).length →
      σ ⟨j, k⟩ + 1 ≤ i.2.2) : Good i (certificate μ σ) := by
  refine ⟨⟨⟨hw.1, ?_⟩, ?_⟩, ?_⟩
  · intro a b h
    change ((certificate μ σ)[a.val]).1 < ((certificate μ σ)[b.val]).1
    simp only [certificate, List.getElem_ofFn]
    exact h
  · refine List.forall₂_of_length_eq_of_get (by simp [certificate]) fun n hn hn' => ?_
    simp only [certificate, List.get_ofFn]
    let j : Fin i.2.1.length := ⟨n, hn⟩
    change Fits _ (i.2.1.get j) (j.val, List.ofFn fun k => (σ ⟨j, k⟩, μ ⟨j, k⟩))
    refine ⟨⟨hw.2.1 _ (List.get_mem _ j), ?_⟩, ?_⟩
    · intro a b h
      simp only [List.get_ofFn]
      exact times hs j (Fin.lt_def.mpr (Fin.lt_def.mp h))
    · refine List.forall₂_of_length_eq_of_get (by simp) fun m hm hm' => ?_
      let k : Fin (i.2.1.get j).length := ⟨m, hm⟩
      simp only [List.get_ofFn]
      refine ⟨⟨?_, hs.1 ⟨j, k⟩⟩, ?_⟩
      · rw [← hw.1]
        exact hw.2.2.2 _ (List.get_mem _ j) _ (List.get_mem _ k)
      · exact start_lt hs last ⟨j, k⟩
  · intro r hr s hs'
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hs'
    by_cases h : j.val = l.val
    · exact Or.inl h
    right
    intro t ht u hu he
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ht
    obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hu
    exact h (congrArg (fun z : Operation i => z.1.val)
      (hs.2.1 ⟨j, k⟩ ⟨l, p⟩ (congrArg Prod.snd he) (congrArg Prod.fst he)))

private theorem len_certificate {i : Inst} {μ σ : Operation i → ℕ}
    (hs : IsUnitMPMSchedule i μ σ) (hσ : ∀ t, σ t < i.2.2) :
    (bitEncode (certificate μ σ)).length ≤ 64 * ((bitEncode i).length + 1) ^ 3 := by
  let n := (bitEncode i).length
  have hJobs := (PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i)
  have hj := (PolyRaw.length_le_encode_list _).trans hJobs
  have hK := (PolyRaw.length_encode_snd_le i.2).trans (PolyRaw.length_encode_snd_le i)
  have h := PolyRaw.length_encode_list_le (certificate μ σ)
      (2 * n + 1 + n * (2 * (3 * n + 1) + 1)) (by
    intro row hrow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
    have hJob := (PolyRaw.length_encode_mem_le (List.get_mem _ j)).trans hJobs
    have hk := (PolyRaw.length_le_encode_list _).trans hJob
    have hslots := PolyRaw.length_encode_list_le
        (List.ofFn fun k => (σ ⟨j, k⟩, μ ⟨j, k⟩)) (3 * n + 1) (by
      intro e he
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp he
      have ht := (PolyRaw.length_encode_nat_mono (hσ ⟨j, k⟩).le).trans hK
      have hm := (PolyRaw.length_encode_mem_le (hs.1 ⟨j, k⟩)).trans
        ((PolyRaw.length_encode_mem_le (List.get_mem _ k)).trans hJob)
      simp only [PolyRaw.length_encode_prod]
      omega)
    rw [List.length_ofFn] at hslots
    have h₁ := hslots.trans (Nat.mul_le_mul_right _ hk)
    have h₂ := (Cslib.Complexity.PolyTimeKit.size_le_self j.val).trans (j.isLt.le.trans hj)
    rw [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h₂) 1) h₁)
  rw [show (certificate μ σ).length = i.2.1.length by simp [certificate]] at h
  refine (h.trans (Nat.mul_le_mul_right _ hj)).trans ?_
  nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2), Nat.zero_le (n ^ 3)]

end Helpers

/-- **MULTIPURPOSE-MACHINE JOB SHOP `JMPM3|p_ij=1|C_max` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem unitMultiPurposeJobShopMakespan_mem_NP :
    unitMultiPurposeJobShopMakespanDec ∈ Cslib.Complexity.NP
    := by
  have c := polyCanonical_nat
  have d := polyDecodable_nat
  refine mem_NP_of_polyRaw (α := Inst) (β := Cert)
    (polyCanonical_prod c (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list (polyCanonical_list c))) c))
    (polyDecodable_prod d (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list (polyDecodable_list d))) d))
    (polyCanonical_list (polyCanonical_prod c (polyCanonical_list (polyCanonical_prod c c))))
    (polyDecodable_list (polyDecodable_prod d (polyDecodable_list (polyDecodable_prod d d))))
    (P := fun i => WellFormed i ∧ UnitMultiPurposeJobShopMakespanFeasible i) ?_ polyCheck
    (fun i w h => sound ((check_iff i w).mp h)) (Polynomial.C 64 * (Polynomial.X + 1) ^ 3) ?_
  · intro x
    cases h : bitDecode (α := Inst) x <;> simp [unitMultiPurposeJobShopMakespanDec, h]
  · rintro i ⟨hw, μ, σ, hs, last⟩
    refine ⟨certificate μ σ, (check_iff _ _).mpr (complete hw hs last), ?_⟩
    simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one] using len_certificate hs (start_lt hs last)

end MetaMathlibExt.Complexity.NPComplete.UnitMultiPurposeJobShopMakespan
