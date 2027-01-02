/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BoundedParallelBatchingMaxLatenessDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Fintype.EquivFin

/-!
# Bounded parallel batching with maximum lateness belongs to NP

`boundedParallelBatchingMaxLateness_mem_NP` uses a list of job indices, start times and slots.
Jobs with equal start times form a batch. Distinct slots within each batch certify capacity.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingMaxLateness

open BoundedParallelBatchingReleaseCompletion
  (BoundedParallelBatchingReleaseCompletionInstance numJobs proc batchLength completion)
open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

section Helpers

private abbrev Inst := BoundedParallelBatchingReleaseCompletionInstance
private abbrev Row := ℕ × ℕ × ℕ

private def Compatible (a b : Row) (p d k : ℕ) : Prop :=
  (a.2.1 < b.2.1 → a.2.1 + p ≤ b.2.1) ∧
  (a.2.1 = b.2.1 → a.2.1 + p ≤ d + k ∧ (a.2.2 = b.2.2 → a.1 = b.1))

private def Valid (i : Inst) (rs : List Row) : Prop :=
  WellFormed i ∧ (∀ j ∈ List.range (numJobs i), ∃ a ∈ rs, a.1 = j) ∧
  ∀ a ∈ rs, a.1 < numJobs i ∧ a.2.2 < i.1 ∧ ∀ b ∈ rs,
    Compatible a b (i.2.1.getD a.1 (0, 0)).1 (i.2.1.getD b.1 (0, 0)).2 i.2.2

private instance instDecidableValid (i : Inst) (rs : List Row) : Decidable (Valid i rs) := by
  unfold Valid WellFormed Compatible
  infer_instance

attribute [local fun_prop] PolyRaw.le

private theorem polyValid : PolyRaw (fun z : Inst × List Row => decide (Valid z.1 z.2)) := by
  simp only [Valid, WellFormed, numJobs, Compatible, List.decide_forall_mem,
    List.decide_exists_mem, Bool.decide_and, decide_implies, dite_eq_ite]
  fun_prop

private theorem sound {i : Inst} {rs : List Row} (h : Valid i rs) :
    WellFormed i ∧ BoundedParallelBatchingMaxLatenessFeasible i := by
  obtain ⟨hw, cover, hr⟩ := h
  choose r mem idx using fun j : Fin (numJobs i) => cover j (List.mem_range.mpr j.isLt)
  have pair (j l : Fin (numJobs i)) :
      Compatible (r j) (r l) (proc i j) (dueDate i l) i.2.2 := by
    have hc := (hr _ (mem j)).2.2 _ (mem l)
    rw [idx j, idx l, List.getD_eq_getElem _ _ j.isLt, List.getD_eq_getElem _ _ l.isLt] at hc
    exact hc
  let B := fun j => (r j).2.1
  refine ⟨hw, B, id, ?_, ?_, ?_⟩
  · intro j l hjl
    change B j + batchLength (proc i) B (B j) ≤ B l
    obtain ⟨u, hu, heq⟩ := Finset.exists_mem_eq_sup
      (s := Finset.univ.filter fun u => B u = B j)
      ⟨j, by simp⟩ (proc i)
    have he := (Finset.mem_filter.mp hu).2
    unfold batchLength
    rw [heq, ← he]
    exact (pair u l).1 (he.trans_lt hjl)
  · intro k
    let s := Finset.univ.filter fun j => B j = k
    let slot : s → Fin i.1 := fun j => ⟨(r j).2.2, (hr _ (mem j)).2.1⟩
    have inj : Function.Injective slot := by
      intro j l he
      have eq := ((Finset.mem_filter.mp j.property).2).trans
        (Finset.mem_filter.mp l.property).2.symm
      exact Subtype.ext (Fin.ext ((idx j).symm.trans
        (((pair j l).2 eq).2 (congrArg Fin.val he) |>.trans (idx l))))
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective slot inj
  · intro j
    change B j + batchLength (proc i) B (B j) ≤ _
    obtain ⟨u, hu, heq⟩ := Finset.exists_mem_eq_sup
      (s := Finset.univ.filter fun u => B u = B j)
      ⟨j, by simp⟩ (proc i)
    have he := (Finset.mem_filter.mp hu).2
    unfold batchLength
    rw [heq, ← he]
    exact ((pair u j).2 he).1

private theorem complete {i : Inst} (hw : WellFormed i)
    (hf : BoundedParallelBatchingMaxLatenessFeasible i) :
    ∃ rs : List Row, Valid i rs ∧
      (bitEncode rs).length ≤ (bitEncode i).length * (10 * (bitEncode i).length + 5) := by
  classical
  obtain ⟨B, S, seq, cap, due⟩ := hf
  let group := fun k => Finset.univ.filter fun j => B j = k
  let rank := fun k => Fintype.equivFin ↥(group k)
  let member : ∀ j, ↥(group (B j)) := fun j => ⟨j, by simp [group]⟩
  let seat := fun j => (rank (B j) (member j)).val
  have small (j) : seat j < i.1 := by
    apply lt_of_lt_of_le (rank (B j) (member j)).isLt
    rw [Fintype.card_coe]
    exact cap _
  have unique (j l) (h : B j = B l) (he : seat j = seat l) : j = l := by
    let u : ↥(group (B l)) := ⟨j, by simp [group, h]⟩
    have transport (k) (hk : B j = k) :
        seat j = (rank k ⟨j, by simp [group, hk]⟩).val := by
      subst k
      rfl
    have hu : seat j = (rank (B l) u).val := transport _ h
    exact congrArg Subtype.val ((rank (B l)).injective (Fin.ext (hu.symm.trans he)) :
      u = member l)
  let row := fun j => (j.val, S (B j), seat j)
  have pos (j) : 0 < proc i j := hw.2.2 _ (List.get_mem _ j)
  have len (j) : proc i j ≤ batchLength (proc i) B (B j) :=
    Finset.le_sup (f := proc i) (by simp)
  have strict (j l) (h : B j < B l) : S (B j) < S (B l) :=
    lt_of_lt_of_le (Nat.lt_add_of_pos_right ((pos j).trans_le (len j))) (seq j l h)
  refine ⟨List.ofFn row, ⟨hw, ?_, ?_⟩, ?_⟩
  · intro j hj
    exact ⟨row ⟨j, List.mem_range.mp hj⟩, List.mem_ofFn.mpr ⟨_, rfl⟩, rfl⟩
  · intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    refine ⟨j.isLt, small j, ?_⟩
    intro b hb
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hb
    rw [List.getD_eq_getElem _ _ j.isLt, List.getD_eq_getElem _ _ l.isLt]
    constructor
    · change S (B j) < S (B l) → S (B j) + proc i j ≤ S (B l)
      intro h
      have hlt : B j < B l := by
        rcases lt_trichotomy (B j) (B l) with h' | h' | h'
        · exact h'
        · exact False.elim (h.ne (congrArg S h'))
        · exact False.elim (h.asymm (strict l j h'))
      exact (Nat.add_le_add_left (len j) _).trans (seq j l hlt)
    · intro h
      change S (B j) = S (B l) at h
      have eq : B j = B l := by
        rcases lt_trichotomy (B j) (B l) with h' | h' | h'
        · exact False.elim ((strict j l h').ne h)
        · exact h'
        · exact False.elim ((strict l j h').ne h.symm)
      refine ⟨?_, fun he => congrArg Fin.val (unique j l eq he)⟩
      have hle := Nat.add_le_add_left (len j) (S (B j))
      rw [eq] at hle
      change S (B j) + proc i j ≤ _
      rw [eq]
      exact hle.trans (due l)
  · let n := (bitEncode i).length
    have hl : numJobs i ≤ n := (PolyRaw.length_le_encode_list i.2.1).trans
      ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
    have short (m : ℕ) (hm : m < numJobs i) : (bitEncode m).length ≤ n := by
      rw [BinaryNatEncoding.length_bitEncode]
      exact Nat.size_le.mpr ((hm.trans_le hl).trans Nat.lt_two_pow_self)
    refine (PolyRaw.length_encode_list_le _ (5 * n + 2) ?_).trans
      (Nat.mul_le_mul (by simpa only [List.length_ofFn] using hl) (by omega))
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    have hs : S (B j) ≤ dueDate i j + i.2.2 := (Nat.le_add_right _ _).trans (due j)
    have ht : (bitEncode (S (B j))).length ≤ n := by
      refine (PolyRaw.length_encode_nat_mono hs).trans ((PolyRaw.length_encode_add_le _ _).trans ?_)
      have hd : (bitEncode (dueDate i j)).length ≤ (bitEncode i.2.1).length :=
        (PolyRaw.length_encode_snd_le (i.2.1.get j)).trans
          (PolyRaw.length_encode_mem_le (List.get_mem _ j))
      unfold n
      rw [PolyRaw.length_encode_prod i, PolyRaw.length_encode_prod i.2]
      omega
    have hj := short _ j.isLt
    have hv := short _ ((small j).trans hw.2.1)
    simp only [row, PolyRaw.length_encode_prod]
    omega

end Helpers

/-- **BOUNDED PARALLEL-BATCHING MAXIMUM LATENESS (`1|p-batch;b<n|L_max`) belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem boundedParallelBatchingMaxLateness_mem_NP :
    boundedParallelBatchingMaxLatenessDec ∈ Cslib.Complexity.NP
    := by
  classical
  have c := polyCanonical_nat
  have d := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ BoundedParallelBatchingMaxLatenessFeasible i)
    (polyCanonical_prod c (polyCanonical_prod (polyCanonical_list (polyCanonical_prod c c)) c))
    (polyDecodable_prod d (polyDecodable_prod (polyDecodable_list (polyDecodable_prod d d)) d))
    (polyCanonical_list (polyCanonical_prod c (polyCanonical_prod c c)))
    (polyDecodable_list (polyDecodable_prod d (polyDecodable_prod d d)))
    ?_ polyValid (fun _ _ h => sound (of_decide_eq_true h))
    (Polynomial.X * (Polynomial.C 10 * Polynomial.X + Polynomial.C 5)) ?_
  · intro x
    cases hx : bitDecode (α := Inst) x <;> simp [boundedParallelBatchingMaxLatenessDec, hx]
  · rintro i ⟨hw, hf⟩
    simpa using complete hw hf

end MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingMaxLateness
