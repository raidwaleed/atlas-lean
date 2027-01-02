/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TardyTasksWithReleaseTimesDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.GetD

/-!
# Sequencing to minimize tardy tasks with release times belongs to NP

The verifier checks well-formedness and allows at most K exceptions. It checks release times,
deadlines and non-overlap for the remaining tasks, computing finish times from their starts and
lengths. After these checks pass, the exceptions can run after all deadlines and releases.

For a well-formed feasible instance, `complete` records the tardy task indices and caps each
start time at its deadline. The resulting witness takes at most $3n(2n+1)+1$ bits, where $n$ is
the length of the canonical instance encoding.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TardyTasksWithReleaseTimes

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod size_le_self)

private abbrev Inst := TardyTasksWithReleaseTimesInstance
private abbrev Cert := List ℕ × List ℕ

private def Good (i : Inst) (c : Cert) : Prop :=
  let job j := i.1.getD j (0, 0, 0)
  let start j := c.2.getD j 0
  let finish j := start j + (job j).1
  WellFormed i ∧ c.1.length ≤ i.2 ∧
    ∀ j ∈ List.range i.1.length, j ∉ c.1 →
      (job j).2.1 ≤ start j ∧ finish j ≤ (job j).2.2 ∧
      ∀ k ∈ List.range i.1.length, k ∉ c.1 → j ≠ k →
        finish j ≤ start k ∨ finish k ≤ start j

private instance instDecidableGood (i : Inst) (c : Cert) : Decidable (Good i c) := by
  unfold Good WellFormed
  infer_instance

attribute [local fun_prop] PolyRaw.le

private theorem checkGood : PolyRaw (fun z : Inst × Cert => decide (Good z.1 z.2)) := by
  simp only [Good, WellFormed, List.decide_forall_mem, Bool.decide_and, Bool.decide_or,
    decide_implies, dite_eq_ite, ne_eq, ite_not]
  fun_prop

private theorem sound {i : Inst} {c : Cert} (h : Good i c) :
    WellFormed i ∧ TardyTasksWithReleaseTimesFeasible i := by
  obtain ⟨late, s⟩ := c
  simp only [Good, List.mem_range] at h
  obtain ⟨hw, hl, row⟩ := h
  have pos (j : Task i) : 0 < taskLength i j := (hw.1 _ (List.get_mem i.1 j)).1
  -- Reserve a slot of width B for each exception, after all deadlines and releases.
  let B := Finset.univ.sup fun j : Task i => deadline i j + releaseTime i j + taskLength i j
  have big (j : Task i) : deadline i j + releaseTime i j + taskLength i j ≤ B :=
    Finset.le_sup (f := fun j => deadline i j + releaseTime i j + taskLength i j)
      (Finset.mem_univ j)
  let σ (j : Task i) := if j.val ∈ late then B + j.val * B else s.getD j.val 0
  have early (j : Task i) (hj : j.val ∉ late) :
      releaseTime i j ≤ σ j ∧ σ j + taskLength i j ≤ deadline i j := by
    have r := row j.val j.isLt hj
    rw [List.getD_eq_get i.1 _ j] at r
    rw [show σ j = s.getD j.val 0 from ite_eq_right hj]
    exact ⟨r.1, r.2.1⟩
  have before (j k : Task i) (hj : j.val ∉ late) (hk : k.val ∈ late) :
      σ j + taskLength i j ≤ σ k := by
    rw [show σ k = B + k.val * B from ite_eq_left hk]
    have := (early j hj).2
    have := big j
    omega
  have slots (j k : Task i) (hj : j.val ∈ late) (hk : k.val ∈ late) (hlt : j.val < k.val) :
      σ j + taskLength i j ≤ σ k := by
    simp only [σ, ite_eq_left hj, ite_eq_left hk]
    have hm := Nat.mul_le_mul_right B (show j.val + 1 ≤ k.val from hlt)
    rw [Nat.add_mul, one_mul] at hm
    have := big j
    omega
  have sep (j k : Task i) (hne : j ≠ k) :
      σ j + taskLength i j ≤ σ k ∨ σ k + taskLength i k ≤ σ j := by
    have hval : j.val ≠ k.val := fun he => hne (Fin.ext he)
    by_cases hj : j.val ∈ late <;> by_cases hk : k.val ∈ late
    · rcases lt_or_gt_of_ne hval with hlt | hlt
      · exact .inl (slots j k hj hk hlt)
      · exact .inr (slots k j hk hj hlt)
    · exact .inr (before k j hk hj)
    · exact .inl (before j k hj hk)
    · have r := (row j.val j.isLt hj).2.2 k.val k.isLt hk hval
      rw [List.getD_eq_get i.1 _ j, List.getD_eq_get i.1 _ k] at r
      simp only [σ, ite_eq_right hj, ite_eq_right hk]
      exact r
  refine ⟨hw, σ, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j k he
    by_contra hn
    have := sep j k hn
    have := pos j
    have := pos k
    omega
  · intro j k hlt
    have hn : k ≠ j := fun he => (ne_of_lt hlt) (congrArg σ he)
    rcases sep k j hn with hkj | hjk
    · exact hkj
    · omega
  · intro j
    by_cases hj : j.val ∈ late
    · rw [show σ j = B + j.val * B from ite_eq_left hj]
      have := big j
      omega
    exact (early j hj).1
  · refine le_trans ?_ ((List.toFinset_card_le ..).trans hl)
    apply Finset.card_le_card_of_injOn Fin.val
    · intro j hj
      apply List.mem_toFinset.mpr
      by_contra hn
      exact (Nat.not_lt_of_ge (early j hn).2) (Finset.mem_filter.mp hj).2
    · exact fun _ _ _ _ he => Fin.ext he

private theorem complete {i : Inst} (hw : WellFormed i)
    (hf : TardyTasksWithReleaseTimesFeasible i) :
    ∃ c, Good i c ∧ (bitEncode c).length ≤
      3 * ((bitEncode i).length * (2 * (bitEncode i).length + 1)) + 1 := by
  obtain ⟨σ, hs, hr, ht⟩ := hf
  let bad := Finset.univ.filter fun j => deadline i j < σ j + taskLength i j
  let late := bad.toList.map Fin.val
  have mem (j : Task i) : j.val ∈ late ↔ deadline i j < σ j + taskLength i j := by
    simp [late, bad, Fin.val_inj]
  have hl : late.length ≤ i.2 := by simpa [late, bad] using ht
  let s (j : Task i) := min (σ j) (deadline i j)
  have ontime (j : Task i) (hj : j.val ∉ late) :
      (List.ofFn s).getD j.val 0 = σ j ∧ σ j + taskLength i j ≤ deadline i j := by
    have hd := Nat.le_of_not_gt (mt (mem j).mpr hj)
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    exact ⟨min_eq_left ((Nat.le_add_right _ _).trans hd), hd⟩
  refine ⟨(late, List.ofFn s), ?_, ?_⟩
  · simp only [Good, List.mem_range]
    refine ⟨hw, hl, ?_⟩
    intro n hn hgood
    let j : Task i := ⟨n, hn⟩
    obtain ⟨sj, dj⟩ := ontime j hgood
    rw [List.getD_eq_get i.1 _ j, sj]
    refine ⟨hr j, dj, ?_⟩
    intro m hm hother hne
    let k : Task i := ⟨m, hm⟩
    rw [List.getD_eq_get i.1 _ k, (ontime k hother).1]
    have hdiff : σ j ≠ σ k := fun he => hne (congrArg Fin.val (hs.1 he))
    rcases lt_or_gt_of_ne hdiff with hlt | hlt
    · exact .inl (hs.2 k j hlt)
    · exact .inr (hs.2 j k hlt)
  · have hn := (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
    have bound (l : List ℕ) (h : l.length ≤ i.1.length)
        (hb : ∀ a ∈ l, (bitEncode a).length ≤ (bitEncode i).length) :=
      (PolyRaw.length_encode_list_le _ _ hb).trans (Nat.mul_le_mul_right _ (h.trans hn))
    have h₁ := bound late (hl.trans hw.2.2) (by
      intro a ha
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
      rw [BinaryNatEncoding.length_bitEncode]
      exact (size_le_self j.val).trans (j.isLt.le.trans hn))
    have h₂ := bound (List.ofFn s) (by simp) (by
      intro a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      refine (PolyRaw.length_encode_nat_mono (min_le_right _ (deadline i j))).trans ?_
      refine (PolyRaw.length_encode_snd_le (i.1.get j).2).trans ?_
      refine (PolyRaw.length_encode_snd_le (i.1.get j)).trans ?_
      exact (PolyRaw.length_encode_mem_le (List.get_mem i.1 j)).trans
        (PolyRaw.length_encode_fst_le i))
    simp only [length_bitEncode_prod (late, List.ofFn s)]
    omega

/-- **SEQUENCING TO MINIMIZE TARDY TASKS WITH RELEASE TIMES belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem tardyTasksWithReleaseTimes_mem_NP :
    tardyTasksWithReleaseTimesDec ∈ Cslib.Complexity.NP
    := by
  have n := polyCanonical_nat
  have d := polyDecodable_nat
  have ci : PolyCanonical Inst :=
    polyCanonical_prod (polyCanonical_list (polyCanonical_prod n (polyCanonical_prod n n))) n
  have di : PolyDecodable Inst :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod d (polyDecodable_prod d d))) d
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ TardyTasksWithReleaseTimesFeasible i)
    ci di (polyCanonical_prod (polyCanonical_list n) (polyCanonical_list n))
    (polyDecodable_prod (polyDecodable_list d) (polyDecodable_list d))
    (fun x => ?_) checkGood (fun _ _ h => sound (of_decide_eq_true h))
    (Polynomial.C 3 * (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) + 1) (fun i hg => ?_)
  · cases hd : bitDecode (α := Inst) x <;> simp [tardyTasksWithReleaseTimesDec, hd]
  · obtain ⟨c, hc, hl⟩ := complete hg.1 hg.2
    exact ⟨c, decide_eq_true hc, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.TardyTasksWithReleaseTimes
