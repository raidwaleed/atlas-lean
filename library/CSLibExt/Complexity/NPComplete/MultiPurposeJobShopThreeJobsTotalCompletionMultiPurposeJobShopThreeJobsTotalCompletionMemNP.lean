/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobsTotalCompletionDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# NP membership for the three-job multipurpose-machine job shop

This module proves `multiPurposeJobShopThreeJobsTotalCompletion_mem_NP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobsTotalCompletion

open MultiPurposeJobShopThreeJobs
  (MPMJobShopInstance Operation opLength IsMPMJobShopSchedule MPMWellFormed)
open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

-- One list per job, meant to hold the machine and the start time of each of its operations.
private abbrev Witness := List (List (ℕ × ℕ))

-- The entry of the witness for position `k` of job `j`, with `(0, 0)` where there is none.
private def row (w : Witness) (j k : ℕ) : ℕ × ℕ := (w.getD j []).getD k (0, 0)

-- All operations, each as its job, its position, its processing time and its eligible machines.
private def ops (i : MPMJobShopInstance) : List (ℕ × ℕ × ℕ × List ℕ) :=
  i.2.1.zipIdx.flatMap fun J => J.1.zipIdx.map fun o => (J.2, o.2, o.1)

-- The entry of `ops` for the operation `t`.
private def op {i : MPMJobShopInstance} (t : Operation i) : ℕ × ℕ × ℕ × List ℕ :=
  (t.1, t.2, (i.2.1.get t.1).get t.2)

-- The end of the operation `t` in the schedule that the witness gives.
private def finish (w : Witness) (t : ℕ × ℕ × ℕ × List ℕ) : ℕ := (row w t.1 t.2.1).2 + t.2.2.1

-- The Boolean form of `WellFormed`.
private def wellFormed (i : MPMJobShopInstance) : Bool :=
  decide (i.1 = 3) && i.2.1.all (fun job => !job.isEmpty) &&
    i.2.1.all (fun job => job.all fun o => !o.2.isEmpty) &&
    i.2.1.all (fun job => job.all fun o => o.2.all fun M => decide (1 ≤ M) && decide (M ≤ i.1)) &&
    decide (i.2.1.length = 3)

-- Two different operations of positive length on one machine do not overlap, and `t` ends by the
-- start of `u` when `u` is the next operation of the same job.
private def compatible (w : Witness) (t u : ℕ × ℕ × ℕ × List ℕ) : Bool :=
  ((decide (t.1 = u.1) && decide (t.2.1 = u.2.1)) ||
      !decide ((row w t.1 t.2.1).1 = (row w u.1 u.2.1).1) ||
      decide (t.2.2.1 = 0) || decide (u.2.2.1 = 0) ||
      decide (finish w t ≤ (row w u.1 u.2.1).2) || decide (finish w u ≤ (row w t.1 t.2.1).2)) &&
    (!decide (t.1 = u.1) || !decide (u.2.1 = t.2.1 + 1) ||
      decide (finish w t ≤ (row w u.1 u.2.1).2))

-- The sum of the ends of the last operations of the jobs.
private def total (i : MPMJobShopInstance) (w : Witness) : ℕ :=
  (i.2.1.zipIdx.map fun J =>
    finish w (J.2, J.1.length - 1, J.1.getD (J.1.length - 1) (0, []))).sum

-- The instance is well formed, every operation has an eligible machine, every two operations are
-- `compatible`, and the ends of the jobs add up to at most the bound.
private def check (z : MPMJobShopInstance × Witness) : Bool :=
  wellFormed z.1 && (ops z.1).all (fun t => decide ((row z.2 t.1 t.2.1).1 ∈ t.2.2.2) &&
    (ops z.1).all fun u => compatible z.2 t u) && decide (total z.1 z.2 ≤ z.1.2.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck : PolyRaw check := by
  unfold check wellFormed ops compatible total finish row
  fun_prop

private theorem mem_ops {i : MPMJobShopInstance} {t : ℕ × ℕ × ℕ × List ℕ} :
    t ∈ ops i ↔ ∃ u : Operation i, op u = t := by
  simp only [ops, op, List.mem_flatMap, List.mem_map, List.mem_zipIdx_iff_getElem?, Prod.exists,
    List.getElem?_eq_some_iff, Sigma.exists, Fin.exists_iff, List.get_eq_getElem]
  constructor
  · rintro ⟨job, j, ⟨hj, h⟩, p, μ, k, ⟨hk, he⟩, rfl⟩
    have h : i.2.1[j] = job := h
    subst h
    exact ⟨j, hj, k, hk, by rw [he]⟩
  · rintro ⟨j, hj, k, hk, rfl⟩
    exact ⟨_, j, ⟨hj, rfl⟩, _, _, k, ⟨hk, rfl⟩, rfl⟩

private theorem wellFormed_iff {i : MPMJobShopInstance} : wellFormed i = true ↔ WellFormed i := by
  simp only [wellFormed, WellFormed, MPMWellFormed, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, and_assoc, ne_eq]

private theorem total_eq (i : MPMJobShopInstance) (w : Witness) : total i w =
    ∑ j : Fin i.2.1.length, finish w (j, (i.2.1.get j).length - 1,
      (i.2.1.get j).getD ((i.2.1.get j).length - 1) (0, [])) := by
  rw [total, ← Fin.sum_univ_fun_getElem]
  exact Fintype.sum_equiv (finCongr (by simp)) _ _ fun j => by simp

-- At the last operation `k` of job `j`, the end that `total` adds up is the end of `k`.
private theorem finish_last {i : MPMJobShopInstance} (w : Witness) {j : Fin i.2.1.length}
    (k : Fin (i.2.1.get j).length) (hk : k.val + 1 = (i.2.1.get j).length) :
    finish w (j, (i.2.1.get j).length - 1,
      (i.2.1.get j).getD ((i.2.1.get j).length - 1) (0, [])) =
      (row w j k).2 + opLength i ⟨j, k⟩ := by
  rw [show (i.2.1.get j).length - 1 = k by omega, List.getD_eq_getElem _ _ k.2]
  rfl

-- The check accepts exactly when the instance is well formed and the machines and start times read
-- from the witness form a schedule whose job ends add up to at most the bound.
private theorem check_iff {i : MPMJobShopInstance} {w : Witness} : check (i, w) = true ↔
    WellFormed i ∧ IsMPMJobShopSchedule i (fun t => (row w t.1 t.2).1)
      (fun t => (row w t.1 t.2).2) ∧ total i w ≤ i.2.2 := by
  have hne (t u : Operation i) : t ≠ u ↔ ¬ (t.1.val = u.1.val ∧ t.2.val = u.2.val) := by
    obtain ⟨⟨j, hj⟩, k, hk⟩ := t
    obtain ⟨⟨j', hj'⟩, k', hk'⟩ := u
    refine not_congr ⟨fun h => by cases h; exact ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨h, h'⟩
    simp only at h h'
    subst h h'
    rfl
  simp only [check, compatible, Bool.and_eq_true, wellFormed_iff, List.all_eq_true, mem_ops,
    forall_exists_index, forall_apply_eq_imp_iff, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, IsMPMJobShopSchedule, and_assoc]
  refine and_congr_right fun _ => ?_
  rw [← and_assoc, ← and_assoc]
  refine and_congr_left fun _ => ?_
  constructor
  · intro h
    refine ⟨⟨fun t => (h t).1, fun t u hn hm ht hu => ?_⟩, fun j k k' hk =>
      (((h ⟨j, k⟩).2 ⟨j, k'⟩).2.resolve_left (not_or.mpr ⟨not_not.mpr rfl, not_not.mpr hk⟩))⟩
    rcases ((h t).2 u).1 with ((((he | he) | he) | he) | he) | he
    · exact absurd he ((hne t u).mp hn)
    · exact absurd hm he
    · exact absurd he ht.ne'
    · exact absurd he hu.ne'
    · exact Or.inl he
    · exact Or.inr he
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩ t
    refine ⟨h₁ t, fun u => ⟨?_, or_iff_not_imp_left.mpr fun hn => ?_⟩⟩
    · have h := h₂ t u
      rw [hne, Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero] at h
      simp only [op, finish, opLength] at h ⊢
      tauto
    · obtain ⟨j, k⟩ := t
      obtain ⟨j', k'⟩ := u
      obtain ⟨hj, hk⟩ := not_or.mp hn
      obtain rfl := Fin.ext (not_not.mp hj)
      exact h₃ _ _ _ (not_not.mp hk)

-- In a schedule, no operation of job `j` ends after the end `c` of its last operation.
private theorem finish_le {i : MPMJobShopInstance} {a s : Operation i → ℕ}
    (hs : IsMPMJobShopSchedule i a s) {j : Fin i.2.1.length} {c : ℕ}
    (hc : ∀ k : Fin (i.2.1.get j).length, k.val + 1 = (i.2.1.get j).length →
      c = s ⟨j, k⟩ + opLength i ⟨j, k⟩) (n : ℕ) :
    ∀ k : Fin (i.2.1.get j).length, k.val + 1 + n = (i.2.1.get j).length →
      s ⟨j, k⟩ + opLength i ⟨j, k⟩ ≤ c := by
  induction n with
  | zero => exact fun k hk => (hc k hk).ge
  | succ n ih =>
    exact fun k hk => (hs.2.2 j k ⟨k + 1, by omega⟩ rfl).trans
      ((Nat.le_add_right _ _).trans (ih _ (by simp only; omega)))

/-- **MULTIPURPOSE-MACHINE JOB SHOP `JMPM3|n=3|ΣC_i` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem multiPurposeJobShopThreeJobsTotalCompletion_mem_NP :
    multiPurposeJobShopThreeJobsTotalCompletionDec ∈ Cslib.Complexity.NP
    := by
  have hn := polyCanonical_nat
  have hd := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod hn (polyCanonical_prod (polyCanonical_list (polyCanonical_list
      (polyCanonical_prod hn (polyCanonical_list hn)))) hn))
    (polyDecodable_prod hd (polyDecodable_prod (polyDecodable_list (polyDecodable_list
      (polyDecodable_prod hd (polyDecodable_list hd)))) hd))
    (polyCanonical_list (polyCanonical_list (polyCanonical_prod hn hn)))
    (polyDecodable_list (polyDecodable_list (polyDecodable_prod hd hd)))
    (P := fun i => WellFormed i ∧ MultiPurposeJobShopThreeJobsTotalCompletionFeasible i)
    (fun x => ?_) polyCheck (fun i w h => ?_)
    (Polynomial.X * (2 * (Polynomial.X * (2 * Polynomial.X + 1)) + 1)) ?_
  · cases hx : bitDecode (α := MPMJobShopInstance) x <;>
      simp [multiPurposeJobShopThreeJobsTotalCompletionDec, hx]
  · obtain ⟨hw, hs, hK⟩ := check_iff.mp h
    exact ⟨hw, _, _, hs, _, fun _ k hk => finish_last w k hk, total_eq i w ▸ hK⟩
  · rintro i ⟨hw, a, s, hs, C, hC, hK⟩
    let w : Witness := List.ofFn fun j => List.ofFn fun k => (a ⟨j, k⟩, s ⟨j, k⟩)
    have hrow (t : Operation i) : row w t.1 t.2 = (a t, s t) := by simp [row, w]
    refine ⟨w, check_iff.mpr ⟨hw, by simpa only [hrow] using hs, (total_eq i w).trans_le
      ((Finset.sum_le_sum fun j _ => ?_).trans hK)⟩, ?_⟩
    · have hpos := List.length_pos_iff.mpr (hw.1.2.1 _ (List.get_mem _ j))
      let k : Fin (i.2.1.get j).length := ⟨(i.2.1.get j).length - 1, by omega⟩
      have hk : k.val + 1 = (i.2.1.get j).length := Nat.sub_add_cancel hpos
      rw [finish_last w k hk, hC j k hk, hrow ⟨j, k⟩]
    · have hi := PolyRaw.length_encode_prod i
      have hi' := PolyRaw.length_encode_prod i.2
      have hl := PolyRaw.length_le_encode_list i.2.1
      refine (PolyRaw.length_encode_list_le _
        ((bitEncode i).length * (2 * (bitEncode i).length + 1)) fun l hl' => ?_).trans ?_
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl'
        have hj := PolyRaw.length_le_encode_list (i.2.1.get j)
        have hj' := PolyRaw.length_encode_mem_le (List.get_mem i.2.1 j)
        refine (PolyRaw.length_encode_list_le _ (bitEncode i).length fun r hr => ?_).trans
          (Nat.mul_le_mul_right _ (by simp only [List.length_ofFn]; omega))
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hr
        have ha := PolyRaw.length_encode_nat_mono
          (hw.1.2.2.2 _ (List.get_mem _ j) _ (List.get_mem _ k) _ (hs.1 ⟨j, k⟩)).2
        have hs := PolyRaw.length_encode_nat_mono ((Nat.le_add_right _ _).trans
          ((finish_le hs (hC j) ((i.2.1.get j).length - k.val - 1) k (by omega)).trans
            ((Finset.single_le_sum (fun j _ => Nat.zero_le (C j)) (Finset.mem_univ j)).trans hK)))
        rw [PolyRaw.length_encode_prod]
        dsimp only
        omega
      · have hw : w.length ≤ (bitEncode i).length := by simp only [w, List.length_ofFn]; omega
        simpa using hw

end MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobsTotalCompletion
