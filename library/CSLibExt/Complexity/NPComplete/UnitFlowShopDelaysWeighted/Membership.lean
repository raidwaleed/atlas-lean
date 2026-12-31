/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitFlowShopDelaysWeightedDefs
public import CSLibExt.Computability.Complexity.Defs

import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# `F2|p_ij=1;t_j|Σw_jC_j` belongs to NP

The certificate lists the two start times of each job in input order. The verifier checks that
there is one pair per job and that neither machine has repeated start times. Since each job
occupies each machine for one time unit and starts at an integer time, distinct starts rule out
overlaps. The verifier pairs the jobs with their start times to check the transportation delays
and compare the sum of weighted completion times with the given bound.

Every feasible schedule `(s₁, s₂)` can be compressed without raising any completion time:
replacing `s₁` by its rank order compresses `s₁` into `{0, ..., n - 1}`, and greedily
left-shifting `s₂` in its own increasing order keeps every job's start time on `M₂` at most
`2 n + max_j t_j` while preserving non-overlap and the transportation delays. Thus a yes-instance
has an accepted certificate of encoded length at most `N (6 N + 7)`, where `N` is the length of
the canonical instance encoding.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitFlowShopDelaysWeighted

open MetaMathlibExt MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Schedule compression -/

private def rankOf {n : ℕ} (s : Fin n → ℕ) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun k : Fin n => s k < s j).card

private theorem rankOf_lt {n : ℕ} (s : Fin n → ℕ) (j : Fin n) : rankOf s j < n := by
  have hss : Finset.univ.filter (fun k : Fin n => s k < s j) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, fun he => ?_⟩
    have hj : j ∈ Finset.univ.filter (fun k : Fin n => s k < s j) := by
      rw [he]; exact Finset.mem_univ j
    simp at hj
  unfold rankOf
  simpa using Finset.card_lt_card hss

private theorem rankOf_le {n : ℕ} {s : Fin n → ℕ} (hinj : Function.Injective s) (j : Fin n) :
    rankOf s j ≤ s j := by
  have hcard : (Finset.univ.filter fun k : Fin n => s k < s j).card ≤ (Finset.range (s j)).card :=
    Finset.card_le_card_of_injOn s
      (fun k hk => by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
                      exact Finset.mem_coe.mpr (Finset.mem_range.mpr hk))
      (fun k₁ _ k₂ _ he => hinj he)
  simpa [rankOf] using hcard

private theorem rankOf_strictMono {n : ℕ} {s : Fin n → ℕ} {j k : Fin n} (h : s j < s k) :
    rankOf s j < rankOf s k := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨j, by simp [h], by simp⟩
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    omega

private theorem inj_of_sep {n : ℕ} {s : Fin n → ℕ}
    (h : ∀ j k, j ≠ k → s j + 1 ≤ s k ∨ s k + 1 ≤ s j) : Function.Injective s := by
  intro j k he
  by_contra hne
  have := h j k hne
  omega

private def shiftTime {n : ℕ} (r : Fin n → ℕ) : (m : ℕ) → m < n → ℕ
  | 0, hm => r ⟨0, hm⟩
  | m + 1, hm => max (r ⟨m + 1, hm⟩) (shiftTime r m (by omega) + 1)

private theorem shiftTime_ge {n : ℕ} (r : Fin n → ℕ) : ∀ (m : ℕ) (hm : m < n),
    r ⟨m, hm⟩ ≤ shiftTime r m hm
  | 0, _ => le_rfl
  | _ + 1, _ => le_max_left _ _

private theorem shiftTime_strictMono {n : ℕ} (r : Fin n → ℕ) :
    ∀ (m₁ m₂ : ℕ) (h₁ : m₁ < n) (h₂ : m₂ < n), m₁ < m₂ →
      shiftTime r m₁ h₁ + 1 ≤ shiftTime r m₂ h₂
  | _, 0, _, _, hlt => by omega
  | m₁, m₂ + 1, h₁, h₂, hlt => by
    by_cases he : m₁ = m₂
    · subst he
      exact le_max_right _ _
    · have ih := shiftTime_strictMono r m₁ m₂ h₁ (by omega) (by omega)
      have hstep : shiftTime r m₂ (by omega) + 1 ≤ shiftTime r (m₂ + 1) h₂ := le_max_right _ _
      omega

private theorem shiftTime_le_of_mono {n : ℕ} (r g : Fin n → ℕ) (hrg : ∀ m, r m ≤ g m)
    (hg : ∀ (m : ℕ) (hm : m + 1 < n), g ⟨m, by omega⟩ + 1 ≤ g ⟨m + 1, hm⟩) :
    ∀ (m : ℕ) (hm : m < n), shiftTime r m hm ≤ g ⟨m, hm⟩
  | 0, hm => hrg ⟨0, hm⟩
  | m + 1, hm => max_le (hrg ⟨m + 1, hm⟩)
      ((Nat.add_le_add_right (shiftTime_le_of_mono r g hrg hg m (by omega)) 1).trans (hg m hm))

private theorem shiftTime_le_bound {n : ℕ} (r : Fin n → ℕ) (B : ℕ) (hB : ∀ m, r m ≤ B) :
    ∀ (m : ℕ) (hm : m < n), shiftTime r m hm ≤ B + m
  | 0, hm => by simpa [shiftTime] using hB ⟨0, hm⟩
  | m + 1, hm => max_le ((hB ⟨m + 1, hm⟩).trans (by omega))
      (by have := shiftTime_le_bound r B hB m (by omega); omega)

private theorem compress_schedule (i : UnitFlowShopDelaysWeightedInstance)
    (hf : UnitFlowShopDelaysWeightedFeasible i) :
    ∃ s₁ s₂ : Fin i.1.length → ℕ,
      (∀ j k, j ≠ k → s₁ j + 1 ≤ s₁ k ∨ s₁ k + 1 ≤ s₁ j) ∧
      (∀ j k, j ≠ k → s₂ j + 1 ≤ s₂ k ∨ s₂ k + 1 ≤ s₂ j) ∧
      (∀ j, s₁ j + 1 + (i.1.get j).1 ≤ s₂ j) ∧
      (∑ j, (i.1.get j).2 * (s₂ j + 1) ≤ i.2) ∧
      (∀ j, s₁ j < i.1.length) ∧
      (∀ j, s₂ j ≤ 2 * i.1.length + Finset.univ.sup fun k : Fin i.1.length => (i.1.get k).1) := by
  obtain ⟨s₁, s₂, h₁, h₂, hd, hK⟩ := hf
  let n := i.1.length
  let T := Finset.univ.sup fun k : Fin n => (i.1.get k).1
  have hinj₁ : Function.Injective s₁ := inj_of_sep h₁
  have hinj₂ : Function.Injective s₂ := inj_of_sep h₂
  let s₁' : Fin n → ℕ := rankOf s₁
  have hs₁'_lt : ∀ j, s₁' j < n := rankOf_lt s₁
  have hs₁'_le : ∀ j, s₁' j ≤ s₁ j := rankOf_le hinj₁
  have hs₁'_sep : ∀ j k, j ≠ k → s₁' j + 1 ≤ s₁' k ∨ s₁' k + 1 ≤ s₁' j := by
    intro j k hjk
    dsimp only [s₁']
    rcases h₁ j k hjk with h | h
    · left; have := rankOf_strictMono (s := s₁) (by omega : s₁ j < s₁ k); omega
    · right; have := rankOf_strictMono (s := s₁) (by omega : s₁ k < s₁ j); omega
  let f₂ : Fin n → Fin n := fun j => ⟨rankOf s₂ j, rankOf_lt s₂ j⟩
  have hf₂_inj : Function.Injective f₂ := by
    intro j k he
    by_contra hne
    have hval : rankOf s₂ j = rankOf s₂ k := congrArg Fin.val he
    rcases h₂ j k hne with h | h
    · have := rankOf_strictMono (s := s₂) (by omega : s₂ j < s₂ k); omega
    · have := rankOf_strictMono (s := s₂) (by omega : s₂ k < s₂ j); omega
  let e₂ : Fin n ≃ Fin n := Equiv.ofBijective f₂ (Finite.injective_iff_bijective.mp hf₂_inj)
  let σ : Fin n ≃ Fin n := e₂.symm
  have hσ_mono : ∀ (m : ℕ) (hm : m + 1 < n), s₂ (σ ⟨m, by omega⟩) + 1 ≤ s₂ (σ ⟨m + 1, hm⟩) := by
    intro m hm
    by_contra hlt
    have hne : σ ⟨m, by omega⟩ ≠ σ ⟨m + 1, hm⟩ := fun he => by
      have := σ.injective he
      simp [Fin.ext_iff] at this
    have hgt : s₂ (σ ⟨m + 1, hm⟩) < s₂ (σ ⟨m, by omega⟩) := by
      rcases h₂ _ _ hne with h | h <;> omega
    have hr := rankOf_strictMono hgt
    have he₁ : rankOf s₂ (σ ⟨m, by omega⟩) = m :=
      congrArg Fin.val (e₂.apply_symm_apply ⟨m, by omega⟩)
    have he₂ : rankOf s₂ (σ ⟨m + 1, hm⟩) = m + 1 :=
      congrArg Fin.val (e₂.apply_symm_apply ⟨m + 1, hm⟩)
    omega
  let r : Fin n → ℕ := fun m => s₁' (σ m) + 1 + (i.1.get (σ m)).1
  let s₂' : Fin n → ℕ := fun j => shiftTime r (σ.symm j).1 (σ.symm j).isLt
  have hs₂'_le : ∀ j, s₂' j ≤ s₂ j := by
    intro j
    have h := shiftTime_le_of_mono r (fun m => s₂ (σ m))
      (fun m => by
        have h1 := hs₁'_le (σ m)
        have h2 := hd (σ m)
        dsimp only [r]
        omega)
      hσ_mono (σ.symm j).1 (σ.symm j).isLt
    simpa [s₂'] using h
  refine ⟨s₁', s₂', hs₁'_sep, ?_, ?_, ?_, hs₁'_lt, ?_⟩
  · intro j k hjk
    have hne : (σ.symm j).1 ≠ (σ.symm k).1 := fun h => hjk (σ.symm.injective (Fin.ext h))
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · left; exact shiftTime_strictMono r _ _ _ _ hlt
    · right; exact shiftTime_strictMono r _ _ _ _ hgt
  · intro j
    have h := shiftTime_ge r (σ.symm j).1 (σ.symm j).isLt
    simpa [s₂', r] using h
  · exact (Finset.sum_le_sum fun j _ =>
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (hs₂'_le j) 1)).trans hK
  · intro j
    have hB : ∀ m : Fin n, r m ≤ n + T := by
      intro m
      have h1 := hs₁'_lt (σ m)
      have h2 : (i.1.get (σ m)).1 ≤ T :=
        Finset.le_sup (f := fun k : Fin n => (i.1.get k).1) (Finset.mem_univ (σ m))
      dsimp only [r]
      omega
    have h := shiftTime_le_bound r (n + T) hB (σ.symm j).1 (σ.symm j).isLt
    have hj := (σ.symm j).isLt
    change s₂' j ≤ 2 * n + T
    dsimp only [s₂']
    omega

/-! ### Verification on decoded schedules -/

private def check (z : UnitFlowShopDelaysWeightedInstance × List (ℕ × ℕ)) : Bool :=
  let rows := z.1.1.zip z.2
  decide (z.2.length = z.1.1.length) &&
    decide (z.2.map Prod.fst).Nodup && decide (z.2.map Prod.snd).Nodup &&
    rows.all (fun r => decide (r.2.1 + 1 + r.1.1 ≤ r.2.2)) &&
    decide ((rows.map fun r => r.1.2 * (r.2.2 + 1)).sum ≤ z.1.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.zip PolyRaw.listSum

private theorem polyCheck : PolyRaw check := by
  unfold check
  simp only [← List.dedup_eq_self]
  fun_prop

private theorem check_ofFn (i : UnitFlowShopDelaysWeightedInstance)
    (s : Fin i.1.length → ℕ × ℕ) :
    check (i, List.ofFn s) = true ↔
      Function.Injective (fun j => (s j).1) ∧ Function.Injective (fun j => (s j).2) ∧
      (∀ j, (s j).1 + 1 + (i.1.get j).1 ≤ (s j).2) ∧
      ∑ j, (i.1.get j).2 * ((s j).2 + 1) ≤ i.2 := by
  have hzip : i.1.zip (List.ofFn s) = List.ofFn fun j => (i.1.get j, s j) := by
    apply List.ext_getElem <;> simp [List.get_eq_getElem]
  simp [check, hzip, List.map_ofFn, List.nodup_ofFn, Function.comp_def, List.all_eq_true,
    List.mem_ofFn, List.sum_ofFn, and_assoc]

private theorem check_sound (i : UnitFlowShopDelaysWeightedInstance) :
    ∀ s, check (i, s) = true → UnitFlowShopDelaysWeightedFeasible i := by
  rw [List.forall_iff_forall_tuple]
  intro n s h
  have hn : n = i.1.length := by
    simp only [check, Bool.and_eq_true, and_assoc, decide_eq_true_eq, List.length_ofFn] at h
    exact h.1
  subst n
  obtain ⟨h₁, h₂, hd, hK⟩ := (check_ofFn i s).mp h
  exact ⟨fun j => (s j).1, fun j => (s j).2, fun _ _ h => Nat.lt_or_gt_of_ne (h₁.ne h),
    fun _ _ h => Nat.lt_or_gt_of_ne (h₂.ne h), hd, hK⟩

private theorem check_complete (i : UnitFlowShopDelaysWeightedInstance)
    (hf : UnitFlowShopDelaysWeightedFeasible i) :
    ∃ s, check (i, s) = true ∧
      (bitEncode s).length ≤ (bitEncode i).length * (6 * (bitEncode i).length + 7) := by
  obtain ⟨s₁, s₂, h₁, h₂, hd, hK, hs₁, hs₂⟩ := compress_schedule i hf
  let s := fun j => (s₁ j, s₂ j)
  refine ⟨List.ofFn s, (check_ofFn i s).mpr ⟨inj_of_sep h₁, inj_of_sep h₂, hd, hK⟩, ?_⟩
  let N := (bitEncode i).length
  have hn : i.1.length ≤ N :=
    (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
  have hT : (Finset.univ.sup fun j : Fin i.1.length => (i.1.get j).1) < 2 ^ N := by
    refine (Finset.sup_lt_iff (Nat.two_pow_pos N)).mpr fun j _ => ?_
    rw [← Nat.size_le, ← BinaryNatEncoding.length_bitEncode]
    exact (PolyRaw.length_encode_fst_le _).trans
      ((PolyRaw.length_encode_mem_le (List.get_mem i.1 j)).trans (PolyRaw.length_encode_fst_le i))
  refine (PolyRaw.length_encode_list_le _ (3 * N + 3) ?_).trans
    (Nat.mul_le_mul (by simpa using hn : (List.ofFn s).length ≤ N) (by omega))
  intro p hp
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
  have hn' := hn.trans_lt (Nat.lt_two_pow_self (n := N))
  have h₁' : (s₁ j).size ≤ N := Nat.size_le.mpr ((hs₁ j).trans hn')
  have h₂' : (s₂ j).size ≤ N + 2 := by
    rw [Nat.size_le, pow_succ, pow_succ]
    have := hs₂ j
    omega
  simp only [s, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
  omega

/-! ### Membership in NP -/

/-- **F2|p_ij=1;t_j|Σw_jC_j belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem unitFlowShopDelaysWeighted_mem_NP :
    unitFlowShopDelaysWeightedDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (polyCanonical_prod hc polyCanonical_nat)
    (polyDecodable_prod hd polyDecodable_nat) hc hd (P := UnitFlowShopDelaysWeightedFeasible)
    ?_ polyCheck check_sound (Polynomial.X * (Polynomial.C 6 * Polynomial.X + Polynomial.C 7)) ?_
  · intro x
    unfold unitFlowShopDelaysWeightedDec
    cases bitDecode (α := UnitFlowShopDelaysWeightedInstance) x with
    | none => simp
    | some i =>
      simp only [decide_eq_true_eq]
      simp [WellFormed]
  · intro i hi
    simpa using check_complete i hi

end MetaMathlibExt.Complexity.NPComplete.UnitFlowShopDelaysWeighted
