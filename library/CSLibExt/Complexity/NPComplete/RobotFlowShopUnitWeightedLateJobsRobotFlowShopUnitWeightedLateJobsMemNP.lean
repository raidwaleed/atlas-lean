/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedLateJobsDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Count
import Mathlib.Order.Interval.Finset.Nat

/-!
# The single-robot unit flow shop with weighted late jobs belongs to NP

`robotFlowShopUnitWeightedLateJobs_mem_NP` uses a certificate that lists the jobs in order, each
with its data, its start times on both machines and the start time of its transport.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedLateJobs

open RobotFlowShopUnitWeightedTardiness
open BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev InstanceData := RobotFlowShopUnitWeightedTardinessInstance

-- A job `((t, d, w), s, r, s')`: its data, its start on `M₁`, the start of its transport and its
-- start on `M₂`.
private abbrev Row := (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ

-- Two rows start at different times on each machine and their transports do not overlap.
private def apart (a b : Row) : Bool :=
  !decide (a.2.1 = b.2.1) && !decide (a.2.2.2 = b.2.2.2) &&
    (decide (a.2.2.1 + a.1.1 ≤ b.2.2.1) || decide (b.2.2.1 + b.1.1 ≤ a.2.2.1))

-- The verifier on a decoded instance and a decoded list of rows.
private def check (z : InstanceData × List Row) : Bool :=
  decide (z.2.map (fun a => a.1) = z.1.1) &&
    (z.2.all fun a => decide (a.2.1 + 1 ≤ a.2.2.1) && decide (a.2.2.1 + a.1.1 ≤ a.2.2.2)) &&
    decide (z.2.Pairwise fun a b => apart a b = true) &&
    decide ((z.2.map fun a => if a.1.2.1 < a.2.2.2 + 1 then a.1.2.2 else 0).sum ≤ z.1.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listPairwise PolyRaw.listSum

private theorem polyCheck : PolyRaw check := by
  unfold check apart
  fun_prop

-- The certificate that lists the jobs of `i` with the start times `σ` and `ρ`.
private def rows (i : InstanceData) (σ : Fin 2 → Job i → ℕ) (ρ : Job i → ℕ) : List Row :=
  List.ofFn fun j => (i.1.get j, σ 0 j, ρ j, σ 1 j)

-- The check accepts the certificate built from `σ` and `ρ` exactly when they form a schedule of `i`
-- whose late jobs have total weight at most the bound of `i`.
private theorem check_rows {i : InstanceData} {σ : Fin 2 → Job i → ℕ} {ρ : Job i → ℕ} :
    check (i, rows i σ ρ) = true ↔ IsUnitRobotFlowShopSchedule (transportTime i) σ ρ ∧
      ∑ j ∈ Finset.univ.filter (fun j => dueDate i j < σ 1 j + 1), weight i j ≤ i.2 := by
  simp only [check, rows, apart, List.map_ofFn, Function.comp_def, List.ofFn_get, decide_true,
    Bool.true_and, Bool.and_eq_true, List.all_eq_true, List.forall_mem_ofFn_iff, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, List.pairwise_ofFn,
    List.sum_ofFn, Finset.sum_filter]
  refine and_congr ⟨fun ⟨hl, hp⟩ => ?_, fun ⟨⟨hm, _⟩, hl, hr⟩ => ⟨hl, fun j k h =>
    ⟨⟨(hm 0).1.ne h.ne, (hm 1).1.ne h.ne⟩, hr j k h.ne⟩⟩⟩ Iff.rfl
  have hs (j k : Job i) (h : j ≠ k) : (σ 0 j ≠ σ 0 k ∧ σ 1 j ≠ σ 1 k) ∧
      (ρ j + transportTime i j ≤ ρ k ∨ ρ k + transportTime i k ≤ ρ j) := by
    rcases h.lt_or_gt with h | h
    · exact hp h
    · exact ⟨(hp h).1.imp Ne.symm Ne.symm, (hp h).2.symm⟩
  refine ⟨⟨fun m => ⟨fun j k => not_imp_not.1 fun h => ?_, fun _ _ => id⟩, fun j => ?_⟩, hl,
    fun j k h => (hs j k h).2⟩
  · fin_cases m
    exacts [(hs j k h).1.1, (hs j k h).1.2]
  · have := hl j
    change _ + 1 + (i.1.get j).1 ≤ _
    omega

-- An instance with an accepted certificate is feasible.
private theorem sound {i : InstanceData} {c : List Row} (h : check (i, c) = true) :
    RobotFlowShopUnitWeightedLateJobsFeasible i := by
  have hc : c.map (fun a => a.1) = i.1 := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1
  have hl : c.length = i.1.length := by rw [← hc, List.length_map]
  let a (j : Job i) : Row := c[j.1]'(j.2.trans_eq hl.symm)
  refine ⟨fun m j => if m = 0 then (a j).2.1 else (a j).2.2.2, fun j => (a j).2.2.1,
    check_rows.1 ?_⟩
  convert h
  refine List.ext_getElem (by simp [rows, hl]) fun j _ _ => ?_
  simp [rows, a, ← hc]

-- A feasible instance has start times whose certificate is accepted and whose starts on `M₂` are at
-- most the sum of `t + 2` over the jobs: replace each time by the number of busy times before it,
-- where a time is busy when an operation starts at it or a transport runs at it.
private theorem complete {i : InstanceData} (h : RobotFlowShopUnitWeightedLateJobsFeasible i) :
    ∃ σ ρ, check (i, rows i σ ρ) = true ∧
      ∀ j, σ 1 j ≤ (i.1.map fun a => a.1 + 2).sum := by
  obtain ⟨σ, ρ, ⟨⟨hm, _⟩, hl, hr⟩, hK⟩ := h
  let O : Finset ℕ := Finset.univ.biUnion fun j =>
    insert (σ 0 j) (insert (σ 1 j) (Finset.Ico (ρ j) (ρ j + transportTime i j)))
  have hO {j : Job i} {k : ℕ} (h : k = σ 0 j ∨ k = σ 1 j ∨ ρ j ≤ k ∧ k < ρ j + transportTime i j) :
      k ∈ O := Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, by simpa using h⟩
  have hσ (m : Fin 2) (j : Job i) : σ m j ∈ O := hO (j := j) (by fin_cases m <;> simp)
  -- the number of busy times before `s`; busy intervals keep their lengths and their order
  let f (s : ℕ) : ℕ := Nat.count (· ∈ O) s
  have hf {s d u : ℕ} (hs : ∀ k < d, s + k ∈ O) (h : s + d ≤ u) : f s + d ≤ f u := by
    refine le_of_eq_of_le ?_ (Nat.count_monotone (· ∈ O) h)
    rw [Nat.count_add, Nat.count_of_forall hs]
  have hρ {j : Job i} {u : ℕ} (h : ρ j + transportTime i j ≤ u) :
      f (ρ j) + transportTime i j ≤ f u := hf (fun k hk => hO (j := j) (.inr (.inr (by omega)))) h
  have h1 (m : Fin 2) (j : Job i) {u : ℕ} (h : σ m j + 1 ≤ u) : f (σ m j) + 1 ≤ f u :=
    hf (fun k hk => by simpa [Nat.lt_one_iff.1 hk] using hσ m j) h
  have hl' (j : Job i) := And.intro (h1 0 j (hl j).1) (hρ (hl j).2)
  refine ⟨fun m j => f (σ m j), fun j => f (ρ j), check_rows.2 ⟨⟨⟨fun m => ⟨fun j k h =>
    (hm m).1 (Nat.count_injective (hσ m j) (hσ m k) h), fun _ _ => id⟩, fun j => ?_⟩, hl',
    fun j k h => (hr j k h).imp hρ hρ⟩, (Finset.sum_le_sum_of_subset fun j => ?_).trans hK⟩,
    fun j => ?_⟩
  · have := hl' j
    dsimp only
    omega
  · have : f (σ 1 j) ≤ σ 1 j := Nat.count_le _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · refine ((Nat.count_eq_card_filter_range (· ∈ O) _).trans_le (Finset.card_le_card
      fun k hk => (Finset.mem_filter.1 hk).2)).trans (Finset.card_biUnion_le.trans ?_)
    rw [← Fin.sum_univ_fun_getElem]
    refine Finset.sum_le_sum fun j _ => ?_
    grw [Finset.card_insert_le, Finset.card_insert_le, Nat.card_Ico]
    simp [transportTime]

/-- **F2;R1|p_ij=1;t_i|Σw_iU_i belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem robotFlowShopUnitWeightedLateJobs_mem_NP :
    robotFlowShopUnitWeightedLateJobsDec ∈ Cslib.Complexity.NP
    := by
  classical
  obtain ⟨q, hq⟩ := PolyRaw.length_bound
    (f := fun i : InstanceData => (i.1.map fun a => a.1 + 2).sum) (by fun_prop)
  have hn := polyCanonical_nat
  have hd := polyDecodable_nat
  have hj := polyCanonical_prod hn (polyCanonical_prod hn hn)
  have hj' := polyDecodable_prod hd (polyDecodable_prod hd hd)
  refine mem_NP_of_polyRaw (polyCanonical_prod (polyCanonical_list hj) hn)
    (polyDecodable_prod (polyDecodable_list hj') hd) (polyCanonical_list (polyCanonical_prod hj hj))
    (polyDecodable_list (polyDecodable_prod hj' hj'))
    (P := RobotFlowShopUnitWeightedLateJobsFeasible) (fun x => ?_) polyCheck (fun i c => sound)
    (Polynomial.X * (2 * (2 * Polynomial.X + 5 * q + 3) + 1)) fun i hi => ?_
  · cases h : bitDecode (α := InstanceData) x <;>
      simp [robotFlowShopUnitWeightedLateJobsDec, h, WellFormed]
  · obtain ⟨σ, ρ, hc, hb⟩ := complete hi
    have hl := (check_rows.1 hc).1.2.1
    have hq' {k : ℕ} {j : Job i} (h : k ≤ σ 1 j) : (bitEncode k).length ≤ _ :=
      (PolyRaw.length_encode_nat_mono (h.trans (hb j))).trans (hq i)
    refine ⟨_, hc, (PolyRaw.length_encode_list_le (rows i σ ρ)
      (2 * (bitEncode i).length + 5 * q.eval (bitEncode i).length + 3) ?_).trans ?_⟩
    · refine List.forall_mem_ofFn_iff.2 fun j => ?_
      have hj := (PolyRaw.length_encode_mem_le (i.1.get_mem j)).trans
        (PolyRaw.length_encode_fst_le i)
      have h₀ := hq' (k := σ 0 j) (j := j) (by have := hl j; omega)
      have h₁ := hq' (k := ρ j) (j := j) (by have := hl j; omega)
      have h₂ := hq' (j := j) le_rfl
      generalize q.eval (bitEncode i).length = Q at h₀ h₁ h₂ ⊢
      simp only [PolyRaw.length_encode_prod] at hj ⊢
      omega
    · have hn := (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
      simpa [rows] using hn

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedLateJobs
