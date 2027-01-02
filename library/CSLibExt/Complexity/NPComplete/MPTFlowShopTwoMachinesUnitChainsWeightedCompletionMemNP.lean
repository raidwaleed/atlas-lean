/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Count

/-!
# NP membership for the two-machine unit MPT flow shop with weighted completion times

A certificate has one row per job: the start times of its operations, stage by stage, and then a
bound on its completion time. The check makes these bounds increase strictly along every arc, so an
accepted instance has no cycle of arcs. For a yes-instance, the certificate comes from a feasible
schedule by replacing each time by the number of distinct start times before it, which is at most
the number of operations.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsWeightedCompletion

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (size_le_self)
open MPTFlowShopTwoMachinesUnitChainsLateJobs (WellFormed)
open MultipurposeFlowShopPrecedenceMakespan (completionTime)

open MPMOpenShopTwoMachinesUnitChainsWeightedCompletion
  (MPMOpenShopTwoMachinesUnitChainsWeightedCompletionInstance)

private abbrev Shop := MPMOpenShopTwoMachinesUnitChainsWeightedCompletionInstance

/-! ### The check on decoded instances and certificates -/

-- Entry `s` of row `j`. Missing entries denote zero in every check, so a short row can never
-- suppress a machine conflict or a contribution to the cost.
private def time (w : List (List ℕ)) (j s : ℕ) : ℕ := (w.getD j []).getD s 0

-- Which of the two machines a stage uses.
private def used (M : List ℕ) : Bool × Bool := (decide (0 ∈ M), decide (1 ∈ M))

-- The check of a certificate `w` against an instance `(μ, weights, arcs, K)` with `n` jobs and `r`
-- stages: entry `s < r` of row `j < n` is the start time of operation `(j, s)`, and entry `r` is a
-- bound on the completion time of job `j`.
private def check (q : Shop × List (List ℕ)) : Bool :=
  !q.1.1.isEmpty && (q.1.1.all fun M => M.all fun k => decide (k < 2)) &&
    decide ((q.1.1.map used).dedup = q.1.1.map used) &&
    decide (q.1.2.2.1.dedup = q.1.2.2.1) &&
    (q.1.2.2.1.all fun a => decide (a.1 < q.1.2.1.length) && decide (a.2 < q.1.2.1.length)) &&
    (q.1.2.2.1.all fun a => q.1.2.2.1.all fun b => !decide (a.1 = b.1) || decide (a = b)) &&
    (q.1.2.2.1.all fun a => q.1.2.2.1.all fun b => !decide (a.2 = b.2) || decide (a = b)) &&
    ((List.range q.1.2.1.length).all fun j => (List.range q.1.1.length).all fun s =>
      decide (time q.2 j s < time q.2 j (s + 1)) &&
      decide (time q.2 j s < time q.2 j q.1.1.length) &&
      (List.range q.1.2.1.length).all fun k => (List.range q.1.1.length).all fun t =>
        !decide (time q.2 j s = time q.2 k t) ||
          (!((q.1.1.getD s []).any fun m => decide (m ∈ q.1.1.getD t [])) ||
            decide ((j, s) = (k, t)))) &&
    (q.1.2.2.1.all fun a => (List.range q.1.1.length).all fun s =>
      decide (time q.2 a.1 q.1.1.length ≤ time q.2 a.2 s)) &&
    decide (((List.range q.1.2.1.length).map fun j =>
      q.1.2.1.getD j 0 * time q.2 j q.1.1.length).sum ≤ q.1.2.2.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck : PolyRaw check := by
  unfold check used time
  fun_prop

/-! ### Soundness and completeness -/

-- For machine sets with indices below `2`, the sets are pairwise different exactly when the pairs
-- `used` are.
private theorem nodup_used {μ : List (List ℕ)} (h : ∀ M ∈ μ, ∀ k ∈ M, k < 2) :
    (μ.map used).Nodup ↔ (μ.map List.toFinset).Nodup := by
  have e : μ.map used =
      (μ.map List.toFinset).map fun S => (decide (0 ∈ S), decide (1 ∈ S)) := by simp [used]
  rw [e]
  refine ⟨List.Nodup.of_map _, List.Nodup.map_on ?_⟩
  simp only [List.mem_map, Prod.mk.injEq, decide_eq_decide]
  rintro _ ⟨M, hM, rfl⟩ _ ⟨N, hN, rfl⟩ ⟨h₀, h₁⟩
  ext k
  rcases k with _ | _ | k
  · exact h₀
  · exact h₁
  · simp only [List.mem_toFinset]
    exact iff_of_false (fun hk => absurd (h M hM _ hk) (by omega))
      fun hk => absurd (h N hN _ hk) (by omega)

-- The check as a statement on the jobs and stages of the instance.
private theorem check_iff {i : Shop} {w : List (List ℕ)} :
    check (i, w) = true ↔ MultipurposeFlowShopPrecedenceMakespan.StagesWellFormed 2 i.1 ∧
      i.2.2.1.Nodup ∧ (∀ a ∈ i.2.2.1, a.1 < i.2.1.length ∧ a.2 < i.2.1.length) ∧
      (∀ a ∈ i.2.2.1, ∀ b ∈ i.2.2.1, a.1 = b.1 → a = b) ∧
      (∀ a ∈ i.2.2.1, ∀ b ∈ i.2.2.1, a.2 = b.2 → a = b) ∧
      (∀ (j : Fin i.2.1.length) (s : Fin i.1.length), time w j s < time w j (s + 1) ∧
        time w j s < time w j i.1.length ∧
        ∀ (k : Fin i.2.1.length) (t : Fin i.1.length), time w j s = time w k t →
          (∃ m, m ∈ i.1.get s ∧ m ∈ i.1.get t) → (j, s) = (k, t)) ∧
      (∀ a ∈ i.2.2.1, ∀ s : Fin i.1.length, time w a.1 i.1.length ≤ time w a.2 s) ∧
      ∑ j : Fin i.2.1.length, i.2.1.get j * time w j i.1.length ≤ i.2.2.2 := by
  have all (n : ℕ) (f : ℕ → Bool) : (List.range n).all f = true ↔ ∀ j : Fin n, f j = true := by
    simp [Fin.forall_iff]
  have sum (n : ℕ) (f : ℕ → ℕ) : ((List.range n).map f).sum = ∑ j : Fin n, f j :=
    (Fin.sum_univ_eq_sum_range f n).symm
  simp only [check, all, sum, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, List.all_eq_true, List.any_eq_true, List.isEmpty_iff, decide_eq_true_eq,
    List.dedup_eq_self, List.getD_eq_get, ← imp_iff_not_or, and_assoc, Prod.mk.injEq,
    Fin.ext_iff, MultipurposeFlowShopPrecedenceMakespan.StagesWellFormed]
  exact and_congr_right fun _ => and_congr_right fun h => and_congr (nodup_used h) Iff.rfl

-- An accepted certificate gives a feasible schedule, and the instance is well formed.
private theorem sound {i : Shop} {w : List (List ℕ)} (h : check (i, w) = true) :
    WellFormed i ∧ MPTFlowShopTwoMachinesUnitChainsWeightedCompletionFeasible i := by
  obtain ⟨hs, nd, bounds, src, dst, ht, hp, hc⟩ := check_iff.mp h
  have done (j : Fin i.2.1.length) :
      completionTime (fun _ _ => 1) (fun j (s : Fin i.1.length) => time w j s) j ≤
        time w j i.1.length := Finset.sup_le fun s _ => (ht j s).2.1
  have step (a b : ℕ) (e : (a, b) ∈ i.2.2.1) : time w a i.1.length < time w b i.1.length :=
    let s : Fin i.1.length := ⟨0, List.length_pos_iff.mpr hs.1⟩
    (hp _ e s).trans_lt (ht ⟨b, (bounds _ e).2⟩ s).2.1
  refine ⟨⟨hs, nd, bounds, src, dst, fun j p => ?_⟩, fun j s => time w j s,
    ⟨⟨fun j s _ => (ht j s).1, fun j s k t hne hm => ?_⟩,
      fun j k e s => (done j).trans (hp _ e s)⟩,
    (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (done j)).trans hc⟩
  · have lt := p.lift (p := (· < ·)) (fun j => time w j i.1.length) step
    rw [Relation.transGen_eq_self] at lt
    exact lt_irrefl _ lt
  · simpa using fun e => hne ((ht j s).2.2 k t e hm)

-- A well-formed feasible instance with `n` jobs and `r` stages has an accepted certificate of `n`
-- rows with `r + 1` entries each, all of them at most `n * r`.
private theorem complete {i : Shop} (hw : WellFormed i)
    (hf : MPTFlowShopTwoMachinesUnitChainsWeightedCompletionFeasible i) :
    ∃ w, check (i, w) = true ∧ w.length = i.2.1.length ∧
      ∀ row ∈ w, row.length = i.1.length + 1 ∧ ∀ t ∈ row, t ≤ i.2.1.length * i.1.length := by
  classical
  obtain ⟨σ, ⟨⟨flow, cap⟩, prec⟩, cost⟩ := hf
  -- The certificate replaces a time `x` by the number `Nat.count p x` of distinct start times
  -- before `x`.
  let p (x : ℕ) : Prop := ∃ a : Fin i.2.1.length × Fin i.1.length, σ a.1 a.2 = x
  have hσ (j s) : p (σ j s) := ⟨(j, s), rfl⟩
  let T (j : Fin i.2.1.length) (s : ℕ) : ℕ :=
    if h : s < i.1.length then σ j ⟨s, h⟩ else completionTime (fun _ _ => 1) σ j
  have last (j s) : σ j s < completionTime (fun _ _ => 1) σ j :=
    Finset.le_sup (f := fun s => σ j s + 1) (Finset.mem_univ s)
  let w := List.ofFn fun j => List.ofFn fun s : Fin (i.1.length + 1) => Nat.count p (T j s)
  have hw' (j : Fin i.2.1.length) (s : ℕ) (hs : s < i.1.length + 1) :
      time w j s = Nat.count p (T j s) := by
    simp [time, w, -List.ofFn_succ, hs]
  have hj (j : Fin i.2.1.length) (s : Fin i.1.length) : time w j s = Nat.count p (σ j s) := by
    simpa [T] using hw' j s (by omega)
  have hr (j : Fin i.2.1.length) :
      time w j i.1.length = Nat.count p (completionTime (fun _ _ => 1) σ j) := by
    simpa [T] using hw' j i.1.length (by omega)
  refine ⟨w, check_iff.mpr ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, fun j s => ?_,
    fun a ha s => ?_, ?_⟩, by simp [w], ?_⟩
  · refine ⟨?_, ?_, fun k t e hm => ?_⟩
    · rw [hj, hw' j _ (by omega)]
      refine Nat.count_strict_mono (hσ j s) ?_
      by_cases h : s.1 + 1 < i.1.length
      · simpa [T, h] using flow j s h
      · simpa [T, h] using last j s
    · rw [hj, hr]
      exact Nat.count_strict_mono (hσ j s) (last j s)
    · rw [hj, hj] at e
      by_contra hne
      exact absurd (Nat.count_injective (hσ j s) (hσ k t) e) (by simpa using cap j s k t hne hm)
  · obtain ⟨ha₁, ha₂⟩ := hw.2.2.1 a ha
    rw [hr ⟨a.1, ha₁⟩, hj ⟨a.2, ha₂⟩]
    exact Nat.count_monotone p (prec ⟨a.1, ha₁⟩ ⟨a.2, ha₂⟩ ha s)
  · refine (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_).trans cost
    rw [hr]
    exact Nat.count_le p
  · simp only [w, List.forall_mem_ofFn_iff, List.length_ofFn, true_and]
    intro j s
    rw [Nat.count_eq_card_filter_range]
    refine (Finset.card_le_card (t := Finset.univ.image fun a : Fin i.2.1.length × Fin i.1.length =>
      σ a.1 a.2) fun x hx => ?_).trans (Finset.card_image_le.trans (by simp))
    simpa [p] using (Finset.mem_filter.mp hx).2

/-- **MPT FLOW SHOP FMPT2|chains;p_ij=1|Σw_iC_i belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem mptFlowShopTwoMachinesUnitChainsWeightedCompletion_mem_NP :
    mptFlowShopTwoMachinesUnitChainsWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  have nc := polyCanonical_list polyCanonical_nat
  have nd := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_list nc) (polyCanonical_prod nc (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      polyCanonical_nat)))
    (polyDecodable_prod (polyDecodable_list nd) (polyDecodable_prod nd (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)))
    (polyCanonical_list nc) (polyDecodable_list nd)
    (P := fun i => WellFormed i ∧ MPTFlowShopTwoMachinesUnitChainsWeightedCompletionFeasible i)
    (fun x => ?_) polyCheck (fun _ _ => sound)
    (Polynomial.X * (2 * ((Polynomial.X + 1) * (2 * (Polynomial.X * Polynomial.X) + 1)) + 1))
    fun i ⟨hw, hf⟩ => ?_
  · cases h : bitDecode (α := Shop) x <;>
      simp [mptFlowShopTwoMachinesUnitChainsWeightedCompletionDec, h]
  · obtain ⟨w, hc, hn, hrow⟩ := complete hw hf
    have hs := (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
    have hj := (PolyRaw.length_le_encode_list i.2.1).trans
      ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
    refine ⟨w, hc, (PolyRaw.length_encode_list_le w _ fun row h =>
      (PolyRaw.length_encode_list_le row ((bitEncode i).length * (bitEncode i).length)
        fun t ht => ?_).trans
          (Nat.mul_le_mul_right _ ((hrow row h).1.trans_le (Nat.succ_le_succ hs)))).trans ?_⟩
    · exact (BinaryNatEncoding.length_bitEncode t).trans_le ((size_le_self t).trans
        (((hrow row h).2 t ht).trans (Nat.mul_le_mul hj hs)))
    · simpa [hn] using hj

end MetaMathlibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsWeightedCompletion
