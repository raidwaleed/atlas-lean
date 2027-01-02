/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoMachineFlowShopTwoDelayValuesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# TWO-MACHINE FLOW SHOP WITH TWO DELAY VALUES belongs to NP

This module proves `twoMachineFlowShopTwoDelayValues_mem_NP`: the decision problem TWO-MACHINE FLOW
SHOP WITH TWO DELAY VALUES (`F2|lⱼ ∈ {T₁, T₂}|Cmax`) belongs to NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineFlowShopTwoDelayValues

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Inst := TwoMachineFlowShopTwoDelayValuesInstance

-- A certificate: a FLOW-SHOP SCHEDULING instance `(m, L, D)`, meant to have two processors, the two
-- task lengths of every job in `L` and the bound as deadline, and the start times of every job on
-- `M₁` and on `M₂`.
private abbrev Cert := (ℕ × List (List ℕ) × ℕ) × List (List ℕ)

/-! ### The check on decoded instances -/

private def delayAllowed (i : Inst) (t : ℕ × ℕ × ℕ) : Bool :=
  decide (t.2.2 = i.1) || decide (t.2.2 = i.2.1)

-- The job has no work and no delay.
private def allZero (t : ℕ × ℕ × ℕ) : Bool :=
  decide (t.1 + t.2.1 + t.2.2 = 0)

-- Check the deadline and delay at each job, and non-overlap on each machine for distinct jobs.
-- At deadline zero the all-zero schedule suffices exactly when every job has zero work and delay.
private def fits (i : Inst) (c : Cert) : Bool :=
  let jobs := i.2.2.1
  let job (j : ℕ) := jobs.getD j (0, 0, 0)
  let s₁ (j : ℕ) := (c.2.getD j []).getD 0 0
  let s₂ (j : ℕ) := (c.2.getD j []).getD 1 0
  jobs.all (delayAllowed i) &&
    if i.2.2.2 = 0 then jobs.all allZero
    else decide (c.1 = (2, jobs.map (fun t => [t.1, t.2.1]), i.2.2.2)) &&
      decide (c.2.length = jobs.length) && (List.range jobs.length).all fun j =>
        decide ((c.2.getD j []).length = 2) &&
        decide (s₂ j + (job j).2.1 ≤ i.2.2.2) &&
        decide (s₁ j + (job j).1 + (job j).2.2 ≤ s₂ j) &&
        (List.range jobs.length).all fun k => decide (j = k) ||
          ((decide (s₁ j + (job j).1 ≤ s₁ k) || decide (s₁ k + (job k).1 ≤ s₁ j)) &&
           (decide (s₂ j + (job j).2.1 ≤ s₂ k) || decide (s₂ k + (job k).2.1 ≤ s₂ j)))

private theorem fits_sound {i : Inst} {c : Cert} (h : fits i c = true) :
    WellFormed i ∧ TwoMachineFlowShopTwoDelayValuesFeasible i := by
  obtain ⟨T₁, T₂, jobs, K⟩ := i
  simp only [fits, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hwf, h⟩ := h
  refine ⟨fun t ht => by simpa [delayAllowed] using hwf t ht, ?_⟩
  split_ifs at h with hK
  · have hz (j : ℕ) (hj : j < jobs.length) : jobs[j].1 = 0 ∧ jobs[j].2.1 = 0 ∧ jobs[j].2.2 = 0 := by
      have := List.all_eq_true.mp h _ (List.getElem_mem hj)
      simp only [allZero, decide_eq_true_eq] at this
      omega
    refine ⟨fun _ => 0, fun _ => 0, fun j hj => ?_, fun j hj k _ _ => ?_, fun j hj k _ _ => ?_,
      fun j hj => ?_⟩ <;> simp [hj, hz j hj, hK]
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at h
    obtain ⟨-, rows⟩ := h
    refine ⟨fun j => (c.2.getD j []).getD 0 0, fun j => (c.2.getD j []).getD 1 0,
      fun j hj => (rows j hj).1.1.2, ?_, ?_, fun j hj => (rows j hj).1.2⟩
    · exact fun j hj k hk hne => ((rows j hj).2 k hk |>.resolve_left hne).1
    · exact fun j hj k hk hne => ((rows j hj).2 k hk |>.resolve_left hne).2

-- The certificate of a schedule: FLOW-SHOP SCHEDULING's instance with two processors, the task
-- lengths of the jobs and the bound `K`, and the two start times of every job.
private def certOf (jobs : List (ℕ × ℕ × ℕ)) (K : ℕ) (σ₁ σ₂ : ℕ → ℕ) : Cert :=
  ((2, jobs.map fun t => [t.1, t.2.1], K), List.ofFn fun j : Fin jobs.length => [σ₁ j, σ₂ j])

-- In the witness built from a feasible schedule, each row has two numbers at most `K`.
private theorem cert_short (T₁ T₂ K : ℕ) (jobs : List (ℕ × ℕ × ℕ)) (σ₁ σ₂ : ℕ → ℕ)
    (hle : ∀ j, ∀ hj : j < jobs.length,
      σ₁ j + jobs[j].1 + jobs[j].2.2 ≤ σ₂ j ∧ σ₂ j + jobs[j].2.1 ≤ K) :
    (bitEncode (certOf jobs K σ₁ σ₂)).length ≤
      60 * ((bitEncode (T₁, T₂, jobs, K)).length + 1) ^ 2 := by
  let n := (bitEncode (T₁, T₂, jobs, K)).length
  have htail := PolyRaw.length_encode_snd_le (T₁, T₂, jobs, K)
  have hpair := (PolyRaw.length_encode_snd_le (T₂, jobs, K)).trans htail
  have hn : jobs.length ≤ n := (PolyRaw.length_le_encode_list jobs).trans
    ((PolyRaw.length_encode_fst_le (jobs, K)).trans hpair)
  have hK : (bitEncode K).length ≤ n := (PolyRaw.length_encode_snd_le (jobs, K)).trans hpair
  let B := 2 * (2 * n + 1)
  have hrow (a b : ℕ) (ha : a ≤ K) (hb : b ≤ K) : (bitEncode [a, b]).length ≤ B := by
    refine PolyRaw.length_encode_list_le [a, b] n fun x hx => ?_
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (PolyRaw.length_encode_nat_mono ha).trans hK
    · obtain rfl := List.mem_singleton.mp hx
      exact (PolyRaw.length_encode_nat_mono hb).trans hK
  have hL := PolyRaw.length_encode_list_le (jobs.map fun t => [t.1, t.2.1]) B (by
    intro r hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
    have := hle j hj
    exact hrow _ _ (by omega) (by omega))
  have hS := PolyRaw.length_encode_list_le (List.ofFn fun j : Fin jobs.length => [σ₁ j, σ₂ j]) B (by
    intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    have := hle j j.2
    exact hrow _ _ (by omega) (by omega))
  rw [List.length_map] at hL
  rw [List.length_ofFn] at hS
  have hbound := Nat.mul_le_mul_right (2 * B + 1) hn
  change (bitEncode (certOf jobs K σ₁ σ₂)).length ≤ 60 * (n + 1) ^ 2
  simp only [certOf, PolyRaw.length_encode_prod, show (bitEncode (2 : ℕ)).length = 2 by decide]
  dsimp only [B] at hbound
  nlinarith only [hK, hL.trans hbound, hS.trans hbound]

private theorem fits_complete {i : Inst} (hw : WellFormed i)
    (hf : TwoMachineFlowShopTwoDelayValuesFeasible i) :
    ∃ c : Cert, fits i c = true ∧ (bitEncode c).length ≤ 60 * ((bitEncode i).length + 1) ^ 2 := by
  obtain ⟨T₁, T₂, jobs, K⟩ := i
  obtain ⟨σ₁, σ₂, hdone, h₁, h₂, hdel⟩ := hf
  have hwf : jobs.all (delayAllowed (T₁, T₂, jobs, K)) = true :=
    List.all_eq_true.mpr fun t ht => by simpa [delayAllowed] using hw t ht
  have hle (j : ℕ) (hj : j < jobs.length) :
      σ₁ j + jobs[j].1 + jobs[j].2.2 ≤ σ₂ j ∧ σ₂ j + jobs[j].2.1 ≤ K := by
    simpa [hj] using And.intro (hdel j hj) (hdone j hj)
  refine ⟨certOf jobs K σ₁ σ₂, ?_, ?_⟩
  · simp only [fits, hwf, Bool.true_and]
    split_ifs with hK
    · refine List.all_eq_true.mpr fun t ht => ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
      have := hle j hj
      simp only [allZero, decide_eq_true_eq]
      omega
    · simp only [certOf, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        List.length_ofFn, List.all_eq_true, List.mem_range]
      refine ⟨by simp, fun j hj => ⟨⟨⟨?_, ?_⟩, ?_⟩, fun k hk => ?_⟩⟩
      · simp [hj]
      · simpa [hj] using hdone j hj
      · simpa [hj] using hdel j hj
      · by_cases he : j = k
        · exact .inl he
        · exact .inr (by simpa [hj, hk] using And.intro (h₁ j hj k hk he) (h₂ j hj k hk he))
  · exact cert_short T₁ T₂ K jobs σ₁ σ₂ hle

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le

/-- **TWO-MACHINE FLOW SHOP WITH TWO DELAY VALUES belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem twoMachineFlowShopTwoDelayValues_mem_NP :
    twoMachineFlowShopTwoDelayValuesDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cJobs := polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cn))
  have dJobs := polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dn))
  have cRows := polyCanonical_list (polyCanonical_list cn)
  have dRows := polyDecodable_list (polyDecodable_list dn)
  refine mem_NP_of_polyRaw (α := Inst) (β := Cert)
    (polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_prod cJobs cn)))
    (polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_prod dJobs dn)))
    (polyCanonical_prod (polyCanonical_prod cn (polyCanonical_prod cRows cn)) cRows)
    (polyDecodable_prod (polyDecodable_prod dn (polyDecodable_prod dRows dn)) dRows)
    (P := fun i => WellFormed i ∧ TwoMachineFlowShopTwoDelayValuesFeasible i) ?_
    (V := fun p => fits p.1 p.2) ?_ (fun _ _ => fits_sound)
    (Polynomial.C 60 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases h : bitDecode (α := Inst) x <;> simp [twoMachineFlowShopTwoDelayValuesDec, h]
  · dsimp only [fits]
    unfold delayAllowed allZero
    fun_prop
  · rintro i ⟨hw, hf⟩
    simpa using fits_complete hw hf

end MetaMathlibExt.Complexity.NPComplete.TwoMachineFlowShopTwoDelayValues
