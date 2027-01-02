/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorOpenShopChainsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Tactic.FinCases

/-!
# OPEN SHOP O2|chains|Cmax belongs to NP

The certificate lists both start and finish times, in job order. The verifier uses binary
addition tests for the durations, checks each job against the deadline and compares each pair
of jobs on each machine. Distinct starts are required even for zero durations. In contrast,
a zero-duration task occupies an empty interval in the within-job test.

The first machine's start time is a strict ranking along every precedence arc: distinct jobs
have distinct starts, and a job finishes no earlier than it starts. Checking the ranking on
arcs thus rules out cycles without computing a transitive closure.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopChains

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open NoWaitFlowShopScheduling (IsOpenShopSchedule taskLength)

private abbrev Row := (ℕ × ℕ) × (ℕ × ℕ)
private abbrev Arc := ℕ × ℕ

private def row (c : List Row) (j : ℕ) : Row := c.getD j ((0, 0), (0, 0))

private def fits (d : ℕ) (job : List ℕ) (r : Row) : Bool :=
  decide (job.length = 2 ∧ r.1.1 + job.getD 0 0 = r.1.2 ∧ r.2.1 + job.getD 1 0 = r.2.2 ∧
    r.1.2 ≤ d ∧ r.2.2 ≤ d ∧
    (r.1.2 ≤ r.1.1 ∨ r.1.2 ≤ r.2.1 ∨ r.2.2 ≤ r.1.1 ∨ r.2.2 ≤ r.2.1))

private def apart (u v : ℕ × ℕ) : Bool :=
  decide ((u.1 < v.1 ∧ u.2 ≤ v.1) ∨ (v.1 < u.1 ∧ v.2 ≤ u.1))

private def separate (r s : Row) : Bool := apart r.1 s.1 && apart r.2 s.2

private def precedes (r s : Row) : Bool :=
  decide (r.1.1 < s.1.1 ∧ r.1.2 ≤ s.1.1 ∧ r.1.2 ≤ s.2.1 ∧ r.2.2 ≤ s.1.1 ∧ r.2.2 ≤ s.2.1)

private def respects (c : List Row) (e : Arc) : Bool :=
  decide (e.1 < c.length ∧ e.2 < c.length) && precedes (row c e.1) (row c e.2)

private def uniqueEnds (a b : Arc) : Bool := decide (a.1 ≠ b.1 ∧ a.2 ≠ b.2)

private abbrev Checks (i : TwoProcessorOpenShopChainsInstance) (c : List Row) : Prop :=
  i.1.1 = 2 ∧ 0 < i.1.2.2 ∧ i.1.2.1.length = c.length ∧
    (∀ j : Fin i.1.2.1.length, fits i.1.2.2 (i.1.2.1.get j) (row c j) = true) ∧
    c.Pairwise (fun r s => separate r s = true) ∧
    i.2.Pairwise (fun a b => uniqueEnds a b = true) ∧ ∀ e ∈ i.2, respects c e = true

private theorem chains {es : List Arc} {c : List Row}
    (hu : es.Pairwise (fun a b => uniqueEnds a b = true))
    (hr : ∀ e ∈ es, respects c e = true) : F3UnitChainsLateJobs.ChainsWellFormed c.length es := by
  simp only [uniqueEnds, decide_eq_true_eq] at hu
  simp only [respects, precedes, Bool.and_eq_true, decide_eq_true_eq] at hr
  have hs : Std.Symm (fun a b : Arc => a.1 ≠ b.1 ∧ a.2 ≠ b.2) :=
    ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  refine ⟨hu.imp (fun h he => h.1 (congrArg Prod.fst he)), fun e he => (hr e he).1,
    fun a ha b hb h => by_contra fun hn => (hu.forall ha hb hn).1 h,
    fun a ha b hb h => by_contra fun hn => (hu.forall ha hb hn).2 h, ?_⟩
  have hlt : ∀ a b, Relation.TransGen (fun i j => (i, j) ∈ es) a b →
      (row c a).1.1 < (row c b).1.1 := by
    intro a b h
    induction h with
    | single he => exact (hr _ he).2.1
    | tail _ he ih => exact ih.trans (hr _ he).2.1
  exact fun i hi => lt_irrefl _ (hlt i i hi)

private theorem sound {i : TwoProcessorOpenShopChainsInstance} {c : List Row} (h : Checks i c) :
    WellFormed i ∧ TwoProcessorOpenShopChainsFeasible i := by
  obtain ⟨⟨m, jobs, d⟩, es⟩ := i
  obtain ⟨rfl, hd, hl, hf, hs, hu, hr⟩ := h
  change jobs.length = c.length at hl
  change ∀ j : Fin jobs.length, fits d (jobs.get j) (row c j) = true at hf
  simp only [fits, decide_eq_true_eq, List.get_eq_getElem, List.getD_eq_getElem?_getD] at hf
  have hj : ∀ job ∈ jobs, job.length = 2 := by
    intro job hjob
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hjob
    exact (hf j).1
  have hc := chains hu hr
  rw [← hl] at hc
  let σ (p : Fin 2) (j : Fin jobs.length) :=
    if p = 0 then (row c j).1.1 else (row c j).2.1
  have sep (j k : Fin jobs.length) (hjk : j ≠ k) : separate (row c j) (row c k) = true := by
    have aux (a b : Fin jobs.length) (hab : a < b) : separate (row c a) (row c b) = true := by
      have e := List.pairwise_iff_getElem.mp hs a b (hl ▸ a.isLt) (hl ▸ b.isLt) hab
      rw [List.getElem_eq_getD ((0, 0), (0, 0)), List.getElem_eq_getD ((0, 0), (0, 0))] at e
      exact e
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact aux j k hlt
    · simpa only [separate, apart, or_comm] using aux k j hgt
  simp only [separate, apart, Bool.and_eq_true, decide_eq_true_eq] at sep
  refine ⟨⟨⟨Nat.two_pos, hj, hd⟩, rfl, hc⟩, σ, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p j k he
    by_contra hn
    have e := sep j k hn
    change Fin 2 at p
    fin_cases p <;> simp [σ] at he <;> omega
  · intro p j k hlt
    have e := sep k j (fun he => (ne_of_lt hlt) (congrArg (σ p) he))
    have f := hf k
    change Fin 2 at p
    fin_cases p <;> simp [σ, taskLength] at hlt ⊢ <;> omega
  · intro j p q hn
    have f := hf j
    rw [Set.Ico_disjoint_Ico]
    change Fin 2 at p q
    fin_cases p <;> fin_cases q <;> simp [σ, taskLength] at hn ⊢ <;> omega
  · intro p j
    have f := hf j
    change Fin 2 at p
    fin_cases p <;> simp [σ, taskLength] <;> omega
  · intro a b he p q
    have f := hf a
    have e := hr _ he
    simp only [respects, precedes, Bool.and_eq_true, decide_eq_true_eq] at e
    change Fin 2 at p q
    fin_cases p <;> fin_cases q <;> simp [σ, taskLength] <;> omega

private theorem complete {i : TwoProcessorOpenShopChainsInstance} (hw : WellFormed i)
    (hf : TwoProcessorOpenShopChainsFeasible i) : ∃ c, Checks i c := by
  obtain ⟨⟨m, jobs, d⟩, es⟩ := i
  obtain ⟨⟨-, hj, hd⟩, hm, hn, hb, hs, hp, ha⟩ := hw
  change m = 2 at hm
  subst m
  obtain ⟨σ, ⟨hinj, hmach, hjob, hend⟩, harc⟩ := hf
  change Fin 2 → Fin jobs.length → ℕ at σ
  let task (p : Fin 2) (j : Fin jobs.length) :=
    (σ p j, σ p j + (jobs.get j).getD p 0)
  let r (j : Fin jobs.length) : Row := (task 0 j, task 1 j)
  have get (j : Fin jobs.length) : row (List.ofFn r) j = r j := by
    rw [row, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  refine ⟨List.ofFn r, rfl, hd, (List.length_ofFn).symm, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [get]
    have h := Set.Ico_disjoint_Ico.mp (hjob j 0 1 (show (0 : Fin 2) ≠ 1 by decide))
    have h₀ := hend 0 j
    have h₁ := hend 1 j
    have hl : (jobs.get j).length = 2 := hj _ (List.get_mem _ _)
    simp only [fits, r, task, decide_eq_true_eq, taskLength, Fin.val_zero, Fin.val_one]
      at h h₀ h₁ ⊢
    exact ⟨hl, trivial, trivial, h₀, h₁, by omega⟩
  · have pair (p : Fin 2) (a b : Fin jobs.length) (hne : a ≠ b) :
        apart (task p a) (task p b) = true := by
      simp only [apart, task, decide_eq_true_eq]
      rcases lt_or_gt_of_ne ((hinj p).ne hne) with h | h
      · exact .inl ⟨h, hmach p b a h⟩
      · exact .inr ⟨h, hmach p a b h⟩
    apply List.pairwise_iff_getElem.mpr
    intro a b h₁ h₂ hab
    rw [List.getElem_ofFn, List.getElem_ofFn, separate, Bool.and_eq_true]
    exact ⟨pair 0 _ _ (by simp [hab.ne]), pair 1 _ _ (by simp [hab.ne])⟩
  · apply List.Pairwise.imp_of_mem _ hn
    intro a b h₁ h₂ hne
    exact decide_eq_true ⟨fun h => hne (hs a h₁ b h₂ h), fun h => hne (hp a h₁ b h₂ h)⟩
  · rintro ⟨a, b⟩ he
    obtain ⟨h₁, h₂⟩ := hb _ he
    let j : Fin jobs.length := ⟨a, h₁⟩
    let k : Fin jobs.length := ⟨b, h₂⟩
    have hne : j ≠ k := by
      intro h
      have hab : a = b := congrArg Fin.val h
      subst b
      exact ha a (.single he)
    have strict : σ 0 j < σ 0 k := lt_of_le_of_ne
      ((Nat.le_add_right _ _).trans (harc j k he 0 0)) ((hinj 0).ne hne)
    simp only [respects, Bool.and_eq_true, decide_eq_true_eq, List.length_ofFn]
    refine ⟨⟨h₁, h₂⟩, ?_⟩
    change precedes (row (List.ofFn r) j) (row (List.ofFn r) k) = true
    rw [get, get, precedes, decide_eq_true_eq]
    exact ⟨strict, harc j k he 0 0, harc j k he 0 1, harc j k he 1 0, harc j k he 1 1⟩

/-! ### Polynomial-time checks on job and arc indices -/

attribute [local fun_prop] PolyRaw.le PolyRaw.listPairwise

private theorem checkPoly :
    PolyRaw (fun z : TwoProcessorOpenShopChainsInstance × List Row => decide (Checks z.1 z.2)) := by
  have jobs_eq (xs : List (List ℕ)) (t : List Row) (b : ℕ) :
      decide (∀ j : Fin xs.length, fits b (xs.get j) (row t j) = true) =
        (List.range xs.length).all (fun j => fits b (xs.getD j []) (row t j)) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, List.all_eq_true]
    simp only [List.mem_range, Fin.forall_iff, List.get_eq_getElem]
    exact forall_congr' fun j => forall_congr' fun hj => by rw [List.getD_eq_getElem _ _ hj]
  simp only [Checks, Bool.decide_and, jobs_eq, List.decide_forall_mem, Bool.decide_coe]
  unfold fits separate apart uniqueEnds respects precedes row
  simp only [ne_eq, Bool.decide_and, Bool.decide_or, decide_not]
  fun_prop

/-! ### Certificate size and NP membership -/

open Cslib.Complexity.PolyTimeKit in
private theorem certLength {i : TwoProcessorOpenShopChainsInstance} {c : List Row}
    (hc : Checks i c) :
    (bitEncode c).length ≤ (bitEncode i).length * (18 * (bitEncode i).length + 9) := by
  obtain ⟨-, -, hl, hf, -⟩ := hc
  have bounds : c.length ≤ (bitEncode i).length ∧ i.1.2.2.size ≤ (bitEncode i).length := by
    have := PolyRaw.length_le_encode_list i.1.2.1
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  refine le_trans (length_bitEncode_list_le (m := 9 * (bitEncode i).length + 4) ?_) ?_
  · intro r h
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h
    have f := hf ⟨j, by omega⟩
    simp only [fits, row, List.getD_eq_getElem _ _ hj, decide_eq_true_eq] at f
    have hsize (a : ℕ) (ha : a ≤ i.1.2.2) := (Nat.size_le_size ha).trans bounds.2
    have s₀ := hsize c[j].1.1 (by omega)
    have e₀ := hsize c[j].1.2 (by omega)
    have s₁ := hsize c[j].2.1 (by omega)
    have e₁ := hsize c[j].2.2 (by omega)
    rw [length_bitEncode_prod, BinaryNatEncoding.bitEncode_pair_nat_length,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  · apply Nat.mul_le_mul bounds.1
    omega

/-- **OPEN SHOP `O2|chains|C_max` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem twoProcessorOpenShopChains_mem_NP :
    twoProcessorOpenShopChainsDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have cp := polyCanonical_prod cn cn
  have ci : PolyCanonical TwoProcessorOpenShopChainsInstance := polyCanonical_prod
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_list cn)) cn))
    (polyCanonical_list cp)
  have dn := polyDecodable_nat
  have dp := polyDecodable_prod dn dn
  have di : PolyDecodable TwoProcessorOpenShopChainsInstance := polyDecodable_prod
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_list dn)) dn))
    (polyDecodable_list dp)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ TwoProcessorOpenShopChainsFeasible i)
    ci di (polyCanonical_list (polyCanonical_prod cp cp))
    (polyDecodable_list (polyDecodable_prod dp dp))
    (fun x => ?_) checkPoly (fun _ _ h => sound (of_decide_eq_true h))
    (Polynomial.X * (Polynomial.C 18 * Polynomial.X + Polynomial.C 9)) (fun i h => ?_)
  · cases hx : bitDecode (α := TwoProcessorOpenShopChainsInstance) x <;>
      simp [twoProcessorOpenShopChainsDec, hx]
  · obtain ⟨c, hc⟩ := complete h.1 h.2
    exact ⟨c, decide_eq_true hc, by simpa using certLength hc⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopChains
