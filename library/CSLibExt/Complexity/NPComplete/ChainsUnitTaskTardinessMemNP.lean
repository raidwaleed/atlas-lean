/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChainsUnitTaskTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# Single-machine total tardiness with chains and unit processing times belongs to NP

The verifier reads one start time per job. It checks well-formedness, distinct start times
and precedence, then compares total tardiness with the budget. For a well-formed instance
with a feasible schedule, ranking the jobs by start time preserves precedence and never
increases tardiness. Each start time in the resulting witness is below the number of jobs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChainsUnitTaskTardiness

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open PrecedenceUnitTaskTardiness (PrecedenceUnitTaskTardinessInstance Prec
  PrecedenceUnitTaskTardinessFeasible)
open SequencingToMinimizeWeightedTardiness (Task taskLength deadline weight)

private abbrev Instance := PrecedenceUnitTaskTardinessInstance

private abbrev immediate (i : Instance) (a b : ℕ) : Prop :=
  (a, b) ∈ i.2 ∧ ∀ k ∈ List.range i.1.1.length, ¬((a, k) ∈ i.2 ∧ (k, b) ∈ i.2)

private abbrev jobsCheck (i : Instance) : Prop :=
  let jobs := List.range i.1.1.length
  0 < i.1.2 ∧ (∀ x ∈ i.1.1, x.1 = 1 ∧ x.2.1 = 1 ∧ 0 < x.2.2) ∧
  (∀ p ∈ i.2, p.1 < i.1.1.length ∧ p.2 < i.1.1.length) ∧
  (∀ a ∈ jobs, (a, a) ∉ i.2) ∧
  ∀ a ∈ jobs, ∀ b ∈ jobs, ∀ d ∈ jobs,
    ((a, b) ∈ i.2 → (b, d) ∈ i.2 → (a, d) ∈ i.2) ∧
    (immediate i b a → immediate i d a → b = d) ∧
    (immediate i a b → immediate i a d → b = d)

private abbrev check (i : Instance) (s : List ℕ) : Prop :=
  let jobs := List.range i.1.1.length
  jobsCheck i ∧ s.length = i.1.1.length ∧
  (∀ a ∈ jobs, ∀ b ∈ jobs,
    (s.getD a 0 = s.getD b 0 → a = b) ∧ ((a, b) ∈ i.2 → s.getD a 0 < s.getD b 0)) ∧
  (jobs.map fun a => s.getD a 0 + 1 - (i.1.1.getD a (0, 0, 0)).2.2).sum ≤ i.1.2

variable {i : Instance}

private theorem jobsCheck_iff : jobsCheck i ↔ WellFormed i := by
  simp only [jobsCheck, immediate, ← List.map_coe_finRange_eq_range, List.forall_mem_map,
    List.mem_finRange, forall_const, ← Fin.ext_iff]
  constructor
  · rintro ⟨hk, hu, hp, hirr, h⟩
    refine ⟨⟨⟨?_, hk⟩, ?_, hp, { irrefl := hirr, trans := fun a b d => (h a b d).1 }⟩,
      fun a b d => (h a b d).2.1, fun a b d => (h a b d).2.2⟩
    · intro x hx
      obtain ⟨hl, hw, hd⟩ := hu x hx
      exact ⟨hl.symm ▸ Nat.zero_lt_one, hw.symm ▸ Nat.zero_lt_one, hd⟩
    · exact fun x hx => ⟨(hu x hx).1, (hu x hx).2.1⟩
  · rintro ⟨⟨⟨hpos, hk⟩, hu, hp, ho⟩, hpred, hsucc⟩
    exact ⟨hk, fun x hx => ⟨(hu x hx).1, (hu x hx).2, (hpos x hx).2.2⟩, hp,
      ho.irrefl, fun a b d => ⟨ho.trans a b d, hpred a b d, hsucc a b d⟩⟩

private theorem check_iff {s : List ℕ} : check i s ↔
    WellFormed i ∧ s.length = i.1.1.length ∧
    (∀ a b : Task i.1, (s.getD a.val 0 = s.getD b.val 0 → a = b) ∧
      (Prec i a b → s.getD a.val 0 < s.getD b.val 0)) ∧
    (∑ a : Task i.1, (s.getD a.val 0 + 1 - deadline i.1 a)) ≤ i.1.2 := by
  simp only [check, jobsCheck_iff, ← List.map_coe_finRange_eq_range, List.forall_mem_map,
    List.mem_finRange, forall_const, ← Fin.ext_iff, Prec, List.map_map, Function.comp_def,
    Fin.sum_univ_def, deadline, List.getD_eq_getElem _ _ (Fin.isLt _), List.get_eq_getElem]

private theorem units (hw : WellFormed i) (a : Task i.1) :
    taskLength i.1 a = 1 ∧ weight i.1 a = 1 := hw.1.2.1 _ (List.get_mem _ a)

private theorem cost_eq (hw : WellFormed i) (σ : Task i.1 → ℕ) :
    (∑ a ∈ Finset.univ.filter (fun a => deadline i.1 a < σ a + taskLength i.1 a),
      (σ a + taskLength i.1 a - deadline i.1 a) * weight i.1 a) =
      ∑ a, (σ a + 1 - deadline i.1 a) := by
  simp only [(fun a => (units hw a).1), (fun a => (units hw a).2), mul_one]
  exact Finset.sum_filter_of_ne fun _ _ h =>
    Nat.lt_of_not_le fun hle => h (Nat.sub_eq_zero_of_le hle)

private theorem sound {s : List ℕ} (h : check i s) :
    WellFormed i ∧ PrecedenceUnitTaskTardinessFeasible i := by
  obtain ⟨hw, -, hs, hk⟩ := check_iff.mp h
  refine ⟨hw, fun a => s.getD a.val 0, ⟨fun {a b} => (hs a b).1, ?_⟩, ?_, ?_⟩
  · intro a b hab
    rw [(units hw b).1]
    exact hab
  · intro a b hab
    rw [(units hw a).1]
    exact (hs a b).2 hab
  · rw [cost_eq hw]
    exact hk

/-! ### Removing idle time -/

private theorem compress {n : ℕ} {σ : Fin n → ℕ} (hinj : Function.Injective σ) :
    ∃ u : Fin n → ℕ, Function.Injective u ∧ (∀ a b, σ a < σ b → u a < u b) ∧
      ∀ a, u a < n ∧ u a ≤ σ a := by
  let earlier (a : Fin n) := Finset.univ.filter fun b => σ b < σ a
  let u (a : Fin n) := (earlier a).card
  have lt (a b : Fin n) (hab : σ a < σ b) : u a < u b := by
    refine Finset.card_lt_card ⟨fun j hj => ?_, fun h => ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hj).2.trans hab)⟩
    · have ha : a ∈ earlier b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
      exact lt_irrefl _ (Finset.mem_filter.mp (h ha)).2
  refine ⟨u, ?_, lt, fun a => ⟨?_, ?_⟩⟩
  · intro a b h
    apply hinj
    exact le_antisymm (le_of_not_gt fun hba => (lt b a hba).ne h.symm)
      (le_of_not_gt fun hab => (lt a b hab).ne h)
  · have h : (earlier a).card < (Finset.univ : Finset (Fin n)).card :=
      Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨a, Finset.mem_univ _, lt_irrefl _⟩)
    simpa using h
  · have h : (earlier a).card ≤ (Finset.range (σ a)).card :=
      Finset.card_le_card_of_injOn σ (fun _ hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
        hinj.injOn
    simpa using h

private theorem complete (hw : WellFormed i) (hf : PrecedenceUnitTaskTardinessFeasible i) :
    ∃ s : List ℕ, check i s ∧
      (bitEncode s).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨σ, hs, hp, hk⟩ := hf
  obtain ⟨u, hu, hlt, hb⟩ := compress hs.1
  refine ⟨List.ofFn u, check_iff.mpr ?_, ?_⟩
  · have get (a : Task i.1) : (List.ofFn u).getD a.val 0 = u a := by
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    simp only [List.length_ofFn, get, true_and]
    refine ⟨hw, fun a b => ⟨fun h => hu h, fun hab => hlt a b ?_⟩, ?_⟩
    · have := hp a b hab
      rw [(units hw a).1] at this
      exact this
    · rw [cost_eq hw] at hk
      exact (Finset.sum_le_sum fun a _ =>
        Nat.sub_le_sub_right (Nat.succ_le_succ (hb a).2) (deadline i.1 a)).trans hk
  · have hn := (PolyRaw.length_le_encode_list i.1.1).trans
      ((PolyRaw.length_encode_fst_le i.1).trans (PolyRaw.length_encode_fst_le i))
    refine bounded_nat_list_encode_length_le _ _ (by simpa using hn) fun x hx => ?_
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hx
    exact (hb a).1.trans_le hn

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

/-- **SINGLE-MACHINE TOTAL TARDINESS with chains and unit processing times belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem chainsUnitTaskTardiness_mem_NP :
    chainsUnitTaskTardinessDec ∈ Cslib.Complexity.NP := by
  classical
  have hc := polyCanonical_nat
  have hd := polyDecodable_nat
  have ci : PolyCanonical Instance := polyCanonical_prod
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hc (polyCanonical_prod hc hc))) hc)
    (polyCanonical_list (polyCanonical_prod hc hc))
  have di : PolyDecodable Instance := polyDecodable_prod
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hd (polyDecodable_prod hd hd))) hd)
    (polyDecodable_list (polyDecodable_prod hd hd))
  refine mem_NP_of_polyRaw ci di (polyCanonical_list hc) (polyDecodable_list hd)
    (P := fun i => WellFormed i ∧ PrecedenceUnitTaskTardinessFeasible i)
    (V := fun z => decide (check z.1 z.2)) ?_ ?_ (fun _ _ h => sound (of_decide_eq_true h))
    (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) ?_
  · intro x
    cases hx : bitDecode (α := Instance) x <;> simp [chainsUnitTaskTardinessDec, hx]
  · dsimp only [check, jobsCheck, immediate]
    simp only [Bool.decide_and, List.decide_forall_mem, decide_not, decide_implies, dite_eq_ite,
      Bool.ite_true_right]
    fun_prop
  · rintro i ⟨hw, hf⟩
    obtain ⟨s, hs, hlen⟩ := complete hw hf
    exact ⟨s, decide_eq_true hs, by simpa using hlen⟩

end MetaMathlibExt.Complexity.NPComplete.ChainsUnitTaskTardiness
