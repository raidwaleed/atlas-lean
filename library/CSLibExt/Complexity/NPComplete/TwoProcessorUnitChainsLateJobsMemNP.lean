/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitChainsLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Two processors, unit chains and a bound on the number of late jobs

A certificate lists the start times in job order; a missing entry is read as zero and further
entries are ignored. The check on the decoded instance and certificate requires that the instance
is well formed, that no three jobs start together, that the start times increase along the
precedence pairs and that the number of late jobs is at most the bound.

Replacing each occupied slot by the number of earlier occupied slots preserves strict order
and can only improve completion times. Thus, if an instance is well formed and feasible, even by a
schedule with arbitrarily large gaps, then some list of start times below the number of jobs passes
the check, and the encoded length of this list is at most quadratic in that of the instance. The
shared theorem on verifiers for decoded values then gives membership in NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitChainsLateJobs

open TardyTasksUnitChains (TardyTasksUnitChainsInstance Task deadline Prec ImmediatePredecessor)
open BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on decoded data -/

private def edge (es : List (ℕ × ℕ)) (a b : ℕ) : Bool := decide ((a, b) ∈ es)

private def immediate (js : List ℕ) (es : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  edge es a b && js.all fun c => !(edge es a c && edge es c b)

-- The check of a list `s` of start times; a missing start time is read as zero.
private def check : TardyTasksUnitChainsInstance × List ℕ → Bool
  | ((ds, es, k), s) =>
    let js := List.range ds.length
    es.all (fun p => decide (p.1 < ds.length) && decide (p.2 < ds.length)) &&
    (js.all fun a => js.all fun b => !edge es a b || decide (s.getD a 0 < s.getD b 0)) &&
    (js.all fun a => js.all fun b => js.all fun c =>
      (!(edge es a b && edge es b c) || edge es a c) &&
      (!(immediate js es b a && immediate js es c a) || decide (b = c)) &&
      (!(immediate js es a b && immediate js es a c) || decide (b = c))) &&
    (js.all fun a =>
      decide ((js.filter fun b => decide (s.getD b 0 = s.getD a 0)).length ≤ 2)) &&
    decide ((js.filter fun a => decide (ds.getD a 0 < s.getD a 0 + 1)).length ≤ k)

attribute [local fun_prop] PolyRaw.le in
private theorem polyRaw_check : PolyRaw check := by
  unfold check immediate edge
  fun_prop

/-! ### Correctness of the check -/

private theorem all_range (n : ℕ) (p : ℕ → Bool) :
    (List.range n).all p = true ↔ ∀ j : Fin n, p j = true := by
  simp [Fin.forall_iff]

private theorem length_filter_range (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((List.range n).filter fun j => decide (p j)).length =
      (Finset.univ.filter fun j : Fin n => p j).card := by
  rw [← List.map_coe_finRange_eq_range, List.filter_map, List.length_map, Fin.univ_def]
  rfl

private theorem check_iff (i : TardyTasksUnitChainsInstance) (s : List ℕ) :
    check (i, s) = true ↔ WellFormed i ∧
      (∀ a : Task i, (Finset.univ.filter fun b : Task i => s.getD b 0 = s.getD a 0).card ≤ 2) ∧
      (∀ a b : Task i, Prec i a b → s.getD a 0 < s.getD b 0) ∧
      (Finset.univ.filter fun a : Task i => deadline i a < s.getD a 0 + 1).card ≤ i.2.2 := by
  have hd (a : Task i) : i.1.getD a 0 = deadline i a := by simp [deadline]
  simp only [check, immediate, edge, Bool.and_eq_true, List.all_eq_true (l := i.2.1), all_range,
    length_filter_range, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, decide_eq_true_eq,
    ← imp_iff_not_or, ← Fin.ext_iff, hd]
  constructor
  · rintro ⟨⟨⟨⟨he, hp⟩, ht⟩, hcap⟩, hl⟩
    have ho : IsStrictOrder (Task i) (Prec i) :=
      { irrefl := fun a h => (hp a a h).false
        trans := fun a b c h h' => (ht a b c).1.1 ⟨h, h'⟩ }
    exact ⟨⟨he, ho, fun a b c h h' => (ht a b c).1.2 ⟨h, h'⟩,
      fun a b c h h' => (ht a b c).2 ⟨h, h'⟩⟩,
      hcap, hp, hl⟩
  · rintro ⟨⟨he, ho, hb, ha⟩, hcap, hp, hl⟩
    exact ⟨⟨⟨⟨he, hp⟩, fun a b c => ⟨⟨fun h => ho.trans a b c h.1 h.2,
      fun h => hb a b c h.1 h.2⟩, fun h => ha a b c h.1 h.2⟩⟩, hcap⟩, hl⟩

private theorem sound (i : TardyTasksUnitChainsInstance) (s : List ℕ) (h : check (i, s) = true) :
    WellFormed i ∧ TwoProcessorUnitChainsLateJobsFeasible i := by
  obtain ⟨hw, hcap, hp, hl⟩ := (check_iff i s).mp h
  refine ⟨hw, fun a => s.getD a 0, fun u => ?_, hp, hl⟩
  by_contra! hu
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hu)
  exact hu.not_ge ((Finset.mem_filter.mp ha).2 ▸ hcap a)

/-! ### Certificates of feasible instances -/

private theorem compact {i : TardyTasksUnitChainsInstance}
    (hf : TwoProcessorUnitChainsLateJobsFeasible i) :
    ∃ τ : Task i → ℕ, (∀ a, τ a < i.1.length) ∧
      (∀ a, (Finset.univ.filter fun b => τ b = τ a).card ≤ 2) ∧
      (∀ a b, Prec i a b → τ a < τ b) ∧
      (Finset.univ.filter fun a => deadline i a < τ a + 1).card ≤ i.2.2 := by
  obtain ⟨σ, hcap, hp, hd⟩ := hf
  let slots := Finset.univ.image σ
  let before := fun a => slots.filter fun u => u < σ a
  have hmem (a : Task i) : σ a ∈ slots := Finset.mem_image_of_mem σ (Finset.mem_univ a)
  have hle (a : Task i) : (before a).card ≤ σ a := by
    have hs : before a ⊆ Finset.range (σ a) := fun _ hx =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    simpa using Finset.card_le_card hs
  have hlt (a b : Task i) (hab : σ a < σ b) : (before a).card < (before b).card := by
    refine Finset.card_lt_card ⟨fun u hu => ?_, fun hsub => ?_⟩
    · obtain ⟨hu, hua⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨hu, hua.trans hab⟩
    · exact lt_irrefl _ (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hmem a, hab⟩))).2
  refine ⟨fun a => (before a).card, fun a => ?_, fun a => ?_, fun a b h => hlt a b (hp a b h), ?_⟩
  · have hs : before a ⊂ slots := ⟨Finset.filter_subset _ _, fun hsub =>
      lt_irrefl _ (Finset.mem_filter.mp (hsub (hmem a))).2⟩
    exact (Finset.card_lt_card hs).trans_le
      (Finset.card_image_le.trans (by simp [TardyTasksUnitChains.Task]))
  · refine (Finset.card_le_card
      (Finset.monotone_filter_right _ fun b _ h => ?_)).trans (hcap (σ a))
    exact le_antisymm (le_of_not_gt fun h' => (hlt a b h').ne h.symm)
      (le_of_not_gt fun h' => (hlt b a h').ne h)
  · refine (Finset.card_le_card (Finset.monotone_filter_right _ fun a _ h => ?_)).trans hd
    exact h.trans_le (Nat.succ_le_succ (hle a))

-- A well-formed feasible instance with an encoding of length `n` has a certificate that passes the
-- check and has an encoding of length at most `n (2 n + 1)`.
private theorem complete (i : TardyTasksUnitChainsInstance)
    (h : WellFormed i ∧ TwoProcessorUnitChainsLateJobsFeasible i) :
    ∃ s, check (i, s) = true ∧ (bitEncode s).length ≤
      (Polynomial.X * (2 * Polynomial.X + 1)).eval (bitEncode i).length := by
  obtain ⟨τ, hτ, hτ'⟩ := compact h.2
  have hget (a : Task i) : (List.ofFn τ).getD a 0 = τ a := by simp
  refine ⟨List.ofFn τ, (check_iff i _).mpr ⟨h.1, by simpa only [hget] using hτ'⟩, ?_⟩
  have hn : i.1.length ≤ (bitEncode i).length :=
    (PolyRaw.length_le_encode_list _).trans (PolyRaw.length_encode_fst_le i)
  refine (PolyRaw.length_encode_list_le _ (bitEncode i).length fun u hu => ?_).trans
    (by simpa using hn)
  obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hu
  rw [BinaryNatEncoding.length_bitEncode, Nat.size_le]
  exact ((hτ a).trans_le hn).trans Nat.lt_two_pow_self

/-- **TWO PARALLEL MACHINES, UNIT CHAINS, NUMBER OF LATE JOBS `P2|chains;p_i=1|ΣU_i` belongs to
NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorUnitChainsLateJobs_mem_NP :
    twoProcessorUnitChainsLateJobsDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ TwoProcessorUnitChainsLateJobsFeasible i)
    (polyCanonical_prod (polyCanonical_list cn)
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod (polyDecodable_list dn)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_list cn) (polyDecodable_list dn) (fun x => ?_) polyRaw_check sound _ complete
  unfold twoProcessorUnitChainsLateJobsDec
  cases bitDecode (α := TardyTasksUnitChainsInstance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitChainsLateJobs
