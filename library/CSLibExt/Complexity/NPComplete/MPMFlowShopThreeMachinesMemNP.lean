/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MPMFlowShopThreeMachinesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# NP membership for the three-machine multi-purpose flow shop

A certificate is a pair of stage-by-job tables: the start times and the machine choices. Missing
entries are read as zero and further entries are ignored. The check on the decoded instance and
certificate requires that the instance is well formed and that the tables, read at every stage and
job, form a schedule in which every operation completes by the bound.

If an instance is well formed and feasible, then the tables of a schedule that completes by the
bound pass the check, and the encoded length of this pair is at most a cubic polynomial in that of
the instance. The shared theorem on verifiers for decoded values then gives membership in NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MPMFlowShopThreeMachines

open BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Table := List (List ℕ)

/-! ### The check on decoded data -/

private def cell (t : Table) (p j : ℕ) : ℕ := (t.getD p []).getD j 0

-- Machine sets are compared as sets: one of two different ones has an element outside the other.
private def wellFormed (i : MPMFlowShopInstance) : Bool :=
  decide (0 < i.1.1) && i.1.2.1.all (fun l => decide (l.length = i.1.1)) &&
  decide (0 < i.1.2.2) && decide (i.2.length = i.1.1) &&
  i.2.all (fun l => !decide (l = []) && l.all fun m => decide (m < 3)) &&
  decide (i.2.Pairwise fun l l' =>
    (!(l.all (fun m => decide (m ∈ l')) && l'.all fun m => decide (m ∈ l))) = true)

-- The check of a table `s` of start times and a table `a` of machines, both by stage and job.
private def check : MPMFlowShopInstance × Table × Table → Bool
  | (((r, js, K), μ), s, a) =>
    wellFormed ((r, js, K), μ) &&
    (List.range μ.length).all fun p => (List.range js.length).all fun j =>
      decide (cell a p j ∈ μ.getD p []) && decide (cell s p j + cell js j p ≤ K) &&
      (!decide (p + 1 < μ.length) || decide (cell s p j + cell js j p ≤ cell s (p + 1) j)) &&
      (List.range μ.length).all fun q => (List.range js.length).all fun k =>
        (decide (p = q) && decide (j = k)) || !decide (cell a p j = cell a q k) ||
          decide (cell s p j + cell js j p ≤ cell s q k) ||
          decide (cell s q k + cell js k q ≤ cell s p j)

attribute [local fun_prop] PolyRaw.le PolyRaw.listPairwise in
private theorem polyRaw_check : PolyRaw check := by
  unfold check wellFormed cell
  fun_prop

/-! ### Correctness of the check -/

private theorem wellFormed_iff (i : MPMFlowShopInstance) : wellFormed i = true ↔ WellFormed i := by
  simp [wellFormed, WellFormed, MPMWellFormed, FlowShopScheduling.WellFormed, List.Nodup,
    List.pairwise_map, Finset.Subset.antisymm_iff, Finset.subset_iff, or_iff_not_imp_left,
    and_assoc]

private theorem check_iff (i : MPMFlowShopInstance) (s a : Table) : check (i, s, a) = true ↔
    WellFormed i ∧ IsMPMFlowShopSchedule i (fun p j => cell s p j) (fun p j => cell a p j) ∧
      ∀ (p : Fin i.1.1) (j : Fin i.1.2.1.length),
        cell s p j + FlowShopScheduling.len i.1 p j ≤ i.1.2.2 := by
  obtain ⟨⟨r, js, K⟩, μ⟩ := i
  rw [check, Bool.and_eq_true, wellFormed_iff]
  refine and_congr_right fun hw => ?_
  obtain rfl : μ.length = r := hw.2.1
  have hl (p j) : FlowShopScheduling.len (μ.length, js, K) p j = cell js j p := rfl
  simp only [IsMPMFlowShopSchedule, machineSet, hl, List.all_eq_true, List.mem_range,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, Fin.forall_iff, ne_eq, Prod.mk.injEq, Fin.mk.injEq]
  grind

/-! ### Certificates of feasible instances -/

private def table {m n : ℕ} (f : Fin m → Fin n → ℕ) : Table :=
  List.ofFn fun p => List.ofFn (f p)

private theorem cell_table {m n : ℕ} (f : Fin m → Fin n → ℕ) (p : Fin m) (j : Fin n) :
    cell (table f) p j = f p j := by
  simp [cell, table]

private theorem length_table {m n N : ℕ} (hm : m ≤ N) (hn : n ≤ N) (f : Fin m → Fin n → ℕ)
    (hf : ∀ p j, (bitEncode (f p j)).length ≤ N) :
    (bitEncode (table f)).length ≤ N * (2 * (N * (2 * N + 1)) + 1) := by
  refine (PolyRaw.length_encode_list_le _ (N * (2 * N + 1)) fun l hl => ?_).trans
    (Nat.mul_le_mul_right _ (by simpa [table] using hm))
  obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hl
  refine (PolyRaw.length_encode_list_le _ N fun x hx => ?_).trans
    (Nat.mul_le_mul_right _ (by simpa using hn))
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
  exact hf p j

private noncomputable def budget : Polynomial ℕ :=
  3 * (Polynomial.X * (2 * (Polynomial.X * (2 * Polynomial.X + 1)) + 1)) + 1

-- A well-formed feasible instance has a certificate that passes the check and has an encoding of
-- length at most the value of `budget` at the length of the encoding of the instance.
private theorem complete (i : MPMFlowShopInstance)
    (h : WellFormed i ∧ MPMFlowShopThreeMachinesFeasible i) :
    ∃ c, check (i, c) = true ∧ (bitEncode c).length ≤ budget.eval (bitEncode i).length := by
  obtain ⟨hw, s, a, hs, hd⟩ := h
  refine ⟨(table s, table a), (check_iff i _ _).mpr ?_, ?_⟩
  · simp only [cell_table]
    exact ⟨hw, hs, hd⟩
  have hi := PolyRaw.length_encode_prod i
  have hf := PolyRaw.length_encode_prod i.1
  have hr := PolyRaw.length_encode_prod i.1.2
  have hm := PolyRaw.length_le_encode_list i.2
  have hn := PolyRaw.length_le_encode_list i.1.2.1
  rw [hw.2.1] at hm
  have h₁ := length_table (N := (bitEncode i).length) (by omega) (by omega) s fun p j => by
    have := PolyRaw.length_encode_nat_mono ((Nat.le_add_right _ _).trans (hd p j))
    omega
  have h₂ := length_table (N := (bitEncode i).length) (by omega) (by omega) a fun p j => by
    have := PolyRaw.length_encode_mem_le (hs.1 p j)
    have := PolyRaw.length_encode_getD_le i.2 p []
    rw [machineSet, PolyRaw.encode_nil, List.length_nil] at *
    omega
  rw [PolyRaw.length_encode_prod]
  simp only [budget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one]
  omega

/-- **MULTI-PURPOSE MACHINE FLOW SHOP WITH THREE MACHINES (`FMPM3||C_max`) belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem mpmFlowShopThreeMachines_mem_NP :
    mpmFlowShopThreeMachinesDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have ct := polyCanonical_list (polyCanonical_list cn)
  have dt := polyDecodable_list (polyDecodable_list dn)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MPMFlowShopThreeMachinesFeasible i)
    (polyCanonical_prod (polyCanonical_prod cn (polyCanonical_prod ct cn)) ct)
    (polyDecodable_prod (polyDecodable_prod dn (polyDecodable_prod dt dn)) dt)
    (polyCanonical_prod ct ct) (polyDecodable_prod dt dt) (fun x => ?_) polyRaw_check
    (fun i c h => ?_) _ complete
  · unfold mpmFlowShopThreeMachinesDec
    cases bitDecode (α := MPMFlowShopInstance) x <;> simp
  · obtain ⟨hw, hs, hd⟩ := (check_iff i _ _).mp h
    exact ⟨hw, _, _, hs, hd⟩

end MetaMathlibExt.Complexity.NPComplete.MPMFlowShopThreeMachines
