/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MinTwoSatDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Algorithms.SAT.DPLL.Solver
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# MINIMUM 2-SATISFIABILITY belongs to NP

On a decoded instance `(n, φ, K)`, the verifier sets exactly the variables in a list `T` to true.
It checks that each clause has at most two literals, that every variable index in `φ` is below `n`,
and that at most `K` clause positions are satisfied. Repeated clauses count separately.

If the instance is well formed and an assignment of variables `0, …, n - 1` satisfies at most `K`
clauses, filtering the variable occurrences in `φ` to those set to true gives a list `T` that
passes the check. Its encoding is no longer than the encoding of the full list of occurrences,
which a raw polynomial-time map computes from the instance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinTwoSat

open MetaMathlibExt BitstringEncoding
open Cslib.Logic.LegacyPL
open Cslib.Algorithms.SAT.DPLL (clauseSatisfied clauseSatisfied_eq_true_iff)
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- The positions of clauses satisfied when exactly the variables in `T` are true. -/
private def satisfiedIndices (φ : CNF) (T : List ℕ) : List ℕ :=
  (List.range φ.length).filter fun j => clauseSatisfied (fun x => decide (x ∈ T)) (φ.getD j [])

private theorem mem_satisfiedIndices {φ : CNF} {T : List ℕ} {j : ℕ} (hj : j < φ.length)
    {v : ℕ → Bool} (h : ∀ c ∈ φ, ∀ l ∈ c, decide (l.1 ∈ T) = v l.1) :
    j ∈ satisfiedIndices φ T ↔ CNFClause.Satisfies v (φ.getD j []) := by
  simp only [satisfiedIndices, List.mem_filter, List.mem_range, hj, true_and,
    List.getD_eq_getElem _ _ hj, clauseSatisfied_eq_true_iff, CNFClause.satisfies_def]
  exact exists_congr fun l => and_congr_right fun hl => by rw [h _ (List.getElem_mem hj) l hl]

/-- A clause has at most two literals, each with a variable below `n`. -/
private def clauseOk (n : ℕ) (c : CNFClause) : Bool :=
  decide (c.length ≤ 2) && c.all fun l => decide (l.1 < n)

/-- Check well-formedness and whether setting exactly the variables in `T` to true satisfies at
most `K` clauses of the decoded instance `(n, φ, K)`. -/
private def check (i : MinTwoSatInstance) (T : List ℕ) : Bool :=
  i.2.1.all (clauseOk i.1) && decide ((satisfiedIndices i.2.1 T).length ≤ i.2.2)

private theorem check_sound {i : MinTwoSatInstance} {T : List ℕ} (h : check i T = true) :
    WellFormed i ∧ MinTwoSatFeasible i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, clauseOk] at h
  have hw : WellFormed i := h.1
  refine ⟨hw, (List.range i.1).map (fun x => decide (x ∈ T)), by simp,
    (satisfiedIndices i.2.1 T).toFinset, ?_, (List.toFinset_card_le _).trans h.2, ?_⟩
  · intro j hj
    exact Finset.mem_range.mpr (List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hj)).1)
  · intro j hj
    rw [List.mem_toFinset]
    refine (mem_satisfiedIndices hj ?_).symm
    intro c hc l hl
    simp [List.getD_eq_getElem?_getD, (hw c hc).2 l hl]

attribute [local fun_prop] PolyRaw.le

private theorem checkPoly : PolyRaw (fun z : MinTwoSatInstance × List ℕ => check z.1 z.2) := by
  unfold check clauseOk satisfiedIndices
  simp only [clauseSatisfied, Bool.beq_eq_decide_eq]
  fun_prop

/-- **MINIMUM 2-SATISFIABILITY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minTwoSat_mem_NP :
    minTwoSatDec ∈ Cslib.Complexity.NP := by
  have hvars : PolyRaw (fun i : MinTwoSatInstance => i.2.1.flatMap fun c => c.map Prod.fst) := by
    fun_prop
  obtain ⟨q, hq⟩ := hvars.length_bound
  have hφ := polyCanonical_list (polyCanonical_list (polyCanonical_prod polyCanonical_nat
    polyCanonical_bool))
  have dφ := polyDecodable_list (polyDecodable_list (polyDecodable_prod polyDecodable_nat
    polyDecodable_bool))
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MinTwoSatFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hφ polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod dφ polyDecodable_nat))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    (fun x => ?_) checkPoly (fun _ _ => check_sound) q ?_
  · cases hx : bitDecode (α := MinTwoSatInstance) x <;> simp [minTwoSatDec, hx]
  · rintro i ⟨hw, assign, -, S, -, hcard, hsat⟩
    let T := (i.2.1.flatMap fun c => c.map Prod.fst).filter fun x => assign.getD x false
    refine ⟨T, ?_, (Cslib.Complexity.PolyTimeKit.length_bitEncode_sublist
      List.filter_sublist).trans (hq i)⟩
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, clauseOk]
    refine ⟨hw, ?_⟩
    have hnodup : (satisfiedIndices i.2.1 T).Nodup := List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    refine (Finset.card_le_card fun j hj => ?_).trans hcard
    have hmem := List.mem_toFinset.mp hj
    have hj' := List.mem_range.mp (List.mem_filter.mp hmem).1
    refine (hsat j hj').mp ((mem_satisfiedIndices hj' ?_).mp hmem)
    intro c hc l hl
    have hl' : l.1 ∈ i.2.1.flatMap (fun c => c.map Prod.fst) :=
      List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨l, hl, rfl⟩⟩
    simp [T, hl']

end MetaMathlibExt.Complexity.NPComplete.MinTwoSat
