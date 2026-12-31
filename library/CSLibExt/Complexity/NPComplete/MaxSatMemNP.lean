/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MaxSatDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# MAXIMUM SATISFIABILITY belongs to NP

The certificate `T` lists variables set to true. On a decoded instance `(n, φ, K)`, `check`
tests that all variable indices are below `n` and that at least `K` clauses hold under `T`.
Filtering the clause list counts repeated clauses with their multiplicities.

For a well-formed instance with an assignment satisfying at least `K` clauses, `certificateOf`
keeps just the occurrences of variables the assignment sets to true. The list of all variable
occurrences is computable in polynomial time, so its encoding length gives a polynomial bound
on the encoded length of this witness, without enumerating all `n` variables.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaxSat

open MetaMathlibExt BitstringEncoding
open Cslib.Logic.LegacyPL
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- A literal `(x, b)` holds when `x` occurs in `T` exactly when `b` is true. -/
private def literalHolds (T : List ℕ) (l : ℕ × Bool) : Bool :=
  decide (l.1 ∈ T) == l.2

/-- Accept `(n, φ, K)` and `T` if every variable index in `φ` is below `n` and setting exactly
the variables in `T` to true satisfies at least `K` clauses of `φ`, counted with multiplicity. -/
private def check (i : MaxSatInstance) (T : List ℕ) : Bool :=
  i.2.1.all (fun c => c.all fun l => decide (l.1 < i.1)) &&
    decide (i.2.2 ≤ (i.2.1.filter fun c => c.any (literalHolds T)).length)

/-- **Soundness.** A passing certificate gives a well-formed instance with an assignment that
satisfies at least `K` of its clauses. -/
private theorem check_sound {i : MaxSatInstance} {T : List ℕ} (h : check i T = true) :
    WellFormed i ∧ MaxSatFeasible i := by
  obtain ⟨n, F, K⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hwf, hK⟩ := h
  refine ⟨hwf, List.ofFn fun x : Fin n => decide (x.val ∈ T), by simp,
    F.filter fun c => c.any (literalHolds T), List.filter_sublist, hK, ?_⟩
  intro c hc
  obtain ⟨hc, hholds⟩ := List.mem_filter.mp hc
  obtain ⟨l, hl, hlt⟩ := List.any_eq_true.mp hholds
  have hx : l.1 < n := hwf c hc l hl
  rw [CNFClause.satisfies_def]
  refine ⟨l, hl, ?_⟩
  simp only [literalHolds, beq_iff_eq] at hlt
  simp [List.getD_eq_getElem?_getD, hx, hlt]

/-- Keep the variable index of each literal of `F` whose variable `v` sets to true. -/
private def certificateOf (F : CNF) (v : ℕ → Bool) : List ℕ :=
  (F.flatten.map Prod.fst).filter v

/-- **Completeness.** A well-formed instance with an assignment that satisfies the clauses of a
sublist of length at least `K` passes the certificate of that assignment. -/
private theorem check_complete {i : MaxSatInstance} (hw : WellFormed i) {v : ℕ → Bool}
    {sub : CNF} (hsub : sub.Sublist i.2.1) (hK : i.2.2 ≤ sub.length)
    (hsat : ∀ c ∈ sub, CNFClause.Satisfies v c) : check i (certificateOf i.2.1 v) = true := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hw, hK.trans ?_⟩
  have h := hsub.filter (fun c => c.any (literalHolds (certificateOf i.2.1 v)))
  rw [List.filter_eq_self.mpr (fun c hc => ?_)] at h
  · exact h.length_le
  obtain ⟨l, hl, hv⟩ := CNFClause.satisfies_def.mp (hsat c hc)
  refine List.any_eq_true.mpr ⟨l, hl, ?_⟩
  have hocc : l.1 ∈ i.2.1.flatten.map Prod.fst :=
    List.mem_map_of_mem (List.mem_flatten.mpr ⟨c, hsub.subset hc, hl⟩)
  rw [literalHolds, beq_iff_eq, ← hv, Bool.eq_iff_iff, decide_eq_true_iff, certificateOf,
    List.mem_filter, and_iff_right hocc]

attribute [local fun_prop] PolyRaw.le

/-- **MAXIMUM SATISFIABILITY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem maxSat_mem_NP :
    maxSatDec ∈ Cslib.Complexity.NP := by
  classical
  have hvars : PolyRaw (fun i : MaxSatInstance => i.2.1.flatten.map Prod.fst) := by fun_prop
  obtain ⟨q, hq⟩ := hvars.length_bound
  have hcheck : PolyRaw (fun z : MaxSatInstance × List ℕ => check z.1 z.2) := by
    unfold check literalHolds
    simp only [Bool.beq_eq_decide_eq]
    fun_prop
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MaxSatFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list (polyCanonical_prod polyCanonical_nat
        polyCanonical_bool))) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        polyDecodable_bool))) polyDecodable_nat))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    ?_ hcheck (fun _ _ => check_sound) q ?_
  · intro x
    cases hx : bitDecode (α := MaxSatInstance) x <;> simp [maxSatDec, hx]
  · rintro i ⟨hw, assign, -, sub, hsub, hK, hsat⟩
    refine ⟨certificateOf i.2.1 (fun x => assign.getD x false), check_complete hw hsub hK hsat, ?_⟩
    exact (Cslib.Complexity.PolyTimeKit.length_bitEncode_sublist List.filter_sublist).trans (hq i)

end MetaMathlibExt.Complexity.NPComplete.MaxSat
