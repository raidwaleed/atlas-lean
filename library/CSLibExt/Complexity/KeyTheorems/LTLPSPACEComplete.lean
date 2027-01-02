/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Complexity.KeyTheorems.LTLPSPACEDefs
import CSLibExt.Complexity.KeyTheorems.LTLPSPACE.ModelCheckSearch
import CSLibExt.Complexity.KeyTheorems.LTLPSPACE.RunFormula
import CSLibExt.Complexity.KeyTheorems.LTLPSPACE.TokenScan
import CSLibExt.Complexity.KeyTheorems.LTLPSPACE.WordSpelling
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Satisfiability, validity and model checking of LTL are PSPACE-complete

The three decision problems of `CSLibExt.Complexity.KeyTheorems.LTLPSPACEDefs` take an LTL formula
over atoms in `ℕ`, given by its linear-size token encoding (`Cslib.LTL.Formula.tokens`), and, for
model checking, a finite Kripke structure. The main result, `ltl_pspace_complete`, is membership in
`PSPACE` plus hardness under polynomial many-one reductions for each of them. For model checking
this is the combined complexity (program and formula both part of the input); it follows from
the specification-complexity hardness and the space bound of Vardi's Theorem 25.

Neither Sistla and Clarke's paper nor Vardi's was read by this proof's authors, so how it relates to
their proofs cannot be said here. This proof makes no claim of independence or priority.

## References

* M. Y. Vardi, "An automata-theoretic approach to linear temporal logic", in *Logics for
  Concurrency: Structure versus Automata*, LNCS 1043, Springer, 1996, pp. 238-266,
  Theorems 24 and 25 (author's posted version `banff94rj.pdf`).
* A. P. Sistla and E. M. Clarke, "The complexity of propositional linear temporal logics",
  *J. ACM* 32 (1985), 733-749.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.LTLPSPACEComplete

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.LTL Cslib.LTL.Word

private theorem ltlSatDec_encode (φ : Formula ℕ) : ltlSatDec (bitEncode φ.tokens) = true ↔
    Satisfiable (fun (s : Set ℕ) a => a ∈ s) φ := by
  simp [ltlSatDec, Formula.decodeList_tokens]

private theorem ltlValidDec_encode (φ : Formula ℕ) : ltlValidDec (bitEncode φ.tokens) = true ↔
    Valid (fun (s : Set ℕ) a => a ∈ s) φ := by
  simp [ltlValidDec, Formula.decodeList_tokens]

-- Satisfiability by one query to validity of the negation, and a check of the input.
private theorem exists_sat_to_valid : ∃ (f : List Bool → List Bool) (g : List Bool → Bool),
    PolyRaw f ∧ PolyRaw g ∧ ∀ x, ltlSatDec x = (g x && !ltlValidDec (f x)) := by
  let n (l : List ℕ) : List Bool := bitEncode (Nat.pair 2 0 :: l)
  have hn : PolyRaw n := ((PolyRaw.const (Nat.pair 2 0)).cons .id).comp
    ⟨bitEncode, PHCollapse.polyEncode, fun _ => rfl⟩
  have hc := polyCanonical_list polyCanonical_nat
  have hd := FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat
  refine ⟨fun x => (bitDecode (α := List ℕ) x).elim [] n,
    fun x => (bitDecode (α := List ℕ) x).elim false isFormula,
    .of_bits (PolyRaw.decodeElim hc hd hn _),
    .of_bits (PolyRaw.decodeElim hc hd polyIsFormula _), fun x => ?_⟩
  change _ = ((bitDecode (α := List ℕ) x).elim false isFormula &&
    !ltlValidDec ((bitDecode (α := List ℕ) x).elim [] n))
  cases hx : bitDecode (α := List ℕ) x with
  | none => simp [ltlSatDec, hx]
  | some l =>
    by_cases hl : isFormula l = true
    · obtain ⟨φ, rfl⟩ := (isFormula_iff l).mp hl
      have h : ltlSatDec x = ltlSatDec (bitEncode φ.tokens) := by
        simp only [ltlSatDec, hx, bitDecode_bitEncode]
      have h' := ltlValidDec_encode (.not φ)
      have hs : Valid (fun (s : Set ℕ) a => a ∈ s) (.not φ) ↔
          ¬ Satisfiable (fun (s : Set ℕ) a => a ∈ s) φ := by
        simp [Valid, Satisfiable, Satisfies.not_iff]
      rw [Option.elim_some, Option.elim_some, hl, Bool.true_and, h, Bool.eq_iff_iff,
        ltlSatDec_encode, Bool.not_eq_true', Bool.eq_false_iff]
      exact ((not_congr (h'.trans hs)).trans not_not).symm
    · simp [ltlSatDec, hx, decodeList_eq_none hl, hl]

-- Hardness of satisfiability and of validity.
private theorem hard_ltlSatDec {L : DecisionProblem} (hL : L ∈ PSPACE) :
    Cslib.CookLevin.PolyManyOneRed L ltlSatDec := by
  obtain ⟨F, hF, h⟩ := exists_run_formula hL true
  refine ⟨fun x => bitEncode (F x).tokens, hF.isPolyTime.comp PHCollapse.polyEncode, fun x => ?_⟩
  rw [Bool.eq_iff_iff, ltlSatDec_encode, h]

private theorem hard_ltlValidDec {L : DecisionProblem} (hL : L ∈ PSPACE) :
    Cslib.CookLevin.PolyManyOneRed L ltlValidDec := by
  obtain ⟨F, hF, h⟩ := exists_run_formula hL false
  refine ⟨fun x => bitEncode (Formula.not (F x)).tokens,
    ((PolyRaw.const (Nat.pair 2 0)).cons hF).isPolyTime.comp PHCollapse.polyEncode, fun x => ?_⟩
  rw [Bool.eq_iff_iff, ltlValidDec_encode, valid_iff_not_satisfiable_not]
  have h' := h x
  have hn : Satisfiable (fun (s : Set ℕ) a => a ∈ s) (.not (.not (F x))) ↔
      Satisfiable (fun (s : Set ℕ) a => a ∈ s) (F x) := by
    simp [Satisfiable, Word.Satisfies.not_iff]
  rw [hn, h', Bool.not_eq_false]

/-- **Satisfiability, validity and model checking of LTL are PSPACE-complete.** Each of the
three problems, with the formula given by its linear-size token encoding, is in `PSPACE` and
every `PSPACE` problem reduces to it in polynomial time (Sistla and Clarke, J. ACM 1985; Vardi,
"An automata-theoretic approach to linear temporal logic", LNCS 1043, 1996, Theorem 24 for
satisfiability and validity, Theorem 25 for model checking). -/
theorem ltl_pspace_complete :
    (ltlSatDec ∈ PSPACE ∧ ∀ L : DecisionProblem,
      L ∈ PSPACE → Cslib.CookLevin.PolyManyOneRed L ltlSatDec) ∧
    (ltlValidDec ∈ PSPACE ∧ ∀ L : DecisionProblem,
      L ∈ PSPACE → Cslib.CookLevin.PolyManyOneRed L ltlValidDec) ∧
    (ltlModelCheckDec ∈ PSPACE ∧ ∀ L : DecisionProblem,
      L ∈ PSPACE → Cslib.CookLevin.PolyManyOneRed L ltlModelCheckDec) := by
  obtain ⟨R, hR, h⟩ := exists_valid_to_modelCheck
  obtain ⟨f, g, hf, hg, h'⟩ := exists_sat_to_valid
  refine ⟨⟨?_, fun _ => hard_ltlSatDec⟩, ⟨?_, fun _ => hard_ltlValidDec⟩, ⟨?_, fun L hL => ?_⟩⟩
  · exact mem_PSPACE_of_modelCheck (hf.comp hR) (g := fun q => g q.1 && !q.2)
      ((PolyRaw.fst.comp hg).and_comp PolyRaw.snd.not_comp) fun x => by rw [h', h]
  · exact mem_PSPACE_of_modelCheck hR (g := fun q => q.2) .snd h
  · exact mem_PSPACE_of_modelCheck .id (g := fun q => q.2) .snd fun _ => rfl
  · obtain ⟨f, hf, hL⟩ := hard_ltlValidDec hL
    exact ⟨fun x => R (f x), hf.comp hR.isPolyTime, fun x => (hL x).trans (h _)⟩

end MetaMathlibExt.Complexity.KeyTheorems.LTLPSPACEComplete
