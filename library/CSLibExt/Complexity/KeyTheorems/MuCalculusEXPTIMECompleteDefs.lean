/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Satisfiability of the modal μ-calculus: definitions

Sources cited by the statement:
D. Kozen, "Results on the propositional μ-calculus", Theoretical Computer Science 27
(1983), 333-354; E. A. Emerson and C. S. Jutla, "Tree automata, μ-calculus and
determinacy", FOCS 1991, 368-377.
For the EXPTIME upper bound see E. A. Emerson and C. S. Jutla, "The complexity of
tree automata and logics of programs" (FOCS 1988; journal version 1999).
The result is formalized here. This formalisation makes no claim of independence or
priority.
-/
module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Logics.Modal.MuCalculusEncoding

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete

/-!
# Satisfiability of the modal μ-calculus: definitions

A closed μ-calculus formula over `ℕ` atoms is *satisfiable* when some Kripke model has a
world satisfying it under the empty environment. `muSat` quantifies over all Kripke
models (worlds ranging over an arbitrary type); the decision problem takes a formula's
token list (see `Cslib.Modal.MuCalculus.muTokens`) decoded from the input bitstring
and answers whether the decoded formula is closed and satisfiable
(`muCalculusSatDec`). The encoding has one token per connective, atom and variable; the
Cantor-paired Nat code `muCode` has exponential binary length and is not used here.

`CSLibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete` proves that this problem is
`EXP`-complete.
-/

/-- A closed μ-calculus formula is satisfiable: some Kripke model has a world
satisfying it under the empty environment. -/
def muSat (φ : Cslib.Modal.MuCalculus.MuFormula ℕ) : Prop :=
  ∃ (World : Type) (M : Cslib.Modal.KripkeModel World ℕ) (w : World),
    Cslib.Modal.MuCalculus.sat M (fun _ _ => False) φ w

open Classical in
/-- Satisfiability of the modal μ-calculus as a decision problem over bitstrings:
the input decodes to a formula token list, which decodes to a formula; the answer
is whether that formula is closed and satisfiable. -/
noncomputable def muCalculusSatDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := List ℕ) x with
  | some toks =>
    match Cslib.Modal.MuCalculus.muDecodeList toks with
    | some φ =>
      if Cslib.Modal.MuCalculus.MuFormula.Closed φ ∧ muSat φ then true else false
    | none => false
  | none => false

end MetaMathlibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete
