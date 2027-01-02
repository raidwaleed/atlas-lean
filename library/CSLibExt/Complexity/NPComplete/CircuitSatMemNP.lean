/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.CircuitSatDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# CIRCUIT SAT belongs to NP

The number `n` of variables is written in binary, so an assignment to all of them can be
exponentially longer than the instance. The certificate is therefore sparse: a list `T` of the
variables set to true. The check asks that the instance is well formed and that its last gate has
the value true when a variable `r < n` takes the value `r ∈ T`.

The main steps:

* `sparseEval_eq`: evaluating the gates with `T` gives the values of `EvalCircuit` on an
  assignment of length `n` that agrees with `T` on the variables that the gates name.
* `polyRaw_check`: the check is polynomial-time, since evaluation adds one value per gate.
* `circuitSat_mem_NP`: CIRCUIT SAT belongs to NP. For a satisfying assignment, the certificate
  lists the variables that the gates name and the assignment sets to true. Its encoding is no
  longer than that of the list of gates (`length_encode_filter_le`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CircuitSat

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

theorem length_evalCircuit (assign : List Bool) (gs : List (ℕ × ℕ × ℕ)) :
    (EvalCircuit assign gs).length = gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih => simpa [EvalCircuit, List.foldl_append] using ih

/-- The value of the input `r` of an instance with `n` variables: whether `r ∈ T` for a variable
`r < n`, and otherwise the value of gate `r - n` in the list `vals`, or false if there is none. -/
private def sparseRef (n : ℕ) (T : List ℕ) (vals : List Bool) (r : ℕ) : Bool :=
  if r < n then decide (r ∈ T) else vals.getD (r - n) false

/-- The value of the gate `(o, a, b)`, computed as in `GateValue` from the values that `sparseRef`
gives its inputs; a gate with `o = 3` and `a ≥ n` has the value false. -/
private def sparseGate (n : ℕ) (T : List ℕ) (vals : List Bool) (g : ℕ × ℕ × ℕ) : Bool :=
  if g.1 = 0 then sparseRef n T vals g.2.1 && sparseRef n T vals g.2.2
  else if g.1 = 1 then sparseRef n T vals g.2.1 || sparseRef n T vals g.2.2
  else if g.1 = 2 then !sparseRef n T vals g.2.1
  else if g.1 = 3 then decide (g.2.1 < n) && sparseRef n T vals g.2.1
  else decide (g.1 = 4)

/-- The values of the gates, in order, when a variable `r < n` is true exactly when `r ∈ T`. -/
private def sparseEval (n : ℕ) (T : List ℕ) (gates : List (ℕ × ℕ × ℕ)) : List Bool :=
  gates.foldl (fun vals g => vals ++ [sparseGate n T vals g]) []

/-- If an assignment of length `n` gives every variable `r < n` among the inputs `a` and `b` of the
gates `(o, a, b)` the value `r ∈ T`, then evaluation with `T` is evaluation under the assignment.
-/
private theorem sparseEval_eq {n : ℕ} {T : List ℕ} {gates : List (ℕ × ℕ × ℕ)} {assign : List Bool}
    (hlen : assign.length = n) (hT : ∀ g ∈ gates, ∀ r ∈ [g.2.1, g.2.2], r < n →
      decide (r ∈ T) = assign.getD r false) :
    sparseEval n T gates = EvalCircuit assign gates := by
  refine List.foldl_ext _ _ _ fun vals g hg => ?_
  have href : ∀ r ∈ [g.2.1, g.2.2], sparseRef n T vals r = CircuitRef assign vals r :=
    fun r hr => by
      unfold sparseRef CircuitRef
      rw [hlen]
      split
      · exact hT g hg r hr ‹_›
      · rfl
  have ha := href g.2.1 (by simp)
  have hb := href g.2.2 (by simp)
  obtain ⟨o, a, b⟩ := g
  match o with
  | 0 | 1 | 2 | 4 | _ + 5 => simp_all [sparseGate, GateValue]
  | 3 =>
    simp only [sparseGate, GateValue, ha, CircuitRef, hlen]
    by_cases h : a < n <;> simp [h, List.getD_eq_getElem?_getD, hlen]

/-- The check of a list `T` of natural numbers against an instance with `n` variables: the instance
is well formed, and its last gate has the value true when a variable `r < n` is true exactly when
`r ∈ T`. -/
private def check (z : CircuitSatInstance × List ℕ) : Bool :=
  (z.1.2.zipIdx.all fun p => decide (p.1.1 < 6) &&
    (!(decide (p.1.1 = 0) || decide (p.1.1 = 1)) ||
      decide (p.1.2.1 < z.1.1 + p.2) && decide (p.1.2.2 < z.1.1 + p.2)) &&
    (!decide (p.1.1 = 2) || decide (p.1.2.1 < z.1.1 + p.2)) &&
    (!decide (p.1.1 = 3) || decide (p.1.2.1 < z.1.1))) &&
  (sparseEval z.1.1 z.2 z.1.2).getD ((sparseEval z.1.1 z.2 z.1.2).length - 1) false

private theorem check_iff (z : CircuitSatInstance × List ℕ) : check z = true ↔
    WellFormed z.1 ∧ (sparseEval z.1.1 z.2 z.1.2).getLast? = some true := by
  rw [check, Bool.and_eq_true, List.all_eq_true, List.getLast?_eq_getElem?,
    List.getD_eq_getElem?_getD]
  refine and_congr (forall₂_congr fun p _ => ?_) (by simp [Option.getD_eq_iff])
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not]
  omega

private theorem polyRaw_check : PolyRaw check := by
  have he : PolyRaw fun z : CircuitSatInstance × List ℕ => sparseEval z.1.1 z.2 z.1.2 := by
    refine PolyRaw.foldl_delimit (c := fun _ => []) (l := fun z => z.1.2)
      (f := fun p : (CircuitSatInstance × List ℕ) × List Bool × ℕ × ℕ × ℕ =>
        p.2.1 ++ [sparseGate p.1.1.1 p.1.2 p.2.1 p.2.2]) (by fun_prop) (by fun_prop)
      (by unfold sparseGate sparseRef; fun_prop) fun _ _ _ => ?_
    simp only [PolyRaw.encode_append, PolyRaw.encode_cons, PolyRaw.encode_nil, PolyRaw.encode_bool,
      PolyRaw.encode_prod, List.length_append, length_delimit, List.length_cons, List.length_nil]
    omega
  unfold check
  fun_prop

/-- The list of the inputs `a` and `b` of the gates `(o, a, b)` of a list, restricted to the inputs
that pass a test `p`, has an encoding no longer than that of the list of gates. -/
private theorem length_encode_filter_le (p : ℕ → Bool) (gates : List (ℕ × ℕ × ℕ)) :
    (bitEncode ((gates.flatMap fun g => [g.2.1, g.2.2]).filter p)).length ≤
      (bitEncode gates).length := by
  induction gates with
  | nil => rfl
  | cons g gates ih =>
    rw [List.flatMap_cons, List.filter_append, PolyRaw.encode_append, PolyRaw.encode_cons]
    cases ha : p g.2.1 <;> cases hb : p g.2.2 <;>
      simp [ha, hb, PolyRaw.encode_cons, PolyRaw.encode_nil, PolyRaw.encode_prod] <;> omega

/-- **CIRCUIT SAT belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem circuitSat_mem_NP :
    circuitSatDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ CircuitSatFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list
      (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
        polyCanonical_nat))))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
        polyDecodable_nat))))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    (fun x => ?_) polyRaw_check (fun ⟨n, gates⟩ T h => ?_) Polynomial.X
    fun ⟨n, gates⟩ ⟨hw, assign, hlen, hsat⟩ => ?_
  · cases hx : bitDecode (α := CircuitSatInstance) x <;> simp [circuitSatDec, hx]
  · obtain ⟨hw, hl⟩ := (check_iff _).mp h
    refine ⟨hw, (List.range n).map fun r => decide (r ∈ T), by simp, ?_⟩
    rwa [← sparseEval_eq (n := n) (T := T) (by simp) fun _ _ r _ hr => by
      simp [List.getD_eq_getElem?_getD, hr]]
  · refine ⟨(gates.flatMap fun g => [g.2.1, g.2.2]).filter fun r => assign.getD r false,
      (check_iff _).mpr ⟨hw, ?_⟩, ?_⟩
    · rwa [sparseEval_eq hlen fun g hg r hr _ => ?_]
      simp only [List.mem_filter, List.mem_flatMap, Bool.decide_and, Bool.decide_eq_true]
      simp only [show ∃ g ∈ gates, r ∈ [g.2.1, g.2.2] from ⟨g, hg, hr⟩, decide_true, Bool.true_and]
    · rw [Polynomial.eval_X, PolyRaw.encode_pair, List.length_append]
      exact (length_encode_filter_le _ gates).trans (Nat.le_add_left _ _)

end MetaMathlibExt.Complexity.NPComplete.CircuitSat
