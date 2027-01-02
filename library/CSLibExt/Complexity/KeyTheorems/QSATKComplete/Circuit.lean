/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.QSATKComplete.Defs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryAddresses
import CSLibExt.Computability.Complexity.PolyTimeCircuits.Uniform
import CSLibExt.Computability.Complexity.PolyTimeCircuits
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# Polynomial-time compilation of a predicate into a QBF matrix

A single fixed machine works for all inputs. The first argument is built into the initial
row. Only the bits of the second argument occur as variables, with no tableau witnesses.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.QSATKComplete

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.Classes Cslib.Complexity.NisanWigderson
open Cslib.Complexity.PolyTimeCircuits Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.CookLevin.Situation Cslib.Complexity.DenseSAT

variable {n : ℕ} {C : List (ACGate n)}

private theorem valid_pairs (h : WellFormedCircuit C) :
    qbfCircuitWellFormed (C.map acGateToPair) := by
  intro j hj r hr ht
  simp only [List.getElem_map] at hr ht
  rw [List.length_map] at hj
  apply h j hj r
  generalize C[j] = g at hr ht ⊢
  cases g <;> simp_all [acGateToPair, gateInputs]

private theorem vars_pairs : ∀ v ∈ qbfCircuitVars (C.map acGateToPair), v < n := by
  intro v hv
  obtain ⟨g, hg, hv⟩ := List.mem_flatMap.mp hv
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp hg
  cases g <;> simp [acGateToPair] at hv
  subst v
  exact Fin.isLt _

private theorem eval_pairs (hc : IsModFree C) (a : ℕ → Bool) :
    qbfCircuitEval (C.map acGateToPair) a = circuitEval C (fun i => a i.val) := by
  unfold qbfCircuitEval circuitEval
  rw [List.foldl_map]
  suffices ∀ vs : List Bool,
      C.foldl (fun bs g => bs ++ [qbfGateEval bs a (acGateToPair g)]) vs =
      C.foldl (fun bs g => bs ++ [gateValue bs (fun i => a i.val) g]) vs from this []
  intro vs
  induction C generalizing vs with
  | nil => rfl
  | cons g C ih =>
    have hm := hc g List.mem_cons_self
    rw [List.foldl_cons, List.foldl_cons, ih (fun z hz => hc z (List.mem_cons_of_mem _ hz))]
    have h : qbfGateEval vs a (acGateToPair g) = gateValue vs (fun i => a i.val) g := by
      cases g with
      | const b => cases b <;> rfl
      | modGate => exact hm.elim
      | _ => rfl
    rw [h]

/-- For a polynomial-time predicate on a pair of words and a unary polynomial-time width,
produce in polynomial time a well-formed matrix with variables below that width. On every
assignment the last gate returns the predicate on the input and the word of assigned bits. -/
public theorem exists_matrix {R : List Bool × List Bool → Bool} (hR : IsPolyTime R)
    {m : List Bool → ℕ} (hm : UPoly m) :
    ∃ A : List Bool → List QBFMatrixGate, IsPolyTime A ∧ ∀ x,
      (∀ v ∈ qbfCircuitVars (A x), v < m x) ∧ qbfCircuitWellFormed (A x) ∧
      ∀ a, (qbfCircuitEval (A x) a).getLast? =
        some (R (x, List.ofFn fun i : Fin (m x) => a i.val)) := by
  obtain ⟨h⟩ := hR
  refine ⟨fun x => (machineCircuit h x (m x)).map acGateToPair, ?_, fun x => ?_⟩
  · let M := h.tm
    let E := Enc.ofFinTM2 M
    have hp : IsPolyTime fun x => Converter.encFst x ++ [false] := by
      refine isPolyTime_congr (PHCollapse.polyEncode.comp StreamScan.polyDelimit) fun x => ?_
      rw [Function.comp_apply, Converter.bitEncode_list, Converter.delimit_eq,
        Converter.flatMap_delimit_encSnd]
    have hn := (((upoly_const 6).mul (upoly_length isPolyTime_bits_id)).add
      (upoly_const 1)).add ((upoly_const 3).mul hm)
    have ht := hn.evalPolynomial h.time
    have hh := (hn.add ((ht.add (upoly_const 1)).mul (upoly_const (depth M)))).add
      (upoly_const 1)
    have ho := ((upoly_const E.A0).add ((((upoly_const (E.kc M.k₁)).mul hh).add
      (upoly_const 0)).mul (upoly_const E.g))).add
        (upoly_const (E.enc M.k₁ (h.outputAlphabet.invFun true)))
    exact Tableau.isPolyTime_circuit E h.inputAlphabet.invFun hh hm hp ht ho
  · obtain ⟨hc, he⟩ := machineCircuit_spec h x (m x)
    refine ⟨vars_pairs, valid_pairs hc.1, fun a => ?_⟩
    rw [eval_pairs hc.2, he]

end MetaMathlibExt.Complexity.KeyTheorems.QSATKComplete
