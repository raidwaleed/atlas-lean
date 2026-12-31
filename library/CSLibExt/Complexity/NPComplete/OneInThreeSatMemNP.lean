/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.OneInThreeSatDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# 1-IN-3-SAT belongs to NP

`oneInThreeSat_mem_NP` proves that 1-IN-3-SAT belongs to NP. A certificate for an instance
$(n, \varphi)$ is a list $T$ of literals, and stands for the assignment that makes a variable true
exactly when it is the variable of some literal in $T$. The verifier checks that every clause of
$\varphi$ has three literals, all over variables below $n$, and that exactly one position of the
clause holds a literal true under this assignment.

The number $n$ is written in binary, so a list of all $n$ truth values can be exponentially longer
than the instance. For an assignment that makes exactly one position of every clause true, the
literals of $\varphi$ over true variables form a certificate that the verifier accepts when
$(n, \varphi)$ is well formed, and its encoding is no longer than that of $\varphi$.
-/

namespace MetaMathlibExt.Complexity.NPComplete.OneInThreeSat

open MetaMathlibExt.BitstringEncoding Cslib.Logic.LegacyPL
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

-- The truth value of the variable `x` in the assignment that the list `t` of literals stands for.
private def val (t : CNFClause) (x : ℕ) : Bool := t.any fun m => decide (m.1 = x)

private def check (i : OneInThreeSatInstance) (t : CNFClause) : Bool :=
  i.2.all fun c => (decide (c.length = 3) && c.all fun l => decide (l.1 < i.1)) &&
    decide ((c.filter fun l => decide (val t l.1 = l.2)).length = 1)

private theorem check_iff {i : OneInThreeSatInstance} {t : CNFClause} :
    check i t = true ↔ WellFormed i ∧
      ∀ c ∈ i.2, (c.filter fun l => decide (val t l.1 = l.2)).length = 1 := by
  simp only [check, WellFormed, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, forall_and]

-- A clause of three literals has exactly one true position under `v` exactly when one literal is
-- left after removing those false under `w`, for `v` and `w` that agree on the clause's variables.
private theorem exactlyOne_iff {v w : ℕ → Bool} {c : CNFClause} (hc : c.length = 3)
    (h : ∀ l ∈ c, v l.1 = w l.1) :
    (∃ k < c.length, CNFLiteral.Satisfies v (c.getD k (0, false)) ∧
      ∀ j < c.length, CNFLiteral.Satisfies v (c.getD j (0, false)) → j = k) ↔
      (c.filter fun l => decide (w l.1 = l.2)).length = 1 := by
  have he : (c.filter fun l => decide (w l.1 = l.2)) = c.filter fun l => decide (v l.1 = l.2) :=
    List.filter_congr fun l hl => by rw [h l hl]
  rw [he]
  obtain ⟨l₀, l₁, l₂, rfl⟩ := List.length_eq_three.mp hc
  simp only [List.length_cons, List.length_nil, Nat.exists_lt_succ_left, Nat.forall_lt_succ_left,
    List.getD_cons_zero, List.getD_cons_succ, CNFLiteral.Satisfies, List.filter_cons]
  by_cases h₀ : v l₀.1 = l₀.2 <;> by_cases h₁ : v l₁.1 = l₁.2 <;> by_cases h₂ : v l₂.1 = l₂.2 <;>
    simp [h₀, h₁, h₂]

private theorem length_encode_flatten_le (φ : CNF) :
    (bitEncode φ.flatten).length ≤ (bitEncode φ).length := by
  induction φ with
  | nil => exact le_rfl
  | cons c φ ih =>
    rw [List.flatten_cons, PolyRaw.encode_append, List.length_append, length_bitEncode_cons]
    omega

/-- **1-IN-3-SAT belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem oneInThreeSat_mem_NP :
    oneInThreeSatDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_bool)
  have hd := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_bool)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ OneInThreeSatFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list hc))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list hd)) hc hd
    (fun x => ?_) (V := fun z => check z.1 z.2) ?_ ?_ Polynomial.X ?_
  · cases hx : bitDecode (α := OneInThreeSatInstance) x <;> simp [oneInThreeSatDec, hx]
  · unfold check val
    fun_prop
  · intro i t hv
    obtain ⟨hw, ht⟩ := check_iff.mp hv
    refine ⟨hw, (List.range i.1).map (val t), by simp, fun c hc =>
      (exactlyOne_iff (hw c hc).1 fun l hl => ?_).mpr (ht c hc)⟩
    simp [List.getD_eq_getElem?_getD, (hw c hc).2 l hl]
  · rintro i ⟨hw, a, -, ha⟩
    refine ⟨i.2.flatten.filter fun l => a.getD l.1 false, check_iff.mpr ⟨hw, fun c hc =>
      (exactlyOne_iff (hw c hc).1 fun l hl => ?_).mp (ha c hc)⟩, ?_⟩
    · rw [val, Bool.eq_iff_iff, List.any_eq_true]
      constructor
      · exact fun h => ⟨l, List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨c, hc, hl⟩, h⟩, by simp⟩
      · rintro ⟨m, hm, he⟩
        rw [← of_decide_eq_true he]
        exact (List.mem_filter.mp hm).2
    · rw [Polynomial.eval_X, length_bitEncode_prod]
      exact ((length_bitEncode_sublist List.filter_sublist).trans
        (length_encode_flatten_le i.2)).trans (Nat.le_add_left ..)

end MetaMathlibExt.Complexity.NPComplete.OneInThreeSat
