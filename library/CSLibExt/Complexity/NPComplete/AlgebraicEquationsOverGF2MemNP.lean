/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.AlgebraicEquationsOverGF2Defs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.ZMod.Basic

/-!
# ALGEBRAIC EQUATIONS OVER GF[2] belongs to NP

* `algebraicEquationsOverGF2_mem_NP`: ALGEBRAIC EQUATIONS OVER GF[2] belongs to NP.

## Implementation notes

The verifier evaluates each sum of products on the natural numbers and checks that the sum is
zero modulo two. For a well-formed instance `i` with common zero `u`, the certificate `onesOf i u`
is a sublist of the variable occurrences, so the output length bound for listing all occurrences
suffices.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.AlgebraicEquationsOverGF2

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop Cslib.Complexity.PolyTimeKit

/-! ### The check on decoded values -/

/-- Test whether `P` has even sum with the variables in `T` set to one and the rest to zero. -/
private def evenOn (T : List ℕ) (P : List (List ℕ)) : Bool :=
  decide ((P.map fun t => (t.map fun j => if j ∈ T then 1 else 0).prod).sum % 2 = 0)

/-- The variables of the term `t` are pairwise distinct and below `n`. -/
private def goodTerm (n : ℕ) (t : List ℕ) : Bool :=
  decide (t.dedup = t) && t.all fun j => decide (j < n)

/-- The check of a list `T` against an instance `(n, Ps)`: every term of every polynomial of `Ps`
passes `goodTerm n`, and every polynomial of `Ps` passes `evenOn T`. -/
private def accepts (q : AlgebraicEquationsOverGF2Instance × List ℕ) : Bool :=
  (q.1.2.all fun P => P.all (goodTerm q.1.1)) && q.1.2.all (evenOn q.2)

attribute [local fun_prop] PolyRaw.listSum PolyRaw.listProd BinaryNatGcd.mod2

private theorem polyRaw_accepts : PolyRaw accepts := by
  unfold accepts goodTerm evenOn
  fun_prop

/-! ### Soundness and completeness -/

/-- Suppose that for every index `j` occurring in `P`, the variable `var n j` evaluates at `u`
to one if `j ∈ T` and zero otherwise. Then the parity check passes exactly when `P` evaluates
to zero at `u`. -/
private theorem evenOn_iff {n : ℕ} {u : Fin n → ZMod 2} {T : List ℕ} {P : List (List ℕ)}
    (hu : ∀ t ∈ P, ∀ j ∈ t, MvPolynomial.eval u (var n j) = if j ∈ T then 1 else 0) :
    evenOn T P = true ↔ MvPolynomial.eval u (poly n P) = 0 := by
  rw [evenOn, decide_eq_true_eq, ← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
  simp only [poly, term, map_list_sum, map_list_prod, Nat.cast_list_sum, Nat.cast_list_prod,
    List.map_map, Function.comp_def, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply Iff.of_eq
  congr 1
  exact congrArg List.sum (List.map_congr_left fun t ht =>
    congrArg List.prod (List.map_congr_left fun j hj => (hu t ht j hj).symm))

private theorem accepts_iff {i : AlgebraicEquationsOverGF2Instance} {T : List ℕ} :
    accepts (i, T) = true ↔ WellFormed i ∧ ∀ P ∈ i.2, evenOn T P = true := by
  simp only [accepts, goodTerm, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.dedup_eq_self]
  rfl

/-- **Soundness.** An instance `i` and a list `T` that pass the check give a well-formed instance
whose polynomials have a common zero. -/
private theorem sound {i : AlgebraicEquationsOverGF2Instance} {T : List ℕ}
    (h : accepts (i, T) = true) : WellFormed i ∧ AlgebraicEquationsOverGF2Feasible i := by
  obtain ⟨hw, heven⟩ := accepts_iff.mp h
  refine ⟨hw, fun x => if (x : ℕ) ∈ T then 1 else 0, fun P hP => ?_⟩
  exact (evenOn_iff (fun t ht j hj => by simp [var, (hw P hP t ht).2 j hj])).mp (heven P hP)

-- The same certificate as the private `supportOf` of
-- `CSLibExt.Complexity.NPComplete.QuadraticEquationsOverGF2MemNP`, written differently.
/-- The variables that occur in the instance `i` and have value `1` under `u`, once per
occurrence. -/
private def onesOf (i : AlgebraicEquationsOverGF2Instance) (u : Fin i.1 → ZMod 2) : List ℕ :=
  i.2.flatten.flatten.filter fun j => decide (∃ x : Fin i.1, (x : ℕ) = j ∧ u x = 1)

/-- **Completeness.** A well-formed instance `i` whose polynomials have the common zero `u` passes
the check with the list `onesOf i u`. -/
private theorem complete {i : AlgebraicEquationsOverGF2Instance} (hw : WellFormed i)
    {u : Fin i.1 → ZMod 2} (hu : ∀ P ∈ i.2, MvPolynomial.eval u (poly i.1 P) = 0) :
    accepts (i, onesOf i u) = true := by
  refine accepts_iff.mpr ⟨hw, fun P hP => (evenOn_iff ?_).mpr (hu P hP)⟩
  intro t ht j hjt
  have hj := (hw P hP t ht).2 j hjt
  have hocc := List.mem_flatten_of_mem (List.mem_flatten_of_mem hP ht) hjt
  have hmem : j ∈ onesOf i u ↔ u ⟨j, hj⟩ = 1 := by
    rw [onesOf, List.mem_filter, and_iff_right hocc]
    simp [Fin.exists_iff, hj]
  simp only [var, dite_eq_left hj, MvPolynomial.eval_X, hmem]
  exact (by decide : ∀ a : ZMod 2, a = if a = 1 then 1 else 0) _

/-- **ALGEBRAIC EQUATIONS OVER GF[2] belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem algebraicEquationsOverGF2_mem_NP :
    algebraicEquationsOverGF2Dec ∈ Cslib.Complexity.NP := by
  have hocc : PolyRaw fun i : AlgebraicEquationsOverGF2Instance => i.2.flatten.flatten := by
    fun_prop
  obtain ⟨p, hp⟩ := polyLengthBound hocc.isPolyTime
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ AlgebraicEquationsOverGF2Feasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list hc)))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_list hd)))
    hc hd (fun x => ?_) polyRaw_accepts (fun _ _ => sound) p ?_
  · cases hx : bitDecode (α := AlgebraicEquationsOverGF2Instance) x <;>
      simp [algebraicEquationsOverGF2Dec, hx]
  · rintro i ⟨hw, u, hu⟩
    have hsub : (onesOf i u).Sublist i.2.flatten.flatten := List.filter_sublist
    exact ⟨onesOf i u, complete hw hu, (length_bitEncode_sublist hsub).trans (hp i)⟩

end MetaMathlibExt.Complexity.NPComplete.AlgebraicEquationsOverGF2
