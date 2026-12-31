/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.QuadraticEquationsOverGF2Defs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.ZMod.Basic

/-!
# ALGEBRAIC EQUATIONS OVER GF[2] with at most two variables per term belongs to NP

A certificate is a list `T` of variable indices, read as the assignment `u` with `uⱼ = 1` for
`j ∈ T` and `uⱼ = 0` otherwise. The check `accepts` asks that every term of the instance has at
most two variables, that they are distinct and below `n`, and that every polynomial has an even
number of terms whose variables all lie in `T`. That number, read in `GF[2]`, is the value of the
polynomial under `u`.

* `accepts_iff`: when `u` gives each variable that occurs in the instance and is below `n` the
  value `1` if it lies in `T` and `0` otherwise, the check accepts `T` exactly when the instance is
  well formed and `u` is a common zero of its polynomials.
* `supportOf`: the certificate of an assignment `u`, which lists the variables that occur in the
  instance and have value `1` under `u`.
* `quadraticEquationsOverGF2_mem_NP`: ALGEBRAIC EQUATIONS OVER GF[2] with at most two variables
  per term belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.QuadraticEquationsOverGF2

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.AlgebraicEquationsOverGF2
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### The check on decoded values -/

/-- A term is well formed: it has at most two variables, they are distinct, and each is below
`n`. -/
private def termOk (n : ℕ) (t : List ℕ) : Bool :=
  decide (t.length < 3) && decide t.Nodup && t.all fun j => decide (j < n)

/-- The check of a list `T` against an instance: every term is well formed, and every polynomial
has an even number of terms whose variables all lie in `T`. -/
private def accepts (z : AlgebraicEquationsOverGF2Instance × List ℕ) : Bool :=
  z.1.2.all fun P => P.all (termOk z.1.1) &&
    decide ((P.filter fun t => t.all fun j => decide (j ∈ z.2)).length % 2 = 0)

/-- **The value of a polynomial.** Under an assignment `u` that gives each variable `j` of `P`,
which is below `n`, the value `1` when `j ∈ T` and `0` otherwise, the polynomial `P` takes the
value in `GF[2]` of the number of its terms whose variables all lie in `T`. -/
private theorem eval_poly {n : ℕ} {u : Fin n → ZMod 2} {T : List ℕ} {P : List (List ℕ)}
    (hu : ∀ t ∈ P, ∀ j ∈ t, ∃ h : j < n, u ⟨j, h⟩ = if j ∈ T then 1 else 0) :
    MvPolynomial.eval u (poly n P) =
      (P.filter fun t => t.all fun j => decide (j ∈ T)).length := by
  have hterm (t : List ℕ) (ht : ∀ j ∈ t, ∃ h : j < n, u ⟨j, h⟩ = if j ∈ T then 1 else 0) :
      MvPolynomial.eval u (term n t) = if t.all fun j => decide (j ∈ T) then 1 else 0 := by
    induction t with
    | nil => simp [term]
    | cons j t ih =>
      obtain ⟨⟨h, hj⟩, ht⟩ := List.forall_mem_cons.mp ht
      have ih := ih ht
      simp only [term, List.map_cons, List.prod_cons, map_mul] at ih ⊢
      by_cases hT : j ∈ T <;> simp [ih, var, h, hj, hT]
  induction P with
  | nil => simp [poly]
  | cons t P ih =>
    obtain ⟨ht, hP⟩ := List.forall_mem_cons.mp hu
    have ih := ih hP
    simp only [poly, List.map_cons, List.sum_cons, map_add] at ih ⊢
    rw [ih, hterm t ht, List.filter_cons]
    split <;> simp [add_comm]

/-- Let `u` give each variable `j` that occurs in the instance `i` and is below `i.1` the value
`1` when `j ∈ T` and `0` otherwise. Then `T` passes the check against `i` exactly when `i` is well
formed and `u` is a common zero of its polynomials. -/
private theorem accepts_iff {i : AlgebraicEquationsOverGF2Instance} {T : List ℕ}
    {u : Fin i.1 → ZMod 2}
    (hu : ∀ P ∈ i.2, ∀ t ∈ P, ∀ j ∈ t, ∀ h : j < i.1, u ⟨j, h⟩ = if j ∈ T then 1 else 0) :
    accepts (i, T) = true ↔
      WellFormed i ∧ ∀ P ∈ i.2, MvPolynomial.eval u (poly i.1 P) = 0 := by
  have hval (hw : ∀ P ∈ i.2, ∀ t ∈ P, ∀ j ∈ t, j < i.1) (P) (hP : P ∈ i.2) :
      MvPolynomial.eval u (poly i.1 P) = 0 ↔
        (P.filter fun t => t.all fun j => decide (j ∈ T)).length % 2 = 0 := by
    rw [eval_poly fun t ht j hj => ⟨hw P hP t ht j hj, hu P hP t ht j hj _⟩,
      ZMod.natCast_eq_zero_iff_even, Nat.even_iff]
  simp only [accepts, termOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Nat.lt_succ_iff]
  constructor
  · intro h
    exact ⟨⟨fun P hP t ht => ⟨((h P hP).1 t ht).1.2, ((h P hP).1 t ht).2⟩,
      fun P hP t ht => ((h P hP).1 t ht).1.1⟩,
      fun P hP => (hval (fun P hP t ht => ((h P hP).1 t ht).2) P hP).mpr (h P hP).2⟩
  · rintro ⟨⟨hw, hl⟩, h⟩ P hP
    exact ⟨fun t ht => ⟨⟨hl P hP t ht, (hw P hP t ht).1⟩, (hw P hP t ht).2⟩,
      (hval (fun P hP t ht => (hw P hP t ht).2) P hP).mp (h P hP)⟩

/-- The variables of the instance with value `1` under `u`. -/
private def supportOf (i : AlgebraicEquationsOverGF2Instance) (u : Fin i.1 → ZMod 2) :
    List ℕ :=
  i.2.flatten.flatten.filter fun j => if h : j < i.1 then decide (u ⟨j, h⟩ = 1) else false

/-- Each variable `j` that occurs in the instance `i` and is below `i.1` has the value `1` under
`u` when it lies in `supportOf i u`, and `0` otherwise. -/
private theorem eq_ite_mem_supportOf {i : AlgebraicEquationsOverGF2Instance}
    (u : Fin i.1 → ZMod 2) :
    ∀ P ∈ i.2, ∀ t ∈ P, ∀ j ∈ t, ∀ h : j < i.1,
      u ⟨j, h⟩ = if j ∈ supportOf i u then 1 else 0 := by
  intro P hP t ht j hj h
  have hmem : j ∈ i.2.flatten.flatten :=
    List.mem_flatten.mpr ⟨t, List.mem_flatten.mpr ⟨P, hP, ht⟩, hj⟩
  have hiff : j ∈ supportOf i u ↔ u ⟨j, h⟩ = 1 := by
    rw [supportOf, List.mem_filter, dite_eq_left h, decide_eq_true_eq, and_iff_right hmem]
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (u ⟨j, h⟩) with h' | h' <;> simp [hiff, h']

/-! ### Membership in NP -/

attribute [local fun_prop] BinaryNatGcd.mod2 in
private theorem polyRaw_accepts : PolyRaw accepts := by
  unfold accepts termOk
  simp only [← List.dedup_eq_self]
  fun_prop

/-- **ALGEBRAIC EQUATIONS OVER GF[2] with at most two variables per term belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem quadraticEquationsOverGF2_mem_NP :
    quadraticEquationsOverGF2Dec ∈ Cslib.Complexity.NP := by
  have hocc : PolyRaw fun i : AlgebraicEquationsOverGF2Instance => i.2.flatten.flatten := by
    fun_prop
  obtain ⟨g, hg, hgi⟩ := hocc
  obtain ⟨p, hp⟩ := hg.length_bound
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list hc)))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_list hd))) hc hd
    (P := fun i => WellFormed i ∧ AlgebraicEquationsOverGF2Feasible i) (fun x => ?_)
    polyRaw_accepts (fun i T h => ?_) p ?_
  · cases hx : bitDecode (α := AlgebraicEquationsOverGF2Instance) x <;>
      simp [quadraticEquationsOverGF2Dec, hx]
  · have h := (accepts_iff (u := fun x => if (x : ℕ) ∈ T then 1 else 0)
      fun _ _ _ _ _ _ _ => rfl).mp h
    exact ⟨h.1, _, h.2⟩
  · rintro i ⟨hw, u, hu⟩
    refine ⟨supportOf i u, (accepts_iff (eq_ite_mem_supportOf u)).mpr ⟨hw, hu⟩, ?_⟩
    -- The support is a sublist of the list of all variable occurrences.
    refine (length_bitEncode_sublist List.filter_sublist).trans ?_
    rw [← hgi]
    exact hp _

end MetaMathlibExt.Complexity.NPComplete.QuadraticEquationsOverGF2
