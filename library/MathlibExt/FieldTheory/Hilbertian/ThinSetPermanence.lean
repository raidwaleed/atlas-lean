/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.FieldTheory.Hilbertian.Permanence
public import MathlibExt.FieldTheory.Hilbertian.ThinSet
import MathlibExt.FieldTheory.Hilbertian.Avoidance
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.FieldTheory.Minpoly.Basic

/-!
# From Hilbert irreducibility to avoidance of thin sets

A single irreducibility condition suffices for simultaneous root avoidance in characteristic
zero. To treat a nonmonic equation, take the minimal polynomial of an integral multiple of its
universal root. The new equation is monic, still has degree at least two, and every specialized
root of the original equation yields a specialized root of the new one. For a finite collection
of monic equations, `Avoidance` puts their roots in one finite order and specializes that order.

Combining this implication with `hilbertian_of_fg` gives the thin-set formulation for every
finitely generated extension of the rational numbers, in particular every number field.
-/

open Polynomial
open MathlibExt.NumberTheory.OdoniArborealConjectureAMR126Problem0008Wanted (IsHilbertian)

namespace MathlibExt.Hilbertian

open Internal

variable {k : Type*} [Field k]

/- A nonzero multiple of the universal root cannot satisfy a monic linear equation: this
would make the original polynomial divide a nonzero linear polynomial. -/
private lemma exists_monic_cover (P : Polynomial k[X]) (hp : Irreducible P)
    (hd : 2 ≤ P.natDegree) :
    ∃ Q : Polynomial k[X], Cover Q ∧ ∀ c y : k, (P.map (evalRingHom c)).IsRoot y →
      ∃ z : k, (Q.map (evalRingHom c)).IsRoot z := by
  let A := AdjoinRoot P
  have : IsDomain A := AdjoinRoot.isDomain_of_prime hp.prime
  have hr : IsAlgebraic k[X] (AdjoinRoot.root P) :=
    ⟨P, hp.ne_zero, by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]⟩
  obtain ⟨a, ha, hi⟩ := hr.exists_integral_multiple
  let x : A := a • AdjoinRoot.root P
  let Q := minpoly k[X] x
  have hQ : Q.Monic := minpoly.monic hi
  have hroot : aeval x Q = 0 := minpoly.aeval _ _
  refine ⟨Q, ⟨hQ, minpoly.irreducible hi, ?_⟩, ?_⟩
  · have hpos : 0 < Q.natDegree := minpoly.natDegree_pos hi
    by_contra! hlt
    have hlin := hQ.eq_X_add_C (by omega)
    rw [hlin, map_add, aeval_X, aeval_C] at hroot
    have hdvd : P ∣ C a * X + C (Q.coeff 0) := by
      rw [← AdjoinRoot.mk_eq_zero, map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
        AdjoinRoot.mk_C]
      rw [← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def]
      exact hroot
    have hdeg : (C a * X + C (Q.coeff 0)).natDegree = 1 := natDegree_linear ha
    have hne : C a * X + C (Q.coeff 0) ≠ 0 := fun e ↦ by simp [e] at hdeg
    have := natDegree_le_of_dvd hdvd hne
    omega
  · intro c y hy
    rw [Polynomial.IsRoot.def, Polynomial.eval_map] at hy
    let φ := AdjoinRoot.lift (evalRingHom c) y hy
    have he : φ.comp (algebraMap k[X] A) = evalRingHom c :=
      RingHom.ext fun _ ↦ AdjoinRoot.lift_of hy
    refine ⟨φ x, ?_⟩
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← he, ← Polynomial.hom_eval₂,
      ← Polynomial.aeval_def, hroot, map_zero]

/-- Over a field of characteristic zero, Hilbert irreducibility for individual bivariate
polynomials implies the thin-set condition: given finitely many irreducible equations of
outer degree at least two, a parameter outside any prescribed finite set simultaneously
avoids roots in the field for every equation. -/
public theorem isHilbertian [CharZero k] (hk : Hilbertian k) : IsHilbertian k := by
  intro S hs E
  have h (P : S) := exists_monic_cover P.val (hs _ P.property).1 (hs _ P.property).2
  choose Q hQ hroot using h
  have hcov : ∀ P ∈ Set.range Q, Cover P := by
    rintro _ ⟨i, rfl⟩
    exact hQ i
  obtain ⟨c, hc, he⟩ := ((simultaneous_avoidance hk (Set.finite_range Q) hcov).sdiff
    E.finite_toSet).nonempty
  refine ⟨c, he, fun P hp y hy ↦ ?_⟩
  obtain ⟨z, hz⟩ := hroot ⟨P, hp⟩ c y hy
  exact hc _ (Set.mem_range_self ⟨P, hp⟩) z hz

end MathlibExt.Hilbertian
