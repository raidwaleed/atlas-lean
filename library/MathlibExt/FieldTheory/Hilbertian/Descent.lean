/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.FieldTheory.Hilbertian.FibreAlgebra
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Conductor

/-!
# Descent of prime specializations

For a finite inclusion of Noetherian algebras over a polynomial ring, the torsion over
the polynomial ring in the cokernel is annihilated by a single nonzero polynomial.
Consequently the inclusion remains injective on all but finitely many scalar fibres.
-/

@[expose] public section

open Polynomial

namespace MathlibExt.Hilbertian.Internal

variable {k A B : Type*} [Field k] [CommRing A] [CommRing B]
  [Algebra k[X] A] [Algebra k[X] B] [Algebra A B] [IsScalarTower k[X] A B]

omit [Algebra k[X] A] [Algebra k[X] B] [Algebra A B] [IsScalarTower k[X] A B] in
/- A polynomial not vanishing at `c` is coprime to the equation of the fibre at `c`: this is
    `Irreducible.coprime_iff_not_dvd` for the irreducible polynomial `X - C c`. -/
lemma coprime_fibre {d : k[X]} {c : k} (h : d.eval c ≠ 0) : IsCoprime d (X - C c) :=
  ((irreducible_X_sub_C c).coprime_iff_not_dvd.mpr fun hd ↦ h (dvd_iff_isRoot.mp hd)).symm

/- Cancel a common polynomial denominator on the saturation of a submodule. -/
theorem uniform_multiplier [IsNoetherian A B] (M : Submodule A B) :
    ∃ d : k[X], d ≠ 0 ∧ ∀ y : B, (∃ r : k[X], r ≠ 0 ∧ r • y ∈ M) → d • y ∈ M := by
  classical
  let N : Submodule A B :=
    { carrier := {y | ∃ r : k[X], r ≠ 0 ∧ r • y ∈ M}
      zero_mem' := ⟨1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro x y ⟨r, hr, hx⟩ ⟨s, hs, hy⟩
        refine ⟨r * s, mul_ne_zero hr hs, ?_⟩
        rw [smul_add, mul_comm r s, mul_smul, mul_comm s r, mul_smul]
        exact M.add_mem (M.smul_of_tower_mem s hx) (M.smul_of_tower_mem r hy)
      smul_mem' := by
        rintro a y ⟨r, hr, hy⟩
        exact ⟨r, hr, by rw [smul_comm]; exact M.smul_mem a hy⟩ }
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian N
  have h (y : S) : ∃ r : k[X], r ≠ 0 ∧ r • y.val ∈ M :=
    (show y.val ∈ N by rw [← hS]; exact Submodule.subset_span y.property)
  choose r hr hr' using h
  let d := ∏ y : S, r y
  refine ⟨d, Finset.prod_ne_zero_iff.mpr (fun y _ ↦ hr y), fun y hy ↦ ?_⟩
  have hy' : y ∈ Submodule.span A (S : Set B) := hS.ge hy
  clear hy
  induction hy' using Submodule.span_induction with
  | mem z hz =>
    let i : S := ⟨z, hz⟩
    obtain ⟨q, hq⟩ := (show r i ∣ d from Finset.dvd_prod_of_mem r (Finset.mem_univ _))
    rw [hq, mul_comm, mul_smul]
    exact M.smul_of_tower_mem q (hr' i)
  | zero => rw [smul_zero]; exact M.zero_mem
  | add x y _ _ hx hy => rw [smul_add]; exact M.add_mem hx hy
  | smul a x _ hx => rw [smul_comm]; exact M.smul_mem a hx

/- Contraction of a principal fibre from a finite extension agrees with the original
    principal fibre for all but finitely many parameters. -/
theorem fibre_contraction [IsNoetherian A B] (hi : Function.Injective (algebraMap A B)) :
    ∃ d : k[X], d ≠ 0 ∧ ∀ c : k, d.eval c ≠ 0 →
      (fibre B c).comap (algebraMap A B) = fibre A c := by
  let M := LinearMap.range (Algebra.linearMap A B)
  obtain ⟨d, hd, hmul⟩ := uniform_multiplier (k := k) M
  refine ⟨d, hd, fun c hc ↦ le_antisymm ?_ ?_⟩
  · intro x hx
    rw [Ideal.mem_comap, fibre, Ideal.mem_span_singleton] at hx
    obtain ⟨y, hy⟩ := hx
    have hy' : (X - C c) • y ∈ M := ⟨x, by rw [Algebra.smul_def]; exact hy⟩
    have hdy := hmul y ⟨X - C c, X_sub_C_ne_zero _, hy'⟩
    obtain ⟨a, b, hab⟩ := coprime_fibre hc
    have hym : y ∈ M := by
      rw [← one_smul k[X] y, ← hab, add_smul, mul_smul, mul_smul]
      exact M.add_mem (M.smul_of_tower_mem a hdy) (M.smul_of_tower_mem b hy')
    obtain ⟨z, hz⟩ := hym
    change algebraMap A B z = y at hz
    rw [fibre, Ideal.mem_span_singleton]
    refine ⟨z, hi ?_⟩
    rw [hy, map_mul, hz, ← IsScalarTower.algebraMap_apply k[X] A B]
  · rw [← Ideal.map_le_iff_le_comap, fibre, Ideal.map_span, Set.image_singleton,
      ← IsScalarTower.algebraMap_apply k[X] A B]

end MathlibExt.Hilbertian.Internal
