/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.CircleRootCount

/-! # Multiplicities and derivative-only zeros on the unit circle -/

open MathlibExt Polynomial

-- With a constant level function, count all real roots without assuming splitting.
example (p : ℝ[X]) :
    p.roots.toFinset.card + (∑ z ∈ p.roots.toFinset, p.derivative.rootMultiplicity z) =
      p.roots.card := by
  simpa using (distinct_level_roots_derivative p (fun _ ↦ (0 : ℕ)) 0).1

-- Two copies in each region, but only one distinct boundary root.
example :
    let p := ofMultiset ({0, 0, 1, 1, 2, 2} : Multiset ℂ)
    p.derivative.rootMultiplicity 1 = 1 := by
  intro p
  have hr : p.roots = {0, 0, 1, 1, 2, 2} := roots_ofMultiset _
  have hd : p.natDegree = 6 := by rw [← IsAlgClosed.card_roots_eq_natDegree, hr]; simp
  have h := (distinct_boundary_roots_derivative p 1 (by omega) one_pos).1
  rw [hd, hr] at h
  norm_num [Multiset.filter_singleton, Finset.filter_insert, Finset.filter_singleton] at h
  omega

-- At 1 the derivative vanishes, but the polynomial does not.
example :
    let p := (X : ℂ[X]) * (X - C 2)
    p.derivative.IsRoot 1 ∧ (p.roots.toFinset.filter fun z ↦ ‖z‖ = 1).card = 0 := by
  intro p
  have hr : p.roots = {0} + {2} := by
    dsimp only [p]
    rw [roots_mul (mul_ne_zero X_ne_zero (X_sub_C_ne_zero _))]
    simp
  have hd : p.natDegree = 2 := by rw [← IsAlgClosed.card_roots_eq_natDegree, hr]; simp
  refine ⟨by norm_num [IsRoot, p, derivative_mul], ?_⟩
  have h := (distinct_boundary_roots_derivative p 1 (by omega) one_pos).2.mpr
    (by norm_num [hr, Multiset.toFinset_add])
  rw [h, hd, hr]
  norm_num [Multiset.filter_singleton]
