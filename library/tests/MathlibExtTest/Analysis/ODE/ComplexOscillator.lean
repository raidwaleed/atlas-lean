/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.ComplexOscillator

open Set MathlibExt

-- The interval need not contain zero, and the frequency need not be real.
example (p q : ℂ) (h : ∀ x ∈ Ioi (1 : ℝ),
    p * Complex.exp (Complex.I * Complex.I * x) +
      q * Complex.exp (-Complex.I * Complex.I * x) = 0) : p = 0 ∧ q = 0 := by
  have he := (complex_oscillator_solution_iff (Ioi 1) Complex.I isOpen_Ioi
    (convex_Ioi 1) ⟨2, one_lt_two⟩).1 Complex.I_ne_zero
  exact Prod.mk.inj (he.2.2 (p, q) (fun _ hx => h _ hx))

-- A trigonometric solution has a unique exponential representation.
example (k : ℂ) (hk : k ≠ 0) : ∃! a : ℂ × ℂ,
    EqOn (fun x : ℝ => Complex.cos (k * x))
      (fun x => a.1 * Complex.exp (Complex.I * k * x) +
        a.2 * Complex.exp (-Complex.I * k * x)) univ := by
  have he := (complex_oscillator_solution_iff univ k isOpen_univ convex_univ univ_nonempty).1 hk
  simpa using (he.1 _ (he.2.1 (1, 0)).1).2

-- With zero frequency the affine family is the solution space.
example (a b : ℂ) : ∃! c : ℂ × ℂ,
    EqOn (fun x : ℝ => a + b * x) (fun x => c.1 + c.2 * x) (Ioo (0 : ℝ) 1) := by
  have h := (complex_oscillator_solution_iff (Ioo 0 1) 0 isOpen_Ioo (convex_Ioo 0 1)
    (nonempty_Ioo.mpr zero_lt_one)).2 rfl
  exact h.1 _ (h.2 (a, b))
