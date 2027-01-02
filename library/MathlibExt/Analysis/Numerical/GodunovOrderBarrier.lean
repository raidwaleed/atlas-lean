/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Monotone.Defs
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic

/-!
# Godunov's order barrier for linear monotone schemes

An explicit linear scheme of radius `r : ℕ` on the integer grid, with real coefficients
`c : ℤ → ℝ`, maps a sequence `U : ℤ → ℝ` to
$$(\mathrm{step}\,U)_j = \sum_{m=-r}^{r} c_m U_{j+m} \qquad (j \in \mathbb{Z}),$$
the same coefficients at every grid point (`linearStep`). Only the values `c m` with
`-r ≤ m ≤ r` enter; the others are ignored. For `r = 0` the scheme is `U ↦ c 0 • U`.
A nondecreasing sequence is `Monotone U`.

* `monotone_linearStep_iff`: the scheme maps every nondecreasing sequence to a nondecreasing
  sequence if and only if `0 ≤ c m` for every `m` with `-r ≤ m ≤ r`.
* `godunov_order_barrier`: let `ν : ℝ`. If `∑ c m = 1`, `∑ m * c m = -ν` and
  `∑ m ^ 2 * c m = ν ^ 2` (sums over `-r ≤ m ≤ r`), and the scheme maps every nondecreasing
  sequence to a nondecreasing sequence, then `ν = k` for an integer `k` with `|k| ≤ r`,
  `c (-k) = 1`, `c m = 0` for every other `m` with `-r ≤ m ≤ r`, and the scheme is the exact
  shift `(step U)_j = U_{j - k}`.
* `moments_iff_reproduces_quadratics`: for a grid spacing `h ≠ 0`, the three moment conditions
  hold if and only if `∑ c m * q (x + m * h) = q (x - ν * h)` for every real polynomial `q` of
  degree at most `2` and every `x : ℝ`. With `ν = a Δt / h` for a time step `Δt`, the
  right-hand side is the exact solution of `u_t + a u_x = 0` at time `Δt` from the initial data
  `q`, so this says that one step of the scheme on the grid `x + h ℤ` reproduces that solution
  for quadratic initial data. For `h = 0` the reproduction identity says only `∑ c m = 1`,
  which is why `h ≠ 0` is assumed.
* `godunov_order_barrier_of_reproduces`: the order barrier with that reproduction hypothesis
  (for some `h ≠ 0`) in place of the moment conditions.

The proof of the first result tests the scheme on the step sequence equal to `1` from index
`m` on and `0` before it, whose image increases by exactly `c m` from `j = -1` to `j = 0`.
For the barrier, nonnegative coefficients and the moment conditions give
`∑ c m * (m + ν) ^ 2 = ν ^ 2 - 2 ν ^ 2 + ν ^ 2 = 0`, so every term `c m * (m + ν) ^ 2`
vanishes. Since `∑ c m = 1`, some `c m₀ ≠ 0`, which forces `ν = -m₀` and then `c m = 0` for
`m ≠ m₀`. This argument does not use the Cauchy–Schwarz inequality.

ATLAS article: `af_9113b35a0f46e8ebe3908c71`.

## References

* B. Seibold, *18.336 Numerical Methods for Partial Differential Equations*, MIT
  OpenCourseWare, spring 2009, lecture 19, "Nonlinear Stability" (not read; unverified).
* Wikipedia, "Godunov's theorem", revision oldid 1386241797 (not read; unverified).
* P. Wesseling, *Principles of Computational Fluid Dynamics*, Springer, 2001, Section 9.2
  (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Analysis.Numerical.GodunovOrderBarrier

open Finset Polynomial

/-- The explicit linear scheme of radius `r` with coefficients `c`:
`linearStep r c U j = ∑ m ∈ Icc (-r) r, c m * U (j + m)`. Only the coefficients `c m` with
`-r ≤ m ≤ r` are used. -/
def linearStep (r : ℕ) (c : ℤ → ℝ) (U : ℤ → ℝ) (j : ℤ) : ℝ :=
  ∑ m ∈ Icc (-(r : ℤ)) r, c m * U (j + m)

/-- **Monotonicity preservation.** The explicit linear scheme of radius `r` with real
coefficients `c` maps every nondecreasing sequence `ℤ → ℝ` to a nondecreasing sequence if and
only if `0 ≤ c m` for every `m` with `-r ≤ m ≤ r`. -/
theorem monotone_linearStep_iff (r : ℕ) (c : ℤ → ℝ) :
    (∀ U : ℤ → ℝ, Monotone U → Monotone (linearStep r c U)) ↔
      ∀ m ∈ Icc (-(r : ℤ)) r, 0 ≤ c m := by
  constructor
  · intro h m hm
    let U : ℤ → ℝ := fun j => if m ≤ j then 1 else 0
    have hU : Monotone U := by
      intro a b hab
      simp only [U]
      split_ifs <;> first | (exfalso; omega) | norm_num
    have key := h U hU (show (-1 : ℤ) ≤ 0 by norm_num)
    have hdiff : linearStep r c U 0 - linearStep r c U (-1) = c m := by
      unfold linearStep
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem m hm]
      · have h1 : m ≤ 0 + m := by omega
        have h2 : ¬ m ≤ -1 + m := by omega
        simp only [U, h1, h2, ↓reduceIte]
        ring
      · intro k _ hk
        simp only [U]
        split_ifs <;> first | (exfalso; omega) | ring
    linarith
  · intro hc U hU a b hab
    unfold linearStep
    apply Finset.sum_le_sum
    intro m hm
    exact mul_le_mul_of_nonneg_left (hU (by omega)) (hc m hm)

/-- **Godunov's order barrier.** Let the explicit linear scheme of radius `r` with real
coefficients `c` satisfy, for some `ν : ℝ` and with sums over `-r ≤ m ≤ r`, the moment
conditions `∑ c m = 1`, `∑ m * c m = -ν` and `∑ m ^ 2 * c m = ν ^ 2`, and map every
nondecreasing sequence `ℤ → ℝ` to a nondecreasing sequence. Then `ν` is an integer `k` with
`-r ≤ -k ≤ r`, `c (-k) = 1`, `c m = 0` for every other `m` with `-r ≤ m ≤ r`, and the scheme
is the exact shift `linearStep r c U j = U (j - k)`.

For a grid spacing `h ≠ 0`, the moment conditions are equivalent to the scheme reproducing the
exact advection solution `x ↦ q (x - ν * h)` for every polynomial `q` of degree at most `2`
(`moments_iff_reproduces_quadratics`). -/
theorem godunov_order_barrier (r : ℕ) (c : ℤ → ℝ) (ν : ℝ)
    (h0 : ∑ m ∈ Icc (-(r : ℤ)) r, c m = 1)
    (h1 : ∑ m ∈ Icc (-(r : ℤ)) r, (m : ℝ) * c m = -ν)
    (h2 : ∑ m ∈ Icc (-(r : ℤ)) r, (m : ℝ) ^ 2 * c m = ν ^ 2)
    (hmono : ∀ U : ℤ → ℝ, Monotone U → Monotone (linearStep r c U)) :
    ∃ k : ℤ, ν = k ∧ -k ∈ Icc (-(r : ℤ)) r ∧
      (∀ m ∈ Icc (-(r : ℤ)) r, c m = if m = -k then 1 else 0) ∧
      ∀ (U : ℤ → ℝ) (j : ℤ), linearStep r c U j = U (j - k) := by
  set S := Icc (-(r : ℤ)) r with hS
  have hc := (monotone_linearStep_iff r c).1 hmono
  have hsum : ∑ m ∈ S, c m * ((m : ℝ) + ν) ^ 2 = 0 := by
    have hexp : ∑ m ∈ S, c m * ((m : ℝ) + ν) ^ 2 =
        ∑ m ∈ S, (m : ℝ) ^ 2 * c m + 2 * ν * ∑ m ∈ S, (m : ℝ) * c m +
          ν ^ 2 * ∑ m ∈ S, c m := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m _
      ring
    rw [hexp, h0, h1, h2]
    ring
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun m hm => mul_nonneg (hc m hm) (sq_nonneg _))).1 hsum
  obtain ⟨m₀, hm₀, hcm₀⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [h0]; norm_num : ∑ m ∈ S, c m ≠ 0)
  have hν : ν = -(m₀ : ℝ) := by
    rcases mul_eq_zero.1 (hzero m₀ hm₀) with h | h
    · exact absurd h hcm₀
    · have := (pow_eq_zero_iff (n := 2) (by norm_num)).1 h
      linarith
  have hother : ∀ m ∈ S, m ≠ m₀ → c m = 0 := by
    intro m hm hne
    rcases mul_eq_zero.1 (hzero m hm) with h | h
    · exact h
    · exfalso
      apply hne
      have := (pow_eq_zero_iff (n := 2) (by norm_num)).1 h
      rw [hν] at this
      exact_mod_cast (by linarith : (m : ℝ) = m₀)
  have hcm₀1 : c m₀ = 1 := by
    rw [Finset.sum_eq_single_of_mem m₀ hm₀ hother] at h0
    exact h0
  refine ⟨-m₀, by rw [hν]; push_cast; ring, by simpa using hm₀, ?_, ?_⟩
  · intro m hm
    rw [neg_neg]
    split_ifs with h
    · rw [h, hcm₀1]
    · exact hother m hm h
  · intro U j
    unfold linearStep
    rw [← hS, Finset.sum_eq_single_of_mem m₀ hm₀
      (fun m hm hne => by rw [hother m hm hne, zero_mul]), hcm₀1, one_mul]
    congr 1
    ring

/-- **Quadratic reproduction and moments.** Let `h ≠ 0` be the grid spacing and `ν : ℝ`. The
coefficients `c` (summed over `-r ≤ m ≤ r`) satisfy `∑ c m = 1`, `∑ m * c m = -ν` and
`∑ m ^ 2 * c m = ν ^ 2` if and only if `∑ c m * q (x + m * h) = q (x - ν * h)` for every real
polynomial `q` of degree at most `2` (`q.natDegree ≤ 2`, the zero polynomial included) and
every `x : ℝ`. -/
theorem moments_iff_reproduces_quadratics (r : ℕ) (c : ℤ → ℝ) (ν h : ℝ) (hh : h ≠ 0) :
    (∑ m ∈ Icc (-(r : ℤ)) r, c m = 1 ∧ ∑ m ∈ Icc (-(r : ℤ)) r, (m : ℝ) * c m = -ν ∧
        ∑ m ∈ Icc (-(r : ℤ)) r, (m : ℝ) ^ 2 * c m = ν ^ 2) ↔
      ∀ q : ℝ[X], q.natDegree ≤ 2 → ∀ x : ℝ,
        ∑ m ∈ Icc (-(r : ℤ)) r, c m * q.eval (x + m * h) = q.eval (x - ν * h) := by
  set S := Icc (-(r : ℤ)) r
  constructor
  · rintro ⟨h0, h1, h2⟩ q hq x
    have hev : ∀ y : ℝ, q.eval y = q.coeff 0 + q.coeff 1 * y + q.coeff 2 * y ^ 2 := by
      intro y
      rw [eval_eq_sum_range' (n := 3) (by omega)]
      simp [Finset.sum_range_succ]
    simp only [hev]
    have hlin : ∑ m ∈ S, c m * (q.coeff 0 + q.coeff 1 * (x + m * h) +
          q.coeff 2 * (x + m * h) ^ 2) =
        (q.coeff 0 + q.coeff 1 * x + q.coeff 2 * x ^ 2) * ∑ m ∈ S, c m +
          (q.coeff 1 * h + 2 * q.coeff 2 * x * h) * ∑ m ∈ S, (m : ℝ) * c m +
          q.coeff 2 * h ^ 2 * ∑ m ∈ S, (m : ℝ) ^ 2 * c m := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m _
      ring
    rw [hlin, h0, h1, h2]
    ring
  · intro hq
    have e0 := hq 1 (by simp) 0
    have e1 := hq X (natDegree_X_le.trans (by norm_num)) 0
    have e2 := hq (X ^ 2) (natDegree_X_pow_le 2) 0
    simp only [eval_one, mul_one, eval_X, eval_pow, zero_add, zero_sub] at e0 e1 e2
    refine ⟨e0, ?_, ?_⟩
    · apply mul_left_cancel₀ hh
      rw [Finset.mul_sum]
      calc ∑ m ∈ S, h * ((m : ℝ) * c m) = ∑ m ∈ S, c m * ((m : ℝ) * h) :=
            Finset.sum_congr rfl (fun m _ => by ring)
        _ = h * -ν := by rw [e1]; ring
    · apply mul_left_cancel₀ (pow_ne_zero 2 hh)
      rw [Finset.mul_sum]
      calc ∑ m ∈ S, h ^ 2 * ((m : ℝ) ^ 2 * c m) = ∑ m ∈ S, c m * ((m : ℝ) * h) ^ 2 :=
            Finset.sum_congr rfl (fun m _ => by ring)
        _ = h ^ 2 * ν ^ 2 := by rw [e2]; ring

/-- **Godunov's order barrier, quadratic-reproduction form.** Let `h ≠ 0` be the grid spacing
and `ν : ℝ` the Courant number. If the explicit linear scheme of radius `r` with real
coefficients `c` reproduces the exact advection solution for quadratic data,
`∑ m ∈ Icc (-r) r, c m * q (x + m * h) = q (x - ν * h)` for every real polynomial `q` of degree
at most `2` and every `x : ℝ`, and maps every nondecreasing sequence `ℤ → ℝ` to a
nondecreasing sequence, then `ν` is an integer `k` with `-r ≤ -k ≤ r`, `c (-k) = 1`,
`c m = 0` for every other `m` with `-r ≤ m ≤ r`, and the scheme is the exact shift
`linearStep r c U j = U (j - k)`. -/
theorem godunov_order_barrier_of_reproduces (r : ℕ) (c : ℤ → ℝ) (ν h : ℝ) (hh : h ≠ 0)
    (hq : ∀ q : ℝ[X], q.natDegree ≤ 2 → ∀ x : ℝ,
      ∑ m ∈ Icc (-(r : ℤ)) r, c m * q.eval (x + m * h) = q.eval (x - ν * h))
    (hmono : ∀ U : ℤ → ℝ, Monotone U → Monotone (linearStep r c U)) :
    ∃ k : ℤ, ν = k ∧ -k ∈ Icc (-(r : ℤ)) r ∧
      (∀ m ∈ Icc (-(r : ℤ)) r, c m = if m = -k then 1 else 0) ∧
      ∀ (U : ℤ → ℝ) (j : ℤ), linearStep r c U j = U (j - k) := by
  obtain ⟨h0, h1, h2⟩ := (moments_iff_reproduces_quadratics r c ν h hh).2 hq
  exact godunov_order_barrier r c ν h0 h1 h2 hmono

end MathlibExt.Analysis.Numerical.GodunovOrderBarrier
