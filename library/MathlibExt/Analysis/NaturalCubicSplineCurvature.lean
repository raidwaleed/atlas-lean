/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Interpolation.NaturalCubicSpline
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# The natural cubic spline minimizes curvature

A natural cubic spline has the least integral of the squared second derivative
among twice continuously differentiable interpolants of the same knot data.

## Main results

- `MathlibExt.Interpolation.integral_sq_iteratedDerivWithin_le_of_isNaturalCubicSpline`:
  the curvature bound.

## References

Source: D. Levy, *Introduction to Numerical Analysis*, lecture notes, Department of
Mathematics, University of Maryland, version of 4 January 2021, Section 3.10.2,
Theorem 3.22 and its proof, https://www.math.umd.edu/~dlevy/resources/notes.pdf.
-/

@[expose] public section

namespace MathlibExt.Interpolation

open Polynomial MeasureTheory
open scoped Topology

/-- **The curvature bound on one piece.** Let `a < b`, let `I` be a set of unique differentiability
containing `[a, b]`, and let `f` be twice continuously differentiable on `I`. Let `s` agree on
`[a, b]` with a real polynomial `p` of degree at most three that takes the values of `f` at `a` and
at `b`. With all derivatives of `s` and `f` taken within `I`, the squares of their second
derivatives are integrable on `[a, b]`, and the integral for `s` plus twice the increment of
`p'' (f' - p')` from `a` to `b` is at most the integral for `f`. -/
private theorem integral_sq_piece_le {a b : ℝ} (hab : a < b) {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    (hsub : Set.Icc a b ⊆ I) {f s : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f I) {p : ℝ[X]}
    (hd : p.natDegree ≤ 3) (hs : Set.EqOn s p.eval (Set.Icc a b))
    (ha : p.eval a = f a) (hb : p.eval b = f b) :
    IntervalIntegrable (fun x => iteratedDerivWithin 2 s I x ^ 2) volume a b ∧
      IntervalIntegrable (fun x => iteratedDerivWithin 2 f I x ^ 2) volume a b ∧
      (∫ x in a..b, iteratedDerivWithin 2 s I x ^ 2) +
          2 * (p.derivative.derivative.eval b * (derivWithin f I b - p.derivative.eval b) -
            p.derivative.derivative.eval a * (derivWithin f I a - p.derivative.eval a)) ≤
        ∫ x in a..b, iteratedDerivWithin 2 f I x ^ 2 := by
  simp only [iteratedDerivWithin_succ, iteratedDerivWithin_zero]
  set D := derivWithin f I
  set F := derivWithin D I
  set S := derivWithin (derivWithin s I) I
  set Q := p.derivative.derivative
  have hD : ContDiffOn ℝ 1 D I := hf.derivWithin hI one_add_one_eq_two.le
  have hnhds {x : ℝ} (hx : x ∈ Set.Ioo a b) : I ∈ 𝓝 x :=
    Filter.mem_of_superset (Icc_mem_nhds hx.1 hx.2) hsub
  have hder {g : ℝ → ℝ} (hg : DifferentiableOn ℝ g I) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
      HasDerivAt g (derivWithin g I x) x :=
    (hg x (mem_of_mem_nhds (hnhds hx))).hasDerivWithinAt.hasDerivAt (hnhds hx)
  have hpoly {g : ℝ → ℝ} {q : ℝ[X]} (h : Set.EqOn g q.eval (Set.Ioo a b)) :
      Set.EqOn (derivWithin g I) q.derivative.eval (Set.Ioo a b) := fun x hx => by
    rw [derivWithin_of_mem_nhds (hnhds hx),
      (h.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2)).deriv_eq, q.deriv]
  have hS : Set.EqOn S Q.eval (Set.Ioo a b) := hpoly (hpoly (hs.mono Set.Ioo_subset_Icc_self))
  have hSi : IntervalIntegrable (fun x => S x ^ 2) volume a b :=
    ((Q.continuous.pow 2).intervalIntegrable a b).congr_uIoo fun x hx => by
      rw [Set.uIoo_of_le hab.le] at hx
      simp only [hS hx, Pi.pow_apply]
  have hFi : IntervalIntegrable (fun x => F x ^ 2) volume a b :=
    (((hD.continuousOn_derivWithin hI le_rfl).mono hsub).pow 2).intervalIntegrable_of_Icc hab.le
  -- As `Q'' = 0`, the function `Q (f' - p') - Q' (f - p)` has derivative `Q (f'' - Q)` on `(a, b)`.
  have hQ : Q.derivative.derivative = 0 := iterate_derivative_eq_zero (Nat.lt_succ_of_le hd)
  have hG {x : ℝ} (hx : x ∈ Set.Ioo a b) : HasDerivAt
      (fun x => Q.eval x * (D x - p.derivative.eval x) - Q.derivative.eval x * (f x - p.eval x))
      (Q.eval x * (F x - Q.eval x)) x := by
    refine (((Q.hasDerivAt x).mul ((hder (hD.differentiableOn one_ne_zero) hx).sub
      (p.derivative.hasDerivAt x))).sub ((Q.derivative.hasDerivAt x).mul
        ((hder (hf.differentiableOn two_ne_zero) hx).sub (p.hasDerivAt x)))).congr_deriv ?_
    simp only [hQ, eval_zero, Pi.sub_apply]
    ring
  -- Twice that derivative is at most `f'' ^ 2 - Q ^ 2`, which is `f'' ^ 2 - s'' ^ 2` on `(a, b)`.
  have hfc := hf.continuousOn.mono hsub
  have hDc := hD.continuousOn.mono hsub
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab.le (by fun_prop)
    (fun x hx => ((hG hx).const_mul 2).hasDerivWithinAt)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).1 (hFi.sub hSi)) fun x hx => by
      simp only [hS hx]
      linarith [sq_nonneg (F x - Q.eval x)]
  rw [intervalIntegral.integral_sub hFi hSi] at h
  simp only [ha, hb, sub_self, mul_zero, sub_zero] at h
  exact ⟨hSi, hFi, by linarith⟩

/-- **The natural cubic spline minimizes curvature.** If `f` is twice continuously
differentiable on the closed interval from the first to the last knot and `s` is
a natural cubic spline interpolating `f` at the strictly increasing knots `t`,
then the integral of the squared second derivative of `s` is at most that of `f`.
Both second derivatives are taken within this interval, so the endpoint derivatives
are one-sided and no regularity outside the interval is required.

Source: D. Levy, *Introduction to Numerical Analysis*, lecture notes, Department of
Mathematics, University of Maryland, version of 4 January 2021, Section 3.10.2,
Theorem 3.22 and its proof, https://www.math.umd.edu/~dlevy/resources/notes.pdf. -/
public theorem integral_sq_iteratedDerivWithin_le_of_isNaturalCubicSpline
    {n : ℕ} {t : Fin (n + 2) → ℝ} {f s : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc (t 0) (t (Fin.last (n + 1)))))
    (hs : IsNaturalCubicSpline t (fun j => f (t j)) s) :
    (∫ x in (t 0)..(t (Fin.last (n + 1))),
      (iteratedDerivWithin 2 s (Set.Icc (t 0) (t (Fin.last (n + 1)))) x) ^ 2) ≤
    ∫ x in (t 0)..(t (Fin.last (n + 1))),
      (iteratedDerivWithin 2 f (Set.Icc (t 0) (t (Fin.last (n + 1)))) x) ^ 2 := by
  obtain ⟨ht, p, hp, hy, hj, hl, hr⟩ := isNaturalCubicSpline_iff.1 hs
  set I := Set.Icc (t 0) (t (Fin.last (n + 1)))
  have hpiece (i : Fin (n + 1)) := integral_sq_piece_le (ht Fin.castSucc_lt_succ)
    (uniqueDiffOn_Icc (ht Fin.last_pos))
    (Set.Icc_subset_Icc (ht.monotone (Fin.zero_le _)) (ht.monotone (Fin.le_last _))) hf
    (hp i).1 (hp i).2 (hy i).1 (hy i).2
  -- Adding the pieces up, the boundary terms cancel at interior knots and vanish at both ends.
  have hsum (i : Fin (n + 1)) :
      IntervalIntegrable (fun x => iteratedDerivWithin 2 s I x ^ 2) volume (t 0) (t i.succ) ∧
      IntervalIntegrable (fun x => iteratedDerivWithin 2 f I x ^ 2) volume (t 0) (t i.succ) ∧
      (∫ x in t 0..t i.succ, iteratedDerivWithin 2 s I x ^ 2) +
          2 * ((p i).derivative.derivative.eval (t i.succ) *
            (derivWithin f I (t i.succ) - (p i).derivative.eval (t i.succ))) ≤
        ∫ x in t 0..t i.succ, iteratedDerivWithin 2 f I x ^ 2 := by
    induction i using Fin.induction with
    | zero => simpa [hl] using hpiece 0
    | succ j ih =>
      obtain ⟨hS, hF, h⟩ := ih
      obtain ⟨hS', hF', h'⟩ := hpiece j.succ
      rw [Fin.succ_castSucc] at hS hF h
      rw [(hj j).1, (hj j).2] at h
      refine ⟨hS.trans hS', hF.trans hF', ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hS hS',
        ← intervalIntegral.integral_add_adjacent_intervals hF hF']
      linarith
  simpa [hr] using (hsum (Fin.last n)).2.2

end MathlibExt.Interpolation
