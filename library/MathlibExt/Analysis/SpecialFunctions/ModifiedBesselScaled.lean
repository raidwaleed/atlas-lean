/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.ModifiedBesselFirstKind
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The scaled modified Bessel function at the axis

An exponential series bounds the differentiated terms on each bounded interval. Removing
the leading power of the radius leaves an even series with the same local bounds.
-/

open Filter Set MetaMathlibExt
open scoped Topology

namespace MathlibExt

private noncomputable def coeff (a : ℝ) (l k : ℕ) : ℝ :=
  a ^ (2 * k + l) / ((k.factorial : ℝ) * (k + l).factorial)

/-- The same majorant works for the original powers and for the even powers left after
factoring out the order. It also covers degrees below the order of differentiation. -/
private theorem term_bound {a R r : ℝ} (ha : 0 < a) (hR : 1 ≤ R) (hr : |r| ≤ R)
    (l k p j : ℕ) (hp : p ≤ 2 * k + l) :
    ‖iteratedDeriv j (fun t : ℝ ↦ coeff a l k * t ^ p) r‖ ≤
      ((2 : ℝ) ^ j * a * R) ^ (2 * k + l) / k.factorial := by
  let m := 2 * k + l
  have hfac : 1 ≤ ((k + l).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + l)
  have hcoef : 0 ≤ coeff a l k := by unfold coeff; positivity
  have hc : coeff a l k ≤ a ^ m / k.factorial := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact le_mul_of_one_le_right (by positivity) hfac
  have hd : (p.descFactorial j : ℝ) ≤ ((2 : ℝ) ^ j) ^ m := by
    rw [pow_right_comm]
    have h : p.descFactorial j ≤ (2 ^ m) ^ j :=
      (Nat.descFactorial_le_pow p j).trans (Nat.pow_le_pow_left (hp.trans Nat.lt_two_pow_self.le) j)
    exact_mod_cast h
  have hx : |r| ^ (p - j) ≤ R ^ m :=
    (pow_le_pow_left₀ (abs_nonneg _) hr _).trans
      (pow_le_pow_right₀ hR ((Nat.sub_le p j).trans hp))
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_pow, abs_of_nonneg hcoef, Nat.abs_cast]
  calc
    _ ≤ a ^ m / k.factorial * (((2 : ℝ) ^ j) ^ m * R ^ m) := by gcongr
    _ = _ := by rw [mul_pow, mul_pow]; dsimp [m]; ring

/-- On a neighborhood of each point the derivative series admit summable uniform bounds. -/
private theorem termwise {a : ℝ} (ha : 0 < a) (l : ℕ) (p : ℕ → ℕ)
    (hp : ∀ k, p k ≤ 2 * k + l) :
    let f := fun (k : ℕ) (t : ℝ) ↦ coeff a l k * t ^ p k
    let F := fun t ↦ ∑' k, f k t
    ContDiff ℝ 2 F ∧ ∀ j r, HasSum (fun k ↦ iteratedDeriv j (f k) r) (iteratedDeriv j F r) := by
  intro f F
  let D := fun (j k : ℕ) ↦ iteratedDeriv j (f k)
  let G := fun (j : ℕ) (r : ℝ) ↦ ∑' k, D j k r
  have hlocal (j : ℕ) (r : ℝ) : Summable (fun k ↦ D j k r) ∧
      HasDerivAt (G j) (G (j + 1) r) r := by
    let R := |r| + 1
    have hR : 1 ≤ R := le_add_of_nonneg_left (abs_nonneg r)
    have hr : r ∈ Ioo (-R) R := abs_lt.mp (lt_add_one |r|)
    let M := fun (i k : ℕ) ↦ ((2 : ℝ) ^ i * a * R) ^ (2 * k + l) / k.factorial
    have hM (i : ℕ) : Summable (M i) := by
      let b := (2 : ℝ) ^ i * a * R
      refine ((Real.summable_pow_div_factorial (b ^ 2)).mul_left (b ^ l)).congr fun k ↦ ?_
      change b ^ l * ((b ^ 2) ^ k / k.factorial) = b ^ (2 * k + l) / k.factorial
      rw [pow_add, pow_mul, ← mul_div_assoc, mul_comm]
    have hbound (i k : ℕ) (x : ℝ) (hx : x ∈ Ioo (-R) R) : ‖D i k x‖ ≤ M i k :=
      term_bound ha hR (abs_lt.mpr hx).le l k (p k) i (hp k)
    have hs : Summable (fun k ↦ D j k r) :=
      .of_norm_bounded (hM j) (fun k ↦ hbound j k r hr)
    refine ⟨hs, hasDerivAt_tsum_of_isPreconnected (g := D j) (g' := D (j + 1))
      (hM (j + 1)) isOpen_Ioo isPreconnected_Ioo ?_ (hbound (j + 1)) hr hs hr⟩
    intro k x _
    have hf : ContDiff ℝ (↑j + 1) (f k) := by dsimp [f]; fun_prop
    rw [show D (j + 1) k = deriv (D j k) from iteratedDeriv_succ]
    exact (hf.differentiable_iteratedDeriv' j x).hasDerivAt
  have heq (j : ℕ) : iteratedDeriv j F = G j := by
    induction j with
    | zero => rw [iteratedDeriv_zero]; simp only [G, D, iteratedDeriv_zero, F]
    | succ j ih =>
      rw [iteratedDeriv_succ, ih]
      exact funext fun r ↦ (hlocal j r).2.deriv
  have hd (j : ℕ) : Differentiable ℝ (iteratedDeriv j F) := by
    rw [heq]
    exact fun r ↦ (hlocal j r).2.differentiableAt
  refine ⟨(contDiff_nat_iff_iteratedDeriv (n := 2)).mpr
    ⟨fun j _ ↦ (hd j).continuous, fun j _ ↦ hd j⟩, fun j r ↦ ?_⟩
  rw [heq]
  exact (hlocal j r).1.hasSum

/-- The square of the Euler operator acts on a monomial by the square of its degree. -/
private theorem euler_sq (c r : ℝ) (m : ℕ) :
    let f := fun t : ℝ ↦ c * t ^ m
    r ^ 2 * deriv (deriv f) r + r * deriv f r = (m : ℝ) ^ 2 * f r := by
  intro f
  have h (j : ℕ) : iteratedDeriv j f r = c * ((m.descFactorial j : ℝ) * r ^ (m - j)) := by
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
  rw [← iteratedDeriv_one (f := f), ← iteratedDeriv_succ, h, h]
  dsimp only [f]
  match m with
  | 0 => simp
  | 1 => simp [Nat.descFactorial_succ, mul_comm]
  | n + 2 =>
    simp [Nat.descFactorial_succ, pow_succ]
    ring

/-- The factorials absorb the difference of the squared degree and the squared order. -/
private theorem shift_term (a r : ℝ) (l k : ℕ) :
    let u := fun n : ℕ ↦ (a * r) ^ (2 * n + l) / ((n.factorial : ℝ) * (n + l).factorial)
    4 * (↑(k + 1 : ℕ) : ℝ) * ((↑(k + 1 : ℕ) : ℝ) + l) * u (k + 1) =
      4 * a ^ 2 * r ^ 2 * u k := by
  intro u
  dsimp only [u]
  rw [show 2 * (k + 1) + l = 2 * k + l + 2 by omega, pow_add, Nat.factorial_succ,
    show k + 1 + l = k + l + 1 by omega, Nat.factorial_succ]
  push_cast
  rw [show (k : ℝ) + 1 + l = k + l + 1 by ring]
  field_simp

/-- For `β > 0` and natural order `l`, the function `F(r) = I_l(√β r)` is the sum over `k ≥ 0`
of `(√β r / 2)^(2k+l) / (k! (k+l)!)`. For every real `r` this series converges absolutely,
and the series of first and second derivatives converge to `F'(r)` and `F''(r)` respectively.
The sum is `C²` on `ℝ`. For `r > 0` it is positive and solves
`r² F'' + r F' - (β r² + l²) F = 0`. As `r` decreases to zero, `F(r) / r^l` tends to
`(√β / 2)^l / l!`. The axis value is one for order zero and zero for positive order. -/
public theorem scaled_modified_bessel_radial (β : ℝ) (l : ℕ) (hβ : 0 < β) :
    let u := fun (k : ℕ) (r : ℝ) ↦ (Real.sqrt β * r / 2) ^ (2 * k + l) /
      ((k.factorial : ℝ) * (k + l).factorial)
    let F := fun r ↦ modifiedBesselI l (Real.sqrt β * r)
    F = (fun r ↦ ∑' k, u k r) ∧ ContDiff ℝ 2 F ∧
    (∀ r, Summable (fun k ↦ |u k r|) ∧ Summable (fun k ↦ deriv (u k) r) ∧
      Summable (fun k ↦ deriv (deriv (u k)) r) ∧ deriv F r = ∑' k, deriv (u k) r ∧
      deriv (deriv F) r = ∑' k, deriv (deriv (u k)) r) ∧
    (∀ r > 0, 0 < F r ∧ r ^ 2 * deriv (deriv F) r + r * deriv F r -
      (β * r ^ 2 + (l : ℝ) ^ 2) * F r = 0) ∧
    Tendsto (fun r ↦ F r / r ^ l) (𝓝[>] 0) (𝓝 ((Real.sqrt β / 2) ^ l / l.factorial)) ∧
      F 0 = if l = 0 then 1 else 0 := by
  intro u F
  let a := Real.sqrt β / 2
  have ha : 0 < a := by unfold a; positivity
  have hF : F = fun r ↦ ∑' k, u k r := by
    funext r
    apply tsum_congr
    intro k
    dsimp only [modifiedBesselI_term, u]
    rw [div_pow, div_div, mul_assoc]
  have hu (k : ℕ) : u k = fun r ↦ coeff a l k * r ^ (2 * k + l) := by
    funext r
    dsimp only [u, coeff]
    rw [show Real.sqrt β * r / 2 = a * r by unfold a; ring, mul_pow]
    ring
  have hs : ContDiff ℝ 2 F ∧ ∀ j r,
      HasSum (fun k ↦ iteratedDeriv j (u k) r) (iteratedDeriv j F r) := by
    simp_rw [hF, hu]
    exact termwise ha l (fun k ↦ 2 * k + l) (fun _ ↦ le_rfl)
  have h0 (r : ℝ) : HasSum (fun k ↦ u k r) (F r) := by
    simpa only [iteratedDeriv_zero] using hs.2 0 r
  have h1 (r : ℝ) : HasSum (fun k ↦ deriv (u k) r) (deriv F r) := by
    simpa only [iteratedDeriv_one] using hs.2 1 r
  have h2 (r : ℝ) : HasSum (fun k ↦ deriv (deriv (u k)) r) (deriv (deriv F) r) := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hs.2 (1 + 1) r
  refine ⟨hF, hs.1, fun r ↦ ⟨summable_abs_iff.mpr (h0 r).summable, (h1 r).summable,
    (h2 r).summable, (h1 r).tsum_eq.symm, (h2 r).tsum_eq.symm⟩, ?_, ?_⟩
  · intro r hr
    constructor
    · rw [hF]
      exact (h0 r).summable.tsum_pos (fun k ↦ by dsimp [u]; positivity) 0 (by dsimp [u]; positivity)
    let v := fun k : ℕ ↦ 4 * (k : ℝ) * ((k : ℝ) + l) * u k r
    have hv : HasSum v (r ^ 2 * deriv (deriv F) r + r * deriv F r - (l : ℝ) ^ 2 * F r) := by
      refine ((((h2 r).mul_left (r ^ 2)).add ((h1 r).mul_left r)).sub
        ((h0 r).mul_left ((l : ℝ) ^ 2))).congr_fun fun k ↦ ?_
      dsimp only [v]
      rw [hu, euler_sq]
      push_cast
      ring
    have hshift (k : ℕ) : v (k + 1) = β * r ^ 2 * u k r := by
      have hscale : 4 * a ^ 2 = β := by
        unfold a
        rw [div_pow, Real.sq_sqrt hβ.le]
        ring
      dsimp only [v, u]
      rw [show Real.sqrt β * r / 2 = a * r by unfold a; ring, shift_term, hscale]
    have heq := hv.tsum_eq.symm.trans hv.summable.tsum_eq_zero_add
    simp only [hshift, tsum_mul_left, (h0 r).tsum_eq, show v 0 = 0 by simp [v], zero_add] at heq
    linear_combination heq
  · let G := fun r : ℝ ↦ ∑' k : ℕ, coeff a l k * r ^ (2 * k)
    have hG : Continuous G := (termwise ha l (fun k ↦ 2 * k) (fun k ↦ by omega)).1.continuous
    have hG0 : G 0 = a ^ l / l.factorial := by
      unfold G
      rw [tsum_eq_single 0]
      · simp [coeff]
      intro k hk
      rw [zero_pow (by omega : 2 * k ≠ 0), mul_zero]
    have heven (r : ℝ) : F r = G r * r ^ l := by
      rw [hF]
      dsimp only [G]
      rw [← tsum_mul_right]
      exact tsum_congr fun k ↦ by simp only [hu, pow_add, mul_assoc]
    constructor
    · have hlim : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) := hG.continuousAt.continuousWithinAt
      rw [hG0] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with r hr
      exact (div_eq_of_eq_mul (pow_ne_zero l (mem_Ioi.mp hr).ne') (heven r)).symm
    rw [heven, hG0]
    split
    · subst l; simp
    · rw [zero_pow (by assumption), mul_zero]

end MathlibExt
