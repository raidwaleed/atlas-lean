/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

section
/-!
# Ramanujan's Notebooks, Part I, Chapter 8

Statements of entries from B. C. Berndt, *Ramanujan's Notebooks, Part I*
(Springer, 1985), with proofs.
-/

namespace MathlibExt.Analysis.Ramanujan.Part1Ch8

namespace Entry12Qgammaintegers

open scoped Interval
open MeasureTheory

noncomputable section

def chapter8UnitPow (x : ℂ) (u : ℝ) : ℂ :=
  if u = 0 then 0 else Complex.exp (x * Real.log u)

def chapter8Entry12Kernel (x : ℂ) (u : ℝ) : ℂ :=
  if u = 0 then 0
  else if u = 1 then 0
  else
    chapter8UnitPow (x - 2) u * ((1 - u : ℝ) : ℂ) ^ 2 /
      (1 - chapter8UnitPow x u)

def chapter8PhiTerm (x : ℂ) (j : ℕ) : ℂ :=
  let k := j + 1
  2 / ((((k : ℂ) * x) ^ 3) - (k : ℂ) * x)

def chapter8Phi (x : ℂ) : ℂ :=
  1 + ∑' j : ℕ, chapter8PhiTerm x j

/-- Summand as a function of u: cpow form, defined everywhere. -/
private def chapter8Fterm (x : ℂ) (j : ℕ) (u : ℝ) : ℂ :=
  (u : ℂ) ^ ((((j + 1 : ℕ)) : ℂ) * x - 2) * (((1 - u : ℝ)) : ℂ) ^ 2

/-- Real majorant for dominated convergence. -/
private def chapter8Bound (x : ℂ) (j : ℕ) (u : ℝ) : ℝ :=
  u ^ (x.re - 2) * u ^ ((j : ℝ)) * (1 - u) ^ 2

/-- If `1 < x.re`, then `1 < ((j + 1) * x).re` for every natural number `j`. -/
private lemma aux_re_gt_one (x : ℂ) (hx : 1 < x.re) (j : ℕ) :
    1 < ((((j + 1 : ℕ)) : ℂ) * x).re := by
  rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  exact one_lt_mul_of_le_of_lt (Nat.one_le_cast_iff_ne_zero.mpr (Nat.succ_ne_zero j)) hx

/-- If `1 < re z`, then none of the factors `z`, `z - 1`, `z + 1` of `z ^ 3 - z` vanishes. -/
private lemma aux_factors {z : ℂ} (hz : 1 < z.re) : z ≠ 0 ∧ z - 1 ≠ 0 ∧ z + 1 ≠ 0 :=
  ⟨Complex.ne_zero_of_one_lt_re hz,
    Complex.ne_zero_of_re_pos (by rw [Complex.sub_re, Complex.one_re]; linarith),
    Complex.ne_zero_of_re_pos (by rw [Complex.add_re, Complex.one_re]; linarith)⟩

private lemma aux_denom (x : ℂ) (hx : 1 < x.re) (j : ℕ) :
    let k : ℂ := j + 1
    (k * x) ^ 3 - k * x ≠ 0 := by
  intro k
  obtain ⟨h0, h1, h2⟩ := aux_factors (z := k * x) (by simpa [k] using aux_re_gt_one x hx j)
  rw [show (k * x) ^ 3 - k * x = k * x * (k * x - 1) * (k * x + 1) by ring]
  exact mul_ne_zero (mul_ne_zero h0 h1) h2

/-- **Exponential and principal powers agree for positive bases (Chapter 8, Entry 12).** For a
complex number $x$ and a real number $u$, let $P_x(u) = 0$ if $u = 0$ and
$P_x(u) = e^{x \log |u|}$ otherwise. Then for every complex $x$ and every real $u > 0$,
$P_x(u) = u^x$, where $u^x$ is the principal complex power. -/
theorem chapter8UnitPow_eq_cpow (x : ℂ) (u : ℝ) (hu : 0 < u) :
    chapter8UnitPow x u = (u : ℂ) ^ x := by
  unfold chapter8UnitPow
  rw [ite_eq_right hu.ne', Complex.cpow_def_of_ne_zero (by exact_mod_cast hu.ne'),
    Complex.ofReal_log hu.le, mul_comm]

private lemma aux_norm (x : ℂ) (hx : 1 < x.re) (u : ℝ) (hu : u ∈ Set.Ioo 0 1) :
    ‖(u : ℂ) ^ x‖ < 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hu.1]
  exact Real.rpow_lt_one hu.1.le hu.2 (by linarith)

private lemma aux_kernel_ne (x : ℂ) (hx : 1 < x.re) (u : ℝ) (hu : u ∈ Set.Ioo 0 1) :
    1 - (u : ℂ) ^ x ≠ 0 := by
  refine fun h => (aux_norm x hx u hu).ne ?_
  rw [← sub_eq_zero.mp h, norm_one]

private lemma aux_kernel_form (x : ℂ) (u : ℝ) (hu : 0 < u) (hu1 : u ≠ 1) :
    chapter8Entry12Kernel x u =
      (u : ℂ) ^ (x - 2) * ((1 - u : ℝ) : ℂ) ^ 2 /
        (1 - (u : ℂ) ^ x) := by
  unfold chapter8Entry12Kernel
  rw [ite_eq_right hu.ne', ite_eq_right hu1, chapter8UnitPow_eq_cpow (x - 2) u hu,
    chapter8UnitPow_eq_cpow x u hu]

private lemma aux_hasSum (x : ℂ) (hx : 1 < x.re) (u : ℝ) (hu : u ∈ Set.Ioo 0 1) :
    HasSum (fun j => chapter8Fterm x j u) (chapter8Entry12Kernel x u) := by
  have h := (hasSum_geometric_of_norm_lt_one (aux_norm x hx u hu)).mul_left
    ((u : ℂ) ^ (x - 2) * ((1 - u : ℝ) : ℂ) ^ 2)
  rw [← div_eq_mul_inv, ← aux_kernel_form x u hu.1 hu.2.ne] at h
  refine h.congr_fun fun j => ?_
  unfold chapter8Fterm
  rw [← Complex.cpow_nat_mul,
    show ((j + 1 : ℕ) : ℂ) * x - 2 = x - 2 + j * x by push_cast; ring,
    Complex.cpow_add _ _ (by exact_mod_cast hu.1.ne')]
  ring

private lemma aux_normF (x : ℂ) (hx : 1 < x.re) (u : ℝ) (hu : u ∈ Set.Ioo 0 1) (j : ℕ) :
    ‖chapter8Fterm x j u‖ ≤ chapter8Bound x j u := by
  unfold chapter8Fterm chapter8Bound
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu.1, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, ← Real.rpow_add hu.1]
  refine mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge hu.1 hu.2.le ?_) (sq_nonneg _)
  rw [← Complex.ofReal_natCast, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofNat]
  push_cast
  nlinarith [j.cast_nonneg (α := ℝ)]

/-- For `u ∈ (0, 1)`, the majorants `chapter8Bound x j u` form a geometric series in `j`
with ratio `u`, summing to `u ^ (x.re - 2) * (1 - u)`. -/
private lemma aux_bound_hasSum (x : ℂ) (u : ℝ) (hu : u ∈ Set.Ioo 0 1) :
    HasSum (fun j => chapter8Bound x j u) (u ^ (x.re - 2) * (1 - u)) := by
  have h := (hasSum_geometric_of_lt_one hu.1.le hu.2).mul_left (u ^ (x.re - 2) * (1 - u) ^ 2)
  rw [sq, ← mul_assoc, mul_inv_cancel_right₀ (sub_ne_zero.2 hu.2.ne')] at h
  exact h.congr_fun fun j => by unfold chapter8Bound; rw [Real.rpow_natCast]; ring

private lemma aux_expand (z : ℂ) (u : ℝ) (hu : u ≠ 0) :
    ((u : ℂ) ^ (z - 2)) * (((1 - u : ℝ)) : ℂ) ^ 2 =
      (u : ℂ) ^ (z - 2) - 2 * (u : ℂ) ^ (z - 1) + (u : ℂ) ^ z := by
  have hcu : (u : ℂ) ≠ 0 := by exact_mod_cast hu
  have h1 : (u : ℂ) ^ (z - 1) = (u : ℂ) ^ (z - 2) * u := by
    rw [show z - 1 = z - 2 + 1 by ring, Complex.cpow_add _ _ hcu, Complex.cpow_one]
  have h2 : (u : ℂ) ^ z = (u : ℂ) ^ (z - 2) * (u : ℂ) ^ 2 := by
    rw [← Complex.cpow_two, ← Complex.cpow_add _ _ hcu, sub_add_cancel]
  rw [h1, h2]
  push_cast
  ring

private lemma aux_intcpow (w : ℂ) (hw : -1 < w.re) :
    (∫ u in (0:ℝ)..1, ((u : ℂ) ^ w)) = 1 / (w + 1) := by
  have h : w + 1 ≠ 0 :=
    Complex.ne_zero_of_re_pos (by rw [Complex.add_re, Complex.one_re]; linarith)
  simp [integral_cpow (Or.inl hw), Complex.zero_cpow h]

/-- If `1 < re x`, then each summand `chapter8Fterm x j` is integrable on `[0, 1]`, with
integral `chapter8PhiTerm x j`. -/
private lemma aux_termintegral (x : ℂ) (hx : 1 < x.re) (j : ℕ) :
    IntervalIntegrable (chapter8Fterm x j) volume 0 1 ∧
      (∫ u in (0:ℝ)..1, chapter8Fterm x j u) = chapter8PhiTerm x j := by
  set z : ℂ := (((j + 1 : ℕ)) : ℂ) * x
  have hzre : (1:ℝ) < z.re := aux_re_gt_one x hx j
  obtain ⟨hz0, hz1, hz2⟩ := aux_factors hzre
  have h1 : -1 < (z - 2).re := by rw [Complex.sub_re, Complex.re_ofNat]; linarith
  have h2 : -1 < (z - 1).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  have h3 : -1 < z.re := by linarith
  have i1 := intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := 1) h1
  have i2 := (intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := 1) h2).const_mul 2
  have i3 := intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := 1) h3
  have hF : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Ι (0:ℝ) 1 →
      (u:ℂ)^(z-2) - 2*(u:ℂ)^(z-1) + (u:ℂ)^z = chapter8Fterm x j u := by
    filter_upwards [volume.ae_ne 0] with u hu _ using (aux_expand _ _ hu).symm
  refine ⟨((i1.sub i2).add i3).congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 hF), ?_⟩
  rw [← intervalIntegral.integral_congr_ae hF, intervalIntegral.integral_add (i1.sub i2) i3,
    intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul, aux_intcpow _ h1,
    aux_intcpow _ h2, aux_intcpow _ h3, sub_add_cancel, show z - 2 + 1 = z - 1 by ring]
  change _ = 2 / (z ^ 3 - z)
  rw [show z ^ 3 - z = z * (z - 1) * (z + 1) by ring]
  field_simp
  ring

/-- Almost every real number that lies in `(0, 1]` lies in `(0, 1)`. -/
private lemma aux_ae : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Ι (0:ℝ) 1 → u ∈ Set.Ioo 0 1 := by
  filter_upwards [volume.ae_ne 1] with u hu1 hu
  rw [Set.uIoc_of_le zero_le_one] at hu
  exact ⟨hu.1, hu.2.lt_of_ne hu1⟩

private lemma aux_ae_restrict : ∀ᵐ u ∂(volume : Measure ℝ).restrict (Ι 0 1), u ∈ Set.Ioo 0 1 :=
  (ae_restrict_iff' measurableSet_uIoc).2 aux_ae

private lemma aux_hmeas (x : ℂ) (hx : 1 < x.re) (j : ℕ) :
    AEStronglyMeasurable (chapter8Fterm x j) (volume.restrict (Ι (0:ℝ) 1)) :=
  (intervalIntegrable_iff.mp (aux_termintegral x hx j).1).aestronglyMeasurable

private lemma aux_closedIntegrable (x : ℂ) (hx : 1 < x.re) :
    IntervalIntegrable (fun u : ℝ => u ^ (x.re - 2) * (1 - u)) volume 0 1 :=
  (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn (by fun_prop)

private lemma aux_kernel_intervalIntegrable (x : ℂ) (hx : 1 < x.re) :
    IntervalIntegrable (chapter8Entry12Kernel x) volume 0 1 :=
  intervalIntegrable_iff.2 <| (intervalIntegrable_iff.1 (aux_closedIntegrable x hx)).mono'
    ((AEStronglyMeasurable.tsum (aux_hmeas x hx)).congr
      (aux_ae_restrict.mono fun u hu => (aux_hasSum x hx u hu).tsum_eq))
    (aux_ae_restrict.mono fun u hu => (aux_hasSum x hx u hu).norm_le_of_bounded
      (aux_bound_hasSum x u hu) (aux_normF x hx u hu))

/-- **Ramanujan's integral for $\varphi(x) - 1$ with principal powers (Chapter 8, Entry 12).**
Let $x$ be a complex number with $\operatorname{Re} x > 1$. For real $u$ and complex $s$ put
$P_s(u) = 0$ if $u = 0$ and $P_s(u) = e^{s \log |u|}$ otherwise, and define $K_x(0) = 0$,
$K_x(1) = 0$ and $K_x(u) = \frac{P_{x-2}(u)\,(1 - u)^2}{1 - P_x(u)}$ for every other real $u$, the
quotient being taken to be $0$ at $u = -1$, where its denominator vanishes. Let
$\varphi(x) = 1 + \sum_{k \ge 1} \frac{2}{(kx)^3 - kx}$. Then $(kx)^3 - kx \ne 0$ for every
positive integer $k$; the series $\sum_{k \ge 1} \frac{2}{(kx)^3 - kx}$ converges
unconditionally; $K_x(0) = 0$ and $K_x(1) = 0$; for every $u \in (0, 1)$, with $u^x$ and
$u^{x-2}$ the principal complex powers, $1 - u^x \ne 0$ and
$K_x(u) = \frac{u^{x-2}\,(1 - u)^2}{1 - u^x}$; $K_x$ is integrable on $[0, 1]$; and
$$\int_0^1 K_x(u)\,du = \varphi(x) - 1.$$

For $u > 0$ the powers $P_s(u)$ and $u^s$ agree, so this is the same statement as the version
written with $P_s$.
-/
theorem ramanujan_part1_ch8_entry12_qgammaintegers_cpow (x : ℂ) (hx : 1 < x.re) :
    (∀ j : ℕ,
      let k : ℂ := j + 1
      (k * x) ^ 3 - k * x ≠ 0) ∧
      Summable (chapter8PhiTerm x) ∧
      chapter8Entry12Kernel x 0 = 0 ∧
      chapter8Entry12Kernel x 1 = 0 ∧
      (∀ u : ℝ, u ∈ Set.Ioo 0 1 →
        1 - (u : ℂ) ^ x ≠ 0 ∧
          chapter8Entry12Kernel x u =
            (u : ℂ) ^ (x - 2) * ((1 - u : ℝ) : ℂ) ^ 2 /
              (1 - (u : ℂ) ^ x)) ∧
      IntervalIntegrable (chapter8Entry12Kernel x) volume 0 1 ∧
      (∫ u in (0 : ℝ)..1, chapter8Entry12Kernel x u) =
        chapter8Phi x - 1 := by
  have h : HasSum (fun j => ∫ u in (0:ℝ)..1, chapter8Fterm x j u)
      (∫ u in (0:ℝ)..1, chapter8Entry12Kernel x u) :=
    intervalIntegral.hasSum_integral_of_dominated_convergence (fun j u => chapter8Bound x j u)
      (aux_hmeas x hx) (fun j => aux_ae.mono fun u h hu => aux_normF x hx u (h hu) j)
      (aux_ae.mono fun u h hu => (aux_bound_hasSum x u (h hu)).summable)
      ((aux_closedIntegrable x hx).congr_ae
        (aux_ae_restrict.mono fun u hu => (aux_bound_hasSum x u hu).tsum_eq.symm))
      (aux_ae.mono fun u h hu => aux_hasSum x hx u (h hu))
  simp only [(aux_termintegral x hx _).2] at h
  refine ⟨aux_denom x hx, h.summable, ?_, ?_,
    fun u hu => ⟨aux_kernel_ne x hx u hu, aux_kernel_form x u hu.1 hu.2.ne⟩,
    aux_kernel_intervalIntegrable x hx, ?_⟩
  · unfold chapter8Entry12Kernel
    simp
  · unfold chapter8Entry12Kernel
    simp
  · unfold chapter8Phi
    rw [h.tsum_eq, add_sub_cancel_left]

/-- **Ramanujan's integral for $\varphi(x) - 1$ (Chapter 8, Entry 12).** Let $x$ be a complex
number with $\operatorname{Re} x > 1$. For real $u$ and complex $s$ put $P_s(u) = 0$ if $u = 0$
and $P_s(u) = e^{s \log |u|}$ otherwise, and define $K_x(0) = 0$, $K_x(1) = 0$ and
$K_x(u) = \frac{P_{x-2}(u)\,(1 - u)^2}{1 - P_x(u)}$ for every other real $u$, the quotient being
taken to be $0$ at $u = -1$, where its denominator vanishes. Let
$\varphi(x) = 1 + \sum_{k \ge 1} \frac{2}{(kx)^3 - kx}$. Then $(kx)^3 - kx \ne 0$ for every
positive integer $k$; the series $\sum_{k \ge 1} \frac{2}{(kx)^3 - kx}$ converges
unconditionally; $K_x(0) = 0$ and $K_x(1) = 0$; for every $u \in (0, 1)$,
$1 - P_x(u) \ne 0$ and $K_x(u) = \frac{P_{x-2}(u)\,(1 - u)^2}{1 - P_x(u)}$; $K_x$ is integrable
on $[0, 1]$; and
$$\int_0^1 K_x(u)\,du = \varphi(x) - 1.$$

Source: Bruce C. Berndt, Ramanujan's Notebooks, Part I, Chapter 8.
-/
theorem ramanujan_part1_ch8_entry12_qgammaintegers (x : ℂ) (hx : 1 < x.re) :
    (∀ j : ℕ,
      let k : ℂ := j + 1
      (k * x) ^ 3 - k * x ≠ 0) ∧
      Summable (chapter8PhiTerm x) ∧
      chapter8Entry12Kernel x 0 = 0 ∧
      chapter8Entry12Kernel x 1 = 0 ∧
      (∀ u : ℝ, u ∈ Set.Ioo 0 1 →
        1 - chapter8UnitPow x u ≠ 0 ∧
          chapter8Entry12Kernel x u =
            chapter8UnitPow (x - 2) u * ((1 - u : ℝ) : ℂ) ^ 2 /
              (1 - chapter8UnitPow x u)) ∧
      IntervalIntegrable (chapter8Entry12Kernel x) volume 0 1 ∧
      (∫ u in (0 : ℝ)..1, chapter8Entry12Kernel x u) =
        chapter8Phi x - 1 := by
  obtain ⟨hdenom, hsum, hk0, hk1, hker, hint, hval⟩ :=
    ramanujan_part1_ch8_entry12_qgammaintegers_cpow x hx
  refine ⟨hdenom, hsum, hk0, hk1, fun u hu => ?_, hint, hval⟩
  rw [chapter8UnitPow_eq_cpow x u hu.1, chapter8UnitPow_eq_cpow (x - 2) u hu.1]
  exact hker u hu

end
end Entry12Qgammaintegers
end MathlibExt.Analysis.Ramanujan.Part1Ch8
end
