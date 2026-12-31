/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import MathlibExt.NumberTheory.CatalanOddMultipleHarmonicDivTsum
public import MathlibExt.NumberTheory.CentralBinomialBetaPartialFractions
public import MathlibExt.NumberTheory.HyperharmonicEulerCentralBinomial
public import MathlibExt.NumberTheory.HyperharmonicEulerSums
public import MathlibExt.NumberTheory.HyperharmonicEulerSumsCentralBinomOddHarmonicSubDivChooseHalfSqTsum

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.RingTheory.Polynomial.Vieta
import MathlibExt.Analysis.SpecialFunctions.Gamma.Digamma
import MathlibExt.NumberTheory.OddZetaDirichletBetaEulerDirichletBetaTwoMulAddOne

/-!
# Quarter-shift hyperharmonic Euler sums

`MetaMathlibExt.hyperharmonicEulerSum_quarter_mem_eulerSumBetaPeriodAlgebra`
gives convergence and period algebra membership at both odd quarters and their translates.
-/

namespace MetaMathlibExt

@[expose] public section

open Real

section Helpers

open Finset Filter MeasureTheory Set Polynomial
open scoped Topology

-- The coefficient of degree k in the rising factorial, divided by n!, gives the
-- real form of the generalized hyperharmonic number.
private noncomputable def P (x : ℝ) (n : ℕ) : ℝ[X] :=
  ∏ j ∈ range n, (X + C (x + j))

private noncomputable def H (n k : ℕ) (x : ℝ) : ℝ :=
  (P x n).coeff k / n.factorial

private lemma castH (n k : ℕ) (x : ℝ) :
    (H n k x : ℂ) = generalizedHyperharmonic n k x := by
  unfold H P generalizedHyperharmonic
  split_ifs with h
  · rw [Finset.prod_X_add_C_coeff _ _ (by simpa using h), card_range]
    push_cast
    rfl
  · rw [coeff_eq_zero_of_natDegree_lt, zero_div, Complex.ofReal_zero]
    apply lt_of_le_of_lt _ (Nat.lt_of_not_le h)
    calc
      _ ≤ ∑ j ∈ range n, (X + C (x + j)).natDegree := natDegree_prod_le _ _
      _ = n := by simp only [natDegree_X_add_C, sum_const, card_range, smul_eq_mul, mul_one]

private lemma Hstep (n k : ℕ) (x : ℝ) :
    H (n + 1) k x = ((x + n) * H n k x + if k = 0 then 0 else H n (k - 1) x) /
      (n + 1) := by
  have h : P x (n + 1) = P x n * (X + C (x + n)) := prod_range_succ _ _
  unfold H
  rw [h, mul_add, coeff_add, coeff_mul_C, Nat.factorial_succ]
  cases k <;> simp [coeff_mul_X, div_eq_mul_inv, mul_inv_rev] <;> ring

private lemma Hshift (n k : ℕ) (x : ℝ) :
    (n + 1 : ℝ) * H (n + 1) k x =
      x * H n k (x + 1) + if k = 0 then 0 else H n (k - 1) (x + 1) := by
  have h : P x (n + 1) = P (x + 1) n * (X + C x) := by
    unfold P
    rw [prod_range_succ']
    simp [add_assoc, add_comm, add_left_comm, mul_comm]
  unfold H
  rw [h, mul_add, coeff_add, coeff_mul_C, Nat.factorial_succ]
  cases k <;> simp [coeff_mul_X] <;> field_simp; ring

private lemma Hderiv (n k : ℕ) (x : ℝ) :
    HasDerivAt (H n k) ((k + 1) * H n (k + 1) x) x := by
  induction n generalizing k with
  | zero =>
    unfold H
    simpa [P, coeff_one] using hasDerivAt_const x (if k = 0 then (1 : ℝ) else 0)
  | succ n ih =>
    have h := ((hasDerivAt_id' x).add_const (n : ℝ)).mul (ih k)
    rw [show H (n + 1) k = _ from funext (Hstep n k), Hstep n (k + 1)]
    cases k with
    | zero =>
      simpa [Hstep, mul_comm, add_comm] using h.div_const (n + 1 : ℝ)
    | succ k =>
      convert (h.add (ih k)).div_const (n + 1 : ℝ) using 1
      · simp
      · simp
        ring

private lemma realPsi_differentiable (a : ℝ) (ha : 0 < a) :
    DifferentiableAt ℝ realPsi a := by
  have hnon : ∀ n : ℕ, (a : ℂ) ≠ -(n : ℂ) := by
    intro n h
    have h' := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at h'
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hd := (Complex.analyticAt_digamma (a : ℂ) hnon).differentiableAt.hasDerivAt.real_of_complex
  have he : (fun t : ℝ => (Complex.digamma (t : ℂ)).re) =ᶠ[𝓝 a] realPsi := by
    filter_upwards [Ioi_mem_nhds ha] with t ht
    rw [realPsi_complex t ht, Complex.ofReal_re]
  exact (hd.congr_of_eventuallyEq he.symm).differentiableAt

private lemma realPsi_succ (a : ℝ) (ha : 0 < a) :
    realPsi (a + 1) = realPsi a + a⁻¹ := by
  apply Complex.ofReal_injective
  rw [← realPsi_complex (a + 1) (by positivity)]
  simp only [Complex.ofReal_add, Complex.ofReal_inv, Complex.ofReal_one]
  rw [← realPsi_complex a ha]
  exact Complex.digamma_apply_add_one (a : ℂ) (by
    intro n h
    have h' := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at h'
    linarith [Nat.cast_nonneg (α := ℝ) n])

private lemma Hzero (n : ℕ) (x : ℝ) : H n 0 x = Ring.multichoose x n := by
  rw [multichoose_product]
  unfold H P
  change constantCoeff _ / _ = _
  simp

-- Reserving a quarter of the radius for the coefficient bounds every depth by
-- a multiple of the same summable majorant after division by n + a.
private lemma Hbound (n k : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 / 4 : ℝ) (1 / 4)) :
    |H n k x| ≤ 4 ^ k * Ring.multichoose (1 / 2 : ℝ) n := by
  induction n generalizing k with
  | zero =>
    rw [← Hzero]
    cases k <;> simp [H, P, coeff_one]
  | succ n ih =>
    have hm := multichoose_nonnegative (1 / 2) (by norm_num) n
    have hx' : |x + n| ≤ 1 / 4 + (n : ℝ) :=
      (abs_add_le _ _).trans (add_le_add (abs_le.mpr ⟨by linarith [hx.1], hx.2.le⟩)
        (le_of_eq (abs_of_nonneg (Nat.cast_nonneg n))))
    have h := mul_le_mul hx' (ih k) (abs_nonneg _) (by positivity)
    rw [Hstep, ← Hzero, Hstep, Hzero, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 1),
      ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    cases k with
    | zero => simp; simp at h; nlinarith
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_succ] at *
      linarith [ih k]

private noncomputable def S (k p : ℕ) (x a : ℝ) :=
  ∑' n : ℕ, H n k x / ((n : ℝ) + a) ^ p

private lemma Ssum (k : ℕ) {x a : ℝ} (hx : x ∈ Ioo (-1 / 4 : ℝ) (1 / 4)) (ha : 0 < a) :
    Summable (fun n : ℕ => H n k x / ((n : ℝ) + a)) := by
  refine Summable.of_norm_bounded
    ((multichoose_beta_hasSum (1 / 2) a (by norm_num) (by norm_num) ha).summable.mul_left
      (4 ^ k)) fun n => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (n : ℝ) + a), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (Hbound n k hx) (by positivity)

private lemma Sderiv (k : ℕ) {x a : ℝ} (hx : x ∈ Ioo (-1 / 4 : ℝ) (1 / 4)) (ha : 0 < a) :
    HasDerivAt (fun y => S k 1 y a) ((k + 1) * S (k + 1) 1 x a) x := by
  let g (n : ℕ) (y : ℝ) := H n k y / (n + a)
  let d (n : ℕ) (y : ℝ) := ((k : ℝ) + 1) * (H n (k + 1) y / (n + a))
  have h := (multichoose_beta_hasSum (1 / 2) a (by norm_num) (by norm_num) ha).summable
  simp only [S, pow_one, ← tsum_mul_left]
  refine hasDerivAt_tsum_of_isPreconnected (g := g) (g' := d)
    ((h.mul_left (4 ^ (k + 1))).mul_left (k + 1 : ℝ)) isOpen_Ioo isPreconnected_Ioo
    ?_ ?_ hx (Ssum k hx ha) hx
  · intro n y _
    simpa only [g, d, mul_div_assoc] using (Hderiv n k y).div_const (n + a)
  · intro n y hy
    simp only [d, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by positivity :
      (0 : ℝ) < k + 1), abs_of_pos (by positivity : (0 : ℝ) < n + a), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Hbound n _ hy)
      (by positivity)) (by positivity)

private lemma weightSum (w : ℕ → ℝ) (p : ℕ) {a : ℝ} (ha : 0 < a)
    (h : Summable (fun n : ℕ => w n / ((n : ℝ) + a) ^ p)) :
    Summable (fun n : ℕ => w n / ((n : ℝ) + a) ^ (p + 1)) := by
  refine Summable.of_norm_bounded (h.norm.div_const a) fun n => ?_
  simp only [norm_mul, norm_div, norm_pow, Real.norm_eq_abs, abs_of_pos (by positivity :
    0 < (n : ℝ) + a), pow_succ, div_div]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg n)) (by positivity)

private lemma weightDeriv (w : ℕ → ℝ) (p : ℕ)
    (h : ∀ a : ℝ, 0 < a → Summable (fun n : ℕ => w n / ((n : ℝ) + a) ^ p))
    {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun y => ∑' n : ℕ, w n / ((n : ℝ) + y) ^ p)
      (-(p : ℝ) * ∑' n : ℕ, w n / ((n : ℝ) + a) ^ (p + 1)) a := by
  let g (n : ℕ) (y : ℝ) := w n / ((n : ℝ) + y) ^ p
  let d (n : ℕ) (y : ℝ) := -(p : ℝ) * (w n / ((n : ℝ) + y) ^ (p + 1))
  rw [← tsum_mul_left]
  have ha' : a ∈ Ioi (a / 2) := by simp; linarith
  refine hasDerivAt_tsum_of_isPreconnected (g := g) (g' := d)
    ((weightSum w p (half_pos ha) (h _ (half_pos ha))).norm.mul_left ‖-(p : ℝ)‖)
    isOpen_Ioi isPreconnected_Ioi ?_ ?_ ha' (h _ ha) ha'
  · intro n y hy
    have hy' := lt_trans (half_pos ha) (mem_Ioi.mp hy)
    have hn : (n : ℝ) + y ≠ 0 := by positivity
    convert (hasDerivAt_const y (w n)).fun_div (((hasDerivAt_id' y).const_add (n : ℝ)).pow p)
      (pow_ne_zero p hn) using 1
    dsimp [d]
    cases p with
    | zero => simp
    | succ p => simp only [Nat.add_sub_cancel, pow_succ]; field_simp; ring
  · intro n y hy
    have hy' := lt_trans (half_pos ha) (mem_Ioi.mp hy)
    simp only [d, norm_mul, norm_div, norm_pow, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < (n : ℝ) + y),
      abs_of_pos (by positivity : 0 < (n : ℝ) + a / 2)]
    gcongr
    exact (mem_Ioi.mp hy).le

private noncomputable def Z (p : ℕ) (a : ℝ) :=
  ∑' n : ℕ, 1 / ((n : ℝ) + a) ^ p

private lemma Zsum {p : ℕ} (hp : 1 < p) (a : ℝ) (ha : 0 < a) :
    Summable (fun n : ℕ => 1 / ((n : ℝ) + a) ^ p) := by
  · rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun n => by positivity) ?_
      (((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hp)))
    intro n
    gcongr
    exact le_add_of_nonneg_right ha.le

private lemma Zshift {p : ℕ} (hp : 1 < p) {a : ℝ} (ha : 0 < a) :
    Z p (a + 1) = Z p a - 1 / a ^ p := by
  have h := (Zsum hp a ha).sum_add_tsum_nat_add 1
  simp only [sum_range_one, Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one,
    add_right_comm _ 1 a, add_assoc] at h
  unfold Z
  rw [eq_sub_iff_add_eq, add_comm]
  exact h

private lemma Zderiv {p : ℕ} (hp : 1 < p) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (Z p) (-(p : ℝ) * Z (p + 1) a) a :=
  weightDeriv (fun _ => 1) p (Zsum hp) ha

private lemma psiDeriv {a : ℝ} (ha : 0 < a) : HasDerivAt realPsi (Z 2 a) a := by
  have hd := (realPsi_differentiable (a + 1) (by positivity)).hasDerivAt
  have he : realPsi =ᶠ[𝓝 (a + 1)] (deriv (fun x => Real.log (Real.Gamma x))) := by
    filter_upwards [Ioi_mem_nhds (by positivity : 0 < a + 1)] with t ht
    exact (Real.deriv_log_Gamma t ht).symm
  rw [he.deriv_eq, Real.deriv_deriv_log_Gamma_add_one a ha] at hd
  have hv : (∑' n : ℕ, 1 / (a + (n : ℝ) + 1) ^ 2) = Z 2 (a + 1) := by
    unfold Z
    apply tsum_congr
    intro n
    rw [add_comm a, add_assoc]
  rw [hv, Zshift (by decide) ha] at hd
  have h := (hd.comp a ((hasDerivAt_id' a).add_const 1)).sub
    ((hasDerivAt_id' a).inv ha.ne')
  have heq : realPsi =ᶠ[𝓝 a] fun y => realPsi (y + 1) - y⁻¹ := by
    filter_upwards [Ioi_mem_nhds ha] with y hy
    rw [realPsi_succ y hy, add_sub_cancel_right]
  exact (h.congr_of_eventuallyEq heq).congr_deriv (by ring)

private lemma betaEq {x a : ℝ} (hx : x ∈ Ico (0 : ℝ) (1 / 4)) (ha : 0 < a) :
    S 0 1 x a = realBeta a (1 - x) := by
  simp only [S, Hzero, pow_one]
  rcases hx.1.eq_or_lt with he | h
  · subst x
    have hz (n : ℕ) : Ring.multichoose (0 : ℝ) (n + 1) = 0 := by
      rw [multichoose_product, prod_range_succ']
      simp
    rw [tsum_eq_single 0 (fun n hn => by cases n <;> simp_all)]
    simp [realBeta, Real.Gamma_add_one ha.ne']
    field_simp [(Real.Gamma_pos_of_pos ha).ne']
  · exact (multichoose_beta_hasSum x a h (by linarith [hx.2]) ha).tsum_eq

private lemma betaDeriv {x a : ℝ} (hx : x ∈ Ico (0 : ℝ) (1 / 4)) (ha : 0 < a) :
    HasDerivWithinAt (fun y => S 0 1 y a)
      (S 0 1 x a * (realPsi (a + 1 - x) - realPsi (1 - x))) (Ico 0 (1 / 4)) x := by
  have hb : 0 < 1 - x := by linarith [hx.2]
  have h := (realBeta_derivative (1 - x) a hb ha).comp x
    ((hasDerivAt_id' x).const_sub 1)
  rw [betaEq hx ha]
  have he (y : ℝ) : realBeta (1 - y) a = realBeta a (1 - y) := by
    unfold realBeta
    rw [mul_comm, add_comm]
  apply (h.hasDerivWithinAt.congr_of_mem (fun y hy => (betaEq hy ha).trans (he y).symm)
    hx).congr_deriv
  rw [he, show 1 - x + a = a + 1 - x by ring]
  ring

-- Expressions in the beta integral and logarithmic derivatives. They are closed under
-- differentiation in x, and their restrictions to x = 0 under differentiation in a.

private inductive Expr : (ℝ → ℝ → ℝ) → Prop
  | beta : Expr (S 0 1)
  | psi : Expr (fun x a => realPsi (a + 1 - x) - realPsi (1 - x))
  | shifted (p : ℕ) (hp : 1 < p) : Expr (fun x a => Z p (a + 1 - x))
  | zeta (p : ℕ) (hp : 1 < p) : Expr (fun x _ => Z p (1 - x))
  | rat (q : ℚ) : Expr (fun _ _ => (q : ℝ))
  | add {f g} : Expr f → Expr g → Expr (fun x a => f x a + g x a)
  | mul {f g} : Expr f → Expr g → Expr (fun x a => f x a * g x a)

private lemma Expr.nat (n : ℕ) : Expr (fun _ _ => (n : ℝ)) := by
  simpa using Expr.rat n

private lemma Expr.neg {f} (h : Expr f) : Expr (fun x a => -f x a) := by
  simpa using (Expr.rat (-1)).mul h

private lemma Expr.zero : Expr (fun _ _ => 0) := by simpa using Expr.rat 0

private lemma Expr.dx {f} (hf : Expr f) :
    ∃ g, Expr g ∧ ∀ x ∈ Ico (0 : ℝ) (1 / 4), ∀ a : ℝ, 0 < a →
      HasDerivWithinAt (fun y => f y a) (g x a) (Ico 0 (1 / 4)) x := by
  induction hf with
  | beta => exact ⟨_, Expr.beta.mul Expr.psi, fun _ hx _ ha => betaDeriv hx ha⟩
  | psi =>
    refine ⟨_, (Expr.shifted 2 (by decide)).neg.add (Expr.zeta 2 (by decide)), ?_⟩
    intro x hx a ha
    have h := (psiDeriv (by linarith [hx.2] : 0 < a + 1 - x)).comp x
      ((hasDerivAt_id' x).const_sub (a + 1))
    have h' := (psiDeriv (by linarith [hx.2] : 0 < 1 - x)).comp x
      ((hasDerivAt_id' x).const_sub 1)
    exact ((h.sub h').congr_deriv (by ring)).hasDerivWithinAt
  | shifted p hp =>
    refine ⟨_, (Expr.nat p).mul (Expr.shifted (p + 1) (by omega)), ?_⟩
    intro x hx a ha
    have h := (Zderiv hp (by linarith [hx.2] : 0 < a + 1 - x)).comp x
      ((hasDerivAt_id' x).const_sub (a + 1))
    exact (h.congr_deriv (by ring)).hasDerivWithinAt
  | zeta p hp =>
    refine ⟨_, (Expr.nat p).mul (Expr.zeta (p + 1) (by omega)), ?_⟩
    intro x hx a _
    have h := (Zderiv hp (by linarith [hx.2] : 0 < 1 - x)).comp x
      ((hasDerivAt_id' x).const_sub 1)
    exact (h.congr_deriv (by ring)).hasDerivWithinAt
  | rat q => exact ⟨_, Expr.zero, fun x _ _ _ => (hasDerivAt_const x _).hasDerivWithinAt⟩
  | add _ _ ih ij =>
    obtain ⟨_, hu, du⟩ := ih
    obtain ⟨_, hv, dv⟩ := ij
    exact ⟨_, hu.add hv, fun x hx a ha => (du x hx a ha).add (dv x hx a ha)⟩
  | mul hf hg ih ij =>
    obtain ⟨_, hu, du⟩ := ih
    obtain ⟨_, hv, dv⟩ := ij
    exact ⟨_, (hu.mul hg).add (hf.mul hv), fun x hx a ha =>
      (du x hx a ha).mul (dv x hx a ha)⟩

private lemma betaZero {a : ℝ} (ha : 0 < a) : S 0 1 0 a = a⁻¹ := by
  rw [betaEq (by constructor <;> norm_num) ha]
  simp [realBeta, Real.Gamma_add_one ha.ne']
  field_simp [(Real.Gamma_pos_of_pos ha).ne']

private lemma Expr.da {f} (hf : Expr f) :
    ∃ g, Expr g ∧ ∀ a : ℝ, 0 < a → HasDerivAt (f 0) (g 0 a) a := by
  induction hf with
  | beta =>
    refine ⟨_, (Expr.beta.mul Expr.beta).neg, fun a ha => ?_⟩
    have he : S 0 1 0 =ᶠ[𝓝 a] fun y => y⁻¹ := by
      filter_upwards [Ioi_mem_nhds ha] with y hy using betaZero hy
    rw [betaZero ha]
    exact (((hasDerivAt_id' a).inv ha.ne').congr_of_eventuallyEq he).congr_deriv
      (by field_simp)
  | psi =>
    refine ⟨_, Expr.shifted 2 (by decide), fun a ha => ?_⟩
    simp only [sub_zero]
    exact (((psiDeriv (by positivity : 0 < a + 1)).comp a
      ((hasDerivAt_id' a).add_const 1)).sub_const (realPsi 1)).congr_deriv (by ring)
  | shifted p hp =>
    refine ⟨_, (Expr.nat p).neg.mul (Expr.shifted (p + 1) (by omega)), fun a ha => ?_⟩
    simp only [sub_zero]
    simpa only [Function.comp_def, mul_one] using ((Zderiv hp (by positivity : 0 < a + 1)).comp a
      ((hasDerivAt_id' a).add_const 1))
  | zeta p hp => exact ⟨_, Expr.zero, fun a _ => hasDerivAt_const a _⟩
  | rat q => exact ⟨_, Expr.zero, fun a _ => hasDerivAt_const a _⟩
  | add _ _ ih ij =>
    obtain ⟨_, hu, du⟩ := ih
    obtain ⟨_, hv, dv⟩ := ij
    exact ⟨_, hu.add hv, fun a ha => (du a ha).add (dv a ha)⟩
  | mul hf hg ih ij =>
    obtain ⟨_, hu, du⟩ := ih
    obtain ⟨_, hv, dv⟩ := ij
    exact ⟨_, (hu.mul hg).add (hf.mul hv), fun a ha => (du a ha).mul (dv a ha)⟩

private lemma depthExpr (k : ℕ) :
    ∃ f, Expr f ∧ ∀ x ∈ Ico (0 : ℝ) (1 / 4), ∀ a : ℝ, 0 < a → S k 1 x a = f x a := by
  induction k with
  | zero => exact ⟨_, Expr.beta, fun _ _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨f, hf, he⟩ := ih
    obtain ⟨g, hg, hd⟩ := hf.dx
    refine ⟨_, (Expr.rat ((k + 1 : ℚ)⁻¹)).mul hg, ?_⟩
    intro x hx a ha
    have h := (hd x hx a ha).congr_of_mem (f₁ := fun y => S k 1 y a)
      (fun y hy => he y hy a ha) hx
    have h' := (Sderiv k ⟨by linarith [hx.1], hx.2⟩ ha).hasDerivWithinAt (s := Set.Ico 0 (1 / 4))
    rw [← h.derivWithin (uniqueDiffOn_Ico _ _ x hx),
      h'.derivWithin (uniqueDiffOn_Ico _ _ x hx)]
    push_cast
    field_simp

private lemma powerSum (k p : ℕ) (hp : 0 < p) (a : ℝ) (ha : 0 < a) :
    Summable (fun n : ℕ => H n k 0 / ((n : ℝ) + a) ^ p) := by
  induction p, hp using Nat.le_induction with
  | base => simpa using Ssum k (by constructor <;> norm_num : (0 : ℝ) ∈ Set.Ioo (-1 / 4) (1 / 4)) ha
  | succ p _ ih => exact weightSum _ _ ha ih

private lemma powerExpr (k p : ℕ) (hp : 0 < p) :
    ∃ f, Expr f ∧ ∀ a : ℝ, 0 < a → S k p 0 a = f 0 a := by
  induction p, hp using Nat.le_induction with
  | base =>
    obtain ⟨f, hf, he⟩ := depthExpr k
    exact ⟨f, hf, he 0 (by constructor <;> norm_num)⟩
  | succ p hp ih =>
    obtain ⟨f, hf, he⟩ := ih
    obtain ⟨g, hg, hd⟩ := hf.da
    refine ⟨_, (Expr.rat (-(p : ℚ)⁻¹)).mul hg, fun a ha => ?_⟩
    have heq : (fun y => S k p 0 y) =ᶠ[𝓝 a] f 0 := by
      filter_upwards [Ioi_mem_nhds ha] with y hy using he y hy
    have h : HasDerivAt (fun y => S k p 0 y) (-(p : ℝ) * S k (p + 1) 0 a) a :=
      weightDeriv _ p (powerSum k p hp) ha
    rw [((hd a ha).congr_of_eventuallyEq heq).unique h]
    push_cast
    field_simp

private noncomputable abbrev A := eulerSumBetaPeriodAlgebra

private lemma ratMem (q : ℚ) : (q : ℂ) ∈ A := by
  simpa using A.algebraMap_mem q

private lemma divNatMem {z : ℂ} (hz : z ∈ A) (n : ℕ) : z / n ∈ A := by
  rw [div_eq_mul_inv]
  exact A.mul_mem hz (by simpa using ratMem (n : ℚ)⁻¹)

private lemma piMem : (π : ℂ) ∈ A := generators_mem_eulerSumBetaPeriodAlgebra.2.1

private lemma zetaMem (p : ℕ) (hp : 1 < p) : riemannZeta p ∈ A := by
  rcases Nat.even_or_odd p with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [show p = 2 * k by omega, Nat.cast_mul, Nat.cast_ofNat,
      riemannZeta_two_mul_nat (by omega : k ≠ 0)]
    exact divNatMem (A.mul_mem (A.mul_mem (A.mul_mem
      (A.pow_mem (A.neg_mem A.one_mem) _) (A.pow_mem (by simp) _))
      (A.pow_mem piMem _)) (ratMem _)) _
  · rw [show p = 2 * (k - 1) + 3 by omega, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_ofNat]
    exact generators_mem_eulerSumBetaPeriodAlgebra.2.2.1 _

private lemma Z_one_mem (p : ℕ) (hp : 1 < p) : (Z p 1 : ℂ) ∈ A := by
  have h := zetaMem p hp
  rw [zeta_nat_eq_tsum_of_gt_one hp] at h
  have he : (Z p 1 : ℂ) = ∑' n : ℕ, 1 / (n : ℂ) ^ p := by
    rw [Z, Complex.ofReal_tsum]
    refine Eq.trans ?_ ((add_left_injective 1).tsum_eq (f := fun n : ℕ => 1 / (n : ℂ) ^ p) ?_)
    · apply tsum_congr
      intro n
      push_cast
      rfl
    · intro n hn
      cases n with
      | zero => simp at hn; omega
      | succ n => exact ⟨n, rfl⟩
  rwa [he]

private lemma castZsum (p : ℕ) (hp : 1 < p) {a : ℝ} (ha : 0 < a) :
    HasSum (fun n : ℕ => 1 / ((n : ℂ) + a) ^ p) (Z p a : ℂ) := by
  simpa only [Z, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow,
    Complex.ofReal_add, Complex.ofReal_natCast] using
    Complex.hasSum_ofReal.mpr (Zsum hp a ha).hasSum

open MathlibExt.Analysis.Ramanujan.Part1Ch7.DirichletBeta

private lemma betaOddMem (k : ℕ) : chapter7DirichletBeta (2 * k + 1) ∈ A := by
  rw [dirichletBeta_two_mul_add_one, ← div_div]
  apply divNatMem
  rw [div_eq_mul_inv]
  exact A.mul_mem (A.mul_mem (A.pow_mem piMem _) (A.intCast_mem _)) (by
      simpa using ratMem ((2 : ℚ) ^ (2 * k + 2))⁻¹)

private lemma betaSeriesMem (p : ℕ) (hp : 1 < p) :
    (∑' n : ℕ, (-1 : ℂ) ^ n / (2 * n + 1 : ℂ) ^ p) ∈ A := by
  rcases Nat.even_or_odd p with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h := generators_mem_eulerSumBetaPeriodAlgebra.2.2.2 (k - 1)
    rw [Complex.ofReal_tsum, show 2 * (k - 1) + 2 = p by omega] at h
    push_cast at h
    exact h
  · have hs : 1 < (p : ℂ).re := by simpa using hp
    let f := LSeries.term (fun n : ℕ => chapter7BetaCharacter (n : ZMod 4)) (p : ℂ)
    have hf : HasSum f (chapter7DirichletBeta p) := by
      rw [chapter7DirichletBeta, ZMod.LFunction_eq_LSeries _ hs]
      exact (ZMod.LSeriesSummable_of_one_lt_re _ hs).LSeriesHasSum
    have he (n : ℕ) : f (2 * n) = 0 := by
      have hc : chapter7BetaCharacter (↑(2 * n : ℕ) : ZMod 4) = 0 := by
        rw [← ZMod.natCast_mod]
        rcases (show 2 * n % 4 = 0 ∨ 2 * n % 4 = 2 by omega) with h | h <;> simp [h]
      simp only [f, LSeries.term, hc, zero_div, ite_self]
    have ho (n : ℕ) : f (2 * n + 1) = (-1 : ℂ) ^ n / (2 * n + 1 : ℂ) ^ p := by
      have hc : chapter7BetaCharacter (↑(2 * n + 1 : ℕ) : ZMod 4) = (-1 : ℂ) ^ n := by
        rw [← ZMod.natCast_mod]
        rcases Nat.even_or_odd n with hn | hn
        · rw [hn.neg_one_pow]
          obtain ⟨m, hm⟩ := hn
          simp [show (2 * n + 1) % 4 = 1 by omega]
        · rw [hn.neg_one_pow]
          obtain ⟨m, hm⟩ := hn
          simp [show (2 * n + 1) % 4 = 3 by omega]
      unfold f
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero (2 * n)), hc, Complex.cpow_natCast]
      push_cast
      rfl
    have h := hf.summable.comp_injective (show Function.Injective (fun n : ℕ => 2 * n + 1)
      from fun n m h => by dsimp at h; omega)
    have hz : HasSum (fun n : ℕ => f (2 * n)) 0 := by simp [he]
    have h' := hf.unique (HasSum.even_add_odd (f := f) hz h.hasSum)
    simp only [Function.comp_def, ho, zero_add] at h'
    rw [← h', hk]
    push_cast
    exact betaOddMem k

-- The sum of the two residue classes comes from the half shift. Their difference
-- comes from the alternating odd denominators of the beta series.
private lemma Zquarter (p : ℕ) (hp : 1 < p) :
    (Z p (1 / 4) : ℂ) ∈ A ∧ (Z p (3 / 4) : ℂ) ∈ A := by
  have hu := castZsum p hp (by norm_num : (0 : ℝ) < 1 / 4)
  have hv := castZsum p hp (by norm_num : (0 : ℝ) < 3 / 4)
  push_cast at hu hv
  have hs : (Z p (1 / 4) : ℂ) + Z p (3 / 4) ∈ A := by
    have h := (hasSum_one_div_nat_add_half_pow p hp).mul_left ((2 : ℂ) ^ p)
    have he : HasSum (fun n : ℕ => (2 : ℂ) ^ p * (1 / ((n : ℂ) + 1 / 2) ^ p))
        ((Z p (1 / 4) : ℂ) + Z p (3 / 4)) := by
      apply HasSum.even_add_odd
      · refine hu.congr_fun fun n => ?_
        push_cast
        rw [show 2 * (n : ℂ) + 1 / 2 = 2 * (n + 1 / 4) by ring, mul_pow]
        field_simp
      · refine hv.congr_fun fun n => ?_
        push_cast
        rw [show 2 * (n : ℂ) + 1 + 1 / 2 = 2 * (n + 3 / 4) by ring, mul_pow]
        field_simp
    rw [he.unique h]
    exact A.mul_mem (A.pow_mem (by simp) _) (A.mul_mem
      (A.sub_mem (A.pow_mem (by simp) _) A.one_mem) (zetaMem p hp))
  have hd : (Z p (1 / 4) : ℂ) - Z p (3 / 4) ∈ A := by
    have he : HasSum (fun n : ℕ => (4 : ℂ) ^ p * ((-1 : ℂ) ^ n / (2 * n + 1 : ℂ) ^ p))
        ((Z p (1 / 4) : ℂ) + -(Z p (3 / 4) : ℂ)) := by
      apply HasSum.even_add_odd
      · refine hu.congr_fun fun n => ?_
        rw [Even.neg_one_pow (even_two.mul_right n)]
        push_cast
        rw [show 2 * (2 * (n : ℂ)) + 1 = 4 * (n + 1 / 4) by ring, mul_pow]
        field_simp
      · refine hv.neg.congr_fun fun n => ?_
        rw [Odd.neg_one_pow (show Odd (2 * n + 1) from ⟨n, rfl⟩)]
        push_cast
        rw [show 2 * (2 * (n : ℂ) + 1) + 1 = 4 * (n + 3 / 4) by ring, mul_pow]
        field_simp
    rw [sub_eq_add_neg, ← he.tsum_eq, tsum_mul_left]
    exact A.mul_mem (A.pow_mem (by simp) _) (betaSeriesMem p hp)
  constructor
  · convert divNatMem (A.add_mem hs hd) 2 using 1
    push_cast
    ring
  · convert divNatMem (A.sub_mem hs hd) 2 using 1
    push_cast
    ring

private lemma psiQuarter :
    ((realPsi (1 / 4) - realPsi 1 : ℝ) : ℂ) ∈ A ∧
    ((realPsi (3 / 4) - realPsi 1 : ℝ) : ℂ) ∈ A := by
  have hi (n : ℤ) : (1 / 4 : ℂ) ≠ (n : ℂ) := by
    intro h
    have hh := congrArg Complex.re h
    norm_num at hh
    have hz : (0 : ℝ) < n ∧ (n : ℝ) < 1 := by constructor <;> linarith
    have h' : (0 : ℤ) < n ∧ n < 1 := by exact_mod_cast hz
    omega
  have h := Complex.digamma_one_sub hi
  have hc : Complex.cot ((Real.pi : ℂ) * (1 / 4)) = 1 := by
    rw [show (Real.pi : ℂ) * (1 / 4) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cot, Real.cot_eq_cos_div_sin, Real.cos_pi_div_four,
      Real.sin_pi_div_four, div_self (by positivity), Complex.ofReal_one]
  rw [show (1 : ℂ) - 1 / 4 = 3 / 4 by norm_num, hc, mul_one] at h
  have hd := Complex.digamma_two_mul (s := 1 / 4) (by
    intro m hm
    have hh := congrArg Complex.re hm
    norm_num at hh
    linarith [Nat.cast_nonneg (α := ℝ) m])
  rw [show (2 : ℂ) * (1 / 4) = 1 / 2 by norm_num, Complex.digamma_one_half,
    show (1 : ℂ) / 4 + 1 / 2 = 3 / 4 by norm_num] at hd
  have hl : Complex.log 2 ∈ A := by
    simpa [Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)] using
      generators_mem_eulerSumBetaPeriodAlgebra.1
  rw [Complex.ofReal_sub, Complex.ofReal_sub, ← realPsi_complex _ one_pos,
    ← realPsi_complex _ (by norm_num : (0 : ℝ) < 1 / 4),
    ← realPsi_complex _ (by norm_num : (0 : ℝ) < 3 / 4)]
  push_cast
  rw [Complex.digamma_one]
  have h3 := A.neg_mem (A.mul_mem (show (3 : ℂ) ∈ A by simp) hl)
  constructor
  · convert A.sub_mem h3 (divNatMem piMem 2) using 1
    push_cast
    linear_combination -hd - h / 2
  · convert A.add_mem h3 (divNatMem piMem 2) using 1
    push_cast
    linear_combination -hd + h / 2

private def Regular (a : ℚ) : Prop :=
  0 < (a : ℝ) ∧ ((realPsi a - realPsi 1 : ℝ) : ℂ) ∈ A ∧
    ∀ p : ℕ, 1 < p → (Z p a : ℂ) ∈ A

private lemma Regular.succ {a : ℚ} (h : Regular a) : Regular (a + 1) := by
  obtain ⟨ha, hd, hz⟩ := h
  unfold Regular
  push_cast
  refine ⟨by positivity, ?_, fun p hp => ?_⟩
  · rw [realPsi_succ _ ha, Complex.ofReal_add, add_sub_right_comm, ← Complex.ofReal_sub]
    exact A.add_mem hd (by simpa using ratMem a⁻¹)
  · rw [Zshift hp ha, Complex.ofReal_sub]
    exact A.sub_mem (hz p hp) (by simpa using ratMem (1 / a ^ p))

private lemma Expr.mem {f} (hf : Expr f) {a : ℚ} (h : Regular a) : (f 0 a : ℂ) ∈ A := by
  induction hf with
  | beta =>
    rw [betaZero h.1]
    simpa using ratMem a⁻¹
  | psi => simpa using h.succ.2.1
  | shifted p hp => simpa using h.succ.2.2 p hp
  | zeta p hp => simpa using Z_one_mem p hp
  | rat q => simpa using ratMem q
  | add _ _ ih ij => rw [Complex.ofReal_add]; exact A.add_mem ih ij
  | mul _ _ ih ij => rw [Complex.ofReal_mul]; exact A.mul_mem ih ij

-- Keep the sum and its membership together when passing to tails and linear combinations.
private def Good (f : ℕ → ℝ) : Prop :=
  ∃ v : ℝ, HasSum f v ∧ (v : ℂ) ∈ A

private lemma Good.add {f g} (hf : Good f) (hg : Good g) : Good (fun n => f n + g n) := by
  obtain ⟨_, h, hm⟩ := hf
  obtain ⟨_, h', hm'⟩ := hg
  exact ⟨_, h.add h', by rw [Complex.ofReal_add]; exact A.add_mem hm hm'⟩

private lemma Good.sub {f g} (hf : Good f) (hg : Good g) : Good (fun n => f n - g n) := by
  obtain ⟨_, h, hm⟩ := hf
  obtain ⟨_, h', hm'⟩ := hg
  exact ⟨_, h.sub h', by rw [Complex.ofReal_sub]; exact A.sub_mem hm hm'⟩

private lemma Good.scale {f} (hf : Good f) (q : ℚ) : Good (fun n => (q : ℝ) * f n) := by
  obtain ⟨_, h, hm⟩ := hf
  exact ⟨_, h.mul_left _, by push_cast; exact A.mul_mem (ratMem _) hm⟩

private lemma Good.congr {f g} (hf : Good f) (he : ∀ n, g n = f n) : Good g :=
  (funext he).symm ▸ hf

private lemma Good.tail {f} (hf : Good f) (h0 : (f 0 : ℂ) ∈ A) : Good (fun n => f (n + 1)) := by
  obtain ⟨_, h, hm⟩ := hf
  exact ⟨_, (hasSum_nat_add_iff' 1).mpr h, by
    rw [sum_range_one, Complex.ofReal_sub]; exact A.sub_mem hm h0⟩

private lemma good_of_tail {f} (hf : Good (fun n => f (n + 1))) (h0 : (f 0 : ℂ) ∈ A) :
    Good f := by
  obtain ⟨_, h, hm⟩ := hf
  exact ⟨_, (hasSum_nat_add_iff 1).mp h, by
    rw [sum_range_one, Complex.ofReal_add]; exact A.add_mem hm h0⟩

private noncomputable def T (k r p : ℕ) (a : ℚ) (n : ℕ) :=
  H n k r / ((n : ℝ) + a) ^ p

private lemma Tzero (k r p : ℕ) (a : ℚ) : (T k r p a 0 : ℂ) ∈ A := by
  cases k with
  | zero => simpa [T, H, P] using ratMem (1 / a ^ p)
  | succ k => simp [T, H, P, coeff_one]

private lemma regularGood {a : ℚ} (h : Regular a) (k p : ℕ) (hp : 0 < p) :
    Good (T k 0 p a) := by
  obtain ⟨f, hf, he⟩ := powerExpr k p hp
  refine ⟨S k p 0 a, ?_, ?_⟩
  · unfold T
    simp only [Nat.cast_zero]
    exact (powerSum k p hp a h.1).hasSum
  · rw [he _ h.1]
    exact hf.mem h

private noncomputable def prev (k p : ℕ) (a : ℚ) (n : ℕ) :=
  if k = 0 then 0 else T (k - 1) 0 p a n

private lemma prevGood {a : ℚ} {p : ℕ} (h : ∀ k, Good (T k 0 p a)) (k : ℕ) :
    Good (prev k p a) := by
  cases k with
  | zero => exact ⟨0, by unfold prev; simp, by simp⟩
  | succ k => unfold prev; simpa only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using h k

-- Moving the shift down by one uses the recurrence for H at n + 1. At p = 1
-- combine the two terms of power zero before summing them.
private lemma stepBack (a : ℚ) (hne : ∀ n : ℕ, (n : ℝ) + a ≠ 0)
    (h : ∀ k p : ℕ, 0 < p → Good (T k 0 p (a + 1))) (k p : ℕ) (hp : 0 < p) :
    Good (T k 0 p a) := by
  have ha' : (a : ℝ) ≠ 0 := by simpa using hne 0
  induction p, hp using Nat.le_induction with
  | base =>
    have h1 : ∀ j, Good (T j 0 1 1) := fun j => regularGood
      ⟨by norm_num, by simp, fun p hp => by simpa using Z_one_mem p hp⟩ j 1 one_pos
    have h2 := ((prevGood h1 k).sub (h1 k)).add
      (((h k 1 one_pos).scale (a + 1)).sub (prevGood (fun j => h j 1 one_pos) k))
    refine good_of_tail ((h2.scale a⁻¹).congr ?_) (Tzero _ _ _ _)
    intro n
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hna : (n : ℝ) + 1 + a ≠ 0 := by simpa using hne (n + 1)
    simp only [prev, T, Nat.cast_zero, Nat.cast_add, Nat.cast_one, Hstep, zero_add,
      Rat.cast_inv, Rat.cast_add, Rat.cast_one, pow_one,
      show (n : ℝ) + ((a : ℝ) + 1) = n + 1 + a by ring]
    split <;> field_simp <;> ring
  | succ p hp ih =>
    have h2 := ((ih.tail (Tzero _ _ _ _)).sub (h k p hp)).add
      (((h k (p + 1) (by omega)).scale (a + 1)).sub
        (prevGood (fun j => h j (p + 1) (by omega)) k))
    refine good_of_tail ((h2.scale a⁻¹).congr ?_) (Tzero _ _ _ _)
    intro n
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hna : (n : ℝ) + 1 + a ≠ 0 := by simpa using hne (n + 1)
    simp only [prev, T, Nat.cast_zero, Nat.cast_add, Nat.cast_one, Hstep, zero_add,
      Rat.cast_inv, Rat.cast_add, Rat.cast_one, pow_succ,
      show (n : ℝ) + ((a : ℝ) + 1) = n + 1 + a by ring]
    split <;> field_simp <;> ring

private def Quarter (a : ℚ) : Prop :=
  ∃ (c : ℤ) (b : ℚ), (b = 1 / 4 ∨ b = 3 / 4) ∧ a = c + b

private lemma Quarter.sub_one {a : ℚ} (ha : Quarter a) : Quarter (a - 1) := by
  obtain ⟨c, b, hb, rfl⟩ := ha
  exact ⟨c - 1, b, hb, by push_cast; ring⟩

private lemma Quarter.ne {a : ℚ} (ha : Quarter a) (n : ℕ) : (n : ℝ) + a ≠ 0 := by
  obtain ⟨c, b, hb, rfl⟩ := ha
  intro he
  have h : (0 : ℝ) < ((-((n : ℤ) + c) : ℤ) : ℝ) ∧
      ((-((n : ℤ) + c) : ℤ) : ℝ) < 1 := by
    rcases hb with rfl | rfl <;> push_cast at he ⊢ <;> constructor <;> linarith
  have h' : (0 : ℤ) < -(n + c) ∧ -(n + c) < 1 := by exact_mod_cast h
  omega

private lemma quarterRegular {b : ℚ} (hb : b = 1 / 4 ∨ b = 3 / 4) : Regular b := by
  rcases hb with rfl | rfl
  · exact ⟨by norm_num, by simpa using psiQuarter.1,
      fun p hp => by simpa using (Zquarter p hp).1⟩
  · exact ⟨by norm_num, by simpa using psiQuarter.2,
      fun p hp => by simpa using (Zquarter p hp).2⟩

private lemma orderZero {a : ℚ} (ha : Quarter a) :
    ∀ k p : ℕ, 0 < p → Good (T k 0 p a) := by
  obtain ⟨c, b, hb, rfl⟩ := ha
  have h := quarterRegular hb
  have hpos (n : ℕ) : Regular (n + b) := by
    induction n with
    | zero => simpa using h
    | succ n ih => simpa [add_right_comm] using ih.succ
  have hneg (n : ℕ) : ∀ k p : ℕ, 0 < p → Good (T k 0 p (-(n : ℚ) + b)) := by
    induction n with
    | zero => simpa using regularGood h
    | succ n ih =>
      apply stepBack
      · exact Quarter.ne ⟨-(n + 1 : ℤ), b, hb, by push_cast; ring⟩
      · rw [show -((↑(n + 1 : ℕ) : ℚ)) + b + 1 = -n + b by push_cast; ring]
        exact ih
  cases c with
  | ofNat n => simpa using regularGood (hpos n)
  | negSucc n => simpa using hneg (n + 1)

-- Multiplication by n + 1 reduces the denominator power by one after subtracting
-- the constant part of the shifted denominator.
private lemma weightedTail {a : ℚ} (ha : Quarter a) (k r p : ℕ)
    (hl : Good (T k r p (a - 1))) (hu : Good (T k r (p + 1) (a - 1))) :
    Good (fun n : ℕ => ((n : ℝ) + 1) * H (n + 1) k r / ((n : ℝ) + a) ^ (p + 1)) := by
  refine ((hl.tail (Tzero _ _ _ _)).sub
    ((hu.tail (Tzero _ _ _ _)).scale (a - 1))).congr fun n => ?_
  have hn := ha.ne n
  simp only [T, Rat.cast_sub, Rat.cast_one, Nat.cast_succ, pow_succ,
    show (n : ℝ) + 1 + (a - 1) = n + a by ring]
  field_simp
  ring

private lemma orderOne {a : ℚ} (ha : Quarter a) (k p : ℕ) (hp : 1 < p) :
    Good (T k 1 p a) := by
  obtain _ | p := p
  · omega
  have h := weightedTail ha (k + 1) 0 p (orderZero ha.sub_one _ _ (by omega))
    (orderZero ha.sub_one _ _ (by omega))
  refine h.congr fun n => ?_
  simp [T, Hshift]

private lemma orderSucc {a : ℚ} (ha : Quarter a) (r : ℕ) (hr : 0 < r)
    (ih : ∀ k p : ℕ, r < p → Good (T k r p (a - 1))) (k p : ℕ) (hp : r + 1 < p) :
    Good (T k (r + 1) p a) := by
  obtain _ | p := p
  · omega
  have hr' : (r : ℝ) ≠ 0 := by positivity
  have h (j : ℕ) := weightedTail ha j r p (ih _ _ (by omega)) (ih _ _ (by omega))
  induction k with
  | zero =>
    refine ((h 0).scale (r : ℚ)⁻¹).congr fun n => ?_
    simp only [T, Hshift, Nat.cast_succ, Rat.cast_inv, Rat.cast_natCast, ↓reduceIte, add_zero]
    field_simp
  | succ k hk =>
    refine (((h (k + 1)).sub hk).scale (r : ℚ)⁻¹).congr fun n => ?_
    simp only [T, Hshift, Nat.cast_succ, Rat.cast_inv, Rat.cast_natCast, Nat.succ_ne_zero,
      ↓reduceIte, Nat.add_sub_cancel, add_div, add_sub_cancel_right]
    field_simp

private lemma allGood (r : ℕ) {a : ℚ} (ha : Quarter a) (k p : ℕ) (hp : r < p) :
    Good (T k r p a) := by
  induction r generalizing a k p with
  | zero => exact orderZero ha k p hp
  | succ r ih =>
    rcases eq_or_ne r 0 with rfl | hr
    · exact orderOne ha k p hp
    · exact orderSucc ha r (Nat.pos_of_ne_zero hr) (ih ha.sub_one) k p hp

end Helpers

/-- **Quarter-shift hyperharmonic Euler sums.** Let $k \ge 0$ and $0 \le r < p$ be integers, and
let $a$ be a complex number with $a \in \tfrac14 + \mathbb{Z}$ or $a \in \tfrac34 + \mathbb{Z}$.
Write $H_n^{[r]}(k)$ for the generalized hyperharmonic numbers. Then the generalized
hyperharmonic Euler sum $S(k, r; p; a) = \sum_{n \ge k} H_n^{[r]}(k) / (n + a)^p$ converges, and
its value lies in the $\mathbb{Q}$-algebra
$\mathbb{Q}[\log 2, \pi, \zeta(3), \zeta(5), \dots, \beta(2), \beta(4), \dots]$ of complex
numbers, where $\beta(s) = \sum_{n \ge 0} (-1)^n / (2n+1)^s$ is the Dirichlet beta function.

The source prints $0 \le r \le p$; at $r = p \ge 1$ the series diverges (for $k = 0$ and
$r = p = 1$ it is $\sum_{n \ge 0} 1 / (n + a)$), so $r < p$ is used.

Source: Paul Thomas Young, *Parametric Euler Sums of Generalized Hyperharmonic Numbers*,
INTEGERS 26 (2026), Article A81, Corollary 6 (`integers-2026-A81-cor-6`). -/
public theorem hyperharmonicEulerSum_quarter_mem_eulerSumBetaPeriodAlgebra
    (k p r : ℕ) (hrp : r < p) (a : ℂ) (ha : ∃ c : ℤ, a = c + 1 / 4 ∨ a = c + 3 / 4) :
    Summable (fun n : ℕ =>
        generalizedHyperharmonic (n + k) k r / (((n + k : ℕ) : ℂ) + a) ^ (p : ℤ)) ∧
      hyperharmonicEulerSum k r p a ∈ eulerSumBetaPeriodAlgebra
    := by
  obtain ⟨q, hq, rfl⟩ : ∃ q : ℚ, Quarter q ∧ a = (q : ℂ) := by
    obtain ⟨c, h | h⟩ := ha
    · exact ⟨c + 1 / 4, ⟨c, _, Or.inl rfl, rfl⟩, by push_cast; exact h⟩
    · exact ⟨c + 3 / 4, ⟨c, _, Or.inr rfl, rfl⟩, by push_cast; exact h⟩
  obtain ⟨v, hv, hm⟩ := allGood r hq k p hrp
  have hc : HasSum (fun n : ℕ =>
      generalizedHyperharmonic n k r / ((n : ℂ) + q) ^ (p : ℤ)) (v : ℂ) := by
    refine (Complex.hasSum_ofReal.mpr hv).congr_fun fun n => ?_
    rw [T, Complex.ofReal_div, castH, Complex.ofReal_natCast, Complex.ofReal_pow,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_ratCast, zpow_natCast]
  refine ⟨(summable_nat_add_iff k).mpr hc.summable, ?_⟩
  rwa [hyperharmonicEulerSum_eq_tsum, hc.tsum_eq]

end

end MetaMathlibExt
