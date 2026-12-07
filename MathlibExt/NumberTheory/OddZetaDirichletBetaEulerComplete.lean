/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import MathlibExt.Analysis.Ramanujan.Part1Ch5Entry10bEuleriansymmetry
public import MathlibExt.Analysis.Ramanujan.Part1Ch7DirichletBeta
public import MathlibExt.NumberTheory.OddZetaDirichletBetaEulerDirichletBetaTwoMulAddOne
public import MathlibExt.NumberTheory.OddZetaDirichletBetaEuler
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.ZetaValues
import MathlibExt.Analysis.SineIntegral

namespace MetaMathlibExt

open Filter Topology MeasureTheory
open scoped BigOperators Nat

namespace OddZetaDirichletBetaEulerCompleteHelpers

/-- Finite-sum linearity of `intervalIntegral`. -/
private theorem intervalIntegral_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    have hsum : IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
      have hfun : (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, f i := by ext x; simp
      rw [hfun]
      exact IntervalIntegrable.sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [intervalIntegral.integral_add (hf j (Finset.mem_insert_self j s)) hsum]
    rw [ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Finite-sum preservation of `Filter.Tendsto` in `ℝ`. -/
private theorem tendsto_sum_real {α ι : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (L : ι → ℝ) (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (L i))) :
    Filter.Tendsto (fun x => ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Finite-difference vanishing and leading value for `(a - 2j)^r`:
`∑_{j=0}^k (-1)^j C(k, j) (a - 2j)^r` is `0` when `r < k` and `2^k k!` when `r = k`. -/
private theorem sum_alternating_choose_mul_sub_two_mul_pow :
    ∀ k r : ℕ, ∀ a : ℝ,
      (r < k → ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * (k.choose j : ℝ) * (a - 2 * j) ^ r = 0) ∧
      (r = k → ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * (k.choose j : ℝ) * (a - 2 * j) ^ r = 2 ^ k * (k ! : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro r a
    constructor
    · intro hr; omega
    · rintro rfl; simp
  | succ k ih =>
    have hstep : ∀ (r : ℕ) (a : ℝ),
        ∑ j ∈ Finset.range (k + 2), (-1 : ℝ) ^ j * ((k + 1).choose j : ℝ) * (a - 2 * j) ^ r =
          (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * (a - 2 * j) ^ r) -
          (∑ j ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ j * (k.choose j : ℝ) * ((a - 2) - 2 * j) ^ r) := by
      intro r a
      rw [Finset.sum_range_succ' _ (k + 1)]
      have h0 : (-1 : ℝ) ^ 0 * ((k + 1).choose 0 : ℝ) * (a - 2 * (0 : ℕ)) ^ r =
          (-1 : ℝ) ^ 0 * (k.choose 0 : ℝ) * (a - 2 * (0 : ℕ)) ^ r := by simp
      rw [h0]
      have hsplit : ∑ j ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ (j + 1) * ((k + 1).choose (j + 1) : ℝ) * (a - 2 * ((j + 1 : ℕ) : ℝ)) ^ r =
          (∑ j ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ (j + 1) * (k.choose (j + 1) : ℝ) * (a - 2 * ((j + 1 : ℕ) : ℝ)) ^ r) +
          (∑ j ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ (j + 1) * (k.choose j : ℝ) * (a - 2 * ((j + 1 : ℕ) : ℝ)) ^ r) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.choose_succ_succ, Nat.cast_add]
        ring
      rw [hsplit]
      have h1 : (∑ j ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ (j + 1) * (k.choose (j + 1) : ℝ) * (a - 2 * ((j + 1 : ℕ) : ℝ)) ^ r) +
          (-1 : ℝ) ^ 0 * (k.choose 0 : ℝ) * (a - 2 * (0 : ℕ)) ^ r =
          ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * (a - 2 * j) ^ r := by
        have hlast : (-1 : ℝ) ^ (k + 1) * (k.choose (k + 1) : ℝ) *
            (a - 2 * ((k + 1 : ℕ) : ℝ)) ^ r = 0 := by
          simp
        rw [Finset.sum_range_succ, hlast, add_zero]
        rw [Finset.sum_range_succ' _ k]
      have h2 : ∑ j ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ (j + 1) * (k.choose j : ℝ) * (a - 2 * ((j + 1 : ℕ) : ℝ)) ^ r =
          -(∑ j ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ j * (k.choose j : ℝ) * ((a - 2) - 2 * j) ^ r) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have harg : a - 2 * ((j + 1 : ℕ) : ℝ) = (a - 2) - 2 * (j : ℝ) := by push_cast; ring
        rw [harg, pow_succ]
        ring
      linarith
    intro r a
    have hdiff : ∀ j : ℕ, (a - 2 * (j : ℝ)) ^ r - ((a - 2) - 2 * (j : ℝ)) ^ r =
        ∑ m ∈ Finset.range r, (r.choose m : ℝ) * (2 : ℝ) ^ (r - m) *
          ((a - 2) - 2 * (j : ℝ)) ^ m := by
      intro j
      have hbin := add_pow ((a - 2) - 2 * (j : ℝ)) 2 r
      have harg : ((a - 2) - 2 * (j : ℝ)) + 2 = a - 2 * (j : ℝ) := by ring
      rw [harg, Finset.sum_range_succ] at hbin
      simp only [Nat.choose_self, Nat.sub_self, pow_zero, mul_one, Nat.cast_one] at hbin
      rw [hbin, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun m _ => by ring
    have hmain : ∑ j ∈ Finset.range (k + 2),
          (-1 : ℝ) ^ j * ((k + 1).choose j : ℝ) * (a - 2 * j) ^ r =
        ∑ m ∈ Finset.range r, (r.choose m : ℝ) * (2 : ℝ) ^ (r - m) *
          (∑ j ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ j * (k.choose j : ℝ) * ((a - 2) - 2 * j) ^ m) := by
      rw [hstep r a, ← Finset.sum_sub_distrib]
      calc
        ∑ j ∈ Finset.range (k + 1),
            ((-1 : ℝ) ^ j * (k.choose j : ℝ) * (a - 2 * j) ^ r -
              (-1 : ℝ) ^ j * (k.choose j : ℝ) * ((a - 2) - 2 * j) ^ r)
          = ∑ j ∈ Finset.range (k + 1),
              (-1 : ℝ) ^ j * (k.choose j : ℝ) *
                ((a - 2 * j) ^ r - ((a - 2) - 2 * j) ^ r) :=
            Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ j ∈ Finset.range (k + 1),
              ∑ m ∈ Finset.range r,
                (r.choose m : ℝ) * (2 : ℝ) ^ (r - m) *
                  ((-1 : ℝ) ^ j * (k.choose j : ℝ) * ((a - 2) - 2 * j) ^ m) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hdiff j, Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ m ∈ Finset.range r, (r.choose m : ℝ) * (2 : ℝ) ^ (r - m) *
              (∑ j ∈ Finset.range (k + 1),
                (-1 : ℝ) ^ j * (k.choose j : ℝ) * ((a - 2) - 2 * j) ^ m) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
    constructor
    · intro hr
      rw [hmain]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hmk : m < k := by have := Finset.mem_range.mp hm; omega
      rw [(ih m (a - 2)).1 hmk, mul_zero]
    · intro hr
      subst hr
      rw [hmain, Finset.sum_range_succ]
      have hzero : ∑ m ∈ Finset.range k,
          (((k + 1).choose m : ℝ) * (2 : ℝ) ^ (k + 1 - m) *
            ∑ j ∈ Finset.range (k + 1),
              (-1 : ℝ) ^ j * (k.choose j : ℝ) * (a - 2 - 2 * j) ^ m) = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [(ih m (a - 2)).1 (Finset.mem_range.mp hm), mul_zero]
      rw [hzero, zero_add, (ih k (a - 2)).2 rfl]
      have hchoose : (k + 1).choose k = k + 1 := Nat.choose_succ_self_right k
      rw [hchoose, Nat.add_sub_cancel_left, pow_one, Nat.factorial_succ, pow_succ]
      push_cast
      ring

/-- Complex binomial expansion of `(sin x)^k`. -/
private theorem csin_pow_eq_sum (k : ℕ) (x : ℝ) :
    ((Real.sin x : ℂ) ^ k) =
      (1 / (2 * Complex.I) ^ k) * ∑ j ∈ Finset.range (k + 1),
        (-1 : ℂ) ^ j * (k.choose j : ℂ) * Complex.exp (Complex.I * ((k : ℝ) - 2 * j) * x) := by
  have hsin : (Real.sin x : ℂ) =
      (Complex.exp (Complex.I * x) - Complex.exp (-(Complex.I * x))) / (2 * Complex.I) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have h1 : (-(x : ℂ)) * Complex.I = -(Complex.I * x) := by ring
    have h2 : (x : ℂ) * Complex.I = Complex.I * x := by ring
    rw [h1, h2]
    field_simp [Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring
  rw [hsin, div_pow, div_eq_mul_inv, mul_comm, one_div]
  congr 1
  rw [sub_eq_add_neg, add_pow]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hidx : k + 1 - 1 - j = k - j := by omega
  have hchoose : k.choose (k - j) = k.choose j := Nat.choose_symm hjk
  rw [hidx, hchoose, Nat.sub_sub_self hjk, neg_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have hrearr : Complex.exp (((k - j : ℕ) : ℂ) * (Complex.I * (x : ℂ))) *
      ((-1 : ℂ) ^ j * Complex.exp ((j : ℂ) * -(Complex.I * (x : ℂ)))) * (k.choose j : ℂ) =
      (-1 : ℂ) ^ j * (k.choose j : ℂ) *
        (Complex.exp (((k - j : ℕ) : ℂ) * (Complex.I * (x : ℂ))) *
          Complex.exp ((j : ℂ) * -(Complex.I * (x : ℂ)))) := by ring
  rw [hrearr, ← Complex.exp_add]
  have hexp : ((k - j : ℕ) : ℂ) * (Complex.I * (x : ℂ)) +
      (j : ℂ) * -(Complex.I * (x : ℂ)) = Complex.I * ((k : ℝ) - 2 * j) * (x : ℂ) := by
    rw [Nat.cast_sub hjk]
    push_cast
    ring
  rw [hexp]

/-- `m`-th iterated derivative of `x ↦ exp(c * x)` is `c^m * exp(c * x)`. -/
private theorem iteratedDeriv_cexp_const_mul (c : ℂ) :
    ∀ m : ℕ, iteratedDeriv m (fun x : ℝ => Complex.exp (c * (x : ℂ))) =
      fun x : ℝ => c ^ m * Complex.exp (c * (x : ℂ)) := by
  intro m
  induction m with
  | zero =>
    ext x
    simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    ext x
    have hd : HasDerivAt (fun t : ℝ => c ^ m * Complex.exp (c * (t : ℂ)))
        (c ^ m * (Complex.exp (c * (x : ℂ)) * c)) x := by
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      exact (h1.cexp).const_mul (c ^ m)
    rw [hd.deriv, pow_succ]
    ring

/-- Explicit formula for the `m`-th iterated derivative of `x ↦ (sin x : ℂ)^k`. -/
private theorem iteratedDeriv_csin_pow (k m : ℕ) (x : ℝ) :
    iteratedDeriv m (fun t : ℝ => (Real.sin t : ℂ) ^ k) x =
      (1 / (2 * Complex.I) ^ k) * ∑ j ∈ Finset.range (k + 1),
        (-1 : ℂ) ^ j * (k.choose j : ℂ) *
          (Complex.I * ((k : ℝ) - 2 * j)) ^ m *
          Complex.exp (Complex.I * ((k : ℝ) - 2 * j) * x) := by
  have heq : (fun t : ℝ => (Real.sin t : ℂ) ^ k) =
      fun t : ℝ => (1 / (2 * Complex.I) ^ k) * ∑ j ∈ Finset.range (k + 1),
        ((-1 : ℂ) ^ j * (k.choose j : ℂ)) * Complex.exp (Complex.I * ((k : ℝ) - 2 * j) * t) := by
    ext t
    rw [csin_pow_eq_sum k t]
  rw [heq, iteratedDeriv_const_mul_field]
  congr 1
  have hsum : ∀ s : Finset ℕ,
      iteratedDeriv m (fun t : ℝ => ∑ j ∈ s,
        ((-1 : ℂ) ^ j * (k.choose j : ℂ)) * Complex.exp (Complex.I * ((k : ℝ) - 2 * j) * t)) x =
      ∑ j ∈ s,
        iteratedDeriv m (fun t : ℝ => ((-1 : ℂ) ^ j * (k.choose j : ℂ)) *
          Complex.exp (Complex.I * ((k : ℝ) - 2 * j) * t)) x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hcd1 : ContDiff ℝ m (fun t : ℝ => ((-1 : ℂ) ^ a * (k.choose a : ℂ)) *
          Complex.exp (Complex.I * ((k : ℝ) - 2 * a) * (t : ℂ))) :=
        contDiff_const.mul
          (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))
      have hcd2 : ContDiff ℝ m (fun t : ℝ => ∑ j ∈ s, ((-1 : ℂ) ^ j * (k.choose j : ℂ)) *
          Complex.exp (Complex.I * ((k : ℝ) - 2 * j) * (t : ℂ))) :=
        ContDiff.sum fun j _ =>
          contDiff_const.mul
            (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))
      rw [iteratedDeriv_fun_add hcd1.contDiffAt hcd2.contDiffAt, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedDeriv_const_mul_field]
  have h1 := congrFun (iteratedDeriv_cexp_const_mul (Complex.I * ((k : ℝ) - 2 * j)) m) x
  rw [h1]
  ring

/-- `iteratedDeriv m` commutes with coercion `ℝ → ℂ` for smooth functions. -/
private theorem iteratedDeriv_ofReal_comp (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : WithTop ℕ∞) f) :
    ∀ m : ℕ, iteratedDeriv m (fun t : ℝ => (f t : ℂ)) =
      fun t : ℝ => ((iteratedDeriv m f t : ℝ) : ℂ) := by
  intro m
  induction m with
  | zero => ext t; simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    ext t
    rw [iteratedDeriv_succ]
    have hd : HasDerivAt (iteratedDeriv m f) (deriv (iteratedDeriv m f) t) t :=
      (hf.differentiable_iteratedDeriv m (by simp) t).hasDerivAt
    exact (hd.ofReal_comp).deriv

/-- `iteratedDeriv m (fun t : ℝ => Real.sin t ^ k) x` is the real part of the complex derivative. -/
private theorem iteratedDeriv_sin_pow_eq_re (k m : ℕ) (x : ℝ) :
    iteratedDeriv m (fun t : ℝ => Real.sin t ^ k) x =
      (iteratedDeriv m (fun t : ℝ => (Real.sin t : ℂ) ^ k) x).re := by
  have hcomp : (fun t : ℝ => (Real.sin t : ℂ) ^ k) =
      fun t : ℝ => ((Real.sin t ^ k : ℝ) : ℂ) := by ext t; simp
  rw [hcomp, iteratedDeriv_ofReal_comp _ (Real.contDiff_sin.pow k) m]
  simp

/-- Closed-form trigonometric expansion of the `(k - 1)`-th derivative of `sin^k x`. -/
private theorem iteratedDeriv_sin_pow_pred (k : ℕ) (hk : 1 ≤ k) (x : ℝ) :
    iteratedDeriv (k - 1) (fun t : ℝ => Real.sin t ^ k) x =
      (1 / (2 : ℝ) ^ (k - 1)) * ∑ i ∈ Finset.range (k / 2 + 1),
        (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k : ℝ) - 2 * i) ^ (k - 1) *
          Real.sin (((k : ℝ) - 2 * i) * x) := by
  rw [iteratedDeriv_sin_pow_eq_re, iteratedDeriv_csin_pow]
  have hI : ∀ j : ℕ,
      (1 / (2 * Complex.I) ^ k) *
        ((-1 : ℂ) ^ j * (k.choose j : ℂ) * (Complex.I * ((k : ℝ) - 2 * j)) ^ (k - 1) *
          Complex.exp (Complex.I * ((k : ℝ) - 2 * j) * x)) =
      (1 / (2 : ℂ) ^ k) * ((-1 : ℂ) ^ j * (k.choose j : ℂ) * ((k : ℝ) - 2 * j) ^ (k - 1)) *
        ((-Complex.I) * Complex.exp (Complex.I * ((k : ℝ) - 2 * j) * x)) := by
    intro j
    rw [mul_pow, mul_pow]
    have hIk : Complex.I ^ k = Complex.I ^ (k - 1) * Complex.I := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    have hIpow : Complex.I ^ (k - 1) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    have h2pow : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hIk]
    field_simp [hIpow, h2pow, Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring
  rw [Finset.mul_sum]
  simp_rw [hI]
  rw [Complex.re_sum]
  have hre : ∀ j : ℕ,
      ((1 / (2 : ℂ) ^ k) * ((-1 : ℂ) ^ j * (k.choose j : ℂ) * ((k : ℝ) - 2 * j) ^ (k - 1)) *
        ((-Complex.I) * Complex.exp (Complex.I * ((k : ℝ) - 2 * j) * x))).re =
      (1 / (2 : ℝ) ^ k) * ((-1 : ℝ) ^ j * (k.choose j : ℝ) * ((k : ℝ) - 2 * j) ^ (k - 1)) *
        Real.sin (((k : ℝ) - 2 * j) * x) := by
    intro j
    have hc : (1 / (2 : ℂ) ^ k) *
          ((-1 : ℂ) ^ j * (k.choose j : ℂ) * ((k : ℝ) - 2 * j : ℂ) ^ (k - 1)) =
        (((1 / (2 : ℝ) ^ k) *
          ((-1 : ℝ) ^ j * (k.choose j : ℝ) * ((k : ℝ) - 2 * j) ^ (k - 1)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hc, Complex.re_ofReal_mul]
    congr 1
    have harg : Complex.I * ((k : ℝ) - 2 * j) * (x : ℂ) =
        (((k : ℝ) - 2 * j) * x : ℝ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I, Complex.mul_re]
    simp only [Complex.neg_re, Complex.I_re, neg_zero, zero_mul, Complex.neg_im, Complex.I_im,
      Complex.add_im, Complex.mul_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
      Complex.sin_ofReal_im]
    ring
  simp_rw [hre]
  let term (j : ℕ) : ℝ :=
    (-1 : ℝ) ^ j * (k.choose j : ℝ) * ((k : ℝ) - 2 * j) ^ (k - 1) *
      Real.sin (((k : ℝ) - 2 * j) * x)
  have hsymm : ∀ j ≤ k, term (k - j) = term j := by
    intro j hjk
    dsimp only [term]
    rw [Nat.choose_symm hjk, Nat.cast_sub hjk]
    have harg : (k : ℝ) - 2 * ((k : ℝ) - j) = -((k : ℝ) - 2 * j) := by ring
    rw [harg, neg_mul, Real.sin_neg, neg_eq_neg_one_mul ((k : ℝ) - 2 * j), mul_pow]
    have hsign : (-1 : ℝ) ^ (k - j) * (-1 : ℝ) ^ (k - 1) * -1 = (-1 : ℝ) ^ j := by
      have h1 : (-1 : ℝ) ^ (k - j) * (-1 : ℝ) ^ (k - 1) * (-1 : ℝ) ^ 1 =
          (-1 : ℝ) ^ ((k - j) + k) := by
        rw [← pow_add, ← pow_add]
        congr 1; omega
      rw [pow_one] at h1
      rw [h1]
      have h2 : (-1 : ℝ) ^ (k - j + k) * (-1 : ℝ) ^ j = (-1 : ℝ) ^ (2 * k) := by
        rw [← pow_add]; congr 1; omega
      have h2k : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
      have hj2 : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc
        (-1 : ℝ) ^ (k - j + k) = (-1 : ℝ) ^ (k - j + k) * ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) := by
          rw [hj2, mul_one]
        _ = ((-1 : ℝ) ^ (k - j + k) * (-1 : ℝ) ^ j) * (-1 : ℝ) ^ j := by ring
        _ = (-1 : ℝ) ^ j := by rw [h2, h2k, one_mul]
    calc
      (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * ((-1 : ℝ) ^ (k - 1) * ((k : ℝ) - 2 * j) ^ (k - 1)) *
          -Real.sin (((k : ℝ) - 2 * j) * x)
        = ((-1 : ℝ) ^ (k - j) * (-1 : ℝ) ^ (k - 1) * -1) *
          ((k.choose j : ℝ) * ((k : ℝ) - 2 * j) ^ (k - 1) * Real.sin (((k : ℝ) - 2 * j) * x)) := by
          ring
      _ = (-1 : ℝ) ^ j * (k.choose j : ℝ) * ((k : ℝ) - 2 * j) ^ (k - 1) *
          Real.sin (((k : ℝ) - 2 * j) * x) := by rw [hsign]; ring
  have hsum_eq : ∑ j ∈ Finset.range (k + 1), term j =
      2 * ∑ i ∈ Finset.range (k / 2 + 1), term i := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm : 1 ≤ m := by omega
      have hhalf : (m + m) / 2 = m := by omega
      rw [hhalf]
      have hmid : term m = 0 := by
        dsimp only [term]
        have h0 : ((m + m : ℕ) : ℝ) - 2 * (m : ℝ) = 0 := by push_cast; ring
        rw [h0, zero_mul, Real.sin_zero, mul_zero]
      rw [show m + m + 1 = (m + 1) + m by omega, Finset.sum_range_add]
      have htail : ∑ i ∈ Finset.range m, term (m + 1 + i) = ∑ i ∈ Finset.range m, term i := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun i hi => ?_
        have him : i < m := Finset.mem_range.mp hi
        have heq : m + 1 + (m - 1 - i) = (m + m) - i := by omega
        rw [heq]
        exact hsymm i (by omega)
      rw [htail, Finset.sum_range_succ, hmid, add_zero]
      ring
    · have hhalf : (2 * m + 1) / 2 = m := by omega
      rw [hhalf, show 2 * m + 1 + 1 = (m + 1) + (m + 1) by omega, Finset.sum_range_add]
      have htail : ∑ i ∈ Finset.range (m + 1), term (m + 1 + i) =
          ∑ i ∈ Finset.range (m + 1), term i := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun i hi => ?_
        have him : i < m + 1 := Finset.mem_range.mp hi
        have heq : m + 1 + (m + 1 - 1 - i) = (2 * m + 1) - i := by omega
        rw [heq]
        exact hsymm i (by omega)
      rw [htail]
      ring
  have hlhs : ∑ j ∈ Finset.range (k + 1),
      (1 / (2 : ℝ) ^ k) * ((-1 : ℝ) ^ j * (k.choose j : ℝ) * ((k : ℝ) - 2 * j) ^ (k - 1)) *
        Real.sin (((k : ℝ) - 2 * j) * x) =
      (1 / (2 : ℝ) ^ k) * ∑ j ∈ Finset.range (k + 1), term j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by dsimp [term]; ring
  rw [hlhs, hsum_eq]
  have h2k : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  rw [h2k]
  field_simp
  rfl

/-- Uniform bound on `|iteratedDeriv m (fun t => Real.sin t ^ k) x|` over `ℝ`. -/
private theorem exists_bound_iteratedDeriv_sin_pow (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |iteratedDeriv m (fun t : ℝ => Real.sin t ^ k) x| ≤ C := by
  let C : ℝ := (1 / (2 : ℝ) ^ k) * ∑ j ∈ Finset.range (k + 1),
    (k.choose j : ℝ) * |(k : ℝ) - 2 * j| ^ m
  refine ⟨C, by positivity, fun x => ?_⟩
  rw [iteratedDeriv_sin_pow_eq_re, iteratedDeriv_csin_pow]
  calc
    |((1 / (2 * Complex.I) ^ k) * ∑ j ∈ Finset.range (k + 1),
        (-1 : ℂ) ^ j * (k.choose j : ℂ) * (Complex.I * ((k : ℝ) - 2 * j)) ^ m *
          Complex.exp (Complex.I * ((k : ℝ) - 2 * j) * x)).re|
      ≤ ‖(1 / (2 * Complex.I) ^ k) * ∑ j ∈ Finset.range (k + 1),
          (-1 : ℂ) ^ j * (k.choose j : ℂ) * (Complex.I * ((k : ℝ) - 2 * j)) ^ m *
            Complex.exp (Complex.I * ((k : ℝ) - 2 * j) * x)‖ := Complex.abs_re_le_norm _
    _ = (1 / (2 : ℝ) ^ k) * ‖∑ j ∈ Finset.range (k + 1),
          (-1 : ℂ) ^ j * (k.choose j : ℂ) * (Complex.I * ((k : ℝ) - 2 * j)) ^ m *
            Complex.exp (Complex.I * ((k : ℝ) - 2 * j) * x)‖ := by
        rw [norm_mul, one_div, norm_inv, norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_I,
          mul_one, one_div]
    _ ≤ (1 / (2 : ℝ) ^ k) * ∑ j ∈ Finset.range (k + 1),
          ‖(-1 : ℂ) ^ j * (k.choose j : ℂ) * (Complex.I * ((k : ℝ) - 2 * j)) ^ m *
            Complex.exp (Complex.I * ((k : ℝ) - 2 * j) * x)‖ := by
        gcongr
        exact norm_sum_le _ _
    _ = C := by
        dsimp only [C]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hexp : ‖Complex.exp (Complex.I * ((k : ℝ) - 2 * j) * x)‖ = 1 := by
          have harg : Complex.I * ((k : ℝ) - 2 * j) * (x : ℂ) =
              (((k : ℝ) - 2 * j) * x : ℝ) * Complex.I := by push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, norm_mul, norm_mul, hexp, mul_one, norm_pow, norm_neg, norm_one, one_pow,
          one_mul, Complex.norm_natCast, norm_pow, norm_mul, Complex.norm_I, one_mul]
        congr 2
        convert Complex.norm_real ((k : ℝ) - 2 * j) using 1
        push_cast; rfl

/-- All derivatives of `sin^k x` of order `< k` vanish at `0`. -/
private theorem iteratedDeriv_sin_pow_zero (k m : ℕ) (hm : m < k) :
    iteratedDeriv m (fun t : ℝ => Real.sin t ^ k) 0 = 0 := by
  rw [iteratedDeriv_sin_pow_eq_re, iteratedDeriv_csin_pow]
  have hsum : ∑ j ∈ Finset.range (k + 1),
      (-1 : ℂ) ^ j * (k.choose j : ℂ) * (Complex.I * ((k : ℝ) - 2 * j)) ^ m *
        Complex.exp (Complex.I * ((k : ℝ) - 2 * j) * (0 : ℝ)) = 0 := by
    have h0 : ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * (k.choose j : ℝ) * ((k : ℝ) - 2 * j) ^ m = 0 :=
      (sum_alternating_choose_mul_sub_two_mul_pow k m k).1 hm
    have h0C : (∑ j ∈ Finset.range (k + 1),
        (-1 : ℂ) ^ j * (k.choose j : ℂ) * ((k : ℝ) - 2 * j : ℂ) ^ m) = 0 := by
      have : (∑ j ∈ Finset.range (k + 1),
          (-1 : ℂ) ^ j * (k.choose j : ℂ) * ((k : ℝ) - 2 * j : ℂ) ^ m) =
          ((∑ j ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ j * (k.choose j : ℝ) * ((k : ℝ) - 2 * j) ^ m : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this, h0, Complex.ofReal_zero]
    calc
      ∑ j ∈ Finset.range (k + 1),
          (-1 : ℂ) ^ j * (k.choose j : ℂ) * (Complex.I * ((k : ℝ) - 2 * j)) ^ m *
            Complex.exp (Complex.I * ((k : ℝ) - 2 * j) * (0 : ℝ))
        = Complex.I ^ m * ∑ j ∈ Finset.range (k + 1),
            (-1 : ℂ) ^ j * (k.choose j : ℂ) * ((k : ℝ) - 2 * j : ℂ) ^ m := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, mul_pow]
          ring
      _ = 0 := by rw [h0C, mul_zero]
  rw [hsum, mul_zero, Complex.zero_re]

/-- For `m ≤ k`, `|iteratedDeriv m (sin^k) x| ≤ C * x^(k - m)` for `x ≥ 0`. -/
private theorem iteratedDeriv_sin_pow_le_pow (k : ℕ) :
    ∀ d : ℕ, d ≤ k → ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, 0 ≤ x → |iteratedDeriv (k - d) (fun t : ℝ => Real.sin t ^ k) x| ≤ C * x ^ d := by
  intro d
  induction d with
  | zero =>
    intro _
    obtain ⟨C, hC0, hC⟩ := exists_bound_iteratedDeriv_sin_pow k k
    exact ⟨C, hC0, fun x _ => by simpa using hC x⟩
  | succ d ih =>
    intro hd
    obtain ⟨C, hC0, hC⟩ := ih (by omega)
    refine ⟨C, hC0, fun x hx => ?_⟩
    have hm_lt : k - (d + 1) < k := by omega
    have hsucc : k - (d + 1) + 1 = k - d := by omega
    have hf0 : iteratedDeriv (k - (d + 1)) (fun t : ℝ => Real.sin t ^ k) 0 = 0 :=
      iteratedDeriv_sin_pow_zero k (k - (d + 1)) hm_lt
    have hdiff : ∀ t ∈ Set.Icc (0 : ℝ) x,
        HasDerivAt (iteratedDeriv (k - (d + 1)) (fun s : ℝ => Real.sin s ^ k))
          (iteratedDeriv (k - d) (fun s : ℝ => Real.sin s ^ k) t) t := by
      intro t _
      have hcd : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun s : ℝ => Real.sin s ^ k) :=
        Real.contDiff_sin.pow k
      have hd1 := hcd.differentiable_iteratedDeriv (k - (d + 1)) (by simp) t
      rw [← hsucc, iteratedDeriv_succ]
      exact hd1.hasDerivAt
    have hbound : ∀ t ∈ Set.Icc (0 : ℝ) x,
        ‖iteratedDeriv (k - d) (fun s : ℝ => Real.sin s ^ k) t‖ ≤ C * x ^ d := by
      intro t ht
      rw [Real.norm_eq_abs]
      exact (hC t ht.1).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 d) hC0)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := iteratedDeriv (k - (d + 1)) (fun s : ℝ => Real.sin s ^ k))
      (f' := iteratedDeriv (k - d) (fun s : ℝ => Real.sin s ^ k))
      (s := Set.Icc 0 x)
      (fun t ht => (hdiff t ht).hasDerivWithinAt)
      hbound (convex_Icc 0 x) (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx)
    rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx] at hmvt
    calc
      |iteratedDeriv (k - (d + 1)) (fun t : ℝ => Real.sin t ^ k) x|
        ≤ C * x ^ d * x := hmvt
      _ = C * x ^ (d + 1) := by rw [pow_succ]; ring

/-- One step of integration by parts for `∫_ε^R f(x) / x^(n+2) dx`. -/
private theorem ibp_step (f f' : ℝ → ℝ) (n : ℕ) (ε R : ℝ) (hε : 0 < ε) (hR : ε ≤ R)
    (hf : ∀ x ∈ Set.uIcc ε R, HasDerivAt f (f' x) x) (hf' : Continuous f') :
    ∫ x in ε..R, f x / x ^ (n + 2) =
      (-(f R / ((n + 1 : ℝ) * R ^ (n + 1))) + f ε / ((n + 1 : ℝ) * ε ^ (n + 1))) +
        (1 / (n + 1 : ℝ)) * ∫ x in ε..R, f' x / x ^ (n + 1) := by
  have hpos : ∀ x ∈ Set.uIcc ε R, 0 < x := by
    intro x hx
    rw [Set.uIcc_of_le hR] at hx
    linarith [hx.1]
  have hv : ∀ x ∈ Set.uIcc ε R,
      HasDerivAt (fun t : ℝ => -(((n + 1 : ℝ) * t ^ (n + 1))⁻¹)) (1 / x ^ (n + 2)) x := by
    intro x hx
    have hxpos : 0 < x := hpos x hx
    have h1 : HasDerivAt (fun t : ℝ => (n + 1 : ℝ) * t ^ (n + 1))
        ((n + 1 : ℝ) * ((n + 1 : ℕ) * x ^ n)) x :=
      (hasDerivAt_pow (n + 1) x).const_mul _
    have hne : (n + 1 : ℝ) * x ^ (n + 1) ≠ 0 := by positivity
    have h2 := (h1.inv hne).neg
    convert h2 using 1
    push_cast
    field_simp [hxpos.ne']
    ring
  have hcont_inv : ContinuousOn (fun x : ℝ => 1 / x ^ (n + 2)) (Set.uIcc ε R) := by
    intro x hx
    have hxpos : 0 < x := hpos x hx
    exact (continuousAt_const.div (continuousAt_id.pow (n + 2))
      (pow_ne_zero _ hxpos.ne')).continuousWithinAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf hv
    (hf'.intervalIntegrable ε R) (hcont_inv.intervalIntegrable)
  have hlhs : ∫ x in ε..R, f x / x ^ (n + 2) = ∫ x in ε..R, f x * (1 / x ^ (n + 2)) := by
    refine intervalIntegral.integral_congr fun _ _ => by ring
  have hrhs : ∫ x in ε..R, f' x * -(((n + 1 : ℝ) * x ^ (n + 1))⁻¹) =
      -(1 / (n + 1 : ℝ)) * ∫ x in ε..R, f' x / x ^ (n + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx => ?_
    have hxpos : 0 < x := hpos x hx
    field_simp [hxpos.ne']
  rw [hlhs, hibp, hrhs]
  simp only [div_eq_mul_inv]
  ring

/-- Iterated integration by parts on `[ε, R]` for `f(x) = (sin x)^k`. -/
private theorem iterated_ibp_sin_pow (k : ℕ) (hk : 1 ≤ k) (ε R : ℝ) (hε : 0 < ε) (hR : ε ≤ R) :
    ∫ x in ε..R, (Real.sin x / x) ^ k =
      (∑ m ∈ Finset.range (k - 1),
        (((k - 2 - m)! : ℝ) / ((k - 1)! : ℝ)) *
          (iteratedDeriv m (fun t : ℝ => Real.sin t ^ k) ε / ε ^ (k - 1 - m) -
           iteratedDeriv m (fun t : ℝ => Real.sin t ^ k) R / R ^ (k - 1 - m))) +
      (1 / ((k - 1)! : ℝ)) *
        ∫ x in ε..R, iteratedDeriv (k - 1) (fun t : ℝ => Real.sin t ^ k) x / x := by
  have haux : ∀ r : ℕ, r ≤ k - 1 →
      ∫ x in ε..R, iteratedDeriv (k - 1 - r) (fun t : ℝ => Real.sin t ^ k) x / x ^ (r + 1) =
        (∑ j ∈ Finset.range r,
          (((j ! : ℝ) / (r ! : ℝ)) *
            (iteratedDeriv (k - 2 - j) (fun t : ℝ => Real.sin t ^ k) ε / ε ^ (j + 1) -
             iteratedDeriv (k - 2 - j) (fun t : ℝ => Real.sin t ^ k) R / R ^ (j + 1)))) +
        (1 / (r ! : ℝ)) *
          ∫ x in ε..R, iteratedDeriv (k - 1) (fun t : ℝ => Real.sin t ^ k) x / x := by
    intro r
    induction r with
    | zero =>
      intro _
      simp
    | succ r ih =>
      intro hr
      have hderiv : ∀ x ∈ Set.uIcc ε R,
          HasDerivAt (iteratedDeriv (k - 1 - (r + 1)) (fun t : ℝ => Real.sin t ^ k))
            (iteratedDeriv (k - 1 - r) (fun t : ℝ => Real.sin t ^ k) x) x := by
        intro x _
        have hidx : k - 1 - (r + 1) + 1 = k - 1 - r := by omega
        rw [← hidx, iteratedDeriv_succ]
        have hcd : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun t : ℝ => Real.sin t ^ k) :=
          Real.contDiff_sin.pow k
        exact (hcd.differentiable_iteratedDeriv (k - 1 - (r + 1)) (by simp) x).hasDerivAt
      have hcont : Continuous (iteratedDeriv (k - 1 - r) (fun t : ℝ => Real.sin t ^ k)) :=
        (Real.contDiff_sin.pow k).continuous_iteratedDeriv (k - 1 - r) le_top
      have h1 := ibp_step _ _ r ε R hε hR hderiv hcont
      rw [h1, ih (by omega)]
      rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
      have hfac : ((r + 1)! : ℝ) = (r + 1 : ℝ) * (r ! : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hidx : k - 1 - (r + 1) = k - 2 - r := by omega
      have hsum_eq : ∑ j ∈ Finset.range r,
          (1 / (r + 1 : ℝ)) * ((j ! : ℝ) / (r ! : ℝ) *
            (iteratedDeriv (k - 2 - j) (fun t : ℝ => Real.sin t ^ k) ε / ε ^ (j + 1) -
             iteratedDeriv (k - 2 - j) (fun t : ℝ => Real.sin t ^ k) R / R ^ (j + 1))) =
          ∑ j ∈ Finset.range r,
            ((j ! : ℝ) / ((r + 1)! : ℝ)) *
              (iteratedDeriv (k - 2 - j) (fun t : ℝ => Real.sin t ^ k) ε / ε ^ (j + 1) -
               iteratedDeriv (k - 2 - j) (fun t : ℝ => Real.sin t ^ k) R / R ^ (j + 1)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hfac]; field_simp
      rw [hsum_eq, hidx, hfac]
      have hr1 : (r + 1 : ℝ) ≠ 0 := by positivity
      have hrf : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      field_simp [hr1, hrf]
      ring
  have hmain := haux (k - 1) le_rfl
  rw [Nat.sub_self, show k - 1 + 1 = k by omega] at hmain
  have hlhs : ∫ x in ε..R, (Real.sin x / x) ^ k =
      ∫ x in ε..R, iteratedDeriv 0 (fun t : ℝ => Real.sin t ^ k) x / x ^ k := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [iteratedDeriv_zero, div_pow]
  rw [hlhs, hmain]
  congr 1
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmk : m < k - 1 := Finset.mem_range.mp hm
  have h1 : k - 1 - 1 - m = k - 2 - m := by omega
  have h2 : k - 2 - (k - 1 - 1 - m) = m := by omega
  have h3 : k - 1 - 1 - m + 1 = k - 1 - m := by omega
  rw [h2, h3, h1]

/-- For `0 < t < 2π`, the Dirichlet sine series `∑_{n=1}^N sin(nt) / n` tends to `(π - t) / 2`. -/
private theorem tendsto_sum_sin_div_nat (t : ℝ) (ht0 : 0 < t) (ht2 : t < 2 * Real.pi) :
    Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, Real.sin ((n + 1 : ℝ) * t) / (n + 1 : ℝ))
      Filter.atTop (nhds ((Real.pi - t) / 2)) := by
  have htrig : ∀ (N : ℕ) (u : ℝ),
      2 * Real.sin (u / 2) * (1 / 2 + ∑ n ∈ Finset.range N, Real.cos ((n + 1 : ℝ) * u)) =
        Real.sin (((N : ℝ) + 1 / 2) * u) := by
    intro N u
    induction N with
    | zero =>
      simp; ring_nf
    | succ N ih =>
      rw [Finset.sum_range_succ, ← add_assoc, mul_add, ih]
      have hprod : 2 * Real.sin (u / 2) * Real.cos (((N : ℝ) + 1) * u) =
          Real.sin ((((N + 1 : ℕ) : ℝ) + 1 / 2) * u) - Real.sin (((N : ℝ) + 1 / 2) * u) := by
        have h1 := Real.sin_add (((N : ℝ) + 1) * u) (u / 2)
        have h2 := Real.sin_sub (((N : ℝ) + 1) * u) (u / 2)
        have ha : ((N : ℝ) + 1) * u + u / 2 = (((N + 1 : ℕ) : ℝ) + 1 / 2) * u := by
          push_cast; ring
        have hb : ((N : ℝ) + 1) * u - u / 2 = ((N : ℝ) + 1 / 2) * u := by ring
        rw [ha] at h1
        rw [hb] at h2
        linarith
      linarith
  have hsin_pos : ∀ u ∈ Set.uIcc t Real.pi, 0 < Real.sin (u / 2) := by
    intro u hu
    have hlo : 0 < u / 2 := by
      rcases Set.mem_uIcc.mp hu with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [Real.pi_pos]
    have hhi : u / 2 < Real.pi := by
      rcases Set.mem_uIcc.mp hu with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith [Real.pi_pos]
    exact Real.sin_pos_of_pos_of_lt_pi hlo hhi
  have hsum_eq_int : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, Real.sin ((n + 1 : ℝ) * t) / (n + 1 : ℝ) =
        (Real.pi - t) / 2 -
          ∫ u in t..Real.pi, Real.sin (((N : ℝ) + 1 / 2) * u) / (2 * Real.sin (u / 2)) := by
    intro N
    have h1 : ∑ n ∈ Finset.range N, Real.sin ((n + 1 : ℝ) * t) / (n + 1 : ℝ) =
        ∫ u in t..Real.pi, -(∑ n ∈ Finset.range N, Real.cos ((n + 1 : ℝ) * u)) := by
      rw [intervalIntegral.integral_neg, intervalIntegral_sum]
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        have hd : ∀ u ∈ Set.uIcc t Real.pi,
            HasDerivAt (fun x : ℝ => Real.sin ((n + 1 : ℝ) * x) / (n + 1 : ℝ))
              (Real.cos ((n + 1 : ℝ) * u)) u := by
          intro u _
          have h1 := ((hasDerivAt_id u).const_mul ((n : ℝ) + 1)).sin.div_const ((n : ℝ) + 1)
          have hne : (n : ℝ) + 1 ≠ 0 := by positivity
          simpa [Function.comp_def, mul_div_cancel_right₀ _ hne] using h1
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (by apply Continuous.intervalIntegrable; fun_prop)]
        have hsinpi : Real.sin (((n : ℝ) + 1) * Real.pi) = 0 := by
          have : (((n : ℝ) + 1) * Real.pi) = (((n + 1 : ℕ) : ℝ) * Real.pi) := by push_cast; ring
          rw [this]
          exact Real.sin_nat_mul_pi (n + 1)
        rw [hsinpi, zero_div, zero_sub, neg_neg]
      · intro n _
        exact (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [h1]
    have h2 : ∫ u in t..Real.pi, -(∑ n ∈ Finset.range N, Real.cos ((n + 1 : ℝ) * u)) =
        ∫ u in t..Real.pi, (1 / 2 - Real.sin (((N : ℝ) + 1 / 2) * u) / (2 * Real.sin (u / 2))) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      have hne : 2 * Real.sin (u / 2) ≠ 0 := by linarith [hsin_pos u hu]
      have ht := htrig N u
      have hdiv : Real.sin (((N : ℝ) + 1 / 2) * u) / (2 * Real.sin (u / 2)) =
          1 / 2 + ∑ n ∈ Finset.range N, Real.cos ((n + 1 : ℝ) * u) := by
        rw [div_eq_iff hne]
        linarith
      linarith
    rw [h2, intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)]
    · rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    · apply ContinuousOn.intervalIntegrable
      intro u hu
      have hne : 2 * Real.sin (u / 2) ≠ 0 := by linarith [hsin_pos u hu]
      have hnum : ContinuousAt (fun x : ℝ => Real.sin (((N : ℝ) + 1 / 2) * x)) u :=
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt
      have hden : ContinuousAt (fun x : ℝ => 2 * Real.sin (x / 2)) u :=
        (continuous_const.mul (Real.continuous_sin.comp (continuous_id.div_const 2))).continuousAt
      exact (hnum.div hden hne).continuousWithinAt
  let g (u : ℝ) : ℝ := 1 / (2 * Real.sin (u / 2))
  let g' (u : ℝ) : ℝ := -Real.cos (u / 2) / (4 * Real.sin (u / 2) ^ 2)
  have hg_deriv : ∀ u ∈ Set.uIcc t Real.pi, HasDerivAt g (g' u) u := by
    intro u hu
    have hne : Real.sin (u / 2) ≠ 0 := (hsin_pos u hu).ne'
    have h1 : HasDerivAt (fun x : ℝ => 2 * Real.sin (x / 2)) (Real.cos (u / 2)) u := by
      have h := (((hasDerivAt_id u).div_const 2).sin).const_mul 2
      have hval : 2 * (Real.cos (u / 2) * 2⁻¹) = Real.cos (u / 2) := by ring
      simpa [Function.comp_def, hval] using h
    have h2 := h1.inv (mul_ne_zero two_ne_zero hne)
    convert h2 using 1
    · ext x; simp [g]
    · dsimp only [g']
      field_simp [hne]
      ring
  have hg'_cont : ContinuousOn g' (Set.uIcc t Real.pi) := by
    intro u hu
    have hne : 4 * Real.sin (u / 2) ^ 2 ≠ 0 := by positivity [hsin_pos u hu]
    have hnum : ContinuousAt (fun x : ℝ => -Real.cos (x / 2)) u :=
      (Real.continuous_cos.comp (continuous_id.div_const 2)).neg.continuousAt
    have hden : ContinuousAt (fun x : ℝ => 4 * Real.sin (x / 2) ^ 2) u :=
      (continuous_const.mul
        ((Real.continuous_sin.comp (continuous_id.div_const 2)).pow 2)).continuousAt
    exact (hnum.div hden hne).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hg'_cont
  have hrem_bound : ∀ N : ℕ,
      |∫ u in t..Real.pi, Real.sin (((N : ℝ) + 1 / 2) * u) / (2 * Real.sin (u / 2))| ≤
        (|g Real.pi| + |g t| + M * |Real.pi - t|) / ((N : ℝ) + 1 / 2) := by
    intro N
    set ω : ℝ := (N : ℝ) + 1 / 2
    have hω : 0 < ω := by positivity
    have hv : ∀ u ∈ Set.uIcc t Real.pi,
        HasDerivAt (fun x : ℝ => -Real.cos (ω * x) / ω) (Real.sin (ω * u)) u := by
      intro u _
      have h := (((hasDerivAt_id u).const_mul ω).cos).neg.div_const ω
      have hval : Real.sin (ω * u) * ω / ω = Real.sin (ω * u) := mul_div_cancel_right₀ _ hω.ne'
      simpa [Function.comp_def, hval] using h
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hg_deriv hv
      hg'_cont.intervalIntegrable (by apply Continuous.intervalIntegrable; fun_prop)
    have hlhs : ∫ u in t..Real.pi, Real.sin (ω * u) / (2 * Real.sin (u / 2)) =
        ∫ u in t..Real.pi, g u * Real.sin (ω * u) := by
      refine intervalIntegral.integral_congr fun u _ => by dsimp [g]; ring
    rw [hlhs, hibp]
    have hcos_div : ∀ x : ℝ, |-Real.cos (ω * x) / ω| ≤ 1 / ω := fun x => by
      rw [abs_div, abs_neg, abs_of_pos hω]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hω.le
    have h1 : |g Real.pi * (-Real.cos (ω * Real.pi) / ω)| ≤ |g Real.pi| / ω := by
      rw [abs_mul]
      calc
        |g Real.pi| * |-Real.cos (ω * Real.pi) / ω| ≤ |g Real.pi| * (1 / ω) :=
          mul_le_mul_of_nonneg_left (hcos_div Real.pi) (abs_nonneg _)
        _ = |g Real.pi| / ω := by ring
    have h2 : |g t * (-Real.cos (ω * t) / ω)| ≤ |g t| / ω := by
      rw [abs_mul]
      calc
        |g t| * |-Real.cos (ω * t) / ω| ≤ |g t| * (1 / ω) :=
          mul_le_mul_of_nonneg_left (hcos_div t) (abs_nonneg _)
        _ = |g t| / ω := by ring
    have h3 : |∫ u in t..Real.pi, g' u * (-Real.cos (ω * u) / ω)| ≤
        (M / ω) * |Real.pi - t| := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
      have hu' : u ∈ Set.uIcc t Real.pi := Set.Ioc_subset_Icc_self hu
      rw [norm_mul, Real.norm_eq_abs (-Real.cos (ω * u) / ω)]
      calc
        ‖g' u‖ * |-Real.cos (ω * u) / ω| ≤ M * (1 / ω) :=
          mul_le_mul (hM u hu') (hcos_div u) (abs_nonneg _) ((norm_nonneg (g' u)).trans (hM u hu'))
        _ = M / ω := by ring
    have htri := abs_sub (g Real.pi * (-Real.cos (ω * Real.pi) / ω) -
        g t * (-Real.cos (ω * t) / ω)) (∫ u in t..Real.pi, g' u * (-Real.cos (ω * u) / ω))
    have htri2 := abs_sub (g Real.pi * (-Real.cos (ω * Real.pi) / ω))
        (g t * (-Real.cos (ω * t) / ω))
    calc
      |g Real.pi * (-Real.cos (ω * Real.pi) / ω) - g t * (-Real.cos (ω * t) / ω) -
          ∫ u in t..Real.pi, g' u * (-Real.cos (ω * u) / ω)|
        ≤ |g Real.pi| / ω + |g t| / ω + (M / ω) * |Real.pi - t| := by linarith
      _ = (|g Real.pi| + |g t| + M * |Real.pi - t|) / ω := by ring
  have hrem_zero : Filter.Tendsto
      (fun N : ℕ => ∫ u in t..Real.pi, Real.sin (((N : ℝ) + 1 / 2) * u) / (2 * Real.sin (u / 2)))
      Filter.atTop (nhds 0) := by
    have hconst : Filter.Tendsto
        (fun N : ℕ => (|g Real.pi| + |g t| + M * |Real.pi - t|) / ((N : ℝ) + 1 / 2))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact squeeze_zero_norm' (Filter.Eventually.of_forall fun N => by
      rw [Real.norm_eq_abs]; exact hrem_bound N) hconst
  simp_rw [hsum_eq_int]
  simpa using tendsto_const_nhds.sub hrem_zero

/-- For `k ≥ 2`, the weighted Bernoulli polynomial sum evaluates to `t^(k-1) L - t^k / 2`. -/
private theorem bernoulli_weighted_sum_eq (k : ℕ) (hk : 2 ≤ k) (t : ℝ) :
    -(Real.pi ^ k / (k ! : ℝ)) *
      ((∑ i ∈ Finset.range (k / 2 + 1),
          (if 2 * i = k then (1 / 2 : ℝ) else 1) * (-1 : ℝ) ^ i * (k.choose i : ℝ) *
            bernoulliFun k (((k : ℝ) - 2 * i) * t / (2 * Real.pi)))) =
      t ^ (k - 1) * (Real.pi * ((∑ i ∈ Finset.range (k / 2 + 1),
          (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k : ℝ) - 2 * i) ^ (k - 1)) /
        (2 ^ k * ((k - 1)! : ℝ)))) - t ^ k / 2 := by
  have hB : ∀ x : ℝ, bernoulliFun k x =
      ∑ r ∈ Finset.range (k + 1), ((_root_.bernoulli (k - r) : ℝ) * (k.choose r : ℝ)) * x ^ r := by
    intro x
    rw [bernoulliFun, Polynomial.bernoulli_def, Polynomial.map_sum]
    change Polynomial.evalRingHom x _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [Polynomial.evalRingHom]
  simp_rw [hB]
  let c (i : ℕ) : ℝ := if 2 * i = k then (1 / 2 : ℝ) else 1
  have hswap : ∑ i ∈ Finset.range (k / 2 + 1),
      c i * (-1 : ℝ) ^ i * (k.choose i : ℝ) *
        ∑ r ∈ Finset.range (k + 1),
          ((_root_.bernoulli (k - r) : ℝ) * (k.choose r : ℝ)) *
            (((k : ℝ) - 2 * i) * t / (2 * Real.pi)) ^ r =
      ∑ r ∈ Finset.range (k + 1),
        ((_root_.bernoulli (k - r) : ℝ) * (k.choose r : ℝ) * (t / (2 * Real.pi)) ^ r) *
          (∑ i ∈ Finset.range (k / 2 + 1),
            c i * (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k : ℝ) - 2 * i) ^ r) := by
    calc
      ∑ i ∈ Finset.range (k / 2 + 1),
          c i * (-1 : ℝ) ^ i * (k.choose i : ℝ) *
            ∑ r ∈ Finset.range (k + 1),
              ((_root_.bernoulli (k - r) : ℝ) * (k.choose r : ℝ)) *
                (((k : ℝ) - 2 * i) * t / (2 * Real.pi)) ^ r
        = ∑ i ∈ Finset.range (k / 2 + 1), ∑ r ∈ Finset.range (k + 1),
            ((_root_.bernoulli (k - r) : ℝ) * (k.choose r : ℝ) * (t / (2 * Real.pi)) ^ r) *
              (c i * (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k : ℝ) - 2 * i) ^ r) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [mul_div_assoc, mul_pow]
          ring
      _ = ∑ r ∈ Finset.range (k + 1),
            ((_root_.bernoulli (k - r) : ℝ) * (k.choose r : ℝ) * (t / (2 * Real.pi)) ^ r) *
              (∑ i ∈ Finset.range (k / 2 + 1),
                c i * (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k : ℝ) - 2 * i) ^ r) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
  have heven_inner : ∀ r ≤ k, Even (k - r) →
      2 * (∑ i ∈ Finset.range (k / 2 + 1),
          c i * (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k : ℝ) - 2 * i) ^ r) =
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ j * (k.choose j : ℝ) * ((k : ℝ) - 2 * j) ^ r := by
    intro r hrk hev
    let g (j : ℕ) : ℝ := (-1 : ℝ) ^ j * (k.choose j : ℝ) * ((k : ℝ) - 2 * j) ^ r
    have hgsymm : ∀ j ≤ k, g (k - j) = g j := by
      intro j hjk
      dsimp only [g]
      rw [Nat.choose_symm hjk, Nat.cast_sub hjk]
      have harg : (k : ℝ) - 2 * ((k : ℝ) - j) = -((k : ℝ) - 2 * j) := by ring
      rw [harg, neg_eq_neg_one_mul ((k : ℝ) - 2 * j), mul_pow]
      have hsign : (-1 : ℝ) ^ (k - j) * (-1 : ℝ) ^ r = (-1 : ℝ) ^ j := by
        obtain ⟨u, hu⟩ := hev
        have h1 : (-1 : ℝ) ^ (k - j) * (-1 : ℝ) ^ r * (-1 : ℝ) ^ j = (-1 : ℝ) ^ (k + r) := by
          rw [← pow_add, ← pow_add]
          congr 1; omega
        have hkr : Even (k + r) := ⟨u + r, by omega⟩
        have hkr1 : (-1 : ℝ) ^ (k + r) = 1 := hkr.neg_one_pow
        have hj2 : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc
          (-1 : ℝ) ^ (k - j) * (-1 : ℝ) ^ r
            = (-1 : ℝ) ^ (k - j) * (-1 : ℝ) ^ r * ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) := by
              rw [hj2, mul_one]
          _ = ((-1 : ℝ) ^ (k - j) * (-1 : ℝ) ^ r * (-1 : ℝ) ^ j) * (-1 : ℝ) ^ j := by ring
          _ = (-1 : ℝ) ^ j := by rw [h1, hkr1, one_mul]
      calc
        (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * ((-1 : ℝ) ^ r * ((k : ℝ) - 2 * j) ^ r)
          = ((-1 : ℝ) ^ (k - j) * (-1 : ℝ) ^ r) * ((k.choose j : ℝ) * ((k : ℝ) - 2 * j) ^ r) := by
            ring
        _ = (-1 : ℝ) ^ j * (k.choose j : ℝ) * ((k : ℝ) - 2 * j) ^ r := by rw [hsign]; ring
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hhalf : (m + m) / 2 = m := by omega
      rw [hhalf]
      have h1 : ∑ i ∈ Finset.range (m + 1), c i * g i =
          (∑ i ∈ Finset.range m, g i) + (1 / 2 : ℝ) * g m := by
        rw [Finset.sum_range_succ]
        have hcm : c m = 1 / 2 := by dsimp [c]; simp [two_mul]
        rw [hcm]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have him : i < m := Finset.mem_range.mp hi
        have hci : c i = 1 := by dsimp [c]; split_ifs with h <;> [omega; rfl]
        rw [hci, one_mul]
      have h2 : ∑ j ∈ Finset.range (m + m + 1), g j =
          2 * (∑ i ∈ Finset.range m, g i) + g m := by
        rw [show m + m + 1 = (m + 1) + m by omega, Finset.sum_range_add]
        have htail : ∑ i ∈ Finset.range m, g (m + 1 + i) = ∑ i ∈ Finset.range m, g i := by
          rw [← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun i hi => ?_
          have him : i < m := Finset.mem_range.mp hi
          have heq : m + 1 + (m - 1 - i) = (m + m) - i := by omega
          rw [heq]; exact hgsymm i (by omega)
        rw [htail, Finset.sum_range_succ]; ring
      have hlhs : ∑ i ∈ Finset.range (m + 1),
          c i * (-1 : ℝ) ^ i * ((m + m).choose i : ℝ) * (((m + m : ℕ) : ℝ) - 2 * i) ^ r =
          ∑ i ∈ Finset.range (m + 1), c i * g i :=
        Finset.sum_congr rfl fun _ _ => by dsimp [g]; ring
      rw [hlhs, h1]
      change 2 * ((∑ i ∈ Finset.range m, g i) + 1 / 2 * g m) = ∑ j ∈ Finset.range (m + m + 1), g j
      rw [h2]; ring
    · have hhalf : (2 * m + 1) / 2 = m := by omega
      rw [hhalf]
      have h1 : ∑ i ∈ Finset.range (m + 1),
          c i * (-1 : ℝ) ^ i * ((2 * m + 1).choose i : ℝ) *
            (((2 * m + 1 : ℕ) : ℝ) - 2 * i) ^ r =
          ∑ i ∈ Finset.range (m + 1), g i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hci : c i = 1 := by
          dsimp [c]
          split_ifs with h
          · omega
          · rfl
        rw [hci, one_mul]
      rw [h1]
      change 2 * ∑ i ∈ Finset.range (m + 1), g i = ∑ j ∈ Finset.range (2 * m + 1 + 1), g j
      have hsplit2 : ∑ j ∈ Finset.range (2 * m + 1 + 1), g j =
          (∑ i ∈ Finset.range (m + 1), g i) + ∑ i ∈ Finset.range (m + 1), g (m + 1 + i) := by
        rw [show 2 * m + 1 + 1 = (m + 1) + (m + 1) by omega, Finset.sum_range_add]
      have htail : ∑ i ∈ Finset.range (m + 1), g (m + 1 + i) =
          ∑ i ∈ Finset.range (m + 1), g i := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun i hi => ?_
        have him : i < m + 1 := Finset.mem_range.mp hi
        have heq : m + 1 + (m + 1 - 1 - i) = (2 * m + 1) - i := by omega
        rw [heq]; exact hgsymm i (by omega)
      rw [hsplit2, htail]; ring
  change -(Real.pi ^ k / (k ! : ℝ)) * _ = _
  rw [hswap]
  have hsplit : ∑ r ∈ Finset.range (k + 1),
      ((_root_.bernoulli (k - r) : ℝ) * (k.choose r : ℝ) * (t / (2 * Real.pi)) ^ r) *
        (∑ i ∈ Finset.range (k / 2 + 1),
          c i * (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k : ℝ) - 2 * i) ^ r) =
      ((_root_.bernoulli (k - (k - 1)) : ℝ) * (k.choose (k - 1) : ℝ) *
          (t / (2 * Real.pi)) ^ (k - 1)) *
        (∑ i ∈ Finset.range (k / 2 + 1),
          c i * (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k : ℝ) - 2 * i) ^ (k - 1)) +
      ((_root_.bernoulli (k - k) : ℝ) * (k.choose k : ℝ) * (t / (2 * Real.pi)) ^ k) *
        (∑ i ∈ Finset.range (k / 2 + 1),
          c i * (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k : ℝ) - 2 * i) ^ k) := by
    rw [Finset.sum_range_succ, show k = (k - 1) + 1 by omega, Finset.sum_range_succ]
    have hrest : ∑ r ∈ Finset.range (k - 1),
        ((_root_.bernoulli ((k - 1 + 1) - r) : ℝ) * ((k - 1 + 1).choose r : ℝ) *
            (t / (2 * Real.pi)) ^ r) *
          (∑ i ∈ Finset.range ((k - 1 + 1) / 2 + 1),
            c i * (-1 : ℝ) ^ i * ((k - 1 + 1).choose i : ℝ) *
              (((k - 1 + 1 : ℕ) : ℝ) - 2 * i) ^ r) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hrk : r < k - 1 := Finset.mem_range.mp hr
      rw [show k - 1 + 1 = k by omega]
      rcases Nat.even_or_odd (k - r) with hev | hodd
      · have h2 := heven_inner r (by omega) hev
        have h0 := (sum_alternating_choose_mul_sub_two_mul_pow k r k).1 (by omega)
        have hinner0 : ∑ i ∈ Finset.range (k / 2 + 1),
            c i * (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k : ℝ) - 2 * i) ^ r = 0 := by linarith
        rw [hinner0, mul_zero]
      · have hb0 : _root_.bernoulli (k - r) = 0 :=
          _root_.bernoulli_eq_zero_of_odd hodd (by omega)
        rw [hb0, Rat.cast_zero, zero_mul, zero_mul, zero_mul]
    rw [hrest, zero_add, show k - 1 + 1 = k by omega]
  rw [hsplit]
  have hterm_pred : ∑ i ∈ Finset.range (k / 2 + 1),
      c i * (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k : ℝ) - 2 * i) ^ (k - 1) =
      ∑ i ∈ Finset.range (k / 2 + 1),
        (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k : ℝ) - 2 * i) ^ (k - 1) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [c]
    split_ifs with h
    · have h0 : (k : ℝ) - 2 * (i : ℝ) = 0 := by exact_mod_cast (by omega : (k : ℤ) - 2 * i = 0)
      rw [h0, zero_pow (by omega : k - 1 ≠ 0)]
      ring
    · ring
  have hterm_k : ∑ i ∈ Finset.range (k / 2 + 1),
      c i * (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k : ℝ) - 2 * i) ^ k =
      2 ^ (k - 1) * (k ! : ℝ) := by
    have h2 := heven_inner k le_rfl (by simp)
    have hval := (sum_alternating_choose_mul_sub_two_mul_pow k k k).2 rfl
    have h2k : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    rw [hval, h2k] at h2
    linarith
  rw [hterm_pred, hterm_k]
  rw [show k - (k - 1) = 1 by omega, Nat.sub_self, _root_.bernoulli_one, _root_.bernoulli_zero,
    Nat.choose_self]
  have hchoose_pred : k.choose (k - 1) = k := by
    rw [← Nat.choose_symm (by omega : k - 1 ≤ k), show k - (k - 1) = 1 by omega,
      Nat.choose_one_right]
  rw [hchoose_pred]
  have hfac : (k ! : ℝ) = (k : ℝ) * ((k - 1)! : ℝ) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ]
    push_cast
    rw [show ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) by exact_mod_cast (by omega : k - 1 + 1 = k)]
  have h2k : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hpi : Real.pi ^ k = Real.pi * Real.pi ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hfac_ne : ((k - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_pow, div_pow, mul_pow, mul_pow, hfac, h2k, hpi]
  push_cast
  field_simp [hpi_ne, hk_ne, hfac_ne]
  ring

end OddZetaDirichletBetaEulerCompleteHelpers

@[expose] public section

open MathlibExt.Analysis.Ramanujan.Part1Ch5.Entry10bEuleriansymmetry
open MathlibExt.Analysis.Ramanujan.Part1Ch7.DirichletBeta
open OddZetaDirichletBetaEulerCompleteHelpers
open MathlibExt.Analysis.SineIntegral

/-- **Integrals of powers of $\sin x / x$.** For every natural number $k \ge 1$, the improper
integral $\lim_{R \to \infty} \int_0^R (\sin x / x)^k \, dx$ exists and
$$
\lim_{R \to \infty} \int_0^R \Bigl(\frac{\sin x}{x}\Bigr)^k dx =
\frac{\pi}{2^k (k-1)!} \sum_{i=0}^{\lfloor k/2 \rfloor} (-1)^i \binom{k}{i} (k-2i)^{k-1}.
$$

For $k = 1$ the integral converges only conditionally, hence the limit over $R$.

Source: Jan W. H. Swanepoel, *A Short Simple Probabilistic Proof of a Well Known Identity
and the Derivation of Related New Identities Involving the Bernoulli Numbers and the Euler
Numbers*, INTEGERS 25 (2025), Article A50, Theorem 1 (`integers-2025-A50-thm-1`). -/
public theorem tendsto_integral_sinc_pow (k : ℕ) (hk : 1 ≤ k) :
    Filter.Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, (Real.sin x / x) ^ k) Filter.atTop
      (nhds (Real.pi * ((∑ i ∈ Finset.range (k / 2 + 1),
          (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k : ℝ) - 2 * i) ^ (k - 1)) /
        (2 ^ k * ((k - 1).factorial : ℝ))))) := by
  have hformula : ∀ R : ℝ, 0 < R →
      ∫ x in (0 : ℝ)..R, (Real.sin x / x) ^ k =
        -(∑ m ∈ Finset.range (k - 1),
            (((k - 2 - m)! : ℝ) / ((k - 1)! : ℝ)) *
              (iteratedDeriv m (fun t : ℝ => Real.sin t ^ k) R / R ^ (k - 1 - m))) +
        (1 / (2 ^ (k - 1) * ((k - 1)! : ℝ))) *
          ∑ i ∈ Finset.range (k / 2 + 1),
            (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k : ℝ) - 2 * i) ^ (k - 1) *
              sineIntegral (((k : ℝ) - 2 * i) * R) := by
    intro R hR
    have hlhs_tend : Filter.Tendsto (fun ε : ℝ => ∫ x in ε..R, (Real.sin x / x) ^ k)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ x in (0 : ℝ)..R, (Real.sin x / x) ^ k)) := by
      have heq_sinc : ∀ a : ℝ, ∫ x in a..R, (Real.sin x / x) ^ k =
          ∫ x in a..R, Real.sinc x ^ k := by
        intro a
        refine intervalIntegral.integral_congr_ae ?_
        have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := ae_iff.mpr (by simp)
        filter_upwards [hne] with x hx _
        simp [Real.sinc_of_ne_zero hx]
      simp_rw [heq_sinc]
      have hcont : Continuous (fun a : ℝ => ∫ x in a..R, Real.sinc x ^ k) := by
        have h1 : Continuous (fun a : ℝ => -(∫ x in R..a, Real.sinc x ^ k)) :=
          (intervalIntegral.continuous_primitive
            (fun a b => (Real.continuous_sinc.pow k).intervalIntegrable a b) R).neg
        refine h1.congr fun a => ?_
        rw [intervalIntegral.integral_symm, neg_neg]
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hbdry_tend : ∀ m ∈ Finset.range (k - 1),
        Filter.Tendsto
          (fun ε : ℝ => iteratedDeriv m (fun t : ℝ => Real.sin t ^ k) ε / ε ^ (k - 1 - m))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      intro m hm
      have hmk : m < k - 1 := Finset.mem_range.mp hm
      obtain ⟨C, hC0, hC⟩ := iteratedDeriv_sin_pow_le_pow k (k - m) (by omega)
      rw [Nat.sub_sub_self (by omega)] at hC
      have hC_tend : Filter.Tendsto (fun ε : ℝ => C * ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have h0 : Filter.Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        simpa using h0.const_mul C
      refine squeeze_zero_norm' ?_ hC_tend
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hε _)]
      calc
        |iteratedDeriv m (fun t : ℝ => Real.sin t ^ k) ε| / ε ^ (k - 1 - m)
          ≤ (C * ε ^ (k - m)) / ε ^ (k - 1 - m) :=
            div_le_div_of_nonneg_right (hC ε hε.le) (pow_nonneg hε.le _)
        _ = C * ε := by
            have hpow : ε ^ (k - m) = ε ^ (k - 1 - m) * ε := by
              conv_lhs => rw [show k - m = (k - 1 - m) + 1 by omega, pow_succ]
            rw [hpow]
            field_simp [pow_ne_zero _ hε.ne']
    have hint_eq : ∀ ε : ℝ, 0 < ε →
        ∫ x in ε..R, iteratedDeriv (k - 1) (fun t : ℝ => Real.sin t ^ k) x / x =
          (1 / (2 : ℝ) ^ (k - 1)) * ∑ i ∈ Finset.range (k / 2 + 1),
            (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k : ℝ) - 2 * i) ^ (k - 1) *
              (sineIntegral (((k : ℝ) - 2 * i) * R) - sineIntegral (((k : ℝ) - 2 * i) * ε)) := by
      intro ε hε
      have hcongr : ∫ x in ε..R, iteratedDeriv (k - 1) (fun t : ℝ => Real.sin t ^ k) x / x =
          ∫ x in ε..R, (1 / (2 : ℝ) ^ (k - 1)) * ∑ i ∈ Finset.range (k / 2 + 1),
            ((-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k : ℝ) - 2 * i) ^ (k - 1)) *
              (((k : ℝ) - 2 * i) * Real.sinc (((k : ℝ) - 2 * i) * x)) := by
        refine intervalIntegral.integral_congr_ae ?_
        have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := ae_iff.mpr (by simp)
        filter_upwards [hne] with x hx _
        rw [iteratedDeriv_sin_pow_pred k hk x, mul_div_assoc, Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h0 : (k : ℝ) - 2 * i = 0
        · simp [h0]
        · rw [Real.sinc_of_ne_zero (mul_ne_zero h0 hx)]
          field_simp [h0, hx]
      rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral_sum]
      · congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [intervalIntegral.integral_const_mul]
        congr 1
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (μ := volume) (a := 0) (b := ε) (c := R)
          (f := fun x => ((k : ℝ) - 2 * i) * Real.sinc (x * ((k : ℝ) - 2 * i)))
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
        rw [integral_mul_sinc, integral_mul_sinc] at hsplit
        have hcomm : ∫ x in ε..R, ((k : ℝ) - 2 * i) * Real.sinc (((k : ℝ) - 2 * i) * x) =
            ∫ x in ε..R, ((k : ℝ) - 2 * i) * Real.sinc (x * ((k : ℝ) - 2 * i)) :=
          intervalIntegral.integral_congr fun x _ => by rw [mul_comm ((k : ℝ) - 2 * i) x]
        rw [hcomm]
        linarith
      · intro i _
        exact Continuous.intervalIntegrable (by fun_prop) _ _
    have hrhs_tend : Filter.Tendsto
        (fun ε : ℝ =>
          (∑ m ∈ Finset.range (k - 1),
            (((k - 2 - m)! : ℝ) / ((k - 1)! : ℝ)) *
              (iteratedDeriv m (fun t : ℝ => Real.sin t ^ k) ε / ε ^ (k - 1 - m) -
               iteratedDeriv m (fun t : ℝ => Real.sin t ^ k) R / R ^ (k - 1 - m))) +
          (1 / ((k - 1)! : ℝ)) *
            ∫ x in ε..R, iteratedDeriv (k - 1) (fun t : ℝ => Real.sin t ^ k) x / x)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (-(∑ m ∈ Finset.range (k - 1),
            (((k - 2 - m)! : ℝ) / ((k - 1)! : ℝ)) *
              (iteratedDeriv m (fun t : ℝ => Real.sin t ^ k) R / R ^ (k - 1 - m))) +
          (1 / (2 ^ (k - 1) * ((k - 1)! : ℝ))) *
            ∑ i ∈ Finset.range (k / 2 + 1),
              (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k : ℝ) - 2 * i) ^ (k - 1) *
                sineIntegral (((k : ℝ) - 2 * i) * R))) := by
      have h1 : Filter.Tendsto
          (fun ε : ℝ => ∑ m ∈ Finset.range (k - 1),
            (((k - 2 - m)! : ℝ) / ((k - 1)! : ℝ)) *
              (iteratedDeriv m (fun t : ℝ => Real.sin t ^ k) ε / ε ^ (k - 1 - m) -
               iteratedDeriv m (fun t : ℝ => Real.sin t ^ k) R / R ^ (k - 1 - m)))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (-(∑ m ∈ Finset.range (k - 1),
            (((k - 2 - m)! : ℝ) / ((k - 1)! : ℝ)) *
              (iteratedDeriv m (fun t : ℝ => Real.sin t ^ k) R / R ^ (k - 1 - m))))) := by
        rw [← Finset.sum_neg_distrib]
        refine tendsto_sum_real _ _ _ fun m hm => ?_
        have ht := (hbdry_tend m hm).sub
          (tendsto_const_nhds (x := iteratedDeriv m (fun t : ℝ => Real.sin t ^ k) R /
            R ^ (k - 1 - m)))
        simpa using ht.const_mul (((k - 2 - m)! : ℝ) / ((k - 1)! : ℝ))
      have h2 : Filter.Tendsto
          (fun ε : ℝ => (1 / ((k - 1)! : ℝ)) *
            ∫ x in ε..R, iteratedDeriv (k - 1) (fun t : ℝ => Real.sin t ^ k) x / x)
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds ((1 / (2 ^ (k - 1) * ((k - 1)! : ℝ))) *
            ∑ i ∈ Finset.range (k / 2 + 1),
              (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k : ℝ) - 2 * i) ^ (k - 1) *
                sineIntegral (((k : ℝ) - 2 * i) * R))) := by
        have hsum_t : Filter.Tendsto
            (fun ε : ℝ => ∑ i ∈ Finset.range (k / 2 + 1),
              (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k : ℝ) - 2 * i) ^ (k - 1) *
                (sineIntegral (((k : ℝ) - 2 * i) * R) - sineIntegral (((k : ℝ) - 2 * i) * ε)))
            (nhdsWithin 0 (Set.Ioi 0))
            (nhds (∑ i ∈ Finset.range (k / 2 + 1),
              (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k : ℝ) - 2 * i) ^ (k - 1) *
                sineIntegral (((k : ℝ) - 2 * i) * R))) := by
          refine tendsto_sum_real _ _ _ fun i _ => ?_
          have hc : Filter.Tendsto (fun ε : ℝ => sineIntegral (((k : ℝ) - 2 * i) * ε))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
            have hcont : Continuous (fun ε : ℝ => sineIntegral (((k : ℝ) - 2 * i) * ε)) :=
              continuous_sineIntegral.comp (continuous_const.mul continuous_id)
            simpa [sineIntegral_zero] using
              (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
          simpa using
            ((tendsto_const_nhds (x := sineIntegral (((k : ℝ) - 2 * i) * R))).sub hc).const_mul _
        have hmul := hsum_t.const_mul (1 / ((2 : ℝ) ^ (k - 1) * ((k - 1)! : ℝ)))
        refine hmul.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        rw [hint_eq ε hε]
        ring
      exact h1.add h2
    have hev : (fun ε : ℝ => ∫ x in ε..R, (Real.sin x / x) ^ k) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        (fun ε : ℝ =>
          (∑ m ∈ Finset.range (k - 1),
            (((k - 2 - m)! : ℝ) / ((k - 1)! : ℝ)) *
              (iteratedDeriv m (fun t : ℝ => Real.sin t ^ k) ε / ε ^ (k - 1 - m) -
               iteratedDeriv m (fun t : ℝ => Real.sin t ^ k) R / R ^ (k - 1 - m))) +
          (1 / ((k - 1)! : ℝ)) *
            ∫ x in ε..R, iteratedDeriv (k - 1) (fun t : ℝ => Real.sin t ^ k) x / x) := by
      filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
      exact iterated_ibp_sin_pow k hk ε R hε.1 hε.2.le
    exact tendsto_nhds_unique hlhs_tend (hrhs_tend.congr' hev.symm)
  have hbdry_inf : Filter.Tendsto
      (fun R : ℝ => -(∑ m ∈ Finset.range (k - 1),
          (((k - 2 - m)! : ℝ) / ((k - 1)! : ℝ)) *
            (iteratedDeriv m (fun t : ℝ => Real.sin t ^ k) R / R ^ (k - 1 - m))))
      Filter.atTop (nhds 0) := by
    rw [← neg_zero]
    refine Filter.Tendsto.neg ?_
    rw [← Finset.sum_const_zero (s := Finset.range (k - 1))]
    refine tendsto_sum_real _ _ _ fun m hm => ?_
    have hmk : m < k - 1 := Finset.mem_range.mp hm
    obtain ⟨C, hC0, hC⟩ := exists_bound_iteratedDeriv_sin_pow k m
    have hpow_top : Filter.Tendsto (fun R : ℝ => R ^ (k - 1 - m)) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop (by omega : k - 1 - m ≠ 0)
    have hdiv0 : Filter.Tendsto
        (fun R : ℝ => iteratedDeriv m (fun t : ℝ => Real.sin t ^ k) R / R ^ (k - 1 - m))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop hpow_top)
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hR _)]
      exact div_le_div_of_nonneg_right (hC R) (pow_nonneg hR.le _)
    simpa using hdiv0.const_mul (((k - 2 - m)! : ℝ) / ((k - 1)! : ℝ))
  have hsi_inf : Filter.Tendsto
      (fun R : ℝ => (1 / (2 ^ (k - 1) * ((k - 1)! : ℝ))) *
        ∑ i ∈ Finset.range (k / 2 + 1),
          (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k : ℝ) - 2 * i) ^ (k - 1) *
            sineIntegral (((k : ℝ) - 2 * i) * R))
      Filter.atTop
      (nhds (Real.pi * ((∑ i ∈ Finset.range (k / 2 + 1),
          (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k : ℝ) - 2 * i) ^ (k - 1)) /
        (2 ^ k * ((k - 1)! : ℝ))))) := by
    have hsum_t : Filter.Tendsto
        (fun R : ℝ => ∑ i ∈ Finset.range (k / 2 + 1),
          (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k : ℝ) - 2 * i) ^ (k - 1) *
            sineIntegral (((k : ℝ) - 2 * i) * R))
        Filter.atTop
        (nhds (∑ i ∈ Finset.range (k / 2 + 1),
          (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k : ℝ) - 2 * i) ^ (k - 1) * (Real.pi / 2))) := by
      refine tendsto_sum_real _ _ _ fun i hi => ?_
      have hik : i ≤ k / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases h0 : (k : ℝ) - 2 * i = 0
      · have hk2 : 2 ≤ k := by
          have : (k : ℤ) = 2 * i := by exact_mod_cast sub_eq_zero.mp h0
          omega
        simp [h0, zero_pow (by omega : k - 1 ≠ 0)]
      · have hpos : 0 < (k : ℝ) - 2 * i := by
          have hle : 2 * i ≤ k := by omega
          have hge : 0 ≤ (k : ℝ) - 2 * i := by
            exact_mod_cast (by omega : (0 : ℤ) ≤ (k : ℤ) - 2 * i)
          exact lt_of_le_of_ne hge (Ne.symm h0)
        have ht := tendsto_sineIntegral_atTop.comp (tendsto_id.const_mul_atTop hpos)
        exact ht.const_mul _
    have hmul := hsum_t.const_mul (1 / ((2 : ℝ) ^ (k - 1) * ((k - 1)! : ℝ)))
    convert hmul using 2
    rw [← Finset.sum_mul]
    have h2k : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [h2k]
    ring
  have htot := hbdry_inf.add hsi_inf
  rw [zero_add] at htot
  refine htot.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
  exact (hformula R hR).symm

/-- **Sums of powers of $\sin(nt)/n$.** Let $k \ge 1$ be a natural number, suppose that the
limit $L = \lim_{R \to \infty} \int_0^R (\sin x / x)^k \, dx$ exists, and let $t$ be a real
number with $0 < t < 2\pi$ if $k = 1$ and $0 \le t \le 2\pi/k$ if $k \ge 2$. Then the partial
sums of $\sum_{n \ge 1} \sin^k(nt)/n^k$ converge and
$$\sum_{n=1}^{\infty} \frac{\sin^k(nt)}{n^k} = t^{k-1} L - \frac{t^k}{2}.$$

The source writes $L$ as $\pi I_k$, with $I_k$ the normalized integral of its Theorem 1. For
$k = 1$ the series converges only conditionally.

Source: Jan W. H. Swanepoel, *A Short Simple Probabilistic Proof of a Well Known Identity
and the Derivation of Related New Identities Involving the Bernoulli Numbers and the Euler
Numbers*, INTEGERS 25 (2025), Article A50, Proposition 4 (`integers-2025-A50-prop-4`), quoting its
reference [18]. -/
public theorem tendsto_sum_sin_pow_div_pow (k : ℕ) (hk : 1 ≤ k) (t : ℝ)
    (ht₁ : k = 1 → 0 < t ∧ t < 2 * Real.pi) (ht₂ : 2 ≤ k → 0 ≤ t ∧ t ≤ 2 * Real.pi / k)
    (L : ℝ) (hL : Filter.Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, (Real.sin x / x) ^ k)
      Filter.atTop (nhds L)) :
    Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
        Real.sin ((n + 1 : ℝ) * t) ^ k / ((n : ℝ) + 1) ^ k) Filter.atTop
      (nhds (t ^ (k - 1) * L - t ^ k / 2)) := by
  have hL_eq : L = Real.pi * ((∑ i ∈ Finset.range (k / 2 + 1),
      (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k : ℝ) - 2 * i) ^ (k - 1)) /
      (2 ^ k * ((k - 1).factorial : ℝ))) :=
    tendsto_nhds_unique hL (tendsto_integral_sinc_pow k hk)
  subst hL_eq
  rcases eq_or_lt_of_le hk with rfl | hk2
  · obtain ⟨ht0, ht2pi⟩ := ht₁ rfl
    convert tendsto_sum_sin_div_nat t ht0 ht2pi using 1
    · ext N; refine Finset.sum_congr rfl fun n _ => by simp
    · congr 1
      simp
      ring
  · have hk2' : 2 ≤ k := hk2
    obtain ⟨ht0, ht_le⟩ := ht₂ hk2'
    let c (i : ℕ) : ℝ := if 2 * i = k then (1 / 2 : ℝ) else 1
    have hx_mem : ∀ i ∈ Finset.range (k / 2 + 1),
        ((k : ℝ) - 2 * i) * t / (2 * Real.pi) ∈ Set.Icc (0 : ℝ) 1 := by
      intro i hi
      have hik : i ≤ k / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hge0 : 0 ≤ (k : ℝ) - 2 * i := by
        exact_mod_cast (by omega : (0 : ℤ) ≤ (k : ℤ) - 2 * i)
      have hlek : (k : ℝ) - 2 * i ≤ (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) i]
      refine ⟨div_nonneg (mul_nonneg hge0 ht0) (by positivity), ?_⟩
      rw [div_le_one (by positivity)]
      calc
        ((k : ℝ) - 2 * i) * t ≤ (k : ℝ) * (2 * Real.pi / k) :=
          mul_le_mul hlek ht_le ht0 (by positivity)
        _ = 2 * Real.pi := mul_div_cancel₀ _ (by positivity)
    have hsumC : HasSum (fun n : ℕ => ((Real.sin ((n : ℝ) * t) ^ k / (n : ℝ) ^ k : ℝ) : ℂ))
        (((-(Real.pi ^ k / (k ! : ℝ)) *
          ∑ i ∈ Finset.range (k / 2 + 1),
            c i * (-1 : ℝ) ^ i * (k.choose i : ℝ) *
              bernoulliFun k (((k : ℝ) - 2 * i) * t / (2 * Real.pi))) : ℝ) : ℂ) := by
      have hterm : ∀ i ∈ Finset.range (k / 2 + 1),
          HasSum (fun n : ℕ =>
              (1 / (2 * Complex.I) ^ k) * ((c i : ℂ) * (-1 : ℂ) ^ i * (k.choose i : ℂ)) *
                ((1 : ℂ) / (n : ℂ) ^ k *
                  (fourier n ((((k : ℝ) - 2 * i) * t / (2 * Real.pi) : ℝ) : UnitAddCircle) +
                   (-1 : ℂ) ^ k *
                     fourier (-n) ((((k : ℝ) - 2 * i) * t / (2 * Real.pi) : ℝ) : UnitAddCircle))))
            ((1 / (2 * Complex.I) ^ k) * ((c i : ℂ) * (-1 : ℂ) ^ i * (k.choose i : ℂ)) *
              (-(2 * Real.pi * Complex.I) ^ k / (k ! : ℂ) *
                bernoulliFun k (((k : ℝ) - 2 * i) * t / (2 * Real.pi)))) := by
        intro i hi
        exact (hasSum_one_div_nat_pow_mul_fourier hk2' (hx_mem i hi)).mul_left _
      have htot := hasSum_sum hterm
      convert htot using 1
      · ext n
        have hsin := csin_pow_eq_sum k ((n : ℝ) * t)
        have hpair : ∑ j ∈ Finset.range (k + 1),
            (-1 : ℂ) ^ j * (k.choose j : ℂ) *
              Complex.exp (Complex.I * ((k : ℝ) - 2 * j) * (((n : ℝ) * t : ℝ) : ℂ)) =
            ∑ i ∈ Finset.range (k / 2 + 1),
              (c i : ℂ) * (-1 : ℂ) ^ i * (k.choose i : ℂ) *
                (fourier n ((((k : ℝ) - 2 * i) * t / (2 * Real.pi) : ℝ) : UnitAddCircle) +
                 (-1 : ℂ) ^ k *
                   fourier (-n) ((((k : ℝ) - 2 * i) * t / (2 * Real.pi) : ℝ) : UnitAddCircle)) := by
          have hf_pos : ∀ i : ℕ,
              fourier n ((((k : ℝ) - 2 * i) * t / (2 * Real.pi) : ℝ) : UnitAddCircle) =
                Complex.exp (Complex.I * ((k : ℝ) - 2 * i) * (((n : ℝ) * t : ℝ) : ℂ)) := by
            intro i
            rw [fourier_coe_apply]
            congr 1
            have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
            push_cast
            field_simp [hpi]
          have hf_neg : ∀ i : ℕ,
              fourier (-n) ((((k : ℝ) - 2 * i) * t / (2 * Real.pi) : ℝ) : UnitAddCircle) =
                Complex.exp (-(Complex.I * ((k : ℝ) - 2 * i) * (((n : ℝ) * t : ℝ) : ℂ))) := by
            intro i
            rw [fourier_coe_apply]
            congr 1
            have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
            push_cast
            field_simp [hpi]
          simp_rw [hf_pos, hf_neg]
          let w (j : ℕ) : ℂ := (-1 : ℂ) ^ j * (k.choose j : ℂ) *
            Complex.exp (Complex.I * ((k : ℝ) - 2 * j) * (((n : ℝ) * t : ℝ) : ℂ))
          have hw_symm : ∀ i ≤ k, w (k - i) =
              (-1 : ℂ) ^ i * (k.choose i : ℂ) *
                ((-1 : ℂ) ^ k *
                  Complex.exp (-(Complex.I * ((k : ℝ) - 2 * i) * (((n : ℝ) * t : ℝ) : ℂ)))) := by
            intro i hik
            dsimp only [w]
            rw [Nat.choose_symm hik, Nat.cast_sub hik]
            push_cast
            have harg : Complex.I * ((k : ℂ) - 2 * ((k : ℂ) - (i : ℂ))) * ((n : ℂ) * (t : ℂ)) =
                -(Complex.I * ((k : ℂ) - 2 * (i : ℂ)) * ((n : ℂ) * (t : ℂ))) := by ring
            rw [harg]
            have hsign : (-1 : ℂ) ^ (k - i) = (-1 : ℂ) ^ i * (-1 : ℂ) ^ k := by
              have h1 : (-1 : ℂ) ^ (k - i) * (-1 : ℂ) ^ i = (-1 : ℂ) ^ k := by
                rw [← pow_add, Nat.sub_add_cancel hik]
              have hi2 : (-1 : ℂ) ^ i * (-1 : ℂ) ^ i = 1 := by
                rw [← pow_add, ← two_mul, pow_mul]; norm_num
              calc
                (-1 : ℂ) ^ (k - i) = (-1 : ℂ) ^ (k - i) * ((-1 : ℂ) ^ i * (-1 : ℂ) ^ i) := by
                  rw [hi2, mul_one]
                _ = ((-1 : ℂ) ^ (k - i) * (-1 : ℂ) ^ i) * (-1 : ℂ) ^ i := by ring
                _ = (-1 : ℂ) ^ i * (-1 : ℂ) ^ k := by rw [h1]; ring
            rw [hsign]; ring
          rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · have hhalf : (m + m) / 2 = m := by omega
            rw [hhalf, show m + m + 1 = (m + 1) + m by omega, Finset.sum_range_add]
            have htail : ∑ i ∈ Finset.range m, w (m + 1 + i) =
                ∑ i ∈ Finset.range m, w ((m + m) - i) := by
              rw [← Finset.sum_range_reflect]
              refine Finset.sum_congr rfl fun i hi => ?_
              have him : i < m := Finset.mem_range.mp hi
              congr 1; omega
            change (∑ i ∈ Finset.range (m + 1), w i) + ∑ i ∈ Finset.range m, w (m + 1 + i) = _
            rw [htail, Finset.sum_range_succ, Finset.sum_range_succ]
            have hcm : (c m : ℂ) = 1 / 2 := by dsimp [c]; simp [two_mul]
            rw [hcm]
            have hmid : w m = (1 / 2 : ℂ) * (-1 : ℂ) ^ m * ((m + m).choose m : ℂ) *
                (Complex.exp (Complex.I * (((m + m : ℕ) : ℝ) - 2 * m) * (((n : ℝ) * t : ℝ) : ℂ)) +
                  (-1 : ℂ) ^ (m + m) *
                    Complex.exp
                      (-(Complex.I * (((m + m : ℕ) : ℝ) - 2 * m) * (((n : ℝ) * t : ℝ) : ℂ)))) := by
              dsimp only [w]
              push_cast
              have h0 : (m : ℂ) + (m : ℂ) - 2 * (m : ℂ) = 0 := by ring
              have h2m : (-1 : ℂ) ^ (m + m) = 1 := by
                rw [← two_mul, pow_mul]; norm_num
              rw [h0, h2m]
              simp; ring
            rw [add_right_comm, ← Finset.sum_add_distrib, hmid]
            congr 1
            refine Finset.sum_congr rfl fun i hi => ?_
            have him : i < m := Finset.mem_range.mp hi
            have hci : (c i : ℂ) = 1 := by dsimp [c]; split_ifs with h <;> [omega; simp]
            rw [hci, hw_symm i (by omega)]
            dsimp only [w]; ring
          · have hhalf : (2 * m + 1) / 2 = m := by omega
            rw [hhalf, show 2 * m + 1 + 1 = (m + 1) + (m + 1) by omega, Finset.sum_range_add]
            have htail : ∑ i ∈ Finset.range (m + 1), w (m + 1 + i) =
                ∑ i ∈ Finset.range (m + 1), w ((2 * m + 1) - i) := by
              rw [← Finset.sum_range_reflect]
              refine Finset.sum_congr rfl fun i hi => ?_
              have him : i < m + 1 := Finset.mem_range.mp hi
              congr 1; omega
            change (∑ i ∈ Finset.range (m + 1), w i) +
                ∑ i ∈ Finset.range (m + 1), w (m + 1 + i) = _
            rw [htail, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i hi => ?_
            have him : i < m + 1 := Finset.mem_range.mp hi
            have hci : (c i : ℂ) = 1 := by dsimp [c]; split_ifs with h <;> [omega; simp]
            rw [hci, hw_symm i (by omega)]
            dsimp only [w]; ring
        rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_pow, hsin, hpair,
          Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by push_cast; ring
      · rw [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_pow,
          Complex.ofReal_natCast, Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hcancel : (1 / (2 * Complex.I) ^ k) * (-(2 * (Real.pi : ℂ) * Complex.I) ^ k) =
            -(Real.pi : ℂ) ^ k := by
          have h2I : (2 * Complex.I) ^ k ≠ 0 :=
            pow_ne_zero _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
          have hpow : (2 * (Real.pi : ℂ) * Complex.I) ^ k =
              (2 * Complex.I) ^ k * (Real.pi : ℂ) ^ k := by
            rw [← mul_pow]; congr 1; ring
          rw [hpow]
          field_simp [h2I]
        push_cast
        calc
          -((Real.pi : ℂ) ^ k / (k ! : ℂ)) *
              ((c i : ℂ) * (-1 : ℂ) ^ i * (k.choose i : ℂ) *
                (bernoulliFun k (((k : ℝ) - 2 * i) * t / (2 * Real.pi)) : ℂ))
            = (-(Real.pi : ℂ) ^ k / (k ! : ℂ)) *
                ((c i : ℂ) * (-1 : ℂ) ^ i * (k.choose i : ℂ) *
                  (bernoulliFun k (((k : ℝ) - 2 * i) * t / (2 * Real.pi)) : ℂ)) := by ring
          _ = (1 / (2 * Complex.I) ^ k) * (-(2 * (Real.pi : ℂ) * Complex.I) ^ k) / (k ! : ℂ) *
                ((c i : ℂ) * (-1 : ℂ) ^ i * (k.choose i : ℂ) *
                  (bernoulliFun k (((k : ℝ) - 2 * i) * t / (2 * Real.pi)) : ℂ)) := by
              rw [hcancel]
          _ = _ := by ring
    have hsumR : HasSum (fun n : ℕ => Real.sin ((n : ℝ) * t) ^ k / (n : ℝ) ^ k)
        (t ^ (k - 1) * (Real.pi * ((∑ i ∈ Finset.range (k / 2 + 1),
            (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k : ℝ) - 2 * i) ^ (k - 1)) /
          (2 ^ k * ((k - 1)! : ℝ)))) - t ^ k / 2) := by
      have hR := Complex.hasSum_ofReal.mp hsumC
      rwa [bernoulli_weighted_sum_eq k hk2' t] at hR
    have hshift : HasSum (fun n : ℕ => Real.sin (((n : ℝ) + 1) * t) ^ k / ((n : ℝ) + 1) ^ k)
        (t ^ (k - 1) * (Real.pi * ((∑ i ∈ Finset.range (k / 2 + 1),
            (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k : ℝ) - 2 * i) ^ (k - 1)) /
          (2 ^ k * ((k - 1)! : ℝ)))) - t ^ k / 2) := by
      have h0 : Real.sin ((0 : ℕ) * t) ^ k / ((0 : ℕ) : ℝ) ^ k = 0 := by
        simp [zero_pow (by omega : k ≠ 0)]
      have hs := (hasSum_nat_add_iff' 1).mpr hsumR
      rw [Finset.sum_range_one, h0, sub_zero] at hs
      exact hs.congr_fun fun n => by push_cast; rfl
    exact hshift.tendsto_sum_nat

end

end MetaMathlibExt
