/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Unbundled.AlgebraNorm
public import Mathlib.Data.PNat.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.LinearAlgebra.Matrix.MoorePenrose

/-!
# First-order approximation of the matrix exponential derivative

The direction `J` perturbs the matrix `Q`, not the time `t`. The derivative of `A ↦ e ^ (t A)` at
`Q` in the direction `J` is `e ^ (t Q)` times the integral of `e ^ (-s Q) * J * e ^ (s Q)` over `s`
from `0` to `t`. The approximation `t • (e ^ (t Q) * J)` keeps the constant term of the integrand.
The module proves the formula with its power series, a differential equation for the error, and
bounds for the error after a correction by two constant terms and a term proportional to `t`.

The first part of the module works in a real Banach algebra. The difference
`e ^ (t (Q + ε J)) - e ^ (t Q)` is `ε` times an integral that is continuous in `ε`, which gives the
derivative. For the corrected error `J` is split with `1 - R * Q` and `R * Q` on both sides, where
`R * Q * R = R` and `Q * R = R * Q`. Three of the four parts are integrated explicitly; the fourth
is bounded with the assumed exponential decay of `Q * e ^ (s Q)` for `s ≥ 0`.

For a real matrix `Q` that is diagonalizable over the complex numbers `R` inverts the nonzero
eigenvalues and is `0` on the eigenspace of `0`. It is real: complex conjugation of the entries
fixes `Q`, so the conjugate of `R` satisfies the same three equations `R * Q * R = R`,
`Q * R * Q = Q` and `Q * R = R * Q`, which determine `R`. For a real symmetric matrix the spectral
theorem gives `R` as the Moore–Penrose inverse, with bounds for the operator norms of `R`,
`1 - R * Q` and `Q * e ^ (s Q)`.

## References

* G. Didier, N. E. Glatt-Holtz, A. J. Holbrook, A. F. Magee and M. A. Suchard, *On the surprising
  effectiveness of a simple matrix exponential derivative approximation, with application to global
  SARS-CoV-2*, Proceedings of the National Academy of Sciences 121 (2024), e2318989121 (not read;
  unverified).
-/

public section

open NormedSpace (exp)
open scoped Matrix.Norms.L2Operator

/-! ### The derivative of the exponential in a Banach algebra -/

section BanachAlgebra

open MeasureTheory intervalIntegral NormedSpace

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

private theorem continuous_exp_smul (Q : 𝔸) : Continuous fun s : ℝ => exp (s • Q) := by
  let : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  exact exp_continuous.comp (by fun_prop)

private theorem continuous_exp' : Continuous (exp : 𝔸 → 𝔸) := by
  let : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  exact exp_continuous

private theorem exp_add_smul (Q : 𝔸) (s t : ℝ) : exp ((s + t) • Q) = exp (s • Q) * exp (t • Q) := by
  let : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  rw [add_smul]
  exact exp_add_of_commute (((Commute.refl Q).smul_left s).smul_right t)

private theorem exp_neg_mul (Q : 𝔸) (s : ℝ) : exp ((-s) • Q) * exp (s • Q) = 1 := by
  rw [← exp_add_smul, neg_add_cancel, zero_smul, exp_zero]

private theorem exp_mul_neg (Q : 𝔸) (s : ℝ) : exp (s • Q) * exp ((-s) • Q) = 1 := by
  rw [← exp_add_smul, add_neg_cancel, zero_smul, exp_zero]

omit [CompleteSpace 𝔸] in
private theorem commute_exp (Q : 𝔸) (s : ℝ) : Commute Q (exp (s • Q)) := by
  let : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  exact ((Commute.refl Q).smul_right s).exp_right

-- The integral of `e ^ (-s Q) * J * e ^ (s Q)` over `s` from `0` to `t`.
private noncomputable def conjIntegral (Q J : 𝔸) (t : ℝ) : 𝔸 :=
  ∫ s in (0 : ℝ)..t, exp ((-s) • Q) * J * exp (s • Q)

private theorem continuous_conj (Q J : 𝔸) :
    Continuous fun s : ℝ => exp ((-s) • Q) * J * exp (s • Q) :=
  (((continuous_exp_smul Q).comp continuous_neg).mul continuous_const).mul (continuous_exp_smul Q)

private theorem hasDerivAt_conjIntegral (Q J : 𝔸) (t : ℝ) :
    HasDerivAt (conjIntegral Q J) (exp ((-t) • Q) * J * exp (t • Q)) t :=
  (continuous_conj Q J).integral_hasStrictDerivAt 0 t |>.hasDerivAt

-- Duhamel's formula for the difference of `e ^ (t (Q + ε J))` and `e ^ (t Q)`.
private theorem exp_sub_exp (Q J : 𝔸) (t ε : ℝ) :
    exp (t • (Q + ε • J)) - exp (t • Q) =
      ε • ∫ s in (0 : ℝ)..t, exp ((t - s) • Q) * J * exp (s • (Q + ε • J)) := by
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ => exp ((t - s) • Q) * exp (s • (Q + ε • J)))
      (ε • (exp ((t - s) • Q) * J * exp (s • (Q + ε • J)))) s := by
    have h₁ : HasDerivAt (fun s : ℝ => exp ((t - s) • Q)) (-(exp ((t - s) • Q) * Q)) s := by
      have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) Q (t - s)).scomp s
        ((hasDerivAt_id s).const_sub t)
      rw [neg_one_smul] at h
      exact h
    have h₂ := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Q + ε • J) s
    refine (h₁.mul h₂).congr_deriv ?_
    simp only [mul_add, add_mul, neg_mul, mul_assoc, smul_mul_assoc, mul_smul_comm]
    abel
  have hc : Continuous fun s : ℝ => ε • (exp ((t - s) • Q) * J * exp (s • (Q + ε • J))) :=
    ((((continuous_exp_smul Q).comp (continuous_const.sub continuous_id)).mul
      continuous_const).mul (continuous_exp_smul _)).const_smul ε
  have h := integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_smul] at h
  rw [h]
  simp

private theorem hasDerivAt_direction (Q J : 𝔸) (t : ℝ) :
    HasDerivAt (fun ε : ℝ => exp (t • (Q + ε • J))) (exp (t • Q) * conjIntegral Q J t) 0 := by
  let G : ℝ → 𝔸 := fun ε => ∫ s in (0 : ℝ)..t, exp ((t - s) • Q) * J * exp (s • (Q + ε • J))
  have hG : Continuous G := by
    refine continuous_parametric_intervalIntegral_of_continuous' (f := fun ε s =>
      exp ((t - s) • Q) * J * exp (s • (Q + ε • J))) ?_ 0 t
    exact ((continuous_exp'.comp (by fun_prop)).mul continuous_const).mul
      (continuous_exp'.comp (by fun_prop))
  have hG0 : G 0 = exp (t • Q) * conjIntegral Q J t := by
    have h := (ContinuousLinearMap.mul ℝ 𝔸 (exp (t • Q))).intervalIntegral_comp_comm
      ((continuous_conj Q J).intervalIntegrable (μ := volume) 0 t)
    refine Eq.trans ?_ h
    refine integral_congr fun s _ => ?_
    simp only [zero_smul, add_zero]
    rw [sub_eq_add_neg, exp_add_smul]
    simp only [ContinuousLinearMap.mul_apply', mul_assoc]
  rw [← hG0, hasDerivAt_iff_tendsto_slope]
  refine (hG.tendsto 0).mono_left nhdsWithin_le_nhds |>.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have h := exp_sub_exp Q J t ε
  rw [slope_def_module, sub_zero, zero_smul, add_zero, h, inv_smul_smul₀ hε]

-- The derivative of `A ↦ e ^ (t A)` at `Q` in the direction `J`.
private theorem fderiv_exp_smul (Q J : 𝔸) (t : ℝ) :
    fderiv ℝ (fun A : 𝔸 => exp (t • A)) Q J = exp (t • Q) * conjIntegral Q J t := by
  have hd : DifferentiableAt ℝ (fun A : 𝔸 => exp (t • A)) Q :=
    (exp_analytic (𝕂 := ℝ) (t • Q)).differentiableAt.comp Q (differentiableAt_id.const_smul t)
  have h₁ : HasDerivAt (fun ε : ℝ => Q + ε • J) J 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const J).const_add Q
  have h₂ : HasFDerivAt (fun A : 𝔸 => exp (t • A)) (fderiv ℝ (fun A : 𝔸 => exp (t • A)) Q)
      (Q + (0 : ℝ) • J) := by
    rw [zero_smul, add_zero]
    exact hd.hasFDerivAt
  have h₃ : HasDerivAt (fun ε : ℝ => exp (t • (Q + ε • J))) _ 0 :=
    HasFDerivAt.comp_hasDerivAt (l := fun A : 𝔸 => exp (t • A)) (0 : ℝ) h₂ h₁
  exact h₃.unique (hasDerivAt_direction Q J t)

-- `n!` times the coefficient of `s ^ n` in the power series of `e ^ (-s Q) * J * e ^ (s Q)`.
private noncomputable def coeff (Q J : 𝔸) (n : ℕ) : 𝔸 :=
  ∑ l ∈ Finset.range (n + 1), ((-1 : ℝ) ^ l * n.choose l) • (Q ^ l * J * Q ^ (n - l))

private theorem hasSum_conj (Q J : 𝔸) (s : ℝ) :
    (Summable fun n : ℕ => ‖(s ^ n / (Nat.factorial n : ℝ)) • coeff Q J n‖) ∧
    HasSum (fun n : ℕ => (s ^ n / (Nat.factorial n : ℝ)) • coeff Q J n)
      (exp ((-s) • Q) * J * exp (s • Q)) := by
  let a : ℕ → 𝔸 := fun l => (((Nat.factorial l : ℝ)⁻¹ : ℝ) • ((-s) • Q) ^ l) * J
  let b : ℕ → 𝔸 := fun l => ((Nat.factorial l : ℝ)⁻¹ : ℝ) • (s • Q) ^ l
  have ha : Summable fun l => ‖a l‖ := by
    refine ((norm_expSeries_summable' (𝕂 := ℝ) ((-s) • Q)).mul_right ‖J‖).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun l => norm_mul_le _ _
  have hb : Summable fun l => ‖b l‖ := norm_expSeries_summable' (𝕂 := ℝ) (s • Q)
  have h := hasSum_sum_range_mul_of_summable_norm ha hb
  have hta : ∑' l, a l = exp ((-s) • Q) * J :=
    ((exp_series_hasSum_exp' (𝕂 := ℝ) ((-s) • Q)).mul_right J).tsum_eq
  have htb : ∑' l, b l = exp (s • Q) := (exp_series_hasSum_exp' (𝕂 := ℝ) (s • Q)).tsum_eq
  rw [hta, htb] at h
  have hterm (n : ℕ) : (s ^ n / (Nat.factorial n : ℝ)) • coeff Q J n =
      ∑ k ∈ Finset.range (n + 1), a k * b (n - k) := by
    rw [coeff, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hk0 : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
    have hnk0 : (Nat.factorial (n - k) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hn0 : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
    simp only [a, b, smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    rw [Nat.cast_choose ℝ hkn, neg_pow s k, ← pow_sub_mul_pow s hkn]
    field_simp
  simp only [hterm]
  exact ⟨summable_norm_sum_mul_range_of_summable_norm ha hb, h⟩

-- The power series of `conjIntegral Q J t` in `t`.
private theorem hasSum_conjIntegral (Q J : 𝔸) (t : ℝ) :
    HasSum (fun n : ℕ => (t ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) • coeff Q J n)
      (conjIntegral Q J t) := by
  have h := hasSum_integral_of_dominated_convergence (μ := volume) (a := 0) (b := t)
    (F := fun (n : ℕ) (s : ℝ) => (s ^ n / (Nat.factorial n : ℝ)) • coeff Q J n)
    (fun n _ => ‖(t ^ n / (Nat.factorial n : ℝ)) • coeff Q J n‖)
    (fun n => (Continuous.aestronglyMeasurable (by fun_prop)))
    (fun n => .of_forall fun s hs => by
      rw [norm_smul, norm_smul, norm_div, norm_div, norm_pow, norm_pow]
      have hst : ‖s‖ ≤ ‖t‖ := by
        rcases le_total 0 t with ht | ht
        · rw [Set.uIoc_of_le ht] at hs
          rw [Real.norm_of_nonneg hs.1.le, Real.norm_of_nonneg ht]
          exact hs.2
        · rw [Set.uIoc_of_ge ht] at hs
          rw [Real.norm_of_nonpos hs.2, Real.norm_of_nonpos ht]
          linarith [hs.1]
      gcongr)
    (.of_forall fun _ _ => (hasSum_conj Q J t).1) intervalIntegrable_const
    (.of_forall fun s _ => (hasSum_conj Q J s).2)
  have hterm (n : ℕ) : ∫ s in (0 : ℝ)..t, (s ^ n / (Nat.factorial n : ℝ)) • coeff Q J n =
      (t ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) • coeff Q J n := by
    rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_div, integral_pow]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    simp
  simp only [hterm] at h
  exact h

private theorem conjIntegral_of_commute {Q J : 𝔸} (h : Commute Q J) (t : ℝ) :
    conjIntegral Q J t = t • J := by
  have h₁ (s : ℝ) : exp ((-s) • Q) * J * exp (s • Q) = J := by
    let : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
    have h₂ : Commute J (exp (s • Q)) := (h.symm.smul_right s).exp_right
    rw [mul_assoc, h₂.eq, ← mul_assoc, exp_neg_mul, one_mul]
  simp only [conjIntegral, h₁, intervalIntegral.integral_const, sub_zero]

-- The integral of `e ^ ((t - s) Q) * X * e ^ (s Q)` over `s` from `0` to `t`.
private noncomputable def duhamel (Q : 𝔸) (t : ℝ) (X : 𝔸) : 𝔸 :=
  ∫ s in (0 : ℝ)..t, exp ((t - s) • Q) * X * exp (s • Q)

private theorem continuous_duhamel (Q : 𝔸) (t : ℝ) (X : 𝔸) :
    Continuous fun s : ℝ => exp ((t - s) • Q) * X * exp (s • Q) :=
  (((continuous_exp_smul Q).comp (continuous_const.sub continuous_id)).mul continuous_const).mul
    (continuous_exp_smul Q)

private theorem duhamel_add (Q : 𝔸) (t : ℝ) (X Y : 𝔸) :
    duhamel Q t (X + Y) = duhamel Q t X + duhamel Q t Y := by
  rw [duhamel, duhamel, duhamel, ← intervalIntegral.integral_add
    ((continuous_duhamel Q t X).intervalIntegrable 0 t)
    ((continuous_duhamel Q t Y).intervalIntegrable 0 t)]
  simp only [mul_add, add_mul]

private theorem exp_mul_conjIntegral (Q J : 𝔸) (t : ℝ) :
    exp (t • Q) * conjIntegral Q J t = duhamel Q t J := by
  have h := (ContinuousLinearMap.mul ℝ 𝔸 (exp (t • Q))).intervalIntegral_comp_comm
    ((continuous_conj Q J).intervalIntegrable (μ := volume) 0 t)
  refine Eq.trans h.symm (integral_congr fun s _ => ?_)
  simp only [sub_eq_add_neg, exp_add_smul, ContinuousLinearMap.mul_apply', mul_assoc]

-- Formula for the error of `t • (e ^ (t Q) * J)` with the affine correction; hypotheses in the
-- statement. The proof splits `J` with `1 - R * Q` and `R * Q` on both sides.
private theorem affine_error {Q R : 𝔸} (J : 𝔸) (hR : R * Q * R = R) (hcomm : Commute Q R)
    (hleft : ∀ s : ℝ, exp (s • Q) * (1 - R * Q) = 1 - R * Q)
    (hright : ∀ s : ℝ, (1 - Q * R) * exp (s • Q) = 1 - Q * R) (t : ℝ) :
    R * J * (1 - Q * R) + (1 - R * Q) * J * R + t • ((1 - R * Q) * J * Q * R) + duhamel Q t J -
        t • (exp (t • Q) * J) =
      (1 - R * Q) * J * R ^ 2 * (Q * exp (t • Q)) + Q * exp (t • Q) * (R ^ 2 * J * (1 - Q * R)) +
        (∫ s in (0 : ℝ)..t, Q * exp ((t - s) • Q) * (R * J * R) * (Q * exp (s • Q))) -
          t • (Q * exp (t • Q) * (R * J)) := by
  set U := 1 - R * Q with hU
  set V := 1 - Q * R with hV
  have hS (s : ℝ) : Commute Q (exp (s • Q)) := commute_exp Q s
  have hRS (s : ℝ) : Commute R (exp (s • Q)) := by
    let : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
    exact (hcomm.symm.smul_right s).exp_right
  have hRQ : R * Q = Q * R := hcomm.eq.symm
  have hR2 : R ^ 2 * Q = R := by rw [sq, mul_assoc, hRQ, ← mul_assoc, hR]
  -- the four parts of `J`
  have h₁ : duhamel Q t (U * J * V) = t • (U * J * V) := by
    have h (s : ℝ) : exp ((t - s) • Q) * (U * J * V) * exp (s • Q) = U * J * V := by
      rw [← mul_assoc, ← mul_assoc, hleft, mul_assoc, hright]
    simp only [duhamel, h, intervalIntegral.integral_const, sub_zero]
  have h₂ : duhamel Q t (U * J * Q * R) = U * J * R * exp (t • Q) - U * J * R := by
    have hd (s : ℝ) : HasDerivAt (fun s : ℝ => U * J * R * exp (s • Q))
        (exp ((t - s) • Q) * (U * J * Q * R) * exp (s • Q)) s := by
      refine ((hasDerivAt_exp_smul_const' (𝕂 := ℝ) Q s).const_mul (U * J * R)).congr_deriv ?_
      have h := hleft (t - s)
      calc U * J * R * (Q * exp (s • Q)) = U * J * (R * Q) * exp (s • Q) := by simp only [mul_assoc]
        _ = exp ((t - s) • Q) * U * J * (Q * R) * exp (s • Q) := by rw [h, hRQ]
        _ = _ := by simp only [mul_assoc]
    have h := integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      ((continuous_duhamel Q t _).intervalIntegrable 0 t)
    rw [duhamel, h, zero_smul, exp_zero, mul_one]
  have h₃ : duhamel Q t (R * Q * J * V) = exp (t • Q) * (R * J * V) - R * J * V := by
    have hd (s : ℝ) : HasDerivAt (fun s : ℝ => -(exp ((t - s) • Q) * (R * J * V)))
        (exp ((t - s) • Q) * (R * Q * J * V) * exp (s • Q)) s := by
      have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) Q (t - s)).scomp s
        ((hasDerivAt_id s).const_sub t)
      rw [neg_one_smul] at h
      refine (h.mul_const (R * J * V)).neg.congr_deriv ?_
      calc -(-(exp ((t - s) • Q) * Q) * (R * J * V)) =
          exp ((t - s) • Q) * (Q * R) * J * V := by simp only [neg_mul, neg_neg, mul_assoc]
        _ = exp ((t - s) • Q) * (R * Q) * J * (V * exp (s • Q)) := by rw [hright, hRQ]
        _ = _ := by simp only [mul_assoc]
    have h := integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      ((continuous_duhamel Q t _).intervalIntegrable 0 t)
    rw [duhamel, h, sub_self, zero_smul, exp_zero, one_mul, sub_zero]
    abel
  have h₄ : duhamel Q t (R * Q * J * Q * R) =
      ∫ s in (0 : ℝ)..t, Q * exp ((t - s) • Q) * (R * J * R) * (Q * exp (s • Q)) := by
    refine integral_congr fun s _ => ?_
    calc exp ((t - s) • Q) * (R * Q * J * Q * R) * exp (s • Q) =
        exp ((t - s) • Q) * (R * Q) * J * (Q * R) * exp (s • Q) := by simp only [mul_assoc]
      _ = exp ((t - s) • Q) * Q * R * J * (R * Q) * exp (s • Q) := by
          rw [hRQ]
          simp only [mul_assoc]
      _ = _ := by
          rw [← (hS (t - s)).eq]
          simp only [mul_assoc]
  have hJ : J = U * J * V + U * J * Q * R + (R * Q * J * V + R * Q * J * Q * R) := by
    rw [hU, hV]
    noncomm_ring
  have hSJ : exp (t • Q) * J = U * J + Q * exp (t • Q) * (R * J) := by
    have h : exp (t • Q) * U = U := hleft t
    calc exp (t • Q) * J = exp (t • Q) * U * J + exp (t • Q) * (R * Q) * J := by
          rw [hU]
          noncomm_ring
      _ = U * J + exp (t • Q) * Q * (R * J) := by
          rw [h, hRQ]
          simp only [mul_assoc]
      _ = _ := by rw [← (hS t).eq]
  have hUJ : U * J = U * J * V + U * J * Q * R := by
    rw [hV]
    noncomm_ring
  have h₅ : U * J * R ^ 2 * (Q * exp (t • Q)) = U * J * R * exp (t • Q) := by
    rw [← mul_assoc, mul_assoc (U * J), hR2]
  have h₆ : Q * exp (t • Q) * (R ^ 2 * J * V) = exp (t • Q) * (R * J * V) := by
    calc Q * exp (t • Q) * (R ^ 2 * J * V) = exp (t • Q) * (Q * R ^ 2) * J * V := by
          rw [(hS t).eq]
          simp only [mul_assoc]
      _ = exp (t • Q) * (R ^ 2 * Q) * J * V := by rw [(hcomm.pow_right 2).eq]
      _ = _ := by
          rw [hR2]
          simp only [mul_assoc]
  conv_lhs => rw [show duhamel Q t J = duhamel Q t (U * J * V + U * J * Q * R +
    (R * Q * J * V + R * Q * J * Q * R)) from congrArg _ hJ]
  rw [duhamel_add, duhamel_add, duhamel_add, h₁, h₂, h₃, h₄, h₅, h₆, hSJ, smul_add]
  nth_rewrite 6 [hUJ]
  rw [smul_add]
  abel

end BanachAlgebra

namespace Matrix

variable {d : ℕ+}

/-- **Directional derivative of the matrix exponential.** For real square matrices $Q,J$ of
positive size and real $t$, the derivative at $\epsilon=0$ of $e^{t(Q+\epsilon J)}$ is the
Fréchet derivative of $A\mapsto e^{tA}$ at $Q$ applied to $J$. It is $e^{tQ}$ times the
oriented integral of $e^{-sQ}Je^{sQ}$ from $0$ to $t$. This integral is the sum over
$n\ge 0$ of

$$\frac{t^{n+1}}{(n+1)!}\sum_{l=0}^n(-1)^l\binom{n}{l} Q^l J Q^{n-l}.$$

For commuting $Q,J$ the derivative is exactly $t e^{tQ}J$. The source states the integral
formula for nonnegative time; the target includes negative time as well.

Source: [G. Didier et al., *On the surprising effectiveness of a simple matrix exponential
derivative approximation, …* (Eqs. (2)–(4), (14)–(15) and text after (15))][didier2024matrixexp]. -/
theorem exp_smul_directionalDerivative (Q J : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    let D := fderiv ℝ (fun A : Matrix (Fin d) (Fin d) ℝ => exp (t • A)) Q J
    let K := ∫ s in (0 : ℝ)..t, exp ((-s) • Q) * J * exp (s • Q)
    HasDerivAt (fun ε : ℝ => exp (t • (Q + ε • J))) D 0 ∧
      D = exp (t • Q) * K ∧
      HasSum (fun n : ℕ =>
        (t ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) •
          ∑ l ∈ Finset.range (n + 1),
            ((-1 : ℝ) ^ l * n.choose l) • (Q ^ l * J * Q ^ (n - l))) K ∧
      (Commute Q J → D = t • (exp (t • Q) * J)) := by
  intro D K
  have hD : D = exp (t • Q) * K := fderiv_exp_smul Q J t
  refine ⟨?_, hD, hasSum_conjIntegral Q J t, fun h => ?_⟩
  · rw [hD]
    exact hasDerivAt_direction Q J t
  · rw [hD, show K = t • J from conjIntegral_of_commute h t, mul_smul_comm]

/-- **Evolution of the first-order error.** For real square matrices $Q,J$ of positive size,
let $E(t)$ be the derivative of $A\mapsto e^{tA}$ at $Q$ in direction $J$, minus $t e^{tQ}J$.
Then $E(0)=0$ and, for every real $t$,

$$E'(t)=QE(t)+Je^{tQ}-e^{tQ}J,\qquad
E(t)=e^{tQ}\int_0^t(e^{-sQ}Je^{sQ}-J)\,ds.$$

The integral is oriented; the target also covers times before zero.

Source: [G. Didier et al., *On the surprising effectiveness of a simple matrix exponential
derivative approximation, …* (Eqs. (7), (12)–(18))][didier2024matrixexp]. -/
theorem exp_smul_firstOrder_error (Q J : Matrix (Fin d) (Fin d) ℝ) :
    let E := fun t : ℝ => fderiv ℝ (fun A : Matrix (Fin d) (Fin d) ℝ => exp (t • A)) Q J -
      t • (exp (t • Q) * J)
    E 0 = 0 ∧ ∀ t : ℝ,
      HasDerivAt E (Q * E t + J * exp (t • Q) - exp (t • Q) * J) t ∧
      E t = exp (t • Q) * (∫ s in (0 : ℝ)..t, exp ((-s) • Q) * J * exp (s • Q) - J) := by
  intro E
  have hE (t : ℝ) : E t = exp (t • Q) * (conjIntegral Q J t - t • J) := by
    simp only [E]
    rw [fderiv_exp_smul, mul_sub, mul_smul_comm]
  refine ⟨?_, fun t => ⟨?_, ?_⟩⟩
  · rw [hE]
    simp [conjIntegral]
  · have h₁ := hasDerivAt_exp_smul_const' (𝕂 := ℝ) Q t
    have h₂ := (hasDerivAt_conjIntegral Q J t).sub ((hasDerivAt_id t).smul_const J)
    have h := h₁.mul h₂
    rw [show E = fun t => exp (t • Q) * (conjIntegral Q J t - t • J) from funext hE]
    refine h.congr_deriv ?_
    have h₃ : exp (t • Q) * (exp ((-t) • Q) * J * exp (t • Q)) = J * exp (t • Q) := by
      rw [← mul_assoc, ← mul_assoc, exp_mul_neg, one_mul]
    change Q * exp (t • Q) * (conjIntegral Q J t - t • J) +
      exp (t • Q) * (exp ((-t) • Q) * J * exp (t • Q) - (1 : ℝ) • J) = _
    rw [one_smul, mul_sub (exp (t • Q)) _ J, h₃, mul_assoc]
    abel
  · rw [hE]
    congr 1
    rw [intervalIntegral.integral_sub ((continuous_conj Q J).intervalIntegrable 0 t)
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero]
    rfl

/-! ### Bounds in a submultiplicative matrix norm -/

section AlgebraNorm

variable (N : AlgebraNorm ℝ (Matrix (Fin d) (Fin d) ℝ))

private theorem continuous_algebraNorm : Continuous N := by
  have h : ConvexOn ℝ Set.univ N := N.toSeminorm.convexOn
  exact continuousOn_univ.1 (h.continuousOn isOpen_univ)

private theorem algebraNorm_sub_le (X Y : Matrix (Fin d) (Fin d) ℝ) : N (X - Y) ≤ N X + N Y :=
  map_sub_le_add N X Y

private theorem algebraNorm_smul (c : ℝ) (X : Matrix (Fin d) (Fin d) ℝ) :
    N (c • X) = |c| * N X := N.smul' c X

-- Bound for the norm of an integral; hypotheses in the statement.
private theorem algebraNorm_integral_le {f : ℝ → Matrix (Fin d) (Fin d) ℝ} (hf : Continuous f)
    {t c : ℝ} (ht : 0 ≤ t) (hc : ∀ s ∈ Set.Ioc 0 t, N (f s) ≤ c) :
    N (∫ s in (0 : ℝ)..t, f s) ≤ t * c := by
  rcases ht.eq_or_lt with rfl | ht0
  · simp [map_zero]
  have hset : Convex ℝ {X | N X ≤ c} := by
    intro X hX Y hY a b ha hb hab
    have hX' : N X ≤ c := hX
    have hY' : N Y ≤ c := hY
    change N (a • X + b • Y) ≤ c
    refine (map_add_le_add N _ _).trans ?_
    rw [algebraNorm_smul, algebraNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    calc a * N X + b * N Y ≤ a * c + b * c := by gcongr
      _ = c := by rw [← add_mul, hab, one_mul]
  have h := hset.set_average_mem (μ := MeasureTheory.volume) (t := Set.Ioc 0 t) (f := f)
    (isClosed_le (continuous_algebraNorm N) continuous_const) (by simp [ht0]) (by simp)
    ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2 (.of_forall hc))
    (hf.integrableOn_Ioc)
  rw [MeasureTheory.setAverage_eq, Real.volume_real_Ioc_of_le ht, sub_zero] at h
  have h₁ : N (t⁻¹ • ∫ s in Set.Ioc 0 t, f s) ≤ c := h
  rw [algebraNorm_smul, abs_of_pos (inv_pos.2 ht0), inv_mul_le_iff₀ ht0] at h₁
  rwa [intervalIntegral.integral_of_le ht]

end AlgebraNorm

/-- **Affine-corrected error bound.** Let $Q,J,R$ be real square matrices of positive size
with $RQR=R$ and $QR=RQ$. Set $U=I-RQ$, $V=I-QR$. Suppose $e^{sQ}U=U$ and $Ve^{sQ}=V$
for all real $s$. In any submultiplicative matrix norm with
$\|Qe^{sQ}\|\le C_0 e^{-\kappa s}$ for $s\ge 0$ and $C_0,\kappa>0$, the derivative
$D_J$ of $A\mapsto e^{tA}$ at $Q$ along $J$ satisfies, for $t\ge 0$,

$$\|RJV+UJR+tUJQR+D_J-t e^{tQ}J\|\le C(1+t)e^{-\kappa t},$$

where $C=C_0(\|UJR^2\|+\|R^2JV\|+\|RJ\|)+C_0^2\|RJR\|$.
The sign of $UJR$ is a correction to the source: (24) prints $-UJR$, not $+UJR$.

Source: [G. Didier et al., *On the surprising effectiveness of a simple matrix exponential
derivative approximation, …* (Eq. (18), Theorem 1, Eqs. (20)–(25))][didier2024matrixexp]. -/
theorem exp_smul_affine_error_le (Q J R : Matrix (Fin d) (Fin d) ℝ)
    (N : AlgebraNorm ℝ (Matrix (Fin d) (Fin d) ℝ)) (C₀ κ : ℝ) (hC₀ : 0 < C₀) (hκ : 0 < κ)
    (hR : R * Q * R = R) (hcomm : Commute Q R)
    (hleft : ∀ s : ℝ, exp (s • Q) * (1 - R * Q) = 1 - R * Q)
    (hright : ∀ s : ℝ, (1 - Q * R) * exp (s • Q) = 1 - Q * R)
    (hdecay : ∀ s : ℝ, 0 ≤ s → N (Q * exp (s • Q)) ≤ C₀ * Real.exp (-κ * s))
    (t : ℝ) (ht : 0 ≤ t) :
    let U := 1 - R * Q
    let V := 1 - Q * R
    let C := C₀ * (N (U * J * R ^ 2) + N (R ^ 2 * J * V) + N (R * J)) + C₀ ^ 2 * N (R * J * R)
    let D := fderiv ℝ (fun A : Matrix (Fin d) (Fin d) ℝ => exp (t • A)) Q J
    N (R * J * V + U * J * R + t • (U * J * Q * R) + D - t • (exp (t • Q) * J)) ≤
      C * (1 + t) * Real.exp (-κ * t) := by
  have _ := hκ
  intro U V C D
  have hDt : D = duhamel Q t J := (fderiv_exp_smul Q J t).trans (exp_mul_conjIntegral Q J t)
  have hN0 (X : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ N X := apply_nonneg N X
  have hmul (X Y : Matrix (Fin d) (Fin d) ℝ) : N (X * Y) ≤ N X * N Y := map_mul_le_mul N X Y
  have hadd (X Y : Matrix (Fin d) (Fin d) ℝ) : N (X + Y) ≤ N X + N Y := map_add_le_add N X Y
  set e := Real.exp (-κ * t) with he
  have he0 : 0 < e := Real.exp_pos _
  have hS := hdecay t ht
  rw [← he] at hS
  rw [hDt, affine_error J hR hcomm hleft hright t]
  have h₁ : N (U * J * R ^ 2 * (Q * exp (t • Q))) ≤ N (U * J * R ^ 2) * (C₀ * e) :=
    (hmul _ _).trans (mul_le_mul_of_nonneg_left hS (hN0 _))
  have h₂ : N (Q * exp (t • Q) * (R ^ 2 * J * V)) ≤ C₀ * e * N (R ^ 2 * J * V) :=
    (hmul _ _).trans (mul_le_mul_of_nonneg_right hS (hN0 _))
  have h₃ : N (t • (Q * exp (t • Q) * (R * J))) ≤ t * (C₀ * e * N (R * J)) := by
    rw [algebraNorm_smul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left
      ((hmul _ _).trans (mul_le_mul_of_nonneg_right hS (hN0 _))) ht
  have h₄ : N (∫ s in (0 : ℝ)..t, Q * exp ((t - s) • Q) * (R * J * R) * (Q * exp (s • Q))) ≤
      t * (C₀ ^ 2 * N (R * J * R) * e) := by
    refine algebraNorm_integral_le N ?_ ht fun s hs => ?_
    · exact ((continuous_const.mul ((continuous_exp_smul Q).comp
        (continuous_const.sub continuous_id))).mul continuous_const).mul
        (continuous_const.mul (continuous_exp_smul Q))
    · have h₅ := hdecay (t - s) (by linarith [hs.2])
      have h₆ := hdecay s hs.1.le
      have h₇ : Real.exp (-κ * (t - s)) * Real.exp (-κ * s) = e := by
        rw [← Real.exp_add, he]
        congr 1
        ring
      calc N (Q * exp ((t - s) • Q) * (R * J * R) * (Q * exp (s • Q))) ≤
          C₀ * Real.exp (-κ * (t - s)) * N (R * J * R) * (C₀ * Real.exp (-κ * s)) := by
            refine (hmul _ _).trans (mul_le_mul ((hmul _ _).trans
              (mul_le_mul_of_nonneg_right h₅ (hN0 _))) h₆ (hN0 _) ?_)
            have := hN0 (R * J * R)
            positivity
        _ = C₀ ^ 2 * N (R * J * R) * (Real.exp (-κ * (t - s)) * Real.exp (-κ * s)) := by ring
        _ = _ := by rw [h₇]
  refine (algebraNorm_sub_le N _ _).trans ?_
  refine (add_le_add ((hadd _ _).trans (add_le_add ((hadd _ _).trans (add_le_add h₁ h₂)) h₄))
    h₃).trans ?_
  have h₅ : 0 ≤ t * e * C₀ * (N (U * J * R ^ 2) + N (R ^ 2 * J * V)) := by
    have := hN0 (U * J * R ^ 2)
    have := hN0 (R ^ 2 * J * V)
    positivity
  have h₆ : 0 ≤ e * (C₀ * N (R * J) + C₀ ^ 2 * N (R * J * R)) := by
    have := hN0 (R * J)
    have := hN0 (R * J * R)
    positivity
  simp only [C]
  linarith

/-! ### Diagonalizable matrices -/

private theorem exp_mul_of_mul_eq_zero {Q X : Matrix (Fin d) (Fin d) ℝ} (h : Q * X = 0) (s : ℝ) :
    exp (s • Q) * X = X := by
  let : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  have h₁ : SemiconjBy X 0 (s • Q) := by
    rw [SemiconjBy, mul_zero, smul_mul_assoc, h, smul_zero]
  have h₂ := h₁.exp_right.eq
  rwa [NormedSpace.exp_zero, mul_one, eq_comm] at h₂

private theorem mul_exp_of_mul_eq_zero {Q X : Matrix (Fin d) (Fin d) ℝ} (h : X * Q = 0) (s : ℝ) :
    X * exp (s • Q) = X := by
  let : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  have h₁ : SemiconjBy X (s • Q) 0 := by
    rw [SemiconjBy, zero_mul, mul_smul_comm, h, smul_zero]
  have h₂ := h₁.exp_right.eq
  rwa [NormedSpace.exp_zero, one_mul] at h₂

-- The exponential of `s Q` on the columns of `P`, under the equation in the statement.
private theorem exp_map_mul {Q : Matrix (Fin d) (Fin d) ℝ} {P : Matrix (Fin d) (Fin d) ℂ}
    {z : Fin d → ℂ} (h : Q.map Complex.ofReal * P = P * diagonal z) (s : ℝ) :
    (exp (s • Q)).map Complex.ofReal * P = P * diagonal fun i => Complex.exp (s * z i) := by
  let : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  let : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  let f : Matrix (Fin d) (Fin d) ℝ →+* Matrix (Fin d) (Fin d) ℂ := Complex.ofRealHom.mapMatrix
  have hf : Continuous f := continuous_id.matrix_map Complex.continuous_ofReal
  have h₁ : (exp (s • Q)).map Complex.ofReal = exp (f (s • Q)) := NormedSpace.map_exp f hf _
  have h₂ : f (s • Q) = (s : ℂ) • Q.map Complex.ofReal := by
    ext i j
    simp [f]
  have h₃ : SemiconjBy P (diagonal fun i => (s : ℂ) * z i) (f (s • Q)) := by
    rw [SemiconjBy, h₂, smul_mul_assoc, h, ← mul_smul_comm, ← diagonal_smul]
    rfl
  have h₄ := h₃.exp_right.eq
  rw [h₁, ← h₄, exp_diagonal]
  congr 2
  ext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]

-- Exponential decay of `Q * e ^ (s Q)` in a submultiplicative norm; hypotheses in the statement.
private theorem exists_decay {Q : Matrix (Fin d) (Fin d) ℝ} (P : (Matrix (Fin d) (Fin d) ℂ)ˣ)
    {z : Fin d → ℂ} (h : Q.map Complex.ofReal * P.val = P.val * diagonal z)
    (hz : ∀ i, (z i).re < 0 ∨ z i = 0) (N : AlgebraNorm ℝ (Matrix (Fin d) (Fin d) ℝ)) :
    ∃ C₀ κ : ℝ, 0 < C₀ ∧ 0 < κ ∧
      ∀ s : ℝ, 0 ≤ s → N (Q * exp (s • Q)) ≤ C₀ * Real.exp (-κ * s) := by
  -- a rate for the eigenvalues different from `0`
  obtain ⟨κ, hκ, hκz⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ i, z i ≠ 0 → (z i).re ≤ -κ := by
    let r : Fin d → ℝ := fun i => if z i = 0 then 1 else -(z i).re
    have hr (i : Fin d) : 0 < r i := by
      by_cases hi : z i = 0
      · simp [r, hi]
      · simpa [r, hi] using (hz i).resolve_right hi
    obtain ⟨i₀, hi₀⟩ := Finite.exists_min r
    refine ⟨r i₀, hr i₀, fun i hi => ?_⟩
    have h := hi₀ i
    simp only [r, hi, ite_false] at h ⊢
    linarith
  -- a bound for the entries
  let B : Fin d → Fin d → ℝ := fun i j => ∑ k, ‖P.val i k‖ * ‖z k‖ * ‖P⁻¹.val k j‖
  have hB (i j : Fin d) : 0 ≤ B i j := by positivity
  have hentry (s : ℝ) (hs : 0 ≤ s) (i j : Fin d) :
      |(Q * exp (s • Q)) i j| ≤ B i j * Real.exp (-κ * s) := by
    have h₁ : (Q * exp (s • Q)).map Complex.ofReal =
        P.val * diagonal (fun k => z k * Complex.exp (s * z k)) * P⁻¹.val := by
      have h₂ : (Q * exp (s • Q)).map Complex.ofReal =
          Q.map Complex.ofReal * (exp (s • Q)).map Complex.ofReal :=
        map_mul (Complex.ofRealHom.mapMatrix (m := Fin d)) _ _
      calc (Q * exp (s • Q)).map Complex.ofReal =
          Q.map Complex.ofReal * ((exp (s • Q)).map Complex.ofReal * P.val) * P⁻¹.val := by
            rw [h₂, ← mul_assoc, P.mul_inv_cancel_right]
        _ = _ := by rw [exp_map_mul h, ← mul_assoc, h, mul_assoc P.val, diagonal_mul_diagonal]
    have h₂ : (((Q * exp (s • Q)) i j : ℝ) : ℂ) =
        ∑ k, P.val i k * (z k * Complex.exp (s * z k)) * P⁻¹.val k j := by
      have h₃ : (((Q * exp (s • Q)) i j : ℝ) : ℂ) =
          (P.val * diagonal (fun k => z k * Complex.exp (s * z k)) * P⁻¹.val) i j :=
        congrFun (congrFun h₁ i) j
      rw [h₃, Matrix.mul_apply]
      simp only [mul_diagonal]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, h₂, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun k _ => ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp]
    by_cases hk : z k = 0
    · simp [hk]
    · have h₃ : Real.exp ((s : ℂ) * z k).re ≤ Real.exp (-κ * s) := by
        refine Real.exp_le_exp.2 ?_
        rw [Complex.re_ofReal_mul]
        nlinarith [hκz k hk]
      calc ‖P.val i k‖ * (‖z k‖ * Real.exp ((s : ℂ) * z k).re) * ‖P⁻¹.val k j‖ ≤
          ‖P.val i k‖ * (‖z k‖ * Real.exp (-κ * s)) * ‖P⁻¹.val k j‖ := by gcongr
        _ = _ := by ring
  refine ⟨(∑ i, ∑ j, B i j * N (single i j 1)) + 1, κ, ?_, hκ, fun s hs => ?_⟩
  · have h₁ : 0 ≤ ∑ i, ∑ j, B i j * N (single i j 1) := Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => mul_nonneg (hB i j) (apply_nonneg N _)
    linarith
  · set X := Q * exp (s • Q) with hX
    have h₁ : N X ≤ ∑ i, ∑ j, |X i j| * N (single i j 1) := by
      conv_lhs => rw [matrix_eq_sum_single X]
      refine (Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) _ _).trans
        (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) _ _).trans
        (Finset.sum_le_sum fun j _ => ?_)
      rw [← algebraNorm_smul, smul_single, smul_eq_mul, mul_one]
    have h₂ : ∑ i, ∑ j, |X i j| * N (single i j 1) ≤
        (∑ i, ∑ j, B i j * N (single i j 1)) * Real.exp (-κ * s) := by
      simp only [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (hentry s hs i j) (apply_nonneg N _)
    have h₃ := Real.exp_pos (-κ * s)
    linarith

-- `W * diagonal v * Wᵀ` for an orthogonal matrix `W`.
private noncomputable def conjDiagonal (W : unitary (Matrix (Fin d) (Fin d) ℝ)) (v : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  W * diagonal v * star (W : Matrix (Fin d) (Fin d) ℝ)

private theorem conjDiagonal_mul (W : unitary (Matrix (Fin d) (Fin d) ℝ)) (v w : Fin d → ℝ) :
    conjDiagonal W v * conjDiagonal W w = conjDiagonal W fun i => v i * w i := by
  have h : star (W : Matrix (Fin d) (Fin d) ℝ) * W = 1 := Unitary.coe_star_mul_self W
  rw [conjDiagonal, conjDiagonal, conjDiagonal, ← diagonal_mul_diagonal]
  simp only [mul_assoc]
  rw [← mul_assoc (star (W : Matrix (Fin d) (Fin d) ℝ)) W, h, one_mul]

private theorem conjDiagonal_one (W : unitary (Matrix (Fin d) (Fin d) ℝ)) :
    conjDiagonal W (fun _ => 1) = 1 := by
  have h : (W : Matrix (Fin d) (Fin d) ℝ) * star (W : Matrix (Fin d) (Fin d) ℝ) = 1 :=
    Unitary.coe_mul_star_self W
  rw [conjDiagonal, diagonal_one, mul_one, h]

private theorem conjDiagonal_sub (W : unitary (Matrix (Fin d) (Fin d) ℝ)) (v w : Fin d → ℝ) :
    conjDiagonal W v - conjDiagonal W w = conjDiagonal W fun i => v i - w i := by
  rw [conjDiagonal, conjDiagonal, conjDiagonal, ← diagonal_sub, mul_sub, sub_mul]

private theorem conjDiagonal_transpose (W : unitary (Matrix (Fin d) (Fin d) ℝ)) (v : Fin d → ℝ) :
    (conjDiagonal W v)ᵀ = conjDiagonal W v := by
  rw [conjDiagonal, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  simp only [transpose_mul, transpose_transpose, diagonal_transpose, mul_assoc]

private theorem norm_conjDiagonal_le (W : unitary (Matrix (Fin d) (Fin d) ℝ)) {v : Fin d → ℝ}
    {a : ℝ} (ha : 0 ≤ a) (h : ∀ i, |v i| ≤ a) : ‖conjDiagonal W v‖ ≤ a := by
  rw [conjDiagonal, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg ha).2 h

private theorem exp_smul_conjDiagonal (W : unitary (Matrix (Fin d) (Fin d) ℝ)) (v : Fin d → ℝ)
    (s : ℝ) : exp (s • conjDiagonal W v) = conjDiagonal W fun i => Real.exp (s * v i) := by
  let : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hW : star (W : Matrix (Fin d) (Fin d) ℝ) * W = 1 := Unitary.coe_star_mul_self W
  have h₁ : SemiconjBy (W : Matrix (Fin d) (Fin d) ℝ) (diagonal fun i => s * v i)
      (s • conjDiagonal W v) := by
    rw [SemiconjBy, conjDiagonal, smul_mul_assoc, mul_assoc, hW, mul_one, ← mul_smul_comm,
      ← diagonal_smul]
    rfl
  have h₂ := h₁.exp_right.eq
  have h₃ : exp (diagonal fun i => s * v i) = diagonal fun i => Real.exp (s * v i) := by
    rw [exp_diagonal]
    congr 1
    ext i
    rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ]
  have h₄ : (W : Matrix (Fin d) (Fin d) ℝ) * star (W : Matrix (Fin d) (Fin d) ℝ) = 1 :=
    Unitary.coe_mul_star_self W
  calc exp (s • conjDiagonal W v) = exp (s • conjDiagonal W v) * W * star W.val := by
        rw [mul_assoc, h₄, mul_one]
    _ = _ := by rw [← h₂, h₃, conjDiagonal]

private theorem exists_eq_conjDiagonal {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm) :
    ∃ (W : unitary (Matrix (Fin d) (Fin d) ℝ)) (v : Fin d → ℝ), Q = conjDiagonal W v ∧
      ∀ i, v i ∈ spectrum ℝ Q := by
  have hA : Q.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hQ
  refine ⟨hA.eigenvectorUnitary, hA.eigenvalues, ?_, hA.eigenvalues_mem_spectrum_real⟩
  conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rfl

private theorem inv_mul_mul_inv {𝕜 : Type*} [Field 𝕜] (a : 𝕜) : a⁻¹ * a * a⁻¹ = a⁻¹ := by
  simpa only [inv_inv] using mul_inv_mul_cancel a⁻¹

private theorem moorePenrose_conjDiagonal (W : unitary (Matrix (Fin d) (Fin d) ℝ))
    (v : Fin d → ℝ) : (conjDiagonal W v).moorePenrose = conjDiagonal W fun i => (v i)⁻¹ := by
  refine (IsMoorePenroseInverse.eq_moorePenrose ⟨?_, ?_, ?_, ?_⟩).symm
  · simp only [conjDiagonal_mul, mul_inv_mul_cancel]
  · simp only [conjDiagonal_mul, inv_mul_mul_inv]
  · rw [conjDiagonal_mul, conjDiagonal_transpose]
  · rw [conjDiagonal_mul, conjDiagonal_transpose]

-- Uniqueness of the group inverse under the three displayed equations.
private theorem groupInverse_unique {Q X Y : Matrix (Fin d) (Fin d) ℂ} (hX : X * Q * X = X)
    (hX' : Q * X * Q = Q) (hXc : Commute Q X) (hY : Y * Q * Y = Y) (hY' : Q * Y * Q = Q)
    (hYc : Commute Q Y) : X = Y := by
  have h : X * Q = Y * Q := by
    calc X * Q = X * (Q * Y * Q) := by rw [hY']
      _ = X * Q * (Y * Q) := by simp only [mul_assoc]
      _ = Q * X * (Q * Y) := by rw [hXc.eq, hYc.eq]
      _ = Q * X * Q * Y := by simp only [mul_assoc]
      _ = Y * Q := by rw [hX', hYc.eq]
  calc X = X * Q * X := hX.symm
    _ = Y * (Q * X) := by rw [h, mul_assoc]
    _ = Y * (Q * Y) := by rw [hXc.eq, h, hYc.eq]
    _ = Y := by rw [← mul_assoc, hY]

/-- **Two classes satisfying the decay hypotheses.** A real square matrix $Q$ of positive
size diagonalizable over $\mathbb C$ with each eigenvalue zero or of negative real part
admits a real $R$ with $RQR=R$, $QR=RQ$, $e^{sQ}(I-RQ)=I-RQ$ and
$(I-QR)e^{sQ}=I-QR$ for all real $s$, and in every submultiplicative matrix norm there
are $C_0,\kappa>0$ with $\|Qe^{sQ}\|\le C_0e^{-\kappa s}$ for all $s\ge 0$.
For symmetric $Q$ with nonpositive eigenvalues its Moore–Penrose inverse works as $R$.

Source: [G. Didier et al., *On the surprising effectiveness of a simple matrix exponential
derivative approximation, …* (Remark 1(ii)–(iii), Eqs. (30)–(33))][didier2024matrixexp]. -/
theorem exp_smul_decay_conditions (Q : Matrix (Fin d) (Fin d) ℝ) :
    let admissible := fun R : Matrix (Fin d) (Fin d) ℝ =>
      R * Q * R = R ∧ Commute Q R ∧
      (∀ s : ℝ, exp (s • Q) * (1 - R * Q) = 1 - R * Q) ∧
      (∀ s : ℝ, (1 - Q * R) * exp (s • Q) = 1 - Q * R) ∧
      ∀ N : AlgebraNorm ℝ (Matrix (Fin d) (Fin d) ℝ), ∃ C₀ κ : ℝ, 0 < C₀ ∧ 0 < κ ∧
        ∀ s : ℝ, 0 ≤ s → N (Q * exp (s • Q)) ≤ C₀ * Real.exp (-κ * s)
    (∀ (P : (Matrix (Fin d) (Fin d) ℂ)ˣ) (z : Fin d → ℂ),
      Q.map Complex.ofReal * P.val = P.val * diagonal z →
      (∀ i, (z i).re < 0 ∨ z i = 0) → ∃ R, admissible R) ∧
    (Q.IsSymm → (∀ x ∈ spectrum ℝ Q, x ≤ 0) → admissible Q.moorePenrose) := by
  intro admissible
  have hadm {R : Matrix (Fin d) (Fin d) ℝ} (h₁ : R * Q * R = R) (h₂ : Q * R * Q = Q)
      (hc : Commute Q R) (P : (Matrix (Fin d) (Fin d) ℂ)ˣ) (z : Fin d → ℂ)
      (h : Q.map Complex.ofReal * P.val = P.val * diagonal z)
      (hz : ∀ i, (z i).re < 0 ∨ z i = 0) : admissible R := by
    refine ⟨h₁, hc, fun s => exp_mul_of_mul_eq_zero ?_ s, fun s => mul_exp_of_mul_eq_zero ?_ s,
      fun N => exists_decay P h hz N⟩
    · rw [mul_sub, mul_one, ← mul_assoc, h₂, sub_self]
    · rw [sub_mul, one_mul, h₂, sub_self]
  refine ⟨fun P z h hz => ?_, fun hQ hneg => ?_⟩
  · -- the inverse on the range over the complex numbers is real by uniqueness
    let Qc := Q.map Complex.ofReal
    let X : Matrix (Fin d) (Fin d) ℂ := P.val * diagonal (fun i => (z i)⁻¹) * P⁻¹.val
    have hQc : Qc = P.val * diagonal z * P⁻¹.val := by
      rw [← h, P.mul_inv_cancel_right]
    have hmul (v w : Fin d → ℂ) : P.val * diagonal v * P⁻¹.val * (P.val * diagonal w * P⁻¹.val) =
        P.val * diagonal (fun i => v i * w i) * P⁻¹.val := by
      rw [← diagonal_mul_diagonal]
      simp only [mul_assoc, P.inv_mul_cancel_left]
    have hX₁ : X * Qc * X = X := by simp only [hQc, X, hmul, inv_mul_mul_inv]
    have hX₂ : Qc * X * Qc = Qc := by simp only [hQc, X, hmul, mul_inv_mul_cancel]
    have hX₃ : Commute Qc X := by
      rw [Commute, SemiconjBy]
      simp only [hQc, X, hmul, mul_comm]
    let σ : Matrix (Fin d) (Fin d) ℂ →+* Matrix (Fin d) (Fin d) ℂ := (starRingEnd ℂ).mapMatrix
    have hσ : σ Qc = Qc := by
      ext i j
      exact Complex.conj_ofReal _
    have hσX : σ X = X := by
      refine groupInverse_unique (Q := Qc) ?_ ?_ ?_ hX₁ hX₂ hX₃
      · conv_lhs => rw [← hσ, ← map_mul, ← map_mul, hX₁]
      · conv_lhs => rw [← hσ, ← map_mul, ← map_mul, hX₂]
        exact hσ
      · have h₁ := hX₃.map σ
        rwa [hσ] at h₁
    let R : Matrix (Fin d) (Fin d) ℝ := X.map Complex.re
    let f : Matrix (Fin d) (Fin d) ℝ →+* Matrix (Fin d) (Fin d) ℂ := Complex.ofRealHom.mapMatrix
    have hf : Function.Injective f := map_injective Complex.ofReal_injective
    have hfQ : f Q = Qc := rfl
    have hfR : f R = X := by
      ext i j
      exact Complex.conj_eq_iff_re.1 (congrFun (congrFun hσX i) j)
    refine ⟨R, hadm (hf ?_) (hf ?_) (hf ?_) P z h hz⟩
    · simpa only [map_mul, hfQ, hfR] using hX₁
    · simpa only [map_mul, hfQ, hfR] using hX₂
    · simpa only [map_mul, hfQ, hfR] using hX₃.eq
  · obtain ⟨W, v, hW, hv⟩ := exists_eq_conjDiagonal hQ
    have hM := isMoorePenroseInverse_moorePenrose Q
    have hWW : star (W : Matrix (Fin d) (Fin d) ℝ) * W = 1 := Unitary.coe_star_mul_self W
    have hWW' : (W : Matrix (Fin d) (Fin d) ℝ) * star (W : Matrix (Fin d) (Fin d) ℝ) = 1 :=
      Unitary.coe_mul_star_self W
    let U : (Matrix (Fin d) (Fin d) ℝ)ˣ := ⟨W, star (W : Matrix (Fin d) (Fin d) ℝ), hWW', hWW⟩
    let f : Matrix (Fin d) (Fin d) ℝ →+* Matrix (Fin d) (Fin d) ℂ := Complex.ofRealHom.mapMatrix
    refine hadm hM.2.1 hM.1 ?_ (Units.map (f : Matrix (Fin d) (Fin d) ℝ →*
      Matrix (Fin d) (Fin d) ℂ) U) (fun i => (v i : ℂ)) ?_ fun i => ?_
    · rw [hW, moorePenrose_conjDiagonal, Commute, SemiconjBy]
      simp only [conjDiagonal_mul, mul_comm]
    · have h₁ : Q * W = W * diagonal v := by
        conv_lhs => rw [hW, conjDiagonal, mul_assoc, hWW, mul_one]
      have h₂ := congrArg f h₁
      rw [map_mul, map_mul] at h₂
      refine h₂.trans ?_
      congr 1
      ext i j
      simp only [f, RingHom.mapMatrix_apply, map_apply, diagonal_apply]
      split_ifs <;> simp
    · rcases (hneg _ (hv i)).lt_or_eq with h₁ | h₁
      · exact .inl (by simpa using h₁)
      · exact .inr (by simp [h₁])

/-- **Dimension-dependent operator-norm bound.** Let $Q$ be real symmetric of positive
size $d$ with largest eigenvalue zero. Suppose $0<\mu_1\le\mu_2$ and each nonzero
eigenvalue has modulus in $[\mu_1 d,\mu_2 d]$. Write $R$ for the Moore–Penrose inverse
and $D_J$ for the derivative of $A\mapsto e^{tA}$ at $Q$ along a real matrix $J$.
For $t\ge 0$ the Euclidean operator norm satisfies

$$\|t(I-RQ)JQR+D_J-t e^{tQ}J\|_{op}\le
\left(\frac{\mu_2}{\mu_1^2}(2/d+\mu_1+\mu_2)(1+t)e^{-t\mu_1d}
+\frac{2}{\mu_1d}\right)\|J\|_{op}.$$

The source assumes a gap below a simple zero in (37). It does not state (39) for the
arbitrary multiplicity of zero allowed here.

Source: [G. Didier et al., *On the surprising effectiveness of a simple matrix exponential
derivative approximation, …* (Theorem 2, Eqs. (37), (39))][didier2024matrixexp]. -/
theorem exp_smul_operator_error_le_of_isSymm (Q J : Matrix (Fin d) (Fin d) ℝ)
    (hQ : Q.IsSymm) (hzero : 0 ∈ spectrum ℝ Q) (hnonpos : ∀ x ∈ spectrum ℝ Q, x ≤ 0)
    (μ₁ μ₂ : ℝ) (hμ₁ : 0 < μ₁) (hμ₂ : μ₁ ≤ μ₂)
    (hgap : ∀ x ∈ spectrum ℝ Q, x ≠ 0 → μ₁ * (d : ℕ) ≤ |x| ∧ |x| ≤ μ₂ * (d : ℕ))
    (t : ℝ) (ht : 0 ≤ t) :
    let n : ℝ := (d : ℕ)
    let R := Q.moorePenrose
    let D := fderiv ℝ (fun A : Matrix (Fin d) (Fin d) ℝ => exp (t • A)) Q J
    ‖t • ((1 - R * Q) * J * Q * R) + D - t • (exp (t • Q) * J)‖ ≤
      (μ₂ / μ₁ ^ 2 * (2 / n + μ₁ + μ₂) * (1 + t) * Real.exp (-t * μ₁ * n) +
        2 / (μ₁ * n)) * ‖J‖ := by
  intro n R D
  have hn : 0 < n := Nat.cast_pos.2 d.pos
  have hμ₂0 : 0 < μ₂ := hμ₁.trans_le hμ₂
  have hm : 0 < μ₁ * n := mul_pos hμ₁ hn
  have _ := hzero
  obtain ⟨W, v, hW, hv⟩ := exists_eq_conjDiagonal hQ
  have hR : R = conjDiagonal W fun i => (v i)⁻¹ := by
    simp only [R]
    rw [hW, moorePenrose_conjDiagonal]
  have hRQ : R * Q = conjDiagonal W fun i => (v i)⁻¹ * v i := by
    rw [hR]
    conv_lhs => rw [hW]
    rw [conjDiagonal_mul]
  have hc : Commute Q R := by
    rw [Commute, SemiconjBy, hRQ, hR]
    conv_lhs => rw [hW]
    simp only [conjDiagonal_mul, mul_comm]
  have hM : IsMoorePenroseInverse Q R := isMoorePenroseInverse_moorePenrose Q
  -- the norms of the matrices that occur
  have hRn : ‖R‖ ≤ (μ₁ * n)⁻¹ := by
    rw [hR]
    refine norm_conjDiagonal_le W (inv_nonneg.2 hm.le) fun i => ?_
    by_cases hi : v i = 0
    · rw [hi, _root_.inv_zero, abs_zero]
      exact inv_nonneg.2 hm.le
    · rw [abs_inv]
      exact inv_anti₀ hm (hgap _ (hv i) hi).1
  have hUn : ‖1 - R * Q‖ ≤ 1 := by
    rw [hRQ, ← conjDiagonal_one W, conjDiagonal_sub]
    refine norm_conjDiagonal_le W zero_le_one fun i => ?_
    by_cases hi : v i = 0 <;> simp [hi]
  have hdecay (s : ℝ) (hs : 0 ≤ s) :
      ‖Q * exp (s • Q)‖ ≤ μ₂ * n * Real.exp (-(μ₁ * n) * s) := by
    rw [hW, exp_smul_conjDiagonal, conjDiagonal_mul]
    refine norm_conjDiagonal_le W (by positivity) fun i => ?_
    by_cases hi : v i = 0
    · rw [hi, zero_mul, abs_zero]
      positivity
    · have h := hgap _ (hv i) hi
      rw [abs_mul, Real.abs_exp]
      refine mul_le_mul h.2 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
      have h₁ : v i ≤ -(μ₁ * n) := by
        have h₂ := h.1
        rw [abs_of_nonpos (hnonpos _ (hv i))] at h₂
        linarith
      nlinarith
  let N : AlgebraNorm ℝ (Matrix (Fin d) (Fin d) ℝ) :=
    { toFun := fun X => ‖X‖
      map_zero' := norm_zero
      add_le' := norm_add_le
      neg' := norm_neg
      mul_le' := norm_mul_le
      eq_zero_of_map_eq_zero' := fun _ => norm_eq_zero.1
      smul' := norm_smul }
  have hmain := exp_smul_affine_error_le Q J R N (μ₂ * n) (μ₁ * n) (by positivity) hm hM.2.1 hc
    (exp_mul_of_mul_eq_zero (by rw [mul_sub, mul_one, ← mul_assoc, hM.1, sub_self]))
    (mul_exp_of_mul_eq_zero (by rw [sub_mul, one_mul, hM.1, sub_self])) hdecay t ht
  rw [← hc.eq.symm] at hmain
  change ‖R * J * (1 - R * Q) + (1 - R * Q) * J * R + t • ((1 - R * Q) * J * Q * R) + D -
    t • (exp (t • Q) * J)‖ ≤ (μ₂ * n * (‖(1 - R * Q) * J * R ^ 2‖ + ‖R ^ 2 * J * (1 - R * Q)‖ +
      ‖R * J‖) + (μ₂ * n) ^ 2 * ‖R * J * R‖) * (1 + t) * Real.exp (-(μ₁ * n) * t) at hmain
  set U := 1 - R * Q with hU
  set ρ := (μ₁ * n)⁻¹ with hρ
  have hρ0 : 0 ≤ ρ := inv_nonneg.2 hm.le
  have hJ := norm_nonneg J
  have h₁ : ‖R * J‖ ≤ ρ * ‖J‖ := (norm_mul_le _ _).trans (by gcongr)
  have h₂ : ‖J * R‖ ≤ ‖J‖ * ρ := (norm_mul_le _ _).trans (by gcongr)
  have h₃ : ‖R * J * R‖ ≤ ρ ^ 2 * ‖J‖ := by
    calc ‖R * J * R‖ ≤ ‖R * J‖ * ‖R‖ := norm_mul_le _ _
      _ ≤ ρ * ‖J‖ * ρ := by gcongr
      _ = _ := by ring
  have hU0 := norm_nonneg U
  have h₄ : ‖U * J * R ^ 2‖ ≤ ρ ^ 2 * ‖J‖ := by
    calc ‖U * J * R ^ 2‖ = ‖U * (J * R * R)‖ := by simp only [sq, mul_assoc]
      _ ≤ ‖U‖ * (‖J * R‖ * ‖R‖) := (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ 1 * (‖J‖ * ρ * ρ) := by gcongr
      _ = _ := by ring
  have h₅ : ‖R ^ 2 * J * U‖ ≤ ρ ^ 2 * ‖J‖ := by
    calc ‖R ^ 2 * J * U‖ = ‖R * (R * J) * U‖ := by simp only [sq, mul_assoc]
      _ ≤ ‖R‖ * ‖R * J‖ * ‖U‖ := (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ ρ * (ρ * ‖J‖) * 1 := by gcongr
      _ = _ := by ring
  have h₆ : ‖R * J * U + U * J * R‖ ≤ 2 * ρ * ‖J‖ := by
    have h₇ : ‖R * J * U‖ ≤ ρ * ‖J‖ * 1 := (norm_mul_le _ _).trans (by gcongr)
    have h₈ : ‖U * J * R‖ ≤ 1 * (‖J‖ * ρ) := by
      rw [mul_assoc]
      exact (norm_mul_le _ _).trans (by gcongr)
    refine (norm_add_le _ _).trans ?_
    linarith
  have h₇ : μ₂ * n * (‖U * J * R ^ 2‖ + ‖R ^ 2 * J * U‖ + ‖R * J‖) +
      (μ₂ * n) ^ 2 * ‖R * J * R‖ ≤ μ₂ / μ₁ ^ 2 * (2 / n + μ₁ + μ₂) * ‖J‖ := by
    calc _ ≤ μ₂ * n * (ρ ^ 2 * ‖J‖ + ρ ^ 2 * ‖J‖ + ρ * ‖J‖) + (μ₂ * n) ^ 2 * (ρ ^ 2 * ‖J‖) := by
          gcongr
      _ = _ := by
          rw [hρ]
          field_simp
          ring
  have h₈ : t • (U * J * Q * R) + D - t • (exp (t • Q) * J) =
      (R * J * U + U * J * R + t • (U * J * Q * R) + D - t • (exp (t • Q) * J)) -
        (R * J * U + U * J * R) := by abel
  rw [h₈]
  refine (norm_sub_le _ _).trans ((add_le_add hmain h₆).trans ?_)
  have h₉ : Real.exp (-(μ₁ * n) * t) = Real.exp (-t * μ₁ * n) := by
    congr 1
    ring
  have h₁₀ : 2 * ρ = 2 / (μ₁ * n) := by rw [hρ, div_eq_mul_inv]
  rw [h₉, h₁₀, add_mul _ (2 / (μ₁ * n)) ‖J‖]
  refine add_le_add ?_ le_rfl
  calc _ ≤ μ₂ / μ₁ ^ 2 * (2 / n + μ₁ + μ₂) * ‖J‖ * (1 + t) * Real.exp (-t * μ₁ * n) := by gcongr
    _ = _ := by ring

end Matrix
