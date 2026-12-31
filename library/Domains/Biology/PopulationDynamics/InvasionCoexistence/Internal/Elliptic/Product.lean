/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Elliptic.Box
public import MathlibExt.Probability.Diffusion.KolmogorovEquations

/-!
# Localized Gaussian tests

The mixed terms of the product rule give a bounded change of drift on the
support of the cutoff. Expressing them as a difference of two residuals avoids
any additional estimates on derivatives of the Gaussian.
-/

@[expose] public noncomputable section

namespace PopulationDynamics.Invasion.EcologicalCoefficients.Internal.Elliptic

open MeasureTheory ProbabilityTheory Filter Set Topology Metric Real
open scoped NNReal ENNReal Matrix.Norms.Operator
open MathlibExt.Probability.Diffusion MathlibExt.Probability.Diffusion.Frozen
open MathlibExt.Probability.FokkerPlanck

variable {n : ℕ} {d : EcologicalCoefficients n 1}

local notation "V" => Fin n → ℝ
local notation "X" => State n 1
local notation "M" => Matrix (Fin n) (Fin n) ℝ

variable {χ k : (Fin n → ℝ) → ℝ}

private theorem second_mul (hc : ContDiff ℝ 2 χ) (hk : ContDiff ℝ 2 k) (x : V) (i j : Fin n) :
    pderiv j (pderiv i (fun w => χ w * k w)) x =
      pderiv j (pderiv i χ) x * k x + pderiv i χ x * pderiv j k x +
      (pderiv j χ x * pderiv i k x + χ x * pderiv j (pderiv i k) x) := by
  have hχ := hc.differentiable (by decide)
  have hd := hk.differentiable (by decide)
  have hχ' : Differentiable ℝ (pderiv i χ) :=
    (contDiff_pderiv (k := 1) hc i).differentiable_one
  have hd' : Differentiable ℝ (pderiv i k) :=
    (contDiff_pderiv (k := 1) hk i).differentiable_one
  have e : pderiv i (fun w => χ w * k w) = fun w => pderiv i χ w * k w + χ w * pderiv i k w :=
    funext fun w => pderiv_mul (hχ w) (hd w) i
  rw [e, pderiv_add (f := fun w => pderiv i χ w * k w) (g := fun w => χ w * pderiv i k w)
    ((hχ' x).mul (hd x)) ((hχ x).mul (hd' x)), pderiv_mul (hχ' x) (hd x),
    pderiv_mul (hχ x) (hd' x)]

def tilted (d : EcologicalCoefficients n 1) (χ : (V) → ℝ) (z : X) : V := fun i =>
  χ (vec z) * ((z.1 i : ℝ) * d.f i z) + (1 / 2 : ℝ) * ∑ j,
    (cov d z i j + cov d z j i) * pderiv j χ (vec z)

theorem continuous_tilted (hd : Regular d) (hc : ContDiff ℝ 2 χ) : Continuous (tilted d χ) := by
  have hf := hd.continuous_drift
  have hχ (i : Fin n) : Continuous (pderiv i χ) := (contDiff_pderiv (k := 1) hc i).continuous
  have ha := continuous_cov hd
  have hv := continuous_vec (n := n)
  have h := hc.continuous
  unfold tilted
  fun_prop

private theorem gen_eq (hd : Regular d) (k : (V) → ℝ) (z : X) :
    d.generator (fun _ => k) z = (∑ i, (z.1 i : ℝ) * d.f i z * pderiv i k (vec z)) +
      (1 / 2 : ℝ) * ∑ i, ∑ j, cov d z i j * pderiv j (pderiv i k) (vec z) := by
  rw [generator_eq, ← Finset.sum_mul, hd.rows, zero_mul, add_zero, div_eq_inv_mul, one_div]
  rfl

private theorem generator_mul (hd : Regular d) (hc : ContDiff ℝ 2 χ) (hk : ContDiff ℝ 2 k)
    (z : X) :
    d.generator (fun _ w => χ w * k w) z = d.generator (fun _ => χ) z * k (vec z) +
      (∑ i, tilted d χ z i * pderiv i k (vec z)) +
      χ (vec z) * ((1 / 2 : ℝ) * ∑ i, ∑ j, cov d z i j * pderiv j (pderiv i k) (vec z)) := by
  let A := cov d z
  let x := vec z
  have cross : (∑ i, ∑ j, 1 / 2 * (A i j * (pderiv i χ x * pderiv j k x))) =
      ∑ i, ∑ j, 1 / 2 * (A j i * (pderiv j χ x * pderiv i k x)) := Finset.sum_comm
  have drift (i : Fin n) := pderiv_mul (hc.differentiable (by decide) x)
    (hk.differentiable (by decide) x) i
  rw [gen_eq hd, gen_eq hd]
  simp only [show vec z = x from rfl, show cov d z = A from rfl, tilted, second_mul hc hk, drift,
    mul_add, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [cross]
  simp only [mul_left_comm, mul_comm, mul_assoc]
  ring

/- Error of the time-dependent test, before integrating in the destination. -/
def error (d : EcologicalCoefficients n 1) (χ : (V) → ℝ) (a : (V) → M) (s : ℝ)
    (z : X) (y : V) : ℝ :=
  d.generator (fun _ => χ) z * density (a y) s (vec z) y +
    Frozen.residual (a y) (cov d z) (tilted d χ z) s (vec z) y -
    (1 - χ (vec z)) * Frozen.residual (a y) (cov d z) 0 s (vec z) y

theorem combine (hd : Regular d) (hc : ContDiff ℝ 2 χ) (a : (V) → M) (s : ℝ) (z : X) (y : V) :
    χ (vec z) * Frozen.residual (a y) 0 0 s (vec z) y +
      d.generator (fun _ w => χ w * density (a y) s w y) z = error d χ a s z y := by
  rw [generator_mul hd hc (smooth _ _ _)]
  simp only [error, Frozen.residual, Pi.zero_apply, Matrix.zero_apply, zero_mul,
    Finset.sum_const_zero, mul_zero, add_zero, zero_sub]
  unfold pderiv
  ring

theorem zero_outside (hd : Regular d) (hc : ContDiff ℝ 2 χ) (a : (V) → M) (s : ℝ)
    (z : X) (hz : vec z ∉ tsupport χ) (y : V) : error d χ a s z y = 0 := by
  have e := notMem_tsupport_iff_eventuallyEq.mp hz
  rw [← combine hd hc, show χ (vec z) = 0 from e.eq_of_nhds, zero_mul, zero_add,
    generator_congr (ψ := fun _ _ => 0) ?_, generator_const hd]
  intro k
  filter_upwards [e] with w hw
  rw [hw, Pi.zero_apply, zero_mul]

theorem time_deriv [Nonempty (Fin n)] {A : M} (hA : A.PosDef) (v y : V)
    {t u : ℝ} (ht : t < u) : HasDerivAt (fun t => density A (√(u - t)) v y)
      (Frozen.residual A 0 0 (√(u - t)) v y) t := by
  have h := heat hA (sqrt_pos.mpr (sub_pos.mpr ht)) v y
  rw [sq_sqrt (sub_nonneg.mpr ht.le)] at h
  have h₁ := h.comp t ((hasDerivAt_id' t).const_sub u)
  simp only [Frozen.residual, Pi.zero_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
    mul_zero, add_zero, zero_sub, sq_sqrt (sub_nonneg.mpr ht.le), h.deriv]
  simpa only [Function.comp_def, mul_neg, mul_one] using h₁

end PopulationDynamics.Invasion.EcologicalCoefficients.Internal.Elliptic
