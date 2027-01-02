/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.BrownianMotion.Basic

import MathlibExt.Probability.BrownianTimeInversion
import Mathlib.Tactic

/-!
# Lyapunov exponent of the difference of two noisy LIF trajectories

A layer of $d$ noisy leaky integrate-and-fire neurons has subthreshold membrane potentials
$u_t \in \mathbb R^d$ following the Itô equation
$du_t = f(u_t, I_t)\,dt + g(u_t, I_t)\,dW_t$ with $f(u, I) = a_1 u + B_1 I$ and
$g(u, I) = a_2 \operatorname{diag}(\mathbf 1) + b_2 \operatorname{diag}(f(u, I))$, driven by
a $d$-dimensional Wiener process $W = (W^1, \ldots, W^d)$. Two copies run with the same input
and the same Wiener path differ by $\epsilon_t$, whose coordinates satisfy the linear equations
$d\epsilon^i_t = a_1 \epsilon^i_t\,dt + a_1 b_2 \epsilon^i_t\,dW^i_t$: the input and the additive
part $a_2 \operatorname{diag}(\mathbf 1)$ of the noise cancel in the difference.

`lifDifference` is the closed form of the solution of these linear equations from $\epsilon_0$,
coordinate by coordinate a geometric Brownian motion,
$\epsilon^i_t = \epsilon^i_0 \exp\bigl((a_1 - a_1^2 b_2^2 / 2) t + a_1 b_2 W^i_t\bigr)$. The
module works with this closed form; it does not model the Itô equations themselves and does not
prove that every solution of them has this form.

## Main definitions

* `lifDifference`: the closed-form difference of two trajectories.

## Main results

* `lyapunov_bounds_lifDifference`: almost surely, for every $\epsilon_0 \ne 0$, the exponent
  $\frac1t \log \lVert \epsilon_t \rVert$ converges to $a_1 - a_1^2 b_2^2 / 2$, so the sample
  Lyapunov exponent (its upper limit) equals it; when $a_2 \le |a_1| b_2 \le a_2 + b_2$, this value
  lies between $a_1 - \frac12 a_2^2 - b_2^2 - 2 a_2 b_2$ and
  $a_1 - \frac12 a_2^2 + \frac12 b_2^2 + a_2 b_2$.

## Proof

Each coordinate is $\epsilon^i_0$ times an exponential, so $\lVert \epsilon_t \rVert^2$ lies
between one term $(\epsilon^j_0)^2 e^{2 x^j_t}$ with $\epsilon^j_0 \ne 0$ and
$\lVert \epsilon_0 \rVert^2 e^{2 M_t}$, where $x^i_t$ is the exponent of coordinate $i$ and $M_t$
bounds all of them. Dividing the logarithms by $2t$ and using $W^i_t / t \to 0$
(`ProbabilityTheory.IsBrownianReal.ae_div_time_tendsto_zero`) squeezes the exponent. The two
bounds are algebra in $c = |a_1| b_2 \in [a_2, a_2 + b_2]$.

## References

* G. Ma, R. Yan and H. Tang, "Exploiting noise as a resource for computation and learning in
  spiking neural networks", Patterns 4 (2023), 100831,
  <https://doi.org/10.1016/j.patter.2023.100831>, Eqs. (5)–(9) and Theorem 1
  (not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace Domains.Biology.Neuroscience.NoisyLIFLyapunov

/-- **Closed-form difference of two noisy LIF trajectories.** For real $a_1$ and $b_2$, real
processes $W^1, \ldots, W^d$ indexed by time $t \ge 0$ and $\epsilon_0 \in \mathbb R^d$ (with the
Euclidean norm), the process with coordinates

$$\epsilon^i_t = \epsilon^i_0 \exp\Bigl(\bigl(a_1 - \tfrac12 a_1^2 b_2^2\bigr) t
  + a_1 b_2 W^i_t\Bigr), \qquad 1 \le i \le d.$$

When $W$ is a $d$-dimensional Wiener process, this is the closed form, coordinate by coordinate
a geometric Brownian motion, of the solution of
$d\epsilon^i_t = a_1 \epsilon^i_t\,dt + a_1 b_2 \epsilon^i_t\,dW^i_t$ from $\epsilon_0$: the
equations satisfied by the difference of two solutions of the noisy LIF equation
$du_t = (a_1 u_t + B_1 I_t)\,dt + \bigl(a_2 \operatorname{diag}(\mathbf 1)
  + b_2 \operatorname{diag}(a_1 u_t + B_1 I_t)\bigr)\,dW_t$ run with the same input and the same
Wiener path. That every solution of these equations has this form is not proved here.

Source: introduced here, for the difference $\epsilon_t$ of G. Ma, R. Yan and H. Tang,
"Exploiting noise as a resource for computation and learning in spiking neural networks",
Patterns 4 (2023), 100831, <https://doi.org/10.1016/j.patter.2023.100831>, Eqs. (5)–(9) and
Theorem 1 (not read; unverified). -/
noncomputable def lifDifference {Ω : Type*} {d : ℕ} (a₁ b₂ : ℝ) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (ε₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ ε₀ i * Real.exp ((a₁ - a₁ ^ 2 * b₂ ^ 2 / 2) * t + a₁ * b₂ * W i t ω)

private lemma lifDifference_apply {Ω : Type*} {d : ℕ} (a₁ b₂ : ℝ) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (ε₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) (i : Fin d) :
    lifDifference a₁ b₂ W ε₀ t ω i =
      ε₀ i * Real.exp ((a₁ - a₁ ^ 2 * b₂ ^ 2 / 2) * t + a₁ * b₂ * W i t ω) :=
  rfl

/- Logarithm of a positive square of a product with an exponential. -/
private lemma log_sq_mul_exp {a x : ℝ} (ha : 0 < a) :
    Real.log (a * Real.exp x ^ 2) = Real.log a + 2 * x := by
  rw [Real.log_mul ha.ne' (pow_pos (Real.exp_pos x) 2).ne', Real.log_pow, Real.log_exp]
  push_cast
  ring

/- The two bounds of the exponent `a₁ - a₁² b₂² / 2` when `a₂ ≤ |a₁| b₂ ≤ a₂ + b₂`. -/
private lemma exponent_bounds {a₁ a₂ b₂ : ℝ} (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (hlow : a₂ ≤ |a₁| * b₂) (hup : |a₁| * b₂ ≤ a₂ + b₂) :
    a₁ - a₂ ^ 2 / 2 - b₂ ^ 2 - 2 * a₂ * b₂ ≤ a₁ - a₁ ^ 2 * b₂ ^ 2 / 2 ∧
      a₁ - a₁ ^ 2 * b₂ ^ 2 / 2 ≤ a₁ - a₂ ^ 2 / 2 + b₂ ^ 2 / 2 + a₂ * b₂ := by
  have hc : (|a₁| * b₂) ^ 2 = a₁ ^ 2 * b₂ ^ 2 := by rw [mul_pow, sq_abs]
  have h0 : 0 ≤ |a₁| * b₂ := ha₂.trans hlow
  have hab : 0 ≤ a₂ * b₂ := mul_nonneg ha₂ hb₂
  have h1 : (|a₁| * b₂) ^ 2 ≤ (a₂ + b₂) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hup) (add_nonneg h0 (h0.trans hup))]
  have h2 : a₂ ^ 2 ≤ (|a₁| * b₂) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hlow) (add_nonneg ha₂ h0)]
  constructor <;> nlinarith [sq_nonneg b₂]

/- Pathwise squeeze: if every coordinate of the driving path grows sublinearly, then
`log ‖ε_t‖ / t` converges to `a₁ - a₁² b₂² / 2` for every `ε₀ ≠ 0`. -/
private lemma tendsto_of_sublinear {Ω : Type*} {d : ℕ} (a₁ b₂ : ℝ) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (ω : Ω) (hω : ∀ i, Tendsto (fun t : ℝ≥0 ↦ W i t ω / (t : ℝ)) atTop (𝓝 0))
    (ε₀ : EuclideanSpace ℝ (Fin d)) (hε₀ : ε₀ ≠ 0) :
    Tendsto (fun t : ℝ≥0 ↦ Real.log ‖lifDifference a₁ b₂ W ε₀ t ω‖ / t) atTop
      (𝓝 (a₁ - a₁ ^ 2 * b₂ ^ 2 / 2)) := by
  set lam := a₁ - a₁ ^ 2 * b₂ ^ 2 / 2 with hlam
  set c := a₁ * b₂ with hc
  -- The exponent of each coordinate.
  set x : ℝ≥0 → Fin d → ℝ := fun t i ↦ lam * t + c * W i t ω with hx
  have hnorm0 : 0 < ‖ε₀‖ ^ 2 := pow_pos (norm_pos_iff.2 hε₀) 2
  have hsum0 : ∑ i, ε₀ i ^ 2 ≠ 0 := by
    rw [← EuclideanSpace.real_norm_sq_eq]; exact hnorm0.ne'
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum0
  have hj0 : 0 < ε₀ j ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hj)
  -- The squared norm as a sum over coordinates.
  have hN : ∀ t, ‖lifDifference a₁ b₂ W ε₀ t ω‖ ^ 2 = ∑ i, ε₀ i ^ 2 * Real.exp (x t i) ^ 2 := by
    intro t
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lifDifference_apply, mul_pow]
  -- `log ‖ε_t‖ / t` as half the logarithm of the squared norm over `t`.
  have hf : ∀ t : ℝ≥0, Real.log ‖lifDifference a₁ b₂ W ε₀ t ω‖ / t =
      Real.log (‖lifDifference a₁ b₂ W ε₀ t ω‖ ^ 2) / (2 * t) := by
    intro t
    rw [Real.log_pow]
    push_cast
    rcases eq_or_ne (t : ℝ) 0 with h | h
    · simp [h]
    · field_simp
  have hcoe : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr (tendsto_id : Tendsto (fun t : ℝ≥0 ↦ t) atTop atTop)
  have hinv : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hcoe
  -- Lower comparison function.
  have hlow : Tendsto (fun t : ℝ≥0 ↦ Real.log (ε₀ j ^ 2) / 2 * (t : ℝ)⁻¹ + lam +
      c * (W j t ω / t)) atTop (𝓝 lam) := by
    have h := ((hinv.const_mul (Real.log (ε₀ j ^ 2) / 2)).add
      (tendsto_const_nhds (x := lam))).add ((hω j).const_mul c)
    convert h using 2
    ring
  -- Upper comparison function.
  have hup : Tendsto (fun t : ℝ≥0 ↦ Real.log (‖ε₀‖ ^ 2) / 2 * (t : ℝ)⁻¹ + lam +
      |c| * ∑ k, |W k t ω / t|) atTop (𝓝 lam) := by
    have hs : Tendsto (fun t : ℝ≥0 ↦ ∑ k, |W k t ω / t|) atTop (𝓝 (∑ _k : Fin d, |(0 : ℝ)|)) :=
      tendsto_finsetSum Finset.univ fun k _ ↦ (hω k).abs
    have h := ((hinv.const_mul (Real.log (‖ε₀‖ ^ 2) / 2)).add
      (tendsto_const_nhds (x := lam))).add (hs.const_mul |c|)
    convert h using 2
    simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
    have ht' : (0 : ℝ) < t := ht
    rw [hf]
    have hterm : ε₀ j ^ 2 * Real.exp (x t j) ^ 2 ≤ ‖lifDifference a₁ b₂ W ε₀ t ω‖ ^ 2 := by
      rw [hN]
      exact Finset.single_le_sum (f := fun i ↦ ε₀ i ^ 2 * Real.exp (x t i) ^ 2)
        (fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j)
    have hpos : 0 < ε₀ j ^ 2 * Real.exp (x t j) ^ 2 :=
      mul_pos hj0 (pow_pos (Real.exp_pos _) 2)
    have hlog := Real.log_le_log hpos hterm
    rw [log_sq_mul_exp hj0] at hlog
    calc Real.log (ε₀ j ^ 2) / 2 * (t : ℝ)⁻¹ + lam + c * (W j t ω / t)
        = (Real.log (ε₀ j ^ 2) + 2 * x t j) / (2 * t) := by
          simp only [hx]; field_simp; ring
      _ ≤ Real.log (‖lifDifference a₁ b₂ W ε₀ t ω‖ ^ 2) / (2 * t) := by gcongr
  · filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
    have ht' : (0 : ℝ) < t := ht
    rw [hf]
    set S := ∑ k, |W k t ω / t| with hS
    set M := lam * t + |c| * (t * S) with hM
    have hxM : ∀ i, x t i ≤ M := by
      intro i
      have hi : |W i t ω / t| ≤ S :=
        Finset.single_le_sum (f := fun k ↦ |W k t ω / t|) (fun k _ ↦ abs_nonneg _)
          (Finset.mem_univ i)
      have hWi : |W i t ω| = t * |W i t ω / t| := by
        rw [abs_div, abs_of_pos ht']; field_simp
      have hcW : c * W i t ω ≤ |c| * (t * S) := by
        calc c * W i t ω ≤ |c * W i t ω| := le_abs_self _
          _ = |c| * |W i t ω| := abs_mul _ _
          _ ≤ |c| * (t * S) := by
              rw [hWi]; gcongr
      simp only [hx, hM]; linarith
    have hbound : ‖lifDifference a₁ b₂ W ε₀ t ω‖ ^ 2 ≤ ‖ε₀‖ ^ 2 * Real.exp M ^ 2 := by
      rw [hN, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      gcongr
      exact hxM i
    have hNpos : 0 < ‖lifDifference a₁ b₂ W ε₀ t ω‖ ^ 2 := by
      rw [hN]
      exact lt_of_lt_of_le (mul_pos hj0 (pow_pos (Real.exp_pos _) 2))
        (Finset.single_le_sum (f := fun i ↦ ε₀ i ^ 2 * Real.exp (x t i) ^ 2)
          (fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j))
    have hlog := Real.log_le_log hNpos hbound
    rw [log_sq_mul_exp hnorm0] at hlog
    calc Real.log (‖lifDifference a₁ b₂ W ε₀ t ω‖ ^ 2) / (2 * t)
        ≤ (Real.log (‖ε₀‖ ^ 2) + 2 * M) / (2 * t) := by gcongr
      _ = Real.log (‖ε₀‖ ^ 2) / 2 * (t : ℝ)⁻¹ + lam + |c| * S := by
          simp only [hM]; field_simp; ring

/-- **Lyapunov-exponent bounds for the difference of two noisy LIF trajectories.** Let
$a_1 \in \mathbb R$ and $a_2, b_2 \ge 0$ with $a_2 \le |a_1| b_2 \le a_2 + b_2$, and let
$W^1, \ldots, W^d$ be standard real Brownian motions on $(\Omega, P)$ (no independence is
needed). For $\epsilon_0 \in \mathbb R^d$ let $\epsilon_t$ be the closed-form difference
`lifDifference`, with coordinates
$\epsilon^i_t = \epsilon^i_0 \exp((a_1 - \frac12 a_1^2 b_2^2) t + a_1 b_2 W^i_t)$, and use the
Euclidean norm. Then, almost surely, for every $\epsilon_0 \ne 0$,

$$\frac1t \log \lVert \epsilon_t \rVert \longrightarrow a_1 - \tfrac12 a_1^2 b_2^2
  \qquad (t \to \infty),$$

so the sample Lyapunov exponent $L_E = \limsup_{t \to \infty} \frac1t \log \lVert \epsilon_t
\rVert$ equals $a_1 - \frac12 a_1^2 b_2^2$, and

$$a_1 - \tfrac12 a_2^2 - b_2^2 - 2 a_2 b_2 \le L_E
  \le a_1 - \tfrac12 a_2^2 + \tfrac12 b_2^2 + a_2 b_2 .$$

For the noisy LIF diffusion $g$, the change of the diffusion matrix between the two copies is
$\Delta g(\epsilon) = a_1 b_2 \operatorname{diag}(\epsilon)$, whose Frobenius norm is
$|a_1| b_2 \lVert \epsilon \rVert$, so the hypothesis $a_2 \le |a_1| b_2 \le a_2 + b_2$ is the
condition $a_2 \lVert \epsilon \rVert \le \lVert \Delta g(\epsilon) \rVert_F
\le (a_2 + b_2) \lVert \epsilon \rVert$ for nonzero $\epsilon$. The case $\epsilon_0 = 0$ is
excluded: then $\epsilon_t = 0$ and $\log \lVert \epsilon_t \rVert$ carries no information.
The theorem is about the closed form; that the difference of two solutions of the Itô equation
has this form is not proved here.

Source: the limit is derived here; the two bounds are those of G. Ma, R. Yan and H. Tang,
"Exploiting noise as a resource for computation and learning in spiking neural networks",
Patterns 4 (2023), 100831, <https://doi.org/10.1016/j.patter.2023.100831>, Theorem 1
(not read; unverified). -/
theorem lyapunov_bounds_lifDifference {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {a₁ a₂ b₂ : ℝ} (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (hlow : a₂ ≤ |a₁| * b₂) (hup : |a₁| * b₂ ≤ a₂ + b₂)
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : ∀ i, IsBrownianReal (W i) P) :
    ∀ᵐ ω ∂P, ∀ ε₀ : EuclideanSpace ℝ (Fin d), ε₀ ≠ 0 →
      Tendsto (fun t : ℝ≥0 ↦ Real.log ‖lifDifference a₁ b₂ W ε₀ t ω‖ / t) atTop
          (𝓝 (a₁ - a₁ ^ 2 * b₂ ^ 2 / 2)) ∧
        limsup (fun t : ℝ≥0 ↦ Real.log ‖lifDifference a₁ b₂ W ε₀ t ω‖ / t) atTop =
          a₁ - a₁ ^ 2 * b₂ ^ 2 / 2 ∧
        a₁ - a₂ ^ 2 / 2 - b₂ ^ 2 - 2 * a₂ * b₂ ≤ a₁ - a₁ ^ 2 * b₂ ^ 2 / 2 ∧
        a₁ - a₁ ^ 2 * b₂ ^ 2 / 2 ≤ a₁ - a₂ ^ 2 / 2 + b₂ ^ 2 / 2 + a₂ * b₂ := by
  have hall : ∀ᵐ ω ∂P, ∀ i, Tendsto (fun t : ℝ≥0 ↦ W i t ω / (t : ℝ)) atTop (𝓝 0) :=
    ae_all_iff.2 fun i ↦ (hW i).ae_div_time_tendsto_zero
  filter_upwards [hall] with ω hω ε₀ hε₀
  have h := tendsto_of_sublinear a₁ b₂ W ω hω ε₀ hε₀
  exact ⟨h, h.limsup_eq, exponent_bounds ha₂ hb₂ hlow hup⟩

end Domains.Biology.Neuroscience.NoisyLIFLyapunov
