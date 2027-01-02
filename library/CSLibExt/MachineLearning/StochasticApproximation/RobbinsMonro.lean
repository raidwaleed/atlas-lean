/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.StochasticApproximation.NoiseAveraging
public import MathlibExt.Probability.Martingale.RobbinsSiegmund

/-!
# Robbins–Monro stochastic approximation

To find the root $\theta^*$ of an unknown regression function $M$ at a level $\alpha$ from noisy
observations $Y_n$ of $M(x_n)$, the Robbins–Monro iteration sets
$$
x_{n+1} = x_n - a_n (Y_n - \alpha),
$$
with positive steps $a_n$ whose sum diverges and whose squares have a finite sum. If
$(x - \theta^*)(M(x) - \alpha) > 0$ for $x \ne \theta^*$, $M$ grows at most linearly and the noise
has conditional mean $0$ and bounded conditional variance, then $x_n \to \theta^*$ almost surely
and the second moments of $x_n - \theta^*$ stay bounded.

* `ae_tendsto_of_drift`: the theorem when the drift $(x - \theta^*)(M(x) - \alpha)$ is bounded
  below by a positive number on every annulus $\delta \le |x - \theta^*| \le 1/\delta$.
* `ae_tendsto_of_continuous`: the theorem for continuous $M$, which has such a drift.
* `vanishing_drift_counterexample`: a discontinuous $M$ with the sign condition, for which the
  iteration without noise converges to a point other than $\theta^*$.

## Proof

The squared distance $V_n = (x_n - \theta^*)^2$ satisfies
$$
\mathbb E[V_{n+1} \mid \mathcal F_n] \le (1 + 2 C^2 a_n^2) V_n + (\sigma^2 + 2 C^2) a_n^2
  - 2 a_n (x_n - \theta^*)(M(x_n) - \alpha),
$$
so the Robbins–Siegmund theorem `MeasureTheory.ae_exists_tendsto_and_summable_of_condExp_le`
gives the almost sure convergence of $V_n$ and the summability of the last terms. A positive limit
would keep $x_n$ in an annulus where the drift is at least some $\varepsilon > 0$, and then
$\sum_n a_n < \infty$. Taking expectations bounds the second moments.

## References

* H. Robbins and S. Monro, *A stochastic approximation method*, Annals of Mathematical
  Statistics 22 (1951) 400–407.
* H. Robbins and D. Siegmund, *A convergence theorem for non negative almost supermartingales and
  some applications*, Optimizing Methods in Statistics, Academic Press, 1971, 233–257.
-/

@[expose] public section

open MeasureTheory Filter Topology Set ProbabilityTheory
open Cslib.MachineLearning.StochasticApproximation.NoiseAveraging

namespace Cslib.MachineLearning.StochasticApproximation.RobbinsMonro

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m0}

-- the squared growth bound
private theorem sq_le_of_abs_le {u e C : ℝ} (h : |u| ≤ C * (1 + |e|)) :
    u ^ 2 ≤ 2 * C ^ 2 * (1 + e ^ 2) := by
  have h0 : 0 ≤ C * (1 + |e|) := (abs_nonneg u).trans h
  have h1 : u ^ 2 ≤ (C * (1 + |e|)) ^ 2 := by
    rw [← sq_abs u]
    exact pow_le_pow_left₀ (abs_nonneg u) h 2
  have h2 : (1 + |e|) ^ 2 ≤ 2 * (1 + e ^ 2) := by
    nlinarith [sq_nonneg (1 - |e|), sq_abs e]
  calc u ^ 2 ≤ (C * (1 + |e|)) ^ 2 := h1
    _ = C ^ 2 * (1 + |e|) ^ 2 := by ring
    _ ≤ C ^ 2 * (2 * (1 + e ^ 2)) := mul_le_mul_of_nonneg_left h2 (sq_nonneg C)
    _ = 2 * C ^ 2 * (1 + e ^ 2) := by ring

/-- **Robbins–Monro stochastic approximation under a uniform drift on annuli. Let
$(\mathcal F_n)_{n \ge 0}$ be a filtration on a probability space. Let $M : \mathbb R \to \mathbb R$
be measurable and let $\alpha$, $\theta^*$, $C$ and $\sigma$ be real numbers such that
$|M(y) - \alpha| \le C(1 + |y - \theta^*|)$ for every $y$, and such that for every
$\delta \in (0, 1)$ there is $\varepsilon > 0$ with $(y - \theta^*)(M(y) - \alpha) \ge \varepsilon$
whenever $\delta \le |y - \theta^*| \le 1/\delta$. Let the steps $a_n > 0$ satisfy
$\sum_n a_n = \infty$ and $\sum_n a_n^2 < \infty$. Let $x_0$ be $\mathcal F_0$-measurable with
$\mathbb E x_0^2 < \infty$, let each observation $Y_n$ be $\mathcal F_{n+1}$-measurable, and let
$x_{n+1} = x_n - a_n (Y_n - \alpha)$. Suppose that given $\mathcal F_n$ the noise
$w_n = Y_n - M(x_n)$ has conditional mean $0$ and conditional second moment at most $\sigma^2$, in
the following form: the conditional expectations of $\max(w_n, 0)$ and $\max(-w_n, 0)$ given
$\mathcal F_n$, taken in $[0, \infty]$, agree almost surely, and that of $w_n^2$ is at most
$\sigma^2$ almost surely. Then almost surely $x_n \to \theta^*$, and
$\sup_n \mathbb E (x_n - \theta^*)^2 < \infty$.**

Source: H. Robbins and S. Monro, *A stochastic approximation method*, Annals of Mathematical
Statistics 22 (1951), in substance; the almost sure convergence through H. Robbins and D. Siegmund,
*A convergence theorem for non negative almost supermartingales and some applications*, Optimizing
Methods in Statistics, Academic Press, 1971, in substance. -/
theorem ae_tendsto_of_drift {M : ℝ → ℝ} {α θ C σ : ℝ} {a : ℕ → ℝ} {x Y : ℕ → Ω → ℝ}
    (hM : Measurable M)
    (hdrift : ∀ δ, 0 < δ → δ < 1 → ∃ ε > 0, ∀ y, δ ≤ |y - θ| → |y - θ| ≤ 1 / δ →
      ε ≤ (y - θ) * (M y - α))
    (hlin : ∀ y, |M y - α| ≤ C * (1 + |y - θ|)) (ha : ∀ n, 0 < a n)
    (ha_div : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, a k) atTop atTop)
    (ha_sq : Summable fun n ↦ a n ^ 2) (hx0m : Measurable[ℱ 0] (x 0)) (hx0 : MemLp (x 0) 2 μ)
    (hYm : ∀ n, Measurable[ℱ (n + 1)] (Y n)) (hx : ∀ n ω, x (n + 1) ω = x n ω - a n * (Y n ω - α))
    (hY : ∀ n, IsCenteredNoise (ℱ n) μ (fun ω ↦ Y n ω - M (x n ω)) fun _ ↦ σ ^ 2) :
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ x n ω) atTop (𝓝 θ)) ∧
      ∃ B, ∀ n, ∫ ω, (x n ω - θ) ^ 2 ∂μ ≤ B := by
  -- the uniform drift gives the sign condition
  have hsign : ∀ y, 0 ≤ (y - θ) * (M y - α) := by
    intro y
    rcases eq_or_ne y θ with rfl | hy
    · simp
    have hd : 0 < |y - θ| := abs_pos.2 (sub_ne_zero.2 hy)
    set δ := min (min |y - θ| (1 / |y - θ|)) (1 / 2) with hδ
    have hδ0 : 0 < δ := lt_min (lt_min hd (by positivity)) (by norm_num)
    obtain ⟨ε, hε, hεd⟩ := hdrift δ hδ0 ((min_le_right _ _).trans_lt (by norm_num))
    refine hε.le.trans (hεd y ((min_le_left _ _).trans (min_le_left _ _)) ?_)
    rw [le_div_iff₀ hδ0]
    calc |y - θ| * δ ≤ |y - θ| * (1 / |y - θ|) :=
          mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) hd.le
      _ = 1 := by field_simp
  -- the iterates are adapted
  have hxm : ∀ n, Measurable[ℱ n] (x n) := by
    intro n
    induction n with
    | zero => exact hx0m
    | succ n ih =>
      have : x (n + 1) = fun ω ↦ x n ω - a n * (Y n ω - α) := funext (hx n)
      rw [this]
      exact (ih.mono (ℱ.mono (Nat.le_succ n)) le_rfl).sub
        (((hYm n).sub measurable_const).const_mul _)
  set w : ℕ → Ω → ℝ := fun n ω ↦ Y n ω - M (x n ω) with hwdef
  have hwm : ∀ n, Measurable[m0] (w n) := fun n ↦
    ((hYm n).mono (ℱ.le _) le_rfl).sub (hM.comp ((hxm n).mono (ℱ.le n) le_rfl))
  -- the noise is square integrable, centred, with conditional second moment at most `σ ^ 2`
  have hloc : ∀ n, MemLp (w n) 2 μ ∧ μ[w n | ℱ n] =ᵐ[μ] 0 ∧
      μ[fun ω ↦ w n ω ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ ^ 2 := by
    intro n
    have h := (hY n).localize (ℱ.le n) (hwm n) MeasurableSet.univ (sq_nonneg σ)
      (fun _ _ ↦ le_rfl)
    simpa only [indicator_univ] using h
  -- the drift term, measurable for the past
  have hgm : ∀ n, Measurable[ℱ n] fun ω ↦ M (x n ω) - α := fun n ↦
    (hM.comp (hxm n)).sub_const α
  -- the drift term is square integrable when the iterate is
  have hg2 : ∀ n, MemLp (x n) 2 μ → MemLp (fun ω ↦ M (x n ω) - α) 2 μ := by
    intro n hn
    refine MemLp.of_le (g := fun ω ↦ |C| * (1 + ‖x n ω - θ‖)) ?_
      ((hgm n).mono (ℱ.le n) le_rfl).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    · exact ((memLp_const 1).add (hn.sub (memLp_const θ)).norm).const_mul |C|
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ |C| * (1 + |x n ω - θ|))]
      exact (hlin _).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have hstep : ∀ n ω, x (n + 1) ω = x n ω - a n * (M (x n ω) - α) - a n * w n ω := fun n ω ↦ by
    rw [hx n ω]
    simp only [hwdef]
    ring
  have hx2 : ∀ n, MemLp (x n) 2 μ := by
    intro n
    induction n with
    | zero => exact hx0
    | succ n ih =>
      rw [show x (n + 1) = _ from funext (hstep n)]
      exact (ih.sub ((hg2 n ih).const_mul (a n))).sub ((hloc n).1.const_mul (a n))
  -- the squared distance and the predictable part of the next distance
  set V : ℕ → Ω → ℝ := fun n ω ↦ (x n ω - θ) ^ 2 with hV
  set D : ℕ → Ω → ℝ := fun n ω ↦ x n ω - θ - a n * (M (x n ω) - α) with hD
  have hDm : ∀ n, Measurable[ℱ n] (D n) := fun n ↦
    ((hxm n).sub_const θ).sub ((hgm n).const_mul (a n))
  have hD2 : ∀ n, MemLp (D n) 2 μ := fun n ↦
    ((hx2 n).sub (memLp_const θ)).sub ((hg2 n (hx2 n)).const_mul (a n))
  have hVi : ∀ n, Integrable (V n) μ := fun n ↦ ((hx2 n).sub (memLp_const θ)).integrable_sq
  -- one step of the conditional expectation
  have hcond : ∀ n, μ[V (n + 1) | ℱ n] ≤ᵐ[μ] fun ω ↦ (1 + 2 * C ^ 2 * a n ^ 2) * V n ω +
      (σ ^ 2 + 2 * C ^ 2) * a n ^ 2 - 2 * a n * ((x n ω - θ) * (M (x n ω) - α)) := by
    intro n
    have hw2 := (hloc n).1
    have hI1 : Integrable (fun ω ↦ D n ω ^ 2) μ := (hD2 n).integrable_sq
    have hI3 : Integrable (fun ω ↦ w n ω ^ 2) μ := hw2.integrable_sq
    have hI2 : Integrable (D n * w n) μ := by
      refine (hI1.add hI3).mono' ((hD2 n).aestronglyMeasurable.mul hw2.aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ ?_)
      change ‖D n ω * w n ω‖ ≤ D n ω ^ 2 + w n ω ^ 2
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [sq_nonneg (|D n ω| - |w n ω|), sq_abs (D n ω), sq_abs (w n ω),
        abs_nonneg (D n ω), abs_nonneg (w n ω)]
    have hsplit : V (n + 1) = (fun ω ↦ D n ω ^ 2) - (2 * a n) • (D n * w n) +
        (a n ^ 2) • fun ω ↦ w n ω ^ 2 := by
      funext ω
      simp only [hV, hD, hstep n ω, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply,
        smul_eq_mul]
      ring
    have h1 : μ[fun ω ↦ D n ω ^ 2 | ℱ n] = fun ω ↦ D n ω ^ 2 :=
      condExp_of_stronglyMeasurable (ℱ.le n) ((hDm n).pow_const 2).stronglyMeasurable hI1
    have h2 := condExp_mul_of_stronglyMeasurable_left (hDm n).stronglyMeasurable hI2
      (hw2.integrable one_le_two)
    rw [hsplit]
    filter_upwards [condExp_add (hI1.sub (hI2.smul (2 * a n))) (hI3.smul (a n ^ 2)) (ℱ n),
      condExp_sub hI1 (hI2.smul (2 * a n)) (ℱ n), condExp_smul (2 * a n) (D n * w n) (ℱ n),
      condExp_smul (a n ^ 2) (fun ω ↦ w n ω ^ 2) (ℱ n), h2, (hloc n).2.1, (hloc n).2.2]
      with ω e1 e2 e3 e4 e5 e6 e7
    rw [e1, Pi.add_apply, e2, Pi.sub_apply, e3, e4, h1, Pi.smul_apply, Pi.smul_apply, e5,
      Pi.mul_apply, e6, smul_eq_mul, smul_eq_mul]
    have hgr := sq_le_of_abs_le (hlin (x n ω))
    have ha2 : 0 ≤ a n ^ 2 := sq_nonneg _
    simp only [Pi.zero_apply, hV, hD]
    nlinarith [mul_le_mul_of_nonneg_left hgr ha2, mul_le_mul_of_nonneg_left e7 ha2]
  have hVm : ∀ n, Measurable[ℱ n] (V n) := fun n ↦ ((hxm n).sub_const θ).pow_const 2
  have hV0 : ∀ n ω, 0 ≤ V n ω := fun n ω ↦ sq_nonneg _
  have hc0 : ∀ n ω, 0 ≤ 2 * a n * ((x n ω - θ) * (M (x n ω) - α)) := fun n ω ↦
    mul_nonneg (by linarith [ha n]) (hsign _)
  have hβs : Summable fun n ↦ 2 * C ^ 2 * a n ^ 2 := ha_sq.mul_left _
  have hbs : Summable fun n ↦ (σ ^ 2 + 2 * C ^ 2) * a n ^ 2 := ha_sq.mul_left _
  refine ⟨?_, ?_⟩
  · -- the Robbins–Siegmund theorem, then the drift on annuli against the divergent steps
    have hRS := ae_exists_tendsto_and_summable_of_condExp_le (μ := μ) (ℱ := ℱ) (V := V)
      (c := fun n ω ↦ 2 * a n * ((x n ω - θ) * (M (x n ω) - α)))
      (fun n ↦ (hVm n).stronglyMeasurable)
      (fun n ↦ ((((hxm n).sub_const θ).mul (hgm n)).const_mul _).stronglyMeasurable) hVi
      (fun n ↦ Eventually.of_forall (hV0 n)) (fun n ↦ Eventually.of_forall (hc0 n)) hβs hbs hcond
    filter_upwards [hRS] with ω ⟨⟨L, hL⟩, hcs⟩
    have habs : Tendsto (fun n ↦ |x n ω - θ|) atTop (𝓝 (Real.sqrt L)) :=
      (hL.sqrt).congr fun n ↦ Real.sqrt_sq_eq_abs _
    have hL0 : 0 ≤ L := ge_of_tendsto' hL fun n ↦ hV0 n ω
    rcases hL0.eq_or_lt with hL0 | hLpos
    · rw [← hL0, Real.sqrt_zero] at habs
      have := (tendsto_zero_iff_abs_tendsto_zero _).2 habs
      simpa using this.add_const θ
    · exfalso
      set r := Real.sqrt L with hr
      have hr0 : 0 < r := Real.sqrt_pos.2 hLpos
      set δ := min (min (r / 2) (1 / (2 * r))) (1 / 2) with hδ
      have hδ0 : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
      have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
      have hδr : δ ≤ r / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have hδr' : 2 * r ≤ 1 / δ := by
        have : δ ≤ 1 / (2 * r) := (min_le_left _ _).trans (min_le_right _ _)
        rw [le_div_iff₀ hδ0]
        calc 2 * r * δ ≤ 2 * r * (1 / (2 * r)) := mul_le_mul_of_nonneg_left this (by positivity)
          _ = 1 := by field_simp
      obtain ⟨ε, hε, hεd⟩ := hdrift δ hδ0 hδ1
      have hev : ∀ᶠ n in atTop, ‖a n‖ ≤ (1 / (2 * ε)) * (2 * a n * ((x n ω - θ) *
          (M (x n ω) - α))) := by
        filter_upwards [habs.eventually (Ioo_mem_nhds (half_lt_self hr0)
          (by linarith : r < 2 * r))] with n hn
        have hd := hεd (x n ω) (by linarith [hn.1]) (by linarith [hn.2])
        rw [Real.norm_eq_abs, abs_of_pos (ha n)]
        have ha0 := ha n
        rw [show 1 / (2 * ε) * (2 * a n * ((x n ω - θ) * (M (x n ω) - α))) =
          a n * ((x n ω - θ) * (M (x n ω) - α)) / ε by field_simp]
        rw [le_div_iff₀ hε]
        exact mul_le_mul_of_nonneg_left hd ha0.le
      have hsum : Summable a := Summable.of_norm_bounded_eventually (hcs.mul_left _)
        (by rwa [Nat.cofinite_eq_atTop])
      exact not_tendsto_atTop_of_tendsto_nhds hsum.hasSum.tendsto_sum_nat ha_div
  · -- taking expectations in the one-step inequality
    have hint : ∀ n, ∫ ω, V (n + 1) ω ∂μ ≤
        (1 + 2 * C ^ 2 * a n ^ 2) * ∫ ω, V n ω ∂μ + (σ ^ 2 + 2 * C ^ 2) * a n ^ 2 := by
      intro n
      rw [← integral_condExp (ℱ.le n)]
      calc ∫ ω, μ[V (n + 1) | ℱ n] ω ∂μ
          ≤ ∫ ω, ((1 + 2 * C ^ 2 * a n ^ 2) * V n ω + (σ ^ 2 + 2 * C ^ 2) * a n ^ 2) ∂μ := by
            refine integral_mono_ae integrable_condExp
              (((hVi n).const_mul _).add (integrable_const _)) ?_
            filter_upwards [hcond n] with ω hω
            linarith [hc0 n ω]
        _ = (1 + 2 * C ^ 2 * a n ^ 2) * ∫ ω, V n ω ∂μ + (σ ^ 2 + 2 * C ^ 2) * a n ^ 2 := by
            rw [integral_add ((hVi n).const_mul _) (integrable_const _), integral_const_mul]
            simp
    refine ⟨(∫ ω, V 0 ω ∂μ + ∑' k, (σ ^ 2 + 2 * C ^ 2) * a k ^ 2) *
      Real.exp (∑' k, 2 * C ^ 2 * a k ^ 2), fun n ↦ ?_⟩
    have hE0 : 0 ≤ ∫ ω, V 0 ω ∂μ := integral_nonneg (hV0 0)
    have hb0 : ∀ k, 0 ≤ (σ ^ 2 + 2 * C ^ 2) * a k ^ 2 := fun k ↦ by positivity
    have hβ0 : ∀ k, 0 ≤ 2 * C ^ 2 * a k ^ 2 := fun k ↦ by positivity
    have hind : ∀ n, ∫ ω, V n ω ∂μ ≤ (∫ ω, V 0 ω ∂μ + ∑ k ∈ Finset.range n,
        (σ ^ 2 + 2 * C ^ 2) * a k ^ 2) * Real.exp (∑ k ∈ Finset.range n, 2 * C ^ 2 * a k ^ 2) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Real.exp_add]
        set E := ∫ ω, V n ω ∂μ
        set S := ∑ k ∈ Finset.range n, (σ ^ 2 + 2 * C ^ 2) * a k ^ 2
        set A := Real.exp (∑ k ∈ Finset.range n, 2 * C ^ 2 * a k ^ 2)
        have hS : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ hb0 k
        have hA : 1 ≤ A := Real.one_le_exp (Finset.sum_nonneg fun k _ ↦ hβ0 k)
        have he : 1 + 2 * C ^ 2 * a n ^ 2 ≤ Real.exp (2 * C ^ 2 * a n ^ 2) := by
          rw [add_comm]
          exact Real.add_one_le_exp _
        have he1 : 1 ≤ Real.exp (2 * C ^ 2 * a n ^ 2) := Real.one_le_exp (hβ0 n)
        have hE : 0 ≤ E := integral_nonneg (hV0 n)
        calc ∫ ω, V (n + 1) ω ∂μ ≤ (1 + 2 * C ^ 2 * a n ^ 2) * E +
              (σ ^ 2 + 2 * C ^ 2) * a n ^ 2 := hint n
          _ ≤ Real.exp (2 * C ^ 2 * a n ^ 2) * ((∫ ω, V 0 ω ∂μ + S) * A) +
              (σ ^ 2 + 2 * C ^ 2) * a n ^ 2 * (A * Real.exp (2 * C ^ 2 * a n ^ 2)) := by
            exact add_le_add (mul_le_mul he ih hE (Real.exp_pos _).le)
              (le_mul_of_one_le_right (hb0 n) (one_le_mul_of_one_le_of_one_le hA he1))
          _ = _ := by ring
    calc ∫ ω, (x n ω - θ) ^ 2 ∂μ = ∫ ω, V n ω ∂μ := rfl
      _ ≤ _ := hind n
      _ ≤ _ := by
        gcongr
        · exact hbs.sum_le_tsum _ fun k _ ↦ hb0 k
        · exact hβs.sum_le_tsum _ fun k _ ↦ hβ0 k

/-- **Robbins–Monro theorem. Let $(\mathcal F_n)_{n \ge 0}$ be a filtration on a probability space.
Let $M : \mathbb R \to \mathbb R$ be continuous and let $\alpha$, $\theta^*$, $C$ and $\sigma$ be
real numbers such that $(y - \theta^*)(M(y) - \alpha) > 0$ for every $y \ne \theta^*$ and
$|M(y) - \alpha| \le C(1 + |y - \theta^*|)$ for every $y$. Let the steps $a_n > 0$ satisfy
$\sum_n a_n = \infty$ and $\sum_n a_n^2 < \infty$. Let $x_0$ be $\mathcal F_0$-measurable with
$\mathbb E x_0^2 < \infty$, let each observation $Y_n$ be $\mathcal F_{n+1}$-measurable, and let
$x_{n+1} = x_n - a_n (Y_n - \alpha)$. Suppose that given $\mathcal F_n$ the noise
$w_n = Y_n - M(x_n)$ has conditional mean $0$ and conditional second moment at most $\sigma^2$, in
the following form: the conditional expectations of $\max(w_n, 0)$ and $\max(-w_n, 0)$ given
$\mathcal F_n$, taken in $[0, \infty]$, agree almost surely, and that of $w_n^2$ is at most
$\sigma^2$ almost surely. Then almost surely $x_n \to \theta^*$, and
$\sup_n \mathbb E (x_n - \theta^*)^2 < \infty$.**

Source: H. Robbins and S. Monro, *A stochastic approximation method*, Annals of Mathematical
Statistics 22 (1951), in substance; the almost sure convergence through H. Robbins and D. Siegmund,
*A convergence theorem for non negative almost supermartingales and some applications*, Optimizing
Methods in Statistics, Academic Press, 1971, in substance. -/
theorem ae_tendsto_of_continuous {M : ℝ → ℝ} {α θ C σ : ℝ} {a : ℕ → ℝ} {x Y : ℕ → Ω → ℝ}
    (hM : Continuous M) (hsign : ∀ y, y ≠ θ → 0 < (y - θ) * (M y - α))
    (hlin : ∀ y, |M y - α| ≤ C * (1 + |y - θ|)) (ha : ∀ n, 0 < a n)
    (ha_div : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, a k) atTop atTop)
    (ha_sq : Summable fun n ↦ a n ^ 2) (hx0m : Measurable[ℱ 0] (x 0)) (hx0 : MemLp (x 0) 2 μ)
    (hYm : ∀ n, Measurable[ℱ (n + 1)] (Y n)) (hx : ∀ n ω, x (n + 1) ω = x n ω - a n * (Y n ω - α))
    (hY : ∀ n, IsCenteredNoise (ℱ n) μ (fun ω ↦ Y n ω - M (x n ω)) fun _ ↦ σ ^ 2) :
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ x n ω) atTop (𝓝 θ)) ∧
      ∃ B, ∀ n, ∫ ω, (x n ω - θ) ^ 2 ∂μ ≤ B := by
  refine ae_tendsto_of_drift hM.measurable (fun δ hδ hδ1 ↦ ?_) hlin ha ha_div ha_sq hx0m hx0 hYm
    hx hY
  · -- the drift attains its minimum on the compact annulus
    set K : Set ℝ := {y | δ ≤ |y - θ| ∧ |y - θ| ≤ 1 / δ} with hK
    have hKc : IsCompact K := by
      refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
      · exact (isClosed_le continuous_const (continuous_id.sub continuous_const).abs).inter
          (isClosed_le (continuous_id.sub continuous_const).abs continuous_const)
      · refine (Metric.isBounded_closedBall (x := θ) (r := 1 / δ)).subset fun y hy ↦ ?_
        rw [Metric.mem_closedBall, Real.dist_eq]
        exact hy.2
    have hKne : K.Nonempty := by
      refine ⟨θ + δ, ?_, ?_⟩ <;> simp only [add_sub_cancel_left, abs_of_pos hδ]
      · exact le_rfl
      · rw [le_div_iff₀ hδ]
        nlinarith
    obtain ⟨y0, hy0, hmin⟩ := hKc.exists_isMinOn hKne
      ((continuous_id.sub continuous_const).mul (hM.sub continuous_const)).continuousOn
    refine ⟨(y0 - θ) * (M y0 - α), hsign y0 fun h ↦ ?_, fun y h1 h2 ↦ hmin ⟨h1, h2⟩⟩
    have := hy0.1
    rw [h, sub_self, abs_zero] at this
    linarith

/-- **Without a uniform drift on annuli the conclusion fails. Let $M(y) = y$ for $y \le 1$ and
$M(y) = y - 1$ for $y > 1$. Then $y M(y) > 0$ for every $y \ne 0$, $|M(y)| \le 1 + |y|$ for every
$y$, and $y M(y) \to 0$ as $y$ decreases to $1$. If $x_1 > 1$ and $x_{n+1} = x_n - M(x_n)/(n + 1)$
for every $n \ge 1$, the iteration with $\theta^* = 0$, $\alpha = 0$, steps $a_n = 1/(n + 1)$ and no
noise, then $x_n \to 1$, and $x_n$ does not tend to $\theta^* = 0$.**

Source: derived here. -/
theorem vanishing_drift_counterexample :
    let M : ℝ → ℝ := fun y ↦ if y ≤ 1 then y else y - 1
    (∀ y, y ≠ 0 → 0 < y * M y) ∧ (∀ y, |M y| ≤ 1 + |y|) ∧
      Tendsto (fun y ↦ y * M y) (𝓝[>] 1) (𝓝 0) ∧
      ∀ x : ℕ → ℝ, 1 < x 1 → (∀ n, 1 ≤ n → x (n + 1) = x n - 1 / ((n : ℝ) + 1) * M (x n)) →
        Tendsto x atTop (𝓝 1) ∧ ¬ Tendsto x atTop (𝓝 0) := by
  intro M
  refine ⟨fun y hy ↦ ?_, fun y ↦ ?_, ?_, fun x hx1 hx ↦ ?_⟩
  · simp only [M]
    split_ifs with h
    · exact mul_self_pos.2 hy
    · exact mul_pos (by linarith [not_le.1 h]) (by linarith [not_le.1 h])
  · simp only [M]
    split_ifs with h
    · linarith [abs_nonneg y]
    · rw [abs_le]
      constructor <;> linarith [le_abs_self y, neg_abs_le y]
  · have hc : Tendsto (fun y : ℝ ↦ y * (y - 1)) (𝓝[>] 1) (𝓝 0) := by
      have : Tendsto (fun y : ℝ ↦ y * (y - 1)) (𝓝 1) (𝓝 (1 * (1 - 1))) :=
        (continuous_id.mul (continuous_id.sub continuous_const)).tendsto 1
      rw [sub_self, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 1 < y)
    simp only [M, not_le.2 hy, ↓reduceIte]
  · -- the closed form of the iterates
    have hform : ∀ n : ℕ, x (n + 1) = 1 + (x 1 - 1) / ((n : ℝ) + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hpos : 1 < x (n + 1) := by
          rw [ih]
          have : 0 < (x 1 - 1) / ((n : ℝ) + 1) := div_pos (by linarith) (by positivity)
          linarith
        rw [hx (n + 1) (by omega), ih]
        have hpos' : ¬ 1 + (x 1 - 1) / ((n : ℝ) + 1) ≤ 1 := not_le.2 (ih ▸ hpos)
        simp only [M, hpos', ↓reduceIte, Nat.cast_add, Nat.cast_one]
        field_simp
        ring
    have hlim : Tendsto x atTop (𝓝 1) := by
      rw [← tendsto_add_atTop_iff_nat 1]
      have h0 : Tendsto (fun n : ℕ ↦ 1 + (x 1 - 1) * (1 / ((n : ℝ) + 1))) atTop
          (𝓝 (1 + (x 1 - 1) * 0)) :=
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _)
      rw [mul_zero, add_zero] at h0
      exact h0.congr fun n ↦ by rw [hform n, mul_one_div]
    exact ⟨hlim, fun h0 ↦ one_ne_zero (tendsto_nhds_unique hlim h0)⟩

end Cslib.MachineLearning.StochasticApproximation.RobbinsMonro
