/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.OnlineGradientDescent
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Expected comparator bound for averaged unprojected stochastic gradient descent

Let $f$ be convex on a finite-dimensional real inner product space. For $B, \rho > 0$ and
$T \ge 1$, start at $w_1 = 0$ and set $w_{t+1} = w_t - \eta v_t$ with $\eta = B/(\rho\sqrt T)$.
Suppose the strongly measurable updates have norm at most $\rho$ and their conditional means
given the current iterates are subgradients there almost surely. For the uniform average
$\bar w$ of $w_1, \dots, w_T$, every deterministic comparator $u$ with $\|u\| \le B$ satisfies
$\mathbb E[f(\bar w)] \le f(u) + B\rho/\sqrt T$.

* `subgradients`, `sgdIter`, `sgdIter_zero`, `sgdIter_succ`: subgradients, and the iterates
  $w_1 = 0$, $w_{t+1} = w_t - \eta\, v_t$.
* `norm_sgdIter_le`: for $\eta \ge 0$, the iterate after $t$ steps has norm at most $t\eta\rho$
  when the updates in those steps have norm at most $\rho$.
* `sum_inner_sgdIter_sub_le`: path by path, for $\|v_t\| \le \rho$ and $\|u\| \le B$,
  $\sum_{t=1}^T \langle v_t, w_t - u\rangle \le B\rho\sqrt T$.
* `integral_average_sub_le`: the bound when the conditional mean of $v_t$ given a σ-algebra that
  makes $w_t$ measurable is a subgradient at $w_t$.
* `integral_average_sub_le_of_condExp_iterate`: the case of the σ-algebra of $w_t$.

**Reading.** For $\|u\| \le B$, online gradient descent on the linear losses gives the pathwise
bound $\sum_{t=1}^T \langle v_t, w_t - u\rangle \le B\rho\sqrt T$ (`ogd_regret`). Replacing $v_t$
by its conditional mean preserves the expectation of the inner product
(`integral_inner_eq_integral_inner_condExp`). The new inner product is at least $f(w_t)-f(u)$
almost surely. Jensen's inequality then bounds the objective at the average. The first $T$ iterates
and their average have norm at most $T\eta\rho$, and $f$ is continuous, so the expectations are
finite.

## References

* S. Shalev-Shwartz and S. Ben-David, Understanding Machine Learning: From Theory to Algorithms,
  Cambridge University Press (2014).
-/

@[expose] public section

namespace CSLibExt.MachineLearning.UnprojectedSGD

open MeasureTheory Finset
open scoped InnerProductSpace RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The subgradients of a function $f$ on a real inner product space at a point $w$ are the
vectors $g$ with $f(u) \ge f(w) + \langle g, u - w\rangle$ for every $u$.**

Source: in substance, S. Shalev-Shwartz and S. Ben-David, Understanding Machine Learning: From
Theory to Algorithms, Cambridge University Press (2014). Introduced here as notation. -/
def subgradients (f : E → ℝ) (w : E) : Set E :=
  {g | ∀ u, f w + ⟪g, u - w⟫ ≤ f u}

/-- **With indices starting at zero, the unprojected stochastic gradient iterates for step size
$\eta$ and update vectors $v_t$ satisfy $w_0 = 0$ and $w_{t+1} = w_t - \eta v_t$ path by path.**
The iterate at index $t$ is the iterate numbered $t+1$ when counting from one.

Source: in substance, S. Shalev-Shwartz and S. Ben-David, Understanding Machine Learning: From
Theory to Algorithms, Cambridge University Press (2014), §14.3. Introduced here as notation. -/
noncomputable def sgdIter {Ω : Type*} (η : ℝ) (v : ℕ → Ω → E) (t : ℕ) (ω : Ω) : E :=
  ogdIter id (fun s _ => v s ω) η 0 t

/-- **The first iterate of unprojected stochastic gradient descent is $0$.**

Source: derived here. -/
theorem sgdIter_zero {Ω : Type*} (η : ℝ) (v : ℕ → Ω → E) (ω : Ω) : sgdIter η v 0 ω = 0 :=
  rfl

/-- **Each iterate of unprojected stochastic gradient descent with step size $\eta$ is the previous
one minus $\eta$ times the update vector: $w_{t+1} = w_t - \eta\, v_t$.**

Source: derived here. -/
theorem sgdIter_succ {Ω : Type*} (η : ℝ) (v : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    sgdIter η v (t + 1) ω = sgdIter η v t ω - η • v t ω :=
  rfl

-- The iterates are strongly measurable when the update vectors are.
private theorem stronglyMeasurable_sgdIter {Ω : Type*} [MeasurableSpace Ω] (η : ℝ)
    {v : ℕ → Ω → E} (hv : ∀ t, StronglyMeasurable (v t)) :
    ∀ t, StronglyMeasurable (sgdIter η v t)
  | 0 => stronglyMeasurable_const
  | t + 1 => by
    have h : sgdIter η v (t + 1) = fun ω => sgdIter η v t ω - η • v t ω := funext fun ω => rfl
    rw [h]
    exact (stronglyMeasurable_sgdIter η hv t).sub ((hv t).const_smul η)

/-- **In a real inner product space, for a step size $\eta \ge 0$, a path $\omega$ and a number
$t$ of steps, if the update vectors of the first $t$ steps have norm at most $\rho$, the iterate
after these $t$ steps has norm at most $t \eta \rho$.**

Source: derived here. -/
theorem norm_sgdIter_le {Ω : Type*} {η ρ : ℝ} (hη : 0 ≤ η) {v : ℕ → Ω → E} {ω : Ω} :
    ∀ {t : ℕ}, (∀ s < t, ‖v s ω‖ ≤ ρ) → ‖sgdIter η v t ω‖ ≤ t * (η * ρ)
  | 0, _ => by simp [sgdIter_zero]
  | t + 1, hv => by
    rw [sgdIter_succ]
    calc ‖sgdIter η v t ω - η • v t ω‖ ≤ ‖sgdIter η v t ω‖ + ‖η • v t ω‖ := norm_sub_le _ _
      _ ≤ t * (η * ρ) + η * ρ := by
          rw [norm_smul, Real.norm_of_nonneg hη]
          exact add_le_add (norm_sgdIter_le hη fun s hs => hv s (by omega))
            (mul_le_mul_of_nonneg_left (hv t (by omega)) hη)
      _ = ((t + 1 : ℕ) : ℝ) * (η * ρ) := by push_cast; ring

-- Pathwise: the alignments of the update vectors with the comparator are bounded by the
-- regret bound of online gradient descent for linear losses.
private theorem sum_inner_le {Ω : Type*} {η : ℝ} (hη : 0 < η) (v : ℕ → Ω → E) (ω : Ω) (u : E)
    (T : ℕ) :
    ∑ t ∈ range T, ⟪v t ω, sgdIter η v t ω - u⟫ ≤
      ‖u‖ ^ 2 / (2 * η) + η / 2 * ∑ t ∈ range T, ‖v t ω‖ ^ 2 := by
  have h := ogd_regret (proj := id) (f := fun t x => ⟪v t ω, x⟫) (g := fun t _ => v t ω) hη
    LipschitzWith.id u rfl (fun t x => by rw [inner_sub_right]; linarith) 0 T
  simp only [zero_sub, norm_neg] at h
  simpa only [sgdIter, inner_sub_right] using h

/-- **In a real inner product space, let $B, \rho > 0$ and $T \ge 1$. For $1 \le t \le T$ let
$\|v_t\| \le \rho$ on every path, $w_1 = 0$ and $w_{t+1}=w_t-\eta v_t$ with $\eta=B/(\rho\sqrt T)$.
Then for $\|u\| \le B$, path by path,
$\sum_{t=1}^T \langle v_t, w_t - u\rangle \le B\rho\sqrt T$.**

Source: in substance, S. Shalev-Shwartz and S. Ben-David, Understanding Machine Learning: From
Theory to Algorithms, Cambridge University Press (2014), §§14.3–14.3.1, Theorem 14.8. -/
theorem sum_inner_sgdIter_sub_le {Ω : Type*} {B ρ : ℝ} (hB : 0 < B) (hρ : 0 < ρ) {T : ℕ}
    (hT : 0 < T) (v : ℕ → Ω → E) (hvb : ∀ t < T, ∀ ω, ‖v t ω‖ ≤ ρ) (ω : Ω) {u : E}
    (hu : ‖u‖ ≤ B) :
    ∑ t ∈ range T, ⟪v t ω, sgdIter (B / (ρ * √T)) v t ω - u⟫ ≤ B * ρ * √T := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hsqrt : 0 < √(T : ℝ) := Real.sqrt_pos.2 hTpos
  have hη : 0 < B / (ρ * √T) := by positivity
  refine (sum_inner_le hη v ω u T).trans ?_
  have hsumv : ∑ t ∈ range T, ‖v t ω‖ ^ 2 ≤ T * ρ ^ 2 := by
    calc ∑ t ∈ range T, ‖v t ω‖ ^ 2 ≤ ∑ _t ∈ range T, ρ ^ 2 :=
          sum_le_sum fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hvb t (mem_range.1 ht) ω) 2
      _ = T * ρ ^ 2 := by simp
  have hu2 : ‖u‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
  have hsq : (√(T : ℝ)) ^ 2 = T := Real.sq_sqrt hTpos.le
  calc ‖u‖ ^ 2 / (2 * (B / (ρ * √T))) + B / (ρ * √T) / 2 * ∑ t ∈ range T, ‖v t ω‖ ^ 2
      ≤ B ^ 2 / (2 * (B / (ρ * √T))) + B / (ρ * √T) / 2 * (T * ρ ^ 2) := by gcongr
    _ = B * ρ * √T := by
        field_simp
        rw [hsq]
        ring

/-- **On a probability space, let $X,Y$ take values in a complete real inner product space.
If $X$ is strongly measurable for a sub-σ-algebra $\mathcal F$ and $Y$ and $\langle Y,X\rangle$
are integrable, then
$\mathbb E\langle Y,X\rangle=\mathbb E\langle X,\mathbb E[Y\mid\mathcal F]\rangle$.**

Source: derived here from the pull-out property for continuous bilinear maps. -/
theorem integral_inner_eq_integral_inner_condExp [CompleteSpace E] {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {X Y : Ω → E}
    (hX : StronglyMeasurable[m] X) (hY : Integrable Y μ)
    (hi : Integrable (fun ω => ⟪Y ω, X ω⟫) μ) :
    ∫ ω, ⟪Y ω, X ω⟫ ∂μ = ∫ ω, ⟪X ω, μ[Y | m] ω⟫ ∂μ := by
  have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) (m := m) hX (g := Y)
    (hi.congr (Filter.Eventually.of_forall fun ω => by
      change ⟪Y ω, X ω⟫ = innerSL ℝ (X ω) (Y ω)
      rw [innerSL_apply_apply, real_inner_comm])) hY
  rw [← integral_condExp hm]
  refine integral_congr_ae ?_
  have heq : μ[fun ω => ⟪Y ω, X ω⟫ | m] = μ[fun ω => innerSL ℝ (X ω) (Y ω) | m] := by
    congr 1
    funext ω
    rw [innerSL_apply_apply, real_inner_comm]
  rw [heq]
  filter_upwards [hpull] with ω hω
  rw [hω, innerSL_apply_apply]

-- A convex function on a finite-dimensional space is continuous.
private theorem continuous_of_convexOn [FiniteDimensional ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) : Continuous f :=
  continuousOn_univ.1 (hf.continuousOn isOpen_univ)

-- A continuous function of a bounded strongly measurable random vector is integrable.
private theorem integrable_comp_of_bounded [FiniteDimensional ℝ E] {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : E → ℝ} (hf : Continuous f) {X : Ω → E} (hX : StronglyMeasurable X)
    {R : ℝ} (hR : ∀ ω, ‖X ω‖ ≤ R) : Integrable (fun ω => f (X ω)) μ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    hf.continuousOn
  refine Integrable.of_bound (hf.comp_stronglyMeasurable hX).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω => hC _ ?_)
  simpa using hR ω

/-- **Let $E$ be a finite-dimensional real inner product space, $(\Omega, \mu)$ a probability space,
$f : E \to \mathbb R$ convex, $B, \rho > 0$ and $T \ge 1$. Let $v_t$ be strongly measurable random
vectors with $\|v_t\| \le \rho$, and $w_1 = 0$, $w_{t+1} = w_t - \eta v_t$ with
$\eta = B/(\rho\sqrt T)$. If, for each $t \le T$, some sub-σ-algebra $\mathcal F_t$ makes $w_t$
strongly measurable and $\mathbb E[v_t \mid \mathcal F_t]$ is almost surely a subgradient of $f$ at
$w_t$, then
every $u$ with $\|u\| \le B$ satisfies $\mathbb E[f(\bar w)] - f(u) \le B\rho/\sqrt T$ for the
average $\bar w = T^{-1} \sum_{t=1}^T w_t$.**

Source: in substance, S. Shalev-Shwartz and S. Ben-David, Understanding Machine Learning: From
Theory to Algorithms, Cambridge University Press (2014), §§14.3–14.3.1, Theorem 14.8. -/
theorem integral_average_sub_le [FiniteDimensional ℝ E] {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {B ρ : ℝ} (hB : 0 < B)
    (hρ : 0 < ρ) {T : ℕ} (hT : 0 < T) {v : ℕ → Ω → E} (hv : ∀ t, StronglyMeasurable (v t))
    (hvb : ∀ t ω, ‖v t ω‖ ≤ ρ) (m : ℕ → MeasurableSpace Ω) (hm : ∀ t, m t ≤ mΩ)
    (hwm : ∀ t < T, StronglyMeasurable[m t] (sgdIter (B / (ρ * √T)) v t))
    (hsub : ∀ t < T, ∀ᵐ ω ∂μ,
      μ[v t | m t] ω ∈ subgradients f (sgdIter (B / (ρ * √T)) v t ω))
    {u : E} (hu : ‖u‖ ≤ B) :
    ∫ ω, f ((T : ℝ)⁻¹ • ∑ t ∈ range T, sgdIter (B / (ρ * √T)) v t ω) ∂μ - f u ≤
      B * ρ / √T := by
  set η := B / (ρ * √T) with hηdef
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hsqrt : 0 < √(T : ℝ) := Real.sqrt_pos.2 hTpos
  have hη : 0 < η := by positivity
  set w := sgdIter η v with hw
  have hwsm : ∀ t, StronglyMeasurable (w t) := stronglyMeasurable_sgdIter η hv
  have hwb : ∀ t ω, ‖w t ω‖ ≤ t * (η * ρ) := fun t ω => norm_sgdIter_le hη.le fun s _ => hvb s ω
  have hfc := continuous_of_convexOn hf
  -- integrability
  have hfw : ∀ t, Integrable (fun ω => f (w t ω)) μ := fun t =>
    integrable_comp_of_bounded hfc (hwsm t) (hwb t)
  have hinner_int : ∀ t, Integrable (fun ω => ⟪v t ω, w t ω - u⟫) μ := by
    intro t
    refine Integrable.of_bound (((hv t).inner ((hwsm t).sub stronglyMeasurable_const))
      ).aestronglyMeasurable (ρ * (t * (η * ρ) + ‖u‖)) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul (hvb t ω) ((norm_sub_le _ _).trans
      (add_le_add (hwb t ω) le_rfl)) (norm_nonneg _) hρ.le)
  -- the expected alignment of each step bounds the expected gap of the objective
  have hstep : ∀ t < T, ∫ ω, (f (w t ω) - f u) ∂μ ≤ ∫ ω, ⟪v t ω, w t ω - u⟫ ∂μ := by
    intro t ht
    have hF : StronglyMeasurable[m t] (fun ω => w t ω - u) :=
      (hwm t ht).sub stronglyMeasurable_const
    have hcond : ∫ ω, ⟪v t ω, w t ω - u⟫ ∂μ = ∫ ω, ⟪w t ω - u, μ[v t | m t] ω⟫ ∂μ :=
      integral_inner_eq_integral_inner_condExp (hm t) hF
        (Integrable.of_bound (hv t).aestronglyMeasurable ρ (Filter.Eventually.of_forall (hvb t)))
        (hinner_int t)
    rw [hcond]
    refine integral_mono_ae ((hfw t).sub (integrable_const _)) ?_ ?_
    · have := (integrable_condExp (m := m t) (f := v t) (μ := μ))
      refine Integrable.mono' (g := fun ω => (t * (η * ρ) + ‖u‖) * ‖μ[v t | m t] ω‖)
        (this.norm.const_mul _) ?_ (Filter.Eventually.of_forall fun ω => ?_)
      · exact (((hwsm t).sub stronglyMeasurable_const).aestronglyMeasurable.inner
          (stronglyMeasurable_condExp.mono (hm t)).aestronglyMeasurable)
      · rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          ((norm_sub_le _ _).trans (add_le_add (hwb t ω) le_rfl)) (norm_nonneg _))
    · filter_upwards [hsub t ht] with ω hω
      have := hω u
      have hneg : ⟪w t ω - u, μ[v t | m t] ω⟫ = -⟪μ[v t | m t] ω, u - w t ω⟫ := by
        rw [real_inner_comm, ← inner_neg_right, neg_sub]
      rw [hneg]
      linarith
  -- pathwise bound on the total alignment
  have hpath : ∀ ω, ∑ t ∈ range T, ⟪v t ω, w t ω - u⟫ ≤ B * ρ * √T := fun ω =>
    sum_inner_sgdIter_sub_le hB hρ hT v (fun t _ => hvb t) ω hu
  -- Jensen for the average iterate
  have hjensen : ∀ ω, f ((T : ℝ)⁻¹ • ∑ t ∈ range T, w t ω) ≤
      (T : ℝ)⁻¹ * ∑ t ∈ range T, f (w t ω) := by
    intro ω
    have h := hf.map_sum_le (t := range T) (w := fun _ => (T : ℝ)⁻¹) (p := fun t => w t ω)
      (fun _ _ => by positivity) (by simp [hTpos.ne']) (fun _ _ => Set.mem_univ _)
    simpa only [smul_eq_mul, ← mul_sum, ← smul_sum] using h
  have havg_int : Integrable (fun ω => f ((T : ℝ)⁻¹ • ∑ t ∈ range T, w t ω)) μ := by
    refine integrable_comp_of_bounded hfc
      ((Finset.stronglyMeasurable_fun_sum (range T) fun t _ => hwsm t).const_smul _)
      (R := T * (η * ρ)) fun ω => ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (T : ℝ)⁻¹ * ‖∑ t ∈ range T, w t ω‖ ≤ (T : ℝ)⁻¹ * ∑ _t ∈ range T, T * (η * ρ) := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun t ht => ?_))
            (by positivity)
          refine (hwb t ω).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
          exact_mod_cast (mem_range.1 ht).le
      _ = T * (η * ρ) := by
          rw [sum_const, card_range, nsmul_eq_mul]
          field_simp
  have h1 : ∫ ω, f ((T : ℝ)⁻¹ • ∑ t ∈ range T, w t ω) ∂μ ≤
      ∫ ω, (T : ℝ)⁻¹ * ∑ t ∈ range T, f (w t ω) ∂μ :=
    integral_mono havg_int ((integrable_finsetSum _ fun t _ => hfw t).const_mul _) hjensen
  rw [integral_const_mul, integral_finsetSum _ fun t _ => hfw t] at h1
  have h2 : ∑ t ∈ range T, ∫ ω, f (w t ω) ∂μ ≤ B * ρ * √T + T * f u := by
    have hsplit : ∀ t ∈ range T,
        ∫ ω, f (w t ω) ∂μ = ∫ ω, (f (w t ω) - f u) ∂μ + f u := fun t _ => by
      rw [integral_sub (hfw t) (integrable_const _)]
      simp
    rw [sum_congr rfl hsplit, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    have h3 : ∑ t ∈ range T, ∫ ω, (f (w t ω) - f u) ∂μ ≤
        ∫ ω, ∑ t ∈ range T, ⟪v t ω, w t ω - u⟫ ∂μ := by
      rw [integral_finsetSum _ fun t _ => hinner_int t]
      exact sum_le_sum fun t ht => hstep t (mem_range.1 ht)
    have h4 : ∫ ω, ∑ t ∈ range T, ⟪v t ω, w t ω - u⟫ ∂μ ≤ B * ρ * √T := by
      calc _ ≤ ∫ _ω, B * ρ * √T ∂μ :=
            integral_mono (integrable_finsetSum _ fun t _ => hinner_int t) (integrable_const _)
              hpath
        _ = B * ρ * √T := by simp
    linarith
  have hfinal : (T : ℝ)⁻¹ * (B * ρ * √T + T * f u) = B * ρ / √T + f u := by
    have key : B * ρ * √T / T = B * ρ / √T := by
      rw [div_eq_div_iff hTpos.ne' hsqrt.ne', mul_assoc, Real.mul_self_sqrt hTpos.le]
    rw [mul_add, inv_mul_eq_div, inv_mul_cancel_left₀ hTpos.ne', key]
  have h5 : (T : ℝ)⁻¹ * ∑ t ∈ range T, ∫ ω, f (w t ω) ∂μ ≤
      (T : ℝ)⁻¹ * (B * ρ * √T + T * f u) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

/-- **Let $E$ be a finite-dimensional real inner product space, $(\Omega, \mu)$ a probability space,
$f : E \to \mathbb R$ convex, $B, \rho > 0$ and $T \ge 1$. Let $v_t$ be strongly measurable random
vectors with $\|v_t\| \le \rho$, and $w_1 = 0$, $w_{t+1} = w_t - \eta v_t$ with
$\eta = B/(\rho\sqrt T)$. If $\mathbb E[v_t \mid w_t]$ is almost surely a subgradient of $f$ at
$w_t$ for each $t \le T$, then every deterministic $u$ with $\|u\| \le B$ satisfies
$\mathbb E[f(\bar w)] - f(u) \le B\rho/\sqrt T$ for the average
$\bar w = T^{-1} \sum_{t=1}^T w_t$.** The radius restricts the comparator, not the iterates.

Source: in substance, S. Shalev-Shwartz and S. Ben-David, Understanding Machine Learning: From
Theory to Algorithms, Cambridge University Press (2014), §§14.3–14.3.1, Theorem 14.8. -/
theorem integral_average_sub_le_of_condExp_iterate [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {B ρ : ℝ} (hB : 0 < B) (hρ : 0 < ρ) {T : ℕ}
    (hT : 0 < T) {v : ℕ → Ω → E} (hv : ∀ t, StronglyMeasurable (v t))
    (hvb : ∀ t ω, ‖v t ω‖ ≤ ρ)
    (hsub : ∀ t < T, ∀ᵐ ω ∂μ,
      μ[v t | MeasurableSpace.comap (sgdIter (B / (ρ * √T)) v t) inferInstance] ω ∈
        subgradients f (sgdIter (B / (ρ * √T)) v t ω))
    {u : E} (hu : ‖u‖ ≤ B) :
    ∫ ω, f ((T : ℝ)⁻¹ • ∑ t ∈ range T, sgdIter (B / (ρ * √T)) v t ω) ∂μ - f u ≤
      B * ρ / √T :=
  integral_average_sub_le hf hB hρ hT hv hvb _
    (fun t => (stronglyMeasurable_sgdIter _ hv t).measurable.comap_le)
    (fun _ _ => (comap_measurable _).stronglyMeasurable) hsub hu

end CSLibExt.MachineLearning.UnprojectedSGD
