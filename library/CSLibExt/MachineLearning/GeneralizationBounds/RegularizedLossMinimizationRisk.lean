/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GeneralizationBounds.RegularizedLossMinimization
import CSLibExt.MachineLearning.GeneralizationBounds.ExpectedGeneralizationError

/-!
# The expected risk of regularized loss minimization

Let $\nu$ be a probability law on the examples, $W$ a real inner product space of hypotheses and
$\ell(w, z)$ a loss, measurable in $z$, convex and $\rho$-Lipschitz in $w$ with $\rho \ge 0$, whose
values at $w = 0$ are integrable. Write $L_\nu(w)$ for the expected loss of $w$ under $\nu$ and
$L_S(w)$ for its mean over a sample $S$ of $m \ge 1$ examples, drawn independently from $\nu$. For
$\lambda > 0$, let $A$ return on every sample $S$ a minimizer of
$L_S(w) + \lambda \lVert w \rVert^2$, with $(S, z) \mapsto \ell(A(S), z)$ measurable. Its stability
with rate $2\rho^2/(\lambda m)$ bounds the expected gap between risk and empirical risk, and the
empirical risk of $A(S)$ is at most the regularized empirical risk of every $w$, so
$\mathbb{E}_S[L_\nu(A(S))] \le L_\nu(w) + \lambda \lVert w \rVert^2 + 2\rho^2/(\lambda m)$. When
$\rho > 0$ and $B > 0$, with $\lambda = \frac{\rho}{B} \sqrt{2/m}$ and $\lVert w \rVert \le B$, the
bound is $L_\nu(w) + \rho B \sqrt{8/m}$.

* `integral_risk_le_of_isMinOn_regularized`: the bound.
* `integral_risk_le_of_isMinOn_regularized_of_norm_le`: its tuned form.

The expected gap is bounded by `IsOnAverageReplaceOneStable.integral_risk_sub_empiricalRisk_le` and
the stability `isOnAverageReplaceOneStable_regularized`; the minimizers lie in the ball of radius
$\rho/\lambda$, which makes the losses of the outputs integrable.

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*,
  Cambridge University Press, 2014, Corollary 13.8.
-/

@[expose] public section

namespace CSLibExt.MachineLearning.GeneralizationBounds

open MeasureTheory

variable {W 𝒵 : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [MeasurableSpace 𝒵]

omit [InnerProductSpace ℝ W] [MeasurableSpace 𝒵] in
-- the loss at a hypothesis of norm at most `ρ / λ` is dominated by the loss at `0`
private theorem abs_loss_le {ℓ : W → 𝒵 → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hlip : ∀ z w w', |ℓ w z - ℓ w' z| ≤ ρ * ‖w - w'‖) {lam : ℝ} {w : W} (hw : ‖w‖ ≤ ρ / lam)
    (z : 𝒵) : |ℓ w z| ≤ |ℓ 0 z| + ρ * (ρ / lam) := by
  have h := hlip z w 0
  rw [sub_zero] at h
  have := abs_sub_abs_le_abs_sub (ℓ w z) (ℓ 0 z)
  nlinarith [mul_le_mul_of_nonneg_left hw hρ]

-- the example at a variable index, as a measurable function of the sample and the index
private theorem measurable_eval_index {m : ℕ} :
    Measurable fun x : (Fin m → 𝒵) × 𝒵 × Fin m × Unit ↦ x.1 x.2.2.1 := by
  have h : Measurable fun p : (Fin m → 𝒵) × Fin m ↦ p.1 p.2 :=
    measurable_from_prod_countable_left fun i ↦ measurable_pi_apply i
  exact h.comp (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd)))

-- the sample with one example replaced, as a measurable function of the sample, the example and
-- the index
private theorem measurable_update_index {m : ℕ} :
    Measurable fun x : (Fin m → 𝒵) × 𝒵 × Fin m × Unit ↦ Function.update x.1 x.2.2.1 x.2.1 := by
  have h : Measurable fun p : ((Fin m → 𝒵) × 𝒵) × Fin m ↦
      Function.update p.1.1 p.2 p.1.2 :=
    measurable_from_prod_countable_left fun i ↦ measurable_update' (a := i)
  exact h.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
    (measurable_fst.comp (measurable_snd.comp measurable_snd)))

/-- **Expected risk of regularized loss minimization. For a probability law $\nu$ on the examples, a
real inner product space $W$ of hypotheses, losses $\ell(w, z)$ measurable in $z$, convex and
$\rho$-Lipschitz in $w$ with $\rho \ge 0$ and $\ell(0, \cdot)$ integrable, $m \ge 1$, $\lambda > 0$
and an algorithm $A$ that returns on every sample $S$ a minimizer of
$L_S(w) + \lambda \lVert w \rVert^2$, with $(S, z) \mapsto \ell(A(S), z)$ measurable: for every
hypothesis $w$ the expected risk $\mathbb{E}_{S \sim \nu^m}[L_\nu(A(S))]$ is at most
$L_\nu(w) + \lambda \lVert w \rVert^2 + 2\rho^2 / (\lambda m)$, with $L_\nu$ the risk under $\nu$:**
$$
\mathbb{E}_{S \sim \nu^m}[L_\nu(A(S))] \le
L_\nu(w) + \lambda \lVert w \rVert^2 + \frac{2\rho^2}{\lambda m}.
$$

Source: S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
Algorithms*, Cambridge University Press, 2014, Corollary 13.8, in substance. -/
theorem integral_risk_le_of_isMinOn_regularized {m : ℕ} [NeZero m] (ν : Measure 𝒵)
    [IsProbabilityMeasure ν] {ℓ : W → 𝒵 → ℝ} (hconv : ∀ z, ConvexOn ℝ Set.univ fun w ↦ ℓ w z)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hlip : ∀ z w w', |ℓ w z - ℓ w' z| ≤ ρ * ‖w - w'‖) {lam : ℝ}
    (hlam : 0 < lam) {A : (Fin m → 𝒵) → W}
    (hA : ∀ S, IsMinOn (fun w ↦ empiricalRisk ℓ S w + lam * ‖w‖ ^ 2) Set.univ (A S))
    (hmeas : Measurable fun p : (Fin m → 𝒵) × 𝒵 ↦ ℓ (A p.1) p.2)
    (hℓ : ∀ w, Measurable fun z ↦ ℓ w z) (h0 : Integrable (fun z ↦ ℓ 0 z) ν) (w : W) :
    ∫ S, risk ℓ ν (A S) ∂(Measure.pi fun _ : Fin m ↦ ν) ≤
      risk ℓ ν w + lam * ‖w‖ ^ 2 + 2 * ρ ^ 2 / (lam * m) := by
  set P := Measure.pi fun _ : Fin m ↦ ν
  set C := ρ * (ρ / lam)
  have hnorm : ∀ S, ‖A S‖ ≤ ρ / lam := fun S ↦ norm_le_of_isMinOn_regularized hρ hlip hlam (hA S)
  have hbd : ∀ S z, |ℓ (A S) z| ≤ |ℓ 0 z| + C := fun S z ↦ abs_loss_le hρ hlip (hnorm S) z
  have hint_w : ∀ v : W, Integrable (fun z ↦ ℓ v z) ν := fun v ↦ by
    refine Integrable.mono' (h0.abs.add (integrable_const (ρ * ‖v‖))) (hℓ v).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    have h := hlip z v 0
    rw [sub_zero] at h
    rw [Real.norm_eq_abs]
    have := abs_sub_abs_le_abs_sub (ℓ v z) (ℓ 0 z)
    simp only [Pi.add_apply]
    linarith
  -- the coordinates of the sample
  have hcoord : ∀ (g : 𝒵 → ℝ), Integrable g ν → ∀ i : Fin m, Integrable (fun S ↦ g (S i)) P :=
    fun g hg i ↦ integrable_comp_eval (μ := fun _ : Fin m ↦ ν) hg
  -- the risk of the output
  have hrisk_meas : StronglyMeasurable fun S ↦ risk ℓ ν (A S) :=
    hmeas.stronglyMeasurable.integral_prod_right'
  have hrisk_int : Integrable (fun S ↦ risk ℓ ν (A S)) P := by
    refine Integrable.of_bound hrisk_meas.aestronglyMeasurable (∫ z, |ℓ 0 z| ∂ν + C)
      (ae_of_all _ fun S ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |risk ℓ ν (A S)| ≤ ∫ z, |ℓ (A S) z| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ z, (|ℓ 0 z| + C) ∂ν := integral_mono (hint_w (A S)).abs
          (h0.abs.add (integrable_const C)) (hbd S)
      _ = ∫ z, |ℓ 0 z| ∂ν + C := by rw [integral_add h0.abs (integrable_const C)]; simp
  -- the empirical risk of the output
  have hloss_int : ∀ i : Fin m, Integrable (fun S ↦ ℓ (A S) (S i)) P := fun i ↦ by
    refine Integrable.mono' ((hcoord _ h0.abs i).add (integrable_const C)) ?_
      (ae_of_all _ fun S ↦ by rw [Real.norm_eq_abs]; exact hbd S (S i))
    exact (hmeas.comp (measurable_id.prodMk (measurable_pi_apply i))).aestronglyMeasurable
  have hemp_int : Integrable (fun S ↦ empiricalRisk ℓ S (A S)) P := by
    unfold empiricalRisk
    exact (integrable_finsetSum _ fun i _ ↦ hloss_int i).const_mul _
  -- stability bounds the expected gap
  have hstab := isOnAverageReplaceOneStable_regularized hconv hρ hlip hlam hA
  set μ := P.prod (ν.prod ((ProbabilityTheory.uniformOn (Set.univ : Set (Fin m))).prod
    (Measure.dirac ())))
  have hdom : Integrable (fun x : (Fin m → 𝒵) × 𝒵 × Fin m × Unit ↦
      ∑ j, |ℓ 0 (x.1 j)| + C) μ := by
    refine (integrable_finsetSum _ fun j _ ↦ ?_).add (integrable_const C)
    exact (hcoord _ h0.abs j).comp_fst _
  have hrep : Integrable (fun x : (Fin m → 𝒵) × 𝒵 × Fin m × Unit ↦
      ℓ (A (Function.update x.1 x.2.2.1 x.2.1)) (x.1 x.2.2.1)) μ := by
    refine Integrable.mono' hdom
      (hmeas.comp (measurable_update_index.prodMk measurable_eval_index)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (hbd _ _).trans (add_le_add_left ?_ C)
    exact Finset.single_le_sum (f := fun j ↦ |ℓ 0 (x.1 j)|) (fun j _ ↦ abs_nonneg _)
      (Finset.mem_univ x.2.2.1)
  have horig : Integrable (fun x : (Fin m → 𝒵) × 𝒵 × Fin m × Unit ↦
      ℓ (A x.1) (x.1 x.2.2.1)) μ := by
    refine Integrable.mono' hdom
      (hmeas.comp (measurable_fst.prodMk measurable_eval_index)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (hbd _ _).trans (add_le_add_left ?_ C)
    exact Finset.single_le_sum (f := fun j ↦ |ℓ 0 (x.1 j)|) (fun j _ ↦ abs_nonneg _)
      (Finset.mem_univ x.2.2.1)
  have hgap := hstab.integral_risk_sub_empiricalRisk_le ν hrep horig
  have hemp_meas : Measurable fun S ↦ empiricalRisk ℓ S (A S) := by
    unfold empiricalRisk
    exact (Finset.measurable_sum _ fun i _ ↦
      hmeas.comp (measurable_id.prodMk (measurable_pi_apply i))).const_mul _
  have hgap' : ∫ S, (risk ℓ ν (A S) - empiricalRisk ℓ S (A S)) ∂P ≤ 2 * ρ ^ 2 / (lam * m) := by
    rw [Measure.prod_dirac, integral_map (φ := fun x : Fin m → 𝒵 ↦ (x, ()))
      (by fun_prop) ?_] at hgap
    · exact hgap
    · exact ((hrisk_meas.measurable.sub hemp_meas).comp measurable_fst).aestronglyMeasurable
  -- the empirical risk of the output is at most the regularized empirical risk of `w`
  have hpt : ∀ S, empiricalRisk ℓ S (A S) ≤ empiricalRisk ℓ S w + lam * ‖w‖ ^ 2 := fun S ↦ by
    have h : empiricalRisk ℓ S (A S) + lam * ‖A S‖ ^ 2 ≤ empiricalRisk ℓ S w + lam * ‖w‖ ^ 2 :=
      hA S (Set.mem_univ w)
    nlinarith [mul_nonneg hlam.le (sq_nonneg ‖A S‖)]
  have hempw : ∫ S, empiricalRisk ℓ S w ∂P = risk ℓ ν w :=
    integral_empiricalRisk_pi (hint_w w)
  have hempw_int : Integrable (fun S ↦ empiricalRisk ℓ S w) P := by
    unfold empiricalRisk
    exact (integrable_finsetSum _ fun i _ ↦ hcoord _ (hint_w w) i).const_mul _
  have hsplit : ∫ S, risk ℓ ν (A S) ∂P =
      ∫ S, empiricalRisk ℓ S (A S) ∂P + ∫ S, (risk ℓ ν (A S) - empiricalRisk ℓ S (A S)) ∂P := by
    rw [integral_sub hrisk_int hemp_int]
    ring
  have hle : ∫ S, empiricalRisk ℓ S (A S) ∂P ≤ risk ℓ ν w + lam * ‖w‖ ^ 2 := by
    calc ∫ S, empiricalRisk ℓ S (A S) ∂P ≤ ∫ S, (empiricalRisk ℓ S w + lam * ‖w‖ ^ 2) ∂P :=
          integral_mono hemp_int (hempw_int.add (integrable_const _)) hpt
      _ = risk ℓ ν w + lam * ‖w‖ ^ 2 := by
          rw [integral_add hempw_int (integrable_const _), hempw]
          simp
  linarith

/-- **Tuned expected risk of regularized loss minimization. Let $\nu$ be a probability law on the
examples, $W$ a real inner product space, and $\ell(w,z)$ a loss measurable in $z$, convex and
$\rho$-Lipschitz in $w$, with $\rho > 0$ and $\ell(0,\cdot)$ integrable. Let $B > 0$ and $m \ge 1$,
and put $\lambda = \frac{\rho}{B}\sqrt{2/m}$. Let $A$ return on every sample $S$ a minimizer of
$L_S(v)+\lambda\lVert v\rVert^2$, with $(S,z) \mapsto \ell(A(S),z)$ measurable. Write $L_S$ for the
empirical mean of the loss on $S$ and $L_\nu$ for its expectation under $\nu$. Then every hypothesis
$w$ with $\lVert w \rVert \le B$ satisfies
$\mathbb{E}_{S \sim \nu^m}[L_\nu(A(S))] \le L_\nu(w) + \rho B \sqrt{8/m}$.**

Source: S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
Algorithms*, Cambridge University Press, 2014, Corollary 13.8, in substance. -/
theorem integral_risk_le_of_isMinOn_regularized_of_norm_le {m : ℕ} [NeZero m] (ν : Measure 𝒵)
    [IsProbabilityMeasure ν] {ℓ : W → 𝒵 → ℝ} (hconv : ∀ z, ConvexOn ℝ Set.univ fun w ↦ ℓ w z)
    {ρ : ℝ} (hρ : 0 < ρ) (hlip : ∀ z w w', |ℓ w z - ℓ w' z| ≤ ρ * ‖w - w'‖) {B : ℝ}
    (hB : 0 < B) {A : (Fin m → 𝒵) → W}
    (hA : ∀ S, IsMinOn (fun w ↦ empiricalRisk ℓ S w + ρ / B * √(2 / m) * ‖w‖ ^ 2) Set.univ (A S))
    (hmeas : Measurable fun p : (Fin m → 𝒵) × 𝒵 ↦ ℓ (A p.1) p.2)
    (hℓ : ∀ w, Measurable fun z ↦ ℓ w z) (h0 : Integrable (fun z ↦ ℓ 0 z) ν) {w : W}
    (hw : ‖w‖ ≤ B) :
    ∫ S, risk ℓ ν (A S) ∂(Measure.pi fun _ : Fin m ↦ ν) ≤ risk ℓ ν w + ρ * B * √(8 / m) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne m))
  set s := √(2 / m)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = 2 / m := Real.sq_sqrt (by positivity)
  have hlam : 0 < ρ / B * s := by positivity
  refine (integral_risk_le_of_isMinOn_regularized ν hconv hρ.le hlip hlam hA hmeas hℓ h0 w).trans ?_
  have h8 : √(8 / m) = 2 * s := by
    rw [show (8 : ℝ) / m = 2 ^ 2 * (2 / m) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h8]
  have hw2 : ‖w‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hw 2
  have h1 : ρ / B * s * ‖w‖ ^ 2 ≤ ρ * B * s := by
    calc ρ / B * s * ‖w‖ ^ 2 ≤ ρ / B * s * B ^ 2 := by gcongr
      _ = ρ * B * s := by field_simp
  have h2 : 2 * ρ ^ 2 / (ρ / B * s * m) = ρ * B * s := by
    have hsm : s * m = 2 / s := by
      have h : s ^ 2 * m = 2 := by rw [hs2]; field_simp
      field_simp
      nlinarith [h]
    rw [show ρ / B * s * m = ρ / B * (s * m) by ring, hsm]
    field_simp
  linarith

end CSLibExt.MachineLearning.GeneralizationBounds
