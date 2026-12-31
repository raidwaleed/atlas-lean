/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.WeakSystem
public import MathlibExt.Analysis.FractalUncertainty.SquareMass
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Energy inequality for a weakly closed form

The integrated regularization errors vanish quadratically with the tolerance. For the
left side, truncate each energy density by the limiting density before passing to the
limit, so that no uniform bound on the derivatives of the potential is needed.
-/

open MeasureTheory Filter Topology
open scoped ContDiff

namespace FractalUncertainty

private lemma limit_integral_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} {u : ℕ → X → ℝ} {b : ℕ → ℝ} {B : ℝ}
    (hi : Integrable f μ) (hn : ∀ x, 0 ≤ f x) (hu : ∀ n, Integrable (u n) μ)
    (hp : ∀ n x, 0 ≤ u n x) (hl : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 (f x)))
    (hb : Tendsto b atTop (𝓝 B)) (he : ∀ n, (∫ x, u n x ∂μ) ≤ b n) :
    (∫ x, f x ∂μ) ≤ B := by
  have hm (n) : Integrable (fun x ↦ min (u n x) (f x)) μ := (hu n).inf hi
  have ht : Tendsto (fun n ↦ ∫ x, min (u n x) (f x) ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence f (fun n ↦ (hm n).aestronglyMeasurable)
      hi (fun n ↦ Eventually.of_forall fun x ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (le_min (hp n x) (hn x))]
      exact min_le_right _ _
    filter_upwards [hl] with x hx
    simpa only [min_self] using hx.min (tendsto_const_nhds (x := f x))
  exact le_of_tendsto_of_tendsto ht hb (Eventually.of_forall fun n ↦
    (integral_mono (hm n) (hu n) fun _ ↦ min_le_left _ _).trans (he n))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type} [Fintype ι] {μ : Measure (E × E)}
  [μ.IsAddHaarMeasure] {Φ a : E × E → ℝ} {ε : ℝ} {e : OrthonormalBasis ι ℝ E}
  {q : ι → E × E → ℂ} {g : E × E → ℂ}

private lemma regularizer_limit (r : ∀ n : ℕ, Regularizer Φ (1 / (n + 1 : ℝ)))
    (hg : MemLp g 2 μ) : ∀ᵐ x ∂μ, Tendsto (fun n ↦ (r n).apply μ g x) atTop (𝓝 (g x)) := by
  have hr : Tendsto (fun n ↦ (r n).bump.rOut) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n ↦ (r n).bump.rOut_pos.le)
      (fun n ↦ (r n).radius)
  have hc := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := fun n ↦ (r n).bump) hr (Eventually.of_forall fun n ↦ (r n).ratio)
    (hg.locallyIntegrable (by norm_num))
  filter_upwards [hc] with x hx
  refine hx.congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop ‖x‖)]
    with n hn
  have h : (r n).cut x = 1 := (r n).one x (by simp only [one_div, inv_inv]; linarith)
  simp only [Regularizer.apply, h, Complex.ofReal_one, one_mul, localMean]

namespace WeakSystem

private lemma regularized_energy (h : WeakSystem μ Φ e q g) (hΦ : ContDiff ℝ ∞ Φ)
    (ha : ∀ z, 0 ≤ a z) (hl : ∀ z v, a z * radiusSq v ≤ tracePair Φ z v)
    (hε : 0 < ε) (r : Regularizer Φ ε) :
    (∫ z, a z * ∑ i, ‖r.apply μ (q i) z‖ ^ 2 ∂μ) ≤
      2 * mass μ g + (3 * ε) ^ 2 * (6 * Fintype.card ι * ∑ i, mass μ (q i)) := by
  let u := fun i ↦ r.apply μ (q i)
  have hu (i) : IsTest (u i) := r.test ((h.vec i).locallyIntegrable (by norm_num))
  let f := fun i x ↦ (3 * ε) ^ 2 * squareMean μ r.bump (q i) x
  have hi (i) : Integrable (f i) μ := (squareMean_integrable r.bump (h.vec i)).const_mul _
  have he (i) : (∫ x, f i x ∂μ) = (3 * ε) ^ 2 * mass μ (q i) := by
    unfold f
    rw [integral_const_mul, integral_squareMean _ (h.vec i)]
    rfl
  have hg := squareMean_integrable r.bump h.rhs
  have hs : Integrable (fun z ↦ ∑ i, f i z) μ := integrable_finsetSum _ fun i _ ↦ hi i
  have hd : mass μ (divergence Φ e u) ≤
      2 * (Fintype.card ι * ∑ i, (3 * ε) ^ 2 * mass μ (q i) + mass μ g) := by
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (((hs.const_mul (Fintype.card ι : ℝ)).add hg).const_mul 2)
      (Eventually.of_forall (h.divergence_bound hΦ hε r))).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add (hs.const_mul _) hg, integral_const_mul,
      integral_finsetSum _ (fun i _ ↦ hi i), integral_squareMean _ h.rhs]
    simp only [he, mass]
  have hc (i j) : mass μ (curl Φ e u i j) ≤
      2 * ((3 * ε) ^ 2 * mass μ (q j) + (3 * ε) ^ 2 * mass μ (q i)) := by
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (((hi j).add (hi i)).const_mul 2)
      (Eventually.of_forall (h.curl_bound hΦ hε r i j))).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add (hi j) (hi i), he, he]
  refine (energy_test (μ := μ) hΦ ha hl e hu).trans ?_
  refine (add_le_add hd (Finset.sum_le_sum fun i _ ↦
    Finset.sum_le_sum fun j _ ↦ hc i j)).trans_eq ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

/-- For smooth `Φ` with trace bounded below by `a` times squared length and continuous
`0 ≤ a ≤ 1`, any weakly closed `L²` form with weak backward divergence `g ∈ L²` has
`a`-weighted square mass at most twice the square mass of `g`. -/
public theorem energy (h : WeakSystem μ Φ e q g) (hΦ : ContDiff ℝ ∞ Φ)
    (hc : Continuous a) (ha : ∀ z, 0 ≤ a z) (ha' : ∀ z, a z ≤ 1)
    (hl : ∀ z v, a z * radiusSq v ≤ tracePair Φ z v) :
    (∫ z, a z * ∑ i, ‖q i z‖ ^ 2 ∂μ) ≤ 2 * mass μ g := by
  let ε := fun n : ℕ ↦ 1 / (n + 1 : ℝ)
  have hp (n) : 0 < ε n := by unfold ε; positivity
  let r := fun n ↦ (Regularizer.exists_of_smooth hΦ (hp n)).some
  let u := fun n i ↦ (r n).apply μ (q i)
  have hi (v : ι → E × E → ℂ) (hv : ∀ i, MemLp (v i) 2 μ) :
      Integrable (fun z ↦ a z * ∑ i, ‖v i z‖ ^ 2) μ := by
    refine (integrable_finsetSum _ (fun i _ ↦ (hv i).norm.integrable_sq)).bdd_mul (c := 1)
      hc.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (ha z)]
    exact ha' z
  have hn (v : ι → E × E → ℂ) (z) : 0 ≤ a z * ∑ i, ‖v i z‖ ^ 2 :=
    mul_nonneg (ha z) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine limit_integral_le (hi q h.vec) (hn q) (fun n ↦ hi (u n) fun i ↦
    ((r n).test ((h.vec i).locallyIntegrable (by norm_num))).memLp) (fun n ↦ hn (u n))
    ?_ ?_ (fun n ↦ h.regularized_energy hΦ ha hl (hp n) (r n))
  · have ht : ∀ᵐ z ∂μ, ∀ i, Tendsto (fun n ↦ u n i z) atTop (𝓝 (q i z)) :=
      ae_all_iff.mpr fun i ↦ regularizer_limit r (h.vec i)
    filter_upwards [ht] with z hz
    exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ ↦ (hz i).norm.pow 2)
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero]
    using (((ht.const_mul 3).pow 2).mul_const
      (6 * Fintype.card ι * ∑ i, mass μ (q i))).const_add (2 * mass μ g)

end WeakSystem
end FractalUncertainty
