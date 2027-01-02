/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.PoissonDirichlet
import MathlibExt.Probability.Distributions.GaussianL2Limit
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Korn and Poincaré estimates for zero boundary values

In the crossed derivative term it suffices to approximate just the second component by
interior tests. The other component is differentiated only in the weak sense.
-/

namespace MathlibExt.Analysis.PDE.KornZero

open MeasureTheory Filter Topology Set
open scoped ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)

variable {d : ℕ} {Ω : Set (E d)}
local notation "μ" => volume.restrict Ω

/-- A scalar field and prescribed gradient are simultaneous `L²(Ω)` limits of interior
compact smooth tests and their derivatives. The gradient is part of the data. -/
@[expose] public def ZeroTrace (Ω : Set (E d)) (u : E d → ℝ) (G : Fin d → E d → ℝ) : Prop :=
  ∃ φ : ℕ → E d → ℝ, (∀ k, IsTestFunctionOn Ω (φ k)) ∧
    Tendsto (fun k => eLpNorm (φ k - u) 2 (volume.restrict Ω)) atTop (𝓝 0) ∧
    ∀ i, Tendsto (fun k => eLpNorm (partialDeriv i (φ k) - G i) 2
      (volume.restrict Ω)) atTop (𝓝 0)

/-- Simultaneous interior approximation in value and gradient is preserved by subtraction. -/
public theorem ZeroTrace.sub {u v : E d → ℝ} {G H : Fin d → E d → ℝ}
    (hu : ZeroTrace Ω u G) (hv : ZeroTrace Ω v H) : ZeroTrace Ω (u - v) (G - H) := by
  obtain ⟨φ, hp, h₁, h₂⟩ := hu
  obtain ⟨ψ, hq, h₃, h₄⟩ := hv
  have hlim {a b : ℕ → E d → ℝ} {x y : E d → ℝ}
      (h : Tendsto (fun k => eLpNorm (a k - x) 2 μ) atTop (𝓝 0))
      (h' : Tendsto (fun k => eLpNorm (b k - y) 2 μ) atTop (𝓝 0)) :
      Tendsto (fun k => eLpNorm (a k - b k - (x - y)) 2 μ) atTop (𝓝 0) := by
    have ht := h.add h'
    rw [zero_add] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => bot_le) fun k => ?_
    rw [sub_sub_sub_comm]
    exact eLpNorm_sub_le (by norm_num)
  refine ⟨fun k => φ k - ψ k, fun k => ⟨(hp k).1.sub (hq k).1,
    (hp k).2.1.sub (hq k).2.1, ?_⟩, hlim h₁ h₃, fun i => ?_⟩
  · intro x hx
    by_contra hn
    have ha := notMem_tsupport_iff_eventuallyEq.mp (fun h => hn ((hp k).2.2 h))
    have hb := notMem_tsupport_iff_eventuallyEq.mp (fun h => hn ((hq k).2.2 h))
    exact notMem_tsupport_iff_eventuallyEq.mpr (by simpa using ha.sub hb) hx
  · have he (k) : partialDeriv i (φ k - ψ k) = partialDeriv i (φ k) - partialDeriv i (ψ k) := by
      funext x
      rw [partialDeriv, fderiv_sub ((hp k).1.differentiable (by simp) x)
        ((hq k).1.differentiable (by simp) x)]
      rfl
    simp_rw [he]
    exact hlim (h₂ i) (h₄ i)

/-- For a square-integrable `u` and its square-integrable weak partials `G` with simultaneous
interior approximation on an open set in the closed ball of radius `R ≥ 0` about zero,
any one coordinate controls the squared norm of `u` with factor `4 R²`. -/
public theorem poincare (ho : IsOpen Ω) {R : ℝ} (hR : 0 ≤ R) (hb : ∀ x ∈ Ω, ‖x‖ ≤ R)
    {u : E d → ℝ} {G : Fin d → E d → ℝ} (hu : MemLp u 2 μ) (hg : ∀ i, MemLp (G i) 2 μ)
    (hw : ∀ i, IsWeakPartialDerivOn Ω i u (G i)) (ha : ZeroTrace Ω u G) (i : Fin d) :
    (∫ x in Ω, u x ^ 2) ≤ 4 * R ^ 2 * ∫ x in Ω, G i x ^ 2 := by
  obtain ⟨φ, hφ, hv, hd⟩ := ha
  let c : E d →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
  have hc : MemLp c ⊤ μ := memLp_top_of_bound c.continuous.aestronglyMeasurable R
    ((ae_restrict_mem ho.measurableSet).mono fun x hx => (PiLp.norm_apply_le x i).trans (hb x hx))
  have huc : MemLp (u * ⇑c) 2 μ := hu.mul hc
  have hgc : MemLp (G i * ⇑c) 2 μ := (hg i).mul hc
  have hp (k) : MemLp (φ k) 2 μ :=
    (hφ k).1.continuous.memLp_of_hasCompactSupport (hφ k).2.1
  have hdp (k) : MemLp (partialDeriv i (φ k)) 2 μ :=
    (((hφ k).1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hφ k).2.1.fderiv_apply ℝ _)
  have hi (k) : (∫ x in Ω, (u * ⇑c) x * partialDeriv i (φ k) x) +
      (∫ x in Ω, u x * φ k x) = -(∫ x in Ω, (G i * ⇑c) x * φ k x) := by
    have ht : IsTestFunctionOn Ω (fun x => c x * φ k x) :=
      ⟨c.contDiff.mul (hφ k).1, (hφ k).2.1.mul_left, tsupport_mul_subset_right.trans (hφ k).2.2⟩
    have he := hw i _ ht
    have hd' (x) : partialDeriv i (fun y => c y * φ k y) x =
        c x * partialDeriv i (φ k) x + φ k x := by
      have hc' : c (EuclideanSpace.single i 1) = 1 := by simp [c, EuclideanSpace.single]
      rw [partialDeriv, fderiv_fun_mul c.differentiableAt ((hφ k).1.differentiable (by simp) x),
        add_apply, smul_apply, smul_apply, c.fderiv, hc', smul_eq_mul, smul_eq_mul, mul_one]
      rfl
    simp only [hd', mul_add, ← mul_assoc] at he
    rw [← integral_add (f := fun x => (u * ⇑c) x * partialDeriv i (φ k) x)
      (g := fun x => u x * φ k x) (huc.integrable_mul (hdp k)) (hu.integrable_mul (hp k))]
    exact he
  have h₁ := ProbabilityTheory.tendsto_integral_mul_of_tendsto_eLpNorm
    (fun _ => huc) hdp huc (hg i) (by simp) (hd i)
  have h₂ := ProbabilityTheory.tendsto_integral_mul_of_tendsto_eLpNorm
    (fun _ => hu) hp hu hu (by simp) hv
  have h₃ := ProbabilityTheory.tendsto_integral_mul_of_tendsto_eLpNorm
    (fun _ => hgc) hp hgc hu (by simp) hv
  have he := tendsto_nhds_unique ((h₁.add h₂).congr' (Eventually.of_forall hi)) h₃.neg
  have hsym : (∫ x in Ω, (G i * ⇑c) x * u x) = ∫ x in Ω, (u * ⇑c) x * G i x := by
    apply integral_congr_ae
    filter_upwards with x
    simp only [Pi.mul_apply]; ring
  rw [hsym] at he
  have hm : Integrable (fun x => (u * ⇑c) x * G i x) μ := huc.integrable_mul (hg i)
  have hle : (∫ x in Ω, -4 * ((u * ⇑c) x * G i x)) ≤
      ∫ x in Ω, u x ^ 2 + 4 * R ^ 2 * G i x ^ 2 := by
    apply integral_mono_ae (hm.const_mul _)
      (hu.integrable_sq.add ((hg i).integrable_sq.const_mul _))
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    have hcx : |c x| ≤ R := (PiLp.norm_apply_le x i).trans (hb x hx)
    have hcs : c x ^ 2 ≤ R ^ 2 := by simpa using (sq_le_sq₀ (abs_nonneg _) hR).mpr hcx
    change -4 * (u x * c x * G i x) ≤ u x ^ 2 + 4 * R ^ 2 * G i x ^ 2
    nlinarith only [sq_nonneg (u x + 2 * c x * G i x),
      mul_le_mul_of_nonneg_right hcs (sq_nonneg (G i x))]
  rw [integral_const_mul, integral_add hu.integrable_sq ((hg i).integrable_sq.const_mul _),
    integral_const_mul] at hle
  simp only [← sq] at he
  linarith only [he, hle]

private theorem cross {u v : E d → ℝ} {G H : Fin d → E d → ℝ}
    (hg : ∀ i, MemLp (G i) 2 μ) (hh : ∀ i, MemLp (H i) 2 μ)
    (hw : ∀ i, IsWeakPartialDerivOn Ω i u (G i)) (ha : ZeroTrace Ω v H) (i j : Fin d) :
    (∫ x in Ω, G j x * H i x) = ∫ x in Ω, G i x * H j x := by
  obtain ⟨φ, hp, -, hd⟩ := ha
  have ht (k) (l) : IsTestFunctionOn Ω (partialDeriv l (φ k)) :=
    ⟨((hp k).1.fderiv_right (by simp)).clm_apply contDiff_const,
      (hp k).2.1.fderiv_apply ℝ _, (tsupport_fderiv_apply_subset ℝ _).trans (hp k).2.2⟩
  have hmem (k l) : MemLp (partialDeriv l (φ k)) 2 μ :=
    (ht k l).1.continuous.memLp_of_hasCompactSupport (ht k l).2.1
  have hlim (a b) := ProbabilityTheory.tendsto_integral_mul_of_tendsto_eLpNorm
    (fun _ => hg a) (fun k => hmem k b) (hg a) (hh b) (by simp) (hd b)
  refine tendsto_nhds_unique ((hlim j i).congr' (Eventually.of_forall fun k => ?_)) (hlim i j)
  have hcomm : partialDeriv j (partialDeriv i (φ k)) = partialDeriv i (partialDeriv j (φ k)) := by
    ext x
    unfold partialDeriv
    have h := ((hp k).1.fderiv_right (m := 1) (by norm_num)).differentiable_one x
    rw [fderiv_clm_apply h (differentiableAt_const _),
      fderiv_clm_apply h (differentiableAt_const _)]
    simpa using ((hp k).1.contDiffAt.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤
      (∞ : ℕ∞ω))) (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  have he := hw j _ (ht k i)
  rw [hcomm] at he
  exact neg_injective (he.symm.trans (hw i _ (ht k j)))

/-- For a vector field with square-integrable weak partials `G i j = ∂ⱼuᵢ` and simultaneous
interior approximation of each component and its gradient, the integral of the squared
Frobenius norm of the gradient is at most twice that of the symmetric gradient. -/
public theorem korn {u : Fin d → E d → ℝ} {G : Fin d → Fin d → E d → ℝ}
    (hg : ∀ i j, MemLp (G i j) 2 μ) (hw : ∀ i j, IsWeakPartialDerivOn Ω j (u i) (G i j))
    (ha : ∀ i, ZeroTrace Ω (u i) (G i)) :
    (∫ x in Ω, ∑ i, ∑ j, G i j x ^ 2) ≤
      2 * ∫ x in Ω, ∑ i, ∑ j, ((G i j x + G j i x) / 2) ^ 2 := by
  let W i j x := G i j x * G j i x
  let Z i j x := G i i x * G j j x
  have hW i j : Integrable (W i j) μ := (hg i j).integrable_mul (hg j i)
  have hZ i j : Integrable (Z i j) μ := (hg i i).integrable_mul (hg j j)
  have hsum {F : Fin d → Fin d → E d → ℝ} (hi : ∀ i j, Integrable (F i j) μ) :
      (∫ x in Ω, ∑ i, ∑ j, F i j x) = ∑ i, ∑ j, ∫ x in Ω, F i j x := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hi i j
  have hnonneg : 0 ≤ ∫ x in Ω, ∑ i, ∑ j, W i j x := by
    have he : (∫ x in Ω, ∑ i, ∑ j, W i j x) = ∫ x in Ω, ∑ i, ∑ j, Z i j x := by
      rw [hsum hW, hsum hZ]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        cross (hg i) (hg j) (hw i) (ha j) i j
    rw [he]
    apply integral_nonneg
    intro x
    simp only [Z, ← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_self_nonneg _
  have heq (x) : 2 * (∑ i, ∑ j, ((G i j x + G j i x) / 2) ^ 2) =
      (∑ i, ∑ j, G i j x ^ 2) + ∑ i, ∑ j, W i j x := by
    have hs : (∑ i, ∑ j, G i j x ^ 2) = ∑ i, ∑ j, G j i x ^ 2 := Finset.sum_comm
    have h (i j) : 2 * ((G i j x + G j i x) / 2) ^ 2 =
        (G i j x ^ 2 + G j i x ^ 2) / 2 + W i j x := by unfold W; ring
    simp only [Finset.mul_sum, h, Finset.sum_add_distrib, ← Finset.sum_div]
    linarith only [hs]
  rw [← integral_const_mul]
  simp_rw [heq]
  rw [integral_add (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hg i j).integrable_sq) (integrable_finsetSum _ fun i _ => integrable_finsetSum _
      fun j _ => hW i j)]
  exact le_add_of_nonneg_right hnonneg

end MathlibExt.Analysis.PDE.KornZero
