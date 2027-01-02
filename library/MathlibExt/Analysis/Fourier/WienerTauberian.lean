/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import MathlibExt.Analysis.Fourier.Scaling

open MeasureTheory
open scoped ContDiff FourierTransform

namespace MathlibExt.Analysis.Fourier.WienerWanted

/-! ## Private helpers for Wiener's L¹ Tauberian theorem

The proof takes place in the Banach space `L1` of integrable functions `ℝ → ℂ` up to equality
almost everywhere. Convolutions are integrals of translates with values in `L1` (`avg`, `convolve`),
and elements of `L1` are compared through their Fourier transforms (`ft`, `eq_of_ft_eq`).
For `F` in `L1`:

* `exists_local_inverse`: if the Fourier transform of `F` is not zero at a point, then on a
  neighbourhood of that point its reciprocal is the Fourier transform of an element of `L1`, found
  by a Neumann series.
* `exists_inverse_on`: if the Fourier transform of `F` has no zero on a compact set, then on that
  set its reciprocal is the Fourier transform of an element of `L1`.
* `dense_span_shift`: if the Fourier transform of `F` has no zero, then the translates of `F` span
  a dense subspace of `L1`. Every `G` in `L1` is a limit of elements whose Fourier transforms
  vanish outside a bounded interval, and each of these is a convolution with `F`.

The theorem `wiener_tauberian_L1` is deduced from `dense_span_shift`. -/

/-- The Banach space `L¹(ℝ)` of integrable functions `ℝ → ℂ` up to equality almost everywhere. -/
private noncomputable abbrev L1 := Lp ℂ 1 (volume : Measure ℝ)

/-- Translation by `t`, which sends `G` to `x ↦ G (x - t)`, as a linear isometry of `L1`. -/
private noncomputable def shift (t : ℝ) : L1 →ₗᵢ[ℂ] L1 :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x => x - t) (measurePreserving_sub_right volume t)

private theorem continuous_shift (G : L1) : Continuous fun t => shift t G :=
  (continuous_const (y := G)).compMeasurePreservingLp
    (ContinuousMap.curry ⟨fun p : ℝ × ℝ => p.2 - p.1, by fun_prop⟩).continuous
    (fun t => measurePreserving_sub_right volume t) ENNReal.one_ne_top

/-- The value at `ξ` of the Fourier transform, as a continuous linear functional on `L1`. -/
private noncomputable def ft (ξ : ℝ) : L1 →L[ℂ] ℂ :=
  BoundedContinuousFunction.evalCLM ℂ ξ ∘L Real.Lp.fourierTransformCLM ℝ ℂ

private theorem ft_apply (ξ : ℝ) (G : L1) : ft ξ G = 𝓕 (G : ℝ → ℂ) ξ :=
  rfl

private theorem ft_toL1 {u : ℝ → ℂ} (hu : Integrable u volume) (ξ : ℝ) :
    ft ξ (hu.toL1 u) = 𝓕 u ξ :=
  Real.fourier_congr_ae hu.coeFn_toL1 ξ

private theorem ft_shift (ξ t : ℝ) (G : L1) : ft ξ (shift t G) = 𝐞 (-(t * ξ)) • ft ξ G :=
  calc ft ξ (shift t G) = 𝓕 (fun x => G (x - t)) ξ :=
        Real.fourier_congr_ae (Lp.coeFn_compMeasurePreserving _ _) ξ
    _ = 𝐞 (inner ℝ (-t) ξ) • ft ξ G := by
        simp only [sub_eq_add_neg]
        exact congrFun (VectorFourier.fourierIntegral_comp_add_right 𝐞 volume (innerₗ ℝ) G (-t)) ξ
    _ = 𝐞 (-(t * ξ)) • ft ξ G := by simp [mul_comm]

/-- For `G` in `L1`, `δ > 0` and real `w`, the function `ξ ↦ ft ((ξ - w) / δ) G` is the Fourier
transform of an element of `L1`. -/
private theorem exists_ft_comp_affine (G : L1) {δ : ℝ} (hδ : 0 < δ) (w : ℝ) :
    ∃ H : L1, ∀ ξ, ft ξ H = ft ((ξ - w) / δ) G := by
  -- take `H x = δ * 𝐞 (x * w) * G (δ * x)`
  have hG := (Real.fourierIntegral_convergent_iff (-w)).2
    ((L1.integrable_coeFn G).comp_mul_left' hδ.ne')
  refine ⟨(δ : ℂ) • hG.toL1 _, fun ξ => ?_⟩
  have h : 𝓕 (fun x => 𝐞 (-inner ℝ x (-w)) • G (δ * x)) ξ = 𝓕 (fun x => G (δ * x)) (ξ - w) := by
    simp only [Real.fourier_eq, smul_smul, ← AddChar.map_add_eq_mul, ← neg_add, ← inner_add_right,
      sub_eq_add_neg]
  rw [map_smul, ft_toL1, h, Real.fourier_comp_mul_left_of_pos _ hδ,
    smul_inv_smul₀ (Complex.ofReal_ne_zero.2 hδ.ne'), ft_apply]

/-- Every smooth compactly supported `g : ℝ → ℝ` is the Fourier transform of an element of `L1`. -/
private theorem exists_ft_eq {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    ∃ ψ : L1, ∀ ξ, ft ξ ψ = g ξ := by
  let φ : SchwartzMap ℝ ℂ := HasCompactSupport.toSchwartzMap (f := fun x => (g x : ℂ))
    (hs.comp_left Complex.ofReal_zero) (Complex.ofRealCLM.contDiff.comp hg)
  refine ⟨(𝓕⁻ φ).integrable.toL1 _, fun ξ => ?_⟩
  rw [ft_toL1, ← SchwartzMap.fourier_coe, FourierInvPair.fourier_fourierInv_eq]
  rfl

/-- Elements of `L1` with the same Fourier transform are equal. -/
private theorem eq_of_ft_eq {u v : L1} (h : ∀ ξ, ft ξ u = ft ξ v) : u = v := by
  rw [← sub_eq_zero, Lp.eq_zero_iff_ae_eq_zero]
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (L1.integrable_coeFn (u - v)).locallyIntegrable fun g hg hs => ?_
  obtain ⟨ψ, hψ⟩ := exists_ft_eq hg hs
  have key := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner (L1.integrable_coeFn ψ)
    (L1.integrable_coeFn (u - v))
  rw [flip_innerₗ] at key
  calc ∫ x, g x • (u - v : L1) x = ∫ x, ft x ψ • (u - v : L1) x := by simp [hψ]
    _ = ∫ x, ψ x • ft x (u - v) := key
    _ = 0 := by simp [h]

private theorem integrable_smul_shift (a G : L1) (δ : ℝ) :
    Integrable (fun s => a s • shift (δ * s) G) volume :=
  (L1.integrable_coeFn a).smul_bdd ‖G‖
    ((continuous_shift G).comp (continuous_const_mul δ)).aestronglyMeasurable
    (ae_of_all _ fun _ => (LinearIsometry.norm_map _ G).le)

/-- For `a` in `L1` and real `δ`, the bounded operator on `L1` that sends `G` to the integral
`∫ s, a s • shift (δ * s) G`. -/
private noncomputable def avg (a : L1) (δ : ℝ) : L1 →L[ℂ] L1 :=
  LinearMap.mkContinuous
    { toFun := fun G => ∫ s, a s • shift (δ * s) G
      map_add' := fun G H => by
        simp only [map_add, smul_add]
        exact integral_add (integrable_smul_shift a G δ) (integrable_smul_shift a H δ)
      map_smul' := fun c G => by
        simp only [map_smul, RingHom.id_apply, ← integral_smul, smul_comm c] }
    ‖a‖ fun G => (norm_integral_le_integral_norm _).trans_eq <| by
      simp_rw [norm_smul, LinearIsometry.norm_map, integral_mul_const, L1.norm_eq_integral_norm a]

private theorem avg_apply (a G : L1) (δ : ℝ) : avg a δ G = ∫ s, a s • shift (δ * s) G :=
  rfl

/-- For `a` in `L1` and real `δ`, the operator `avg a δ` has norm at most `‖a‖`. For `δ = 1` this is
the `L¹` case of Young's convolution inequality. -/
private theorem norm_avg_le (a : L1) (δ : ℝ) : ‖avg a δ‖ ≤ ‖a‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

private theorem ft_avg (a G : L1) (δ ξ : ℝ) : ft ξ (avg a δ G) = ft (δ * ξ) a * ft ξ G := by
  rw [avg_apply, ← ContinuousLinearMap.integral_comp_comm _ (integrable_smul_shift a G δ),
    ft_apply (δ * ξ), Real.fourier_real_eq, ← integral_mul_const]
  congr 1 with s
  rw [map_smul, ft_shift, show δ * s * ξ = s * (δ * ξ) by ring, smul_eq_mul, mul_smul_comm,
    smul_mul_assoc]

/-- For `a` and `G` in `L1`, as `δ → 0`, `avg a δ G` tends to `G` times the value at `0` of the
Fourier transform of `a`. -/
private theorem tendsto_avg (a G : L1) :
    Filter.Tendsto (fun δ => avg a δ G) (nhds 0) (nhds (ft 0 a • G)) := by
  have h : ft 0 a • G = avg a 0 G := eq_of_ft_eq fun ξ => by
    rw [ft_avg, zero_mul, map_smul, smul_eq_mul]
  rw [h]
  exact (continuous_of_dominated (fun δ => (integrable_smul_shift a G δ).aestronglyMeasurable)
    (fun δ => ae_of_all _ fun s => by rw [norm_smul, LinearIsometry.norm_map])
    ((L1.integrable_coeFn a).norm.mul_const ‖G‖) (ae_of_all _ fun s =>
      ((continuous_shift G).comp (continuous_mul_const s)).const_smul (a s))).tendsto 0

/-- Convolution with `u` in `L1`: the bounded operator on `L1` that sends `G` to
`∫ s, u s • shift s G`. -/
private noncomputable abbrev convolve (u : L1) : L1 →L[ℂ] L1 := avg u 1

private theorem ft_convolve (ξ : ℝ) (u G : L1) : ft ξ (convolve u G) = ft ξ u * ft ξ G := by
  rw [ft_avg, one_mul]

/-- Some element of `L1` has a Fourier transform equal to `1` on `[-1, 1]` and to `0` outside
`(-2, 2)`. -/
private theorem exists_window :
    ∃ V : L1, (∀ ξ : ℝ, |ξ| ≤ 1 → ft ξ V = 1) ∧ ∀ ξ : ℝ, 2 ≤ |ξ| → ft ξ V = 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, by norm_num⟩
  obtain ⟨V, hV⟩ := exists_ft_eq b.contDiff b.hasCompactSupport
  refine ⟨V, fun ξ hξ => ?_, fun ξ hξ => ?_⟩
  · rw [hV, b.one_of_mem_closedBall (by simpa using hξ), Complex.ofReal_one]
  · rw [hV, b.zero_of_le_dist (by simpa using hξ), Complex.ofReal_zero]

/-- **Wiener's local inversion lemma.** Let `F` be in `L1`. If the Fourier transform of `F` is not
zero at `w₀`, then some `h` in `L1` has a Fourier transform whose product with that of `F` is `1` on
a neighbourhood of `w₀`. -/
private theorem exists_local_inverse {F : L1} {w₀ : ℝ} (hw : ft w₀ F ≠ 0) :
    ∃ h : L1, ∀ᶠ ξ in nhds w₀, ft ξ F * ft ξ h = 1 := by
  obtain ⟨V, hV, -⟩ := exists_window
  -- translate the Fourier transform of `F` so that `w₀` moves to `0`
  obtain ⟨a, ha⟩ : ∃ a : L1, ∀ ξ, ft ξ a = ft (ξ + w₀) F := by
    simpa using exists_ft_comp_affine F one_pos (-w₀)
  have hlim : Filter.Tendsto (fun δ => ‖V - (ft w₀ F)⁻¹ • avg a δ V‖) (nhds 0) (nhds 0) := by
    simpa [ha, hw] using (((tendsto_avg a V).const_smul (ft w₀ F)⁻¹).const_sub V).norm
  obtain ⟨δ, hδ, hu⟩ := (hlim.eventually_lt_const one_pos).exists_gt
  set u : L1 := V - (ft w₀ F)⁻¹ • avg a δ V
  -- the Neumann series of `convolve u` gives a right inverse `N` of `1 - convolve u`
  obtain ⟨N, hN⟩ :=
    (isUnit_one_sub_of_norm_lt_one ((norm_avg_le u 1).trans_lt hu)).exists_right_inv
  have hNV : N V - convolve u (N V) = V := congrArg (· V) hN
  obtain ⟨h, hh⟩ := exists_ft_comp_affine (N V) hδ w₀
  refine ⟨(ft w₀ F)⁻¹ • h, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds w₀ hδ] with ξ hξ
  -- compare the Fourier transforms in `hNV` at `(ξ - w₀) / δ`, where that of `V` is `1`
  have h1 : ft ((ξ - w₀) / δ) V = 1 :=
    hV _ (by rwa [abs_div, abs_of_pos hδ, div_le_one hδ])
  have h2 := congrArg (ft ((ξ - w₀) / δ)) hNV
  rw [map_sub, ft_convolve, map_sub, map_smul, ft_avg, ha, h1, mul_div_cancel₀ _ hδ.ne',
    sub_add_cancel, smul_eq_mul, mul_one] at h2
  rw [map_smul, hh, smul_eq_mul]
  linear_combination h2

/-- Let `F` be in `L1`. If the Fourier transform of `F` has no zero on the compact set `K`, then
some `h` in `L1` has a Fourier transform whose product with that of `F` is `1` on `K`. -/
private theorem exists_inverse_on {F : L1} {K : Set ℝ} (hK : IsCompact K)
    (hF : ∀ w ∈ K, ft w F ≠ 0) : ∃ h : L1, ∀ ξ ∈ K, ft ξ F * ft ξ h = 1 := by
  refine hK.induction_on (p := fun A => ∃ h : L1, ∀ ξ ∈ A, ft ξ F * ft ξ h = 1)
    ⟨0, by simp⟩ (fun A B hAB ⟨h, hh⟩ => ⟨h, fun ξ hξ => hh ξ (hAB hξ)⟩) ?_ fun w hw => ?_
  · -- glue an inverse `h₁` on `A` and an inverse `h₂` on `B`
    rintro A B ⟨h₁, e₁⟩ ⟨h₂, e₂⟩
    refine ⟨h₁ + h₂ - convolve F (convolve h₁ h₂), fun ξ hξ => ?_⟩
    rw [map_sub, map_add, ft_convolve, ft_convolve]
    rcases hξ with hξ | hξ
    · linear_combination (1 - ft ξ F * ft ξ h₂) * e₁ ξ hξ
    · linear_combination (1 - ft ξ F * ft ξ h₁) * e₂ ξ hξ
  · obtain ⟨h, hh⟩ := exists_local_inverse (hF w hw)
    exact ⟨_, mem_nhdsWithin_of_mem_nhds hh, h, fun _ => id⟩

/-- For `u` and `F` in `L1`, the convolution of `u` and `F` lies in the closed span of the
translates of `F`. -/
private theorem convolve_mem_closure_span (u F : L1) :
    convolve u F ∈ (Submodule.span ℂ (Set.range fun t => shift t F)).topologicalClosure := by
  set M := (Submodule.span ℂ (Set.range fun t => shift t F)).topologicalClosure
  have hM (s : ℝ) : u s • shift (1 * s) F ∈ M := M.smul_mem _
    (Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self _)))
  exact Set.mem_of_eq_of_mem (M.subtypeₗᵢ.integral_comp_comm fun s => (⟨_, hM s⟩ : M))
    (Subtype.prop _)

/-- **Wiener's Tauberian theorem in `L1`.** Let `F` be in `L1`. If the Fourier transform of `F` has
no zero, then the translates of `F` span a dense subspace of `L1`. -/
private theorem dense_span_shift {F : L1} (hF : ∀ w, ft w F ≠ 0) :
    Dense (Submodule.span ℂ (Set.range fun t => shift t F) : Set L1) := fun G => by
  obtain ⟨V, hV1, hV0⟩ := exists_window
  have hlim : Filter.Tendsto (fun δ => avg V δ G) (nhds 0) (nhds G) := by
    simpa [hV1] using tendsto_avg V G
  refine isClosed_closure.mem_of_frequently_of_tendsto
    ((frequently_gt_nhds (0 : ℝ)).mono fun δ hδ => ?_) hlim
  -- the Fourier transform of `avg V δ G` vanishes at `ξ` when `2 / δ ≤ |ξ|`
  obtain ⟨h, hh⟩ := exists_inverse_on (isCompact_closedBall 0 (2 / δ)) fun w _ => hF w
  have key : avg V δ G = convolve (convolve (avg V δ G) h) F := eq_of_ft_eq fun ξ => by
    rw [ft_convolve, ft_convolve]
    rcases le_total |ξ| (2 / δ) with hξ | hξ
    · linear_combination (-ft ξ (avg V δ G)) * hh ξ (mem_closedBall_zero_iff.2 hξ)
    · rw [ft_avg, hV0 (δ * ξ) (by rwa [abs_mul, abs_of_pos hδ, ← div_le_iff₀' hδ])]
      ring
  rw [key]
  exact convolve_mem_closure_span _ _

end MathlibExt.Analysis.Fourier.WienerWanted

@[expose] public section

open MeasureTheory Complex
open scoped FourierTransform

namespace MathlibExt.Analysis.Fourier.WienerWanted

/--
**Wiener's Tauberian theorem on $L^1(\mathbb{R})$.** Let $f : \mathbb{R} \to \mathbb{C}$, and
suppose that its Fourier transform
$\hat f(w) = \int_{\mathbb{R}} e^{-2\pi i x w} f(x)\,dx$ vanishes at no real $w$. Then for every
Lebesgue integrable $g : \mathbb{R} \to \mathbb{C}$ and every $\varepsilon > 0$ there are a finite
set $S \subset \mathbb{R}$ and coefficients $c_t \in \mathbb{C}$ for $t \in S$ such that the
function $h(x) = g(x) - \sum_{t \in S} c_t f(x - t)$ is integrable and
$\int_{\mathbb{R}} |h(x)|\,dx < \varepsilon$. In other words, the translates of $f$ span a dense
subspace of $L^1(\mathbb{R})$.

No separate integrability assumption on $f$ is needed. Here the Fourier transform of a
non-integrable function is $0$ by convention, so the non-vanishing hypothesis already forces $f$
to be Lebesgue integrable. Wiener's theorem, stated for Lebesgue integrable $f$, is the special
case in which this is assumed.

Proves `Wanted` entry `wiener_tauberian_L1`.

Source: N. Wiener, Ann. of Math. 33 (1932) 1–100, DOI 10.2307/1968102, Thm I; Rudin, Fourier
Analysis on Groups
-/
theorem wiener_tauberian_L1
    (f : ℝ → ℂ)
    (hF : ∀ w : ℝ, 𝓕 f w ≠ 0) :
    ∀ (g : ℝ → ℂ), Integrable g volume → ∀ ε > 0,
      ∃ (s : Finset ℝ) (c : ℝ → ℂ),
        Integrable (fun x => g x - ∑ t ∈ s, c t * f (x - t)) volume ∧
        ∫ x, ‖g x - ∑ t ∈ s, c t * f (x - t)‖ < ε := by
  intro g hg ε hε
  -- `f` is integrable because its Fourier transform is not zero at `0`
  have hf : Integrable f volume :=
    (Real.fourierIntegral_convergent_iff 0).1 (.of_integral_ne_zero (hF 0))
  obtain ⟨y, hy, hlt⟩ := (dense_span_shift fun w =>
    (ft_toL1 hf w).trans_ne (hF w)).exists_dist_lt (hg.toL1 g) hε
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy
  rw [L1.dist_eq_integral_dist] at hlt
  refine ⟨c.support, c, hg.sub (integrable_finsetSum _ fun t _ =>
    (hf.comp_sub_right t).const_mul _), (integral_congr_ae ?_).trans_lt hlt⟩
  have hc (t : ℝ) : (c t • shift t (hf.toL1 f) : L1) =ᵐ[volume] fun x => c t * f (x - t) :=
    ((hf.comp_sub_right t).smul (c t)).coeFn_toL1
  filter_upwards [hg.coeFn_toL1,
    Lp.coeFn_fun_finsetSum c.support fun t => c t • shift t (hf.toL1 f),
    (Finset.eventually_all c.support).2 fun t _ => hc t] with x h1 h2 h3
  rw [Finsupp.sum, h1, h2, Finset.sum_congr rfl h3, dist_eq_norm]

end MathlibExt.Analysis.Fourier.WienerWanted
