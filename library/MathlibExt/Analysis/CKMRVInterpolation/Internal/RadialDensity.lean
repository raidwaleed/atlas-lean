/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.CKMRVInterpolation.Internal.RadialProfile
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathlibExt.Analysis.Approximation.CkPolynomialApproximation
import MathlibExt.Analysis.Calculus.HadamardLemma

/-!
# Gaussians are dense in the radial Schwartz functions

A smooth radial function with compact support is `g(|x|²)` with a profile `g` of class `C ^ N` on
the closed half-line for every `N`. In the variable `u = exp(-π t)` the profile is approximated,
together with its derivatives up to a given order, by polynomials without constant term, that is by
profiles of linear combinations of Gaussians. A cutoff gives the density in all radial Schwartz
functions.
-/

open UpperHalfPlane Filter Topology Polynomial
open scoped Real SchwartzMap ContDiff Nat

namespace MathlibExt.Analysis.CKMRVInterpolation.Internal

/-! ### Even functions of the square root -/

private lemma exists_even_quotient {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F) (he : ∀ r, F (-r) = F r) :
    ∃ F₁ : ℝ → ℂ, ContDiff ℝ ∞ F₁ ∧ (∀ r, F₁ (-r) = F₁ r) ∧ ∀ r, deriv F r = r * F₁ r := by
  have hodd : ∀ r, deriv F (-r) = -deriv F r := by
    intro r
    have h1 : (fun r ↦ F (-r)) = F := funext he
    have h2 := deriv_comp_neg F r
    rw [h1] at h2
    rw [h2, neg_neg]
  have h0 : deriv F 0 = 0 := by
    have h1 := hodd 0
    rw [neg_zero] at h1
    have h2 : (2 : ℂ) * deriv F 0 = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hF' : ContDiff ℝ ∞ (deriv F) := (contDiff_infty_iff_deriv.mp hF).2
  have h1 : ContDiffOn ℝ ((⊤ : ℕ∞) + 1 : ℕ∞ω) (deriv F) Set.univ := by simpa using hF'.contDiffOn
  obtain ⟨G, hG, -, h2⟩ := convex_univ.exists_contDiffOn_eq_add_apply_sub
    (n := ⊤) isOpen_univ (Set.mem_univ (0 : ℝ)) h1
  have h3 : ∀ r, deriv F r = r * G r 1 := by
    intro r
    have h4 := h2 r (Set.mem_univ r)
    rw [h0, zero_add, sub_zero] at h4
    rw [h4]
    have h5 := (G r).map_smul r (1 : ℝ)
    rw [smul_eq_mul, mul_one] at h5
    rw [h5, Complex.real_smul]
  refine ⟨fun r ↦ G r 1, (contDiffOn_univ.mp hG).clm_apply contDiff_const, fun r ↦ ?_, h3⟩
  rcases eq_or_ne r 0 with rfl | hr
  · rw [neg_zero]
  · have h4 := hodd r
    rw [h3, h3] at h4
    have h5 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    apply mul_left_cancel₀ h5
    push_cast at h4
    linear_combination -h4

private lemma contDiffOn_comp_sqrt (N : ℕ) : ∀ {F : ℝ → ℂ}, ContDiff ℝ ∞ F → (∀ r, F (-r) = F r) →
    ContDiffOn ℝ N (fun t ↦ F √t) (Set.Ici 0) := by
  induction N with
  | zero =>
    intro F hF _
    rw [Nat.cast_zero, contDiffOn_zero]
    exact (hF.continuous.comp Real.continuous_sqrt).continuousOn
  | succ N ih =>
    intro F hF he
    obtain ⟨F₁, hF₁, he₁, hd⟩ := exists_even_quotient hF he
    have hpos : ∀ t : ℝ, 0 < t → HasDerivAt (fun t ↦ F √t) (1 / 2 * F₁ √t) t := by
      intro t ht
      have h1 : HasDerivAt F (deriv F √t) √t :=
        (hF.differentiable (by simp)).differentiableAt.hasDerivAt
      have h2 := h1.scomp t (Real.hasDerivAt_sqrt ht.ne')
      refine h2.congr_deriv ?_
      have h3 : ((√t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
      rw [hd, Complex.real_smul]
      push_cast
      field_simp
    have hcont : Continuous fun t : ℝ ↦ 1 / 2 * F₁ √t :=
      continuous_const.mul (hF₁.continuous.comp Real.continuous_sqrt)
    have hall : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt (fun t ↦ F √t) (1 / 2 * F₁ √t) (Set.Ici 0) t := by
      intro t ht
      rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | h0
      · refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Set.Ioi 0)
          (fun t ht ↦ (hpos t ht).differentiableAt.differentiableWithinAt)
          (hF.continuous.comp Real.continuous_sqrt).continuousWithinAt self_mem_nhdsWithin ?_
        refine ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact (hpos t ht).deriv.symm
      · exact (hpos t h0).hasDerivWithinAt
    have h1 : ((N + 1 : ℕ) : ℕ∞ω) = (N : ℕ∞ω) + 1 := by push_cast; rfl
    rw [h1, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨fun t ht ↦ (hall t ht).differentiableWithinAt, by simp, ?_⟩
    exact (contDiffOn_const.mul (ih hF₁ he₁)).congr fun t ht ↦
      (hall t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)

/-! ### Approximation of a profile with compact support -/

private lemma iteratedDeriv_eval (P : ℂ[X]) (j : ℕ) :
    iteratedDeriv j (fun u : ℝ ↦ P.eval (u : ℂ)) = fun u : ℝ ↦ (derivative^[j] P).eval (u : ℂ) := by
  induction j with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext u
    rw [Function.iterate_succ_apply']
    exact ((derivative^[j] P).hasDerivAt (u : ℂ)).comp_ofReal.deriv

private lemma contDiff_eval (P : ℂ[X]) (n : ℕ∞) : ContDiff ℝ n (fun u : ℝ ↦ P.eval (u : ℂ)) :=
  contDiff_of_differentiable_iteratedDeriv fun j _ ↦ by
    rw [iteratedDeriv_eval]
    exact fun u ↦ ((derivative^[j] P).hasDerivAt (u : ℂ)).comp_ofReal.differentiableAt

-- Let `G` be of class `C ^ (N + 1)` on `[0, 1]` and zero near `0`. For every `δ > 0` there is a
-- polynomial without constant term which approximates `G` such that the derivatives of order at
-- most `N` of the difference are bounded by `δ u` at `u`.
private lemma exists_polynomial_near {G : ℝ → ℂ} {N : ℕ}
    (hG : ContDiffOn ℝ (N + 1 : ℕ) G (Set.Icc 0 1)) (h0 : G =ᶠ[𝓝[Set.Icc 0 1] 0] 0) {δ : ℝ}
    (hδ : 0 < δ) : ∃ P : ℂ[X], P.eval 0 = 0 ∧ ∀ j ≤ N, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin j (fun u ↦ G u - P.eval (u : ℂ)) (Set.Icc 0 1) u‖ ≤ δ * u := by
  obtain ⟨P, hP, hP0⟩ := exists_polynomial_approx_derivatives_anchored (N + 1) hG hδ
  have hs : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc one_pos
  have hmem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hzero : ∀ j, iteratedDerivWithin j G (Set.Icc 0 1) 0 = 0 := by
    intro j
    rw [iteratedDerivWithin, h0.iteratedFDerivWithin_eq (h0.eq_of_nhdsWithin hmem)]
    simp [iteratedFDerivWithin_zero]
  have hP00 : P.eval 0 = 0 := by
    have h1 := hP0 0 (Nat.succ_pos N)
    rw [hzero] at h1
    simpa using h1
  set R : ℝ → ℂ := fun u ↦ G u - P.eval (u : ℂ) with hR
  have hPc : ContDiff ℝ (N + 1 : ℕ) (fun u : ℝ ↦ P.eval (u : ℂ)) := contDiff_eval P (N + 1 : ℕ)
  have hRc : ContDiffOn ℝ (N + 1 : ℕ) R (Set.Icc 0 1) := hG.sub hPc.contDiffOn
  have hval : ∀ j ≤ N + 1, ∀ u ∈ Set.Icc (0 : ℝ) 1, iteratedDerivWithin j R (Set.Icc 0 1) u =
      iteratedDerivWithin j G (Set.Icc 0 1) u - (derivative^[j] P).eval (u : ℂ) := by
    intro j hj u hu
    have h1 : ContDiffWithinAt ℝ j G (Set.Icc 0 1) u := (hG u hu).of_le (by exact_mod_cast hj)
    have h2 : ContDiffWithinAt ℝ j (fun u : ℝ ↦ P.eval (u : ℂ)) (Set.Icc 0 1) u :=
      (contDiff_eval P j).contDiffWithinAt
    have h3 := iteratedDerivWithin_sub hu hs h1 h2
    refine h3.trans ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv hs (contDiff_eval P j).contDiffAt hu,
      iteratedDeriv_eval]
  refine ⟨P, hP00, fun j hj u hu ↦ ?_⟩
  have hdiff : ∀ v ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (iteratedDerivWithin j R (Set.Icc 0 1))
      (iteratedDerivWithin (j + 1) R (Set.Icc 0 1) v) (Set.Icc 0 1) v := by
    intro v hv
    have h1 := hRc.differentiableOn_iteratedDerivWithin (m := j)
      (by exact_mod_cast Nat.lt_succ_of_le hj) hs v hv
    rw [iteratedDerivWithin_succ]
    exact h1.hasDerivWithinAt
  have h1 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hdiff
    (C := δ) (fun v hv ↦ by
      rw [hval (j + 1) (by omega) v hv, norm_sub_rev]
      exact hP (j + 1) (by omega) v hv) hmem hu
  have h2 : iteratedDerivWithin j R (Set.Icc 0 1) 0 = 0 := by
    rw [hval j (by omega) 0 hmem, hP0 j (by omega), hzero, sub_self]
  rw [h2, sub_zero, sub_zero, Real.norm_of_nonneg hu.1] at h1
  exact h1

-- Let `g` be of class `C ^ (N + 1)` on the closed half-line and zero from some point on. For every
-- `δ > 0` there is a Gaussian sum, with purely imaginary `z`, such that the derivative of order
-- `i ≤ N` of the difference of `g` and its profile is bounded by `i! 4 ^ i δ exp(-π t)` at `t ≥ 0`.
private lemma exists_prof_near {g : ℝ → ℂ} {N : ℕ} (hg : ContDiffOn ℝ (N + 1 : ℕ) g (Set.Ici 0))
    {ρ : ℝ} (hρ : ∀ t, ρ ≤ t → g t = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℍ →₀ ℂ, (∀ z ∈ c.support, z.re = 0) ∧ ∀ i ≤ N, ∀ t : ℝ, 0 ≤ t →
      ‖iteratedDerivWithin i (fun t ↦ g t - prof c 0 t) (Set.Ici 0) t‖ ≤
        i ! * 4 ^ i * δ * Real.exp (-(π * t)) := by
  -- the profile in the variable `u = exp(-π t)`
  set G : ℝ → ℂ := fun u ↦ if u ≤ 0 then 0 else g (-Real.log u / π) with hGdef
  have hG0 : G =ᶠ[𝓝[Set.Icc 0 1] 0] 0 := by
    have h1 : ∀ᶠ u in 𝓝 (0 : ℝ), u < Real.exp (-(π * ρ)) :=
      eventually_lt_nhds (Real.exp_pos _)
    filter_upwards [nhdsWithin_le_nhds h1] with u hu
    simp only [hGdef, Pi.zero_apply]
    split_ifs with h2
    · rfl
    · push Not at h2
      apply hρ
      rw [le_div_iff₀ Real.pi_pos]
      have h3 := (Real.log_lt_iff_lt_exp h2).mpr hu
      linarith
  have hGc : ContDiffOn ℝ (N + 1 : ℕ) G (Set.Icc 0 1) := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · exact (contDiffWithinAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hG0
        (hG0.eq_of_nhdsWithin ⟨le_rfl, zero_le_one⟩)
    · have h1 : ContDiffWithinAt ℝ (N + 1 : ℕ) (fun u ↦ g (-Real.log u / π)) (Set.Icc 0 1) u := by
        have h2 : -Real.log u / π ∈ Set.Ici (0 : ℝ) := by
          have := Real.log_nonpos hu.1 hu.2
          exact div_nonneg (by linarith) Real.pi_pos.le
        refine ContDiffWithinAt.comp u (hg _ h2)
          ((Real.contDiffAt_log.mpr hu0.ne').neg.div_const π).contDiffWithinAt fun v hv ↦ ?_
        have := Real.log_nonpos hv.1 hv.2
        exact div_nonneg (by linarith) Real.pi_pos.le
      refine h1.congr_of_eventuallyEq ?_ (by simp only [hGdef]; rw [ite_eq_right (not_le.mpr hu0)])
      filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds hu0)] with v hv
      simp only [hGdef]; rw [ite_eq_right (not_le.mpr hv)]
  obtain ⟨P, hP0, hP⟩ := exists_polynomial_near hGc hG0 hδ
  -- the polynomial as a Gaussian sum
  obtain ⟨Q, rfl⟩ : X ∣ P := by rw [X_dvd_iff, coeff_zero_eq_eval_zero, hP0]
  let w : ℕ → ℍ := fun j ↦ ⟨((j : ℝ) + 1 : ℝ) * Complex.I, by
    simpa using (by positivity : (0 : ℝ) < (j : ℝ) + 1)⟩
  refine ⟨∑ j ∈ Q.support, Finsupp.single (w j) (Q.coeff j), fun z hz ↦ ?_, fun i hi t ht ↦ ?_⟩
  · classical
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hz)
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hj)]
    change (((j : ℝ) + 1 : ℝ) * Complex.I).re = 0
    simp
  have hprof : ∀ t : ℝ, prof (∑ j ∈ Q.support, Finsupp.single (w j) (Q.coeff j)) 0 t =
      (X * Q).eval ((Real.exp (-(π * t)) : ℝ) : ℂ) := by
    intro t
    rw [prof, ← Finsupp.sum_finsetSum_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      eval_mul, eval_X, eval_eq_sum, Polynomial.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finsupp.sum_single_index (zero_mul _), pow_zero, one_mul]
    have h1 : Complex.exp (π * Complex.I * (w j : ℂ) * t) =
        ((Real.exp (-(π * t)) : ℝ) : ℂ) ^ (j + 1) := by
      rw [← Complex.ofReal_pow, ← Real.exp_nat_mul, Complex.ofReal_exp]
      congr 1
      have h2 : (w j : ℂ) = ((j : ℝ) + 1 : ℝ) * Complex.I := rfl
      rw [h2]
      push_cast
      linear_combination (π * (j + 1) * t : ℂ) * Complex.I_sq
    rw [h1]; ring
  set R : ℝ → ℂ := fun u ↦ G u - (X * Q).eval (u : ℂ) with hR
  have hfun : Set.EqOn (fun t ↦ g t - prof (∑ j ∈ Q.support, Finsupp.single (w j) (Q.coeff j)) 0 t)
      (R ∘ fun t ↦ Real.exp (-(π * t))) (Set.Ici 0) := by
    intro t _
    simp only [Function.comp_apply, hR, hGdef]
    rw [hprof, ite_eq_right (not_le.mpr (Real.exp_pos _)), Real.log_exp]
    congr 2
    field_simp
  rw [iteratedDerivWithin_congr hfun ht, ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  have hs : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc one_pos
  have hE : ∀ i, iteratedDeriv i (fun t : ℝ ↦ Real.exp (-(π * t))) =
      fun t ↦ (-π) ^ i * Real.exp (-(π * t)) := by
    intro i
    have := iteratedDeriv_exp_const_mul i (-π)
    simpa only [neg_mul] using this
  have hEc : ContDiff ℝ ∞ fun t : ℝ ↦ Real.exp (-(π * t)) := by fun_prop
  have hRc : ContDiffOn ℝ (N + 1 : ℕ) R (Set.Icc 0 1) :=
    hGc.sub (contDiff_eval (X * Q) (N + 1 : ℕ)).contDiffOn
  have hexp1 : Real.exp (-(π * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ π * t := mul_nonneg Real.pi_pos.le ht
    linarith)
  have key := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (n := i) (N := (N + 1 : ℕ)) hRc
    (hEc.of_le (mod_cast le_top)).contDiffOn (by exact_mod_cast hi.trans (Nat.le_succ N)) hs
    (uniqueDiffOn_Ici 0) (s := Set.Ici 0) (x := t) (fun v hv ↦ ⟨(Real.exp_pos _).le,
      Real.exp_le_one_iff.mpr (by
        have : 0 ≤ π * v := mul_nonneg Real.pi_pos.le hv
        linarith)⟩) ht (C := δ * Real.exp (-(π * t))) (D := 4) (fun j hj ↦ ?_) fun j hj1 hj ↦ ?_
  · refine key.trans (le_of_eq (by ring))
  · rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
    exact hP j (hj.trans hi) _ ⟨(Real.exp_pos _).le, hexp1⟩
  · rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
        (hEc.of_le (mod_cast le_top)).contDiffAt ht, hE, norm_mul, norm_pow, norm_neg,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc π ^ j * Real.exp (-(π * t)) ≤ 4 ^ j * 1 := by
          gcongr
          exact Real.pi_le_four
      _ = _ := mul_one _

/-! ### Density -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma mem_closure_of_hasCompactSupport {e : V} (he : ‖e‖ = 1) {f : 𝓢(V, ℂ)}
    (hf : ∀ x y : V, ‖x‖ = ‖y‖ → f x = f y) (hfc : HasCompactSupport f) :
    f ∈ closure (gsum V '' {c | ∀ z ∈ c.support, z.re = 0}) := by
  -- the profile
  set F : ℝ → ℂ := fun r ↦ f (r • e) with hF
  have hFc : ContDiff ℝ ∞ F := (f.smooth ⊤).comp (contDiff_id.smul contDiff_const)
  have hFe : ∀ r, F (-r) = F r := fun r ↦ hf _ _ (by rw [neg_smul, norm_neg])
  set g : ℝ → ℂ := fun t ↦ F √t with hg
  have hgc := fun N : ℕ ↦ contDiffOn_comp_sqrt N hFc hFe
  have hfg : ∀ x, f x = g (‖x‖ ^ 2) := by
    intro x
    simp only [hg, hF]
    rw [Real.sqrt_sq (norm_nonneg x)]
    exact hf _ _ (by rw [norm_smul, he, mul_one, norm_norm])
  obtain ⟨ρ, hρ⟩ := hfc.isCompact.isBounded.subset_closedBall (0 : V)
  have hgρ : ∀ t, ρ ^ 2 + 1 ≤ t → g t = 0 := by
    intro t ht
    simp only [hg, hF]
    by_contra h0
    have h1 := hρ (subset_tsupport f h0)
    rw [mem_closedBall_zero_iff, norm_smul, he, mul_one,
      Real.norm_of_nonneg (Real.sqrt_nonneg t)] at h1
    have h2 : t ≤ ρ ^ 2 := by
      have h3 : 0 ≤ t := by nlinarith [sq_nonneg ρ]
      calc t = √t ^ 2 := (Real.sq_sqrt h3).symm
        _ ≤ ρ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg t) h1 2
    linarith
  choose c hc using fun l : ℕ ↦ exists_prof_near (hgc (l + 1)) hgρ
    (δ := 1 / ((l : ℝ) + 1)) (by positivity)
  have hlim : Tendsto (fun l ↦ gsum V (c l)) atTop (𝓝 f) := by
    rw [(schwartz_withSeminorms ℝ V ℂ).tendsto_nhds]
    rintro ⟨a, b⟩ η hη
    obtain ⟨C, hC, d, h⟩ := exists_comp_normSq_bound V b
    obtain ⟨K, hK, hKb⟩ := exists_one_add_pow_mul_exp_le (a + d) Real.pi_pos
    have hsmall : ∀ᶠ l : ℕ in atTop, C * (b ! * 4 ^ b) * K * (1 / ((l : ℝ) + 1)) < η := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
        (C * (b ! * 4 ^ b) * K)
      rw [mul_zero] at h1
      exact h1.eventually_lt_const hη
    filter_upwards [hsmall, eventually_ge_atTop b] with l hl hlb
    refine lt_of_le_of_lt ?_ hl
    rw [map_sub_rev]
    refine SchwartzMap.seminorm_le_bound ℝ a b _ (by positivity) fun x ↦ ?_
    have h1 : ⇑(f - gsum V (c l)) = fun x : V ↦ (fun t ↦ g t - prof (c l) 0 t) (‖x‖ ^ 2) := by
      funext x
      rw [sub_apply, hfg, gsum_apply]
    have hd : ContDiffOn ℝ b (fun t ↦ g t - prof (c l) 0 t) (Set.Ici 0) :=
      (hgc b).sub ((contDiff_prof (c l)).of_le (mod_cast le_top)).contDiffOn
    have h2 := h _ hd x (b ! * 4 ^ b * (1 / ((l : ℝ) + 1)) * Real.exp (-(π * ‖x‖ ^ 2)))
      fun i hi ↦ by
        refine ((hc l).2 i (hi.trans hlb) _ (sq_nonneg ‖x‖)).trans ?_
        have h3 : (i ! : ℝ) ≤ b ! := by exact_mod_cast Nat.factorial_le hi
        have h4 : (4 : ℝ) ^ i ≤ 4 ^ b := pow_le_pow_right₀ (by norm_num) hi
        gcongr
    rw [h1]
    have hx := norm_nonneg x
    calc _ ≤ (1 + ‖x‖) ^ a * (C * (1 + ‖x‖) ^ d *
          (b ! * 4 ^ b * (1 / ((l : ℝ) + 1)) * Real.exp (-(π * ‖x‖ ^ 2)))) := by
          gcongr
          linarith
      _ = C * (b ! * 4 ^ b) * (1 / ((l : ℝ) + 1)) *
          ((1 + ‖x‖) ^ (a + d) * Real.exp (-(π * ‖x‖ ^ 2))) := by rw [pow_add]; ring
      _ ≤ C * (b ! * 4 ^ b) * (1 / ((l : ℝ) + 1)) * K := by
          gcongr
          exact hKb _ hx
      _ = _ := by ring
  exact mem_closure_of_tendsto hlim (Eventually.of_forall fun l ↦ ⟨c l, (hc l).1, rfl⟩)

-- The linear combinations of the Gaussians with purely imaginary `z` are dense in the radial
-- Schwartz functions on a finite-dimensional space of positive dimension.
public theorem mem_closure_gsum [FiniteDimensional ℝ V] {e : V} (he : ‖e‖ = 1) {f : 𝓢(V, ℂ)}
    (hf : ∀ x y : V, ‖x‖ = ‖y‖ → f x = f y) :
    f ∈ closure (gsum V '' {c | ∀ z ∈ c.support, z.re = 0}) := by
  set cut : V → ℝ := fun x ↦ Real.smoothTransition (2 - ‖x‖ ^ 2) with hcd
  have hcs' : ContDiff ℝ ∞ cut :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hcc : HasCompactSupport cut := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : V) 2) fun x hx ↦ ?_
    rw [mem_closedBall_zero_iff, not_le] at hx
    exact Real.smoothTransition.zero_of_nonpos (by nlinarith)
  have hc1 : cut =ᶠ[𝓝 0] 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : V) one_pos] with x hx
    rw [mem_ball_zero_iff] at hx
    exact Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg x])
  have hlim : Tendsto (fun ε : ℝ ↦ SchwartzMap.smulLeftCLM ℂ (fun x ↦ cut (ε • x)) f)
      (𝓝[≠] 0) (𝓝 f) :=
    (SchwartzMap.tendsto_smulLeftCLM_comp_smul f (g := hcc.toSchwartzMap hcs')
      hc1.eq_of_nhds).mono_left nhdsWithin_le_nhds
  refine isClosed_closure.mem_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hcs : HasCompactSupport (fun x ↦ cut (ε • x)) := hcc.comp_smul hε
  have htg := hcs.hasTemperateGrowth (hcs'.comp (contDiff_const_smul ε))
  apply mem_closure_of_hasCompactSupport he
  · intro x y hxy
    rw [SchwartzMap.smulLeftCLM_apply_apply htg, SchwartzMap.smulLeftCLM_apply_apply htg,
      hf x y hxy]
    simp only [hcd, norm_smul, hxy]
  · rw [SchwartzMap.smulLeftCLM_apply htg]
    exact hcs.smul_right

end MathlibExt.Analysis.CKMRVInterpolation.Internal
