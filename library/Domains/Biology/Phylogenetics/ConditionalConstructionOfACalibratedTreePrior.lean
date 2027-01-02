/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Domains.Biology.Phylogenetics.ReversedReconstructedYule

import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Conditional construction of a calibrated tree prior

Let `μ` be a reference measure on a space `G` of time trees, `fG` a tree prior density
(`∫⁻ fG ∂μ = 1`), `τ : G → ℝ` the age of the calibrated node, `fT` a Lebesgue density of the
law of `τ` under `fG`, and `ρT` a calibration density. The conditional construction (Eq. 4)
is `ρG g = fG g * (ρT (τ g) / fT (τ g))`.

`conditionalCalibratedPrior_spec` shows that `ρG` has total mass `1`, that the law of `τ`
under `ρG` has density `ρT` (property (I)), and that `ρG` is proportional to `fG` on each level
set of `τ` (property (II)): cross-multiplied for all pairs, and as a quotient of densities
whenever the denominator `ρG g₂` is nonzero and finite. For contrast, the law of `τ` under the
multiplicative prior `fG g * ρT (τ g)` has density `fT * ρT`, and after division by a positive
finite normalizing constant `Z` it is a probability density whose `τ`-marginal is
`fT * ρT / Z`. Finally, for the Yule prior (zero death rate, complete sampling) the age at which
a specified taxon attaches to the reconstructed tree has density `2 λ exp(-2 λ x)`: this
specializes `taggedPendantCDF_eq` and `pendant_density` of `ReversedReconstructedYule`.

Eq. 4 only makes sense where `fT > 0`, so the theorem assumes that `ρT` vanishes almost
everywhere where `fT` does; without this, property (I) fails. The tree space is an arbitrary
measurable space, so the statement covers trees restricted to a monophyletic clade.

## References

* [J. Heled and A. J. Drummond, *Calibrated tree priors for relaxed phylogenetics and
  divergence time estimation*, Systematic Biology 61(1) (2012) 138–149, Eqs. 1–5][heled2012]
  (not read; unverified).
-/

@[expose] public section

noncomputable section

namespace Domains.Biology.Phylogenetics.ConditionalConstructionOfACalibratedTreePrior

open MeasureTheory
open scoped ENNReal

variable {G : Type*} [MeasurableSpace G]

/-- The conditional calibrated tree prior of Eq. 4: `ρG g = fG g * ρT (τ g) / fT (τ g)`. -/
def conditionalCalibratedPrior (fG : G → ℝ≥0∞) (τ : G → ℝ) (fT ρT : ℝ → ℝ≥0∞) : G → ℝ≥0∞ :=
  fun g => fG g * (ρT (τ g) / fT (τ g))

end Domains.Biology.Phylogenetics.ConditionalConstructionOfACalibratedTreePrior

end

end

namespace Domains.Biology.Phylogenetics.ConditionalConstructionOfACalibratedTreePrior

open MeasureTheory
open scoped ENNReal

variable {G : Type*} [MeasurableSpace G]

-- Pushing forward a density of the form `k ∘ τ` along `τ` reweights the image by `k`.
private lemma map_withDensity_comp (ν : Measure G) {τ : G → ℝ} (hτ : Measurable τ)
    {k : ℝ → ℝ≥0∞} (hk : Measurable k) :
    (ν.withDensity (fun g => k (τ g))).map τ = (ν.map τ).withDensity k := by
  ext s hs
  rw [Measure.map_apply hτ hs, withDensity_apply _ (hτ hs), withDensity_apply _ hs,
    setLIntegral_map hs hk hτ]

-- Reweighting a prior by a function of `τ` reweights the marginal density of `τ` by it.
private lemma marginal_mul (μ : Measure G) {fG : G → ℝ≥0∞} (hfG : Measurable fG)
    {τ : G → ℝ} (hτ : Measurable τ) {fT : ℝ → ℝ≥0∞} (hfTm : Measurable fT)
    (hfT : (μ.withDensity fG).map τ = volume.withDensity fT)
    {k : ℝ → ℝ≥0∞} (hk : Measurable k) :
    (μ.withDensity (fun g => fG g * k (τ g))).map τ =
      volume.withDensity (fun x => fT x * k x) := by
  have h1 : μ.withDensity (fun g => fG g * k (τ g)) =
      (μ.withDensity fG).withDensity (fun g => k (τ g)) :=
    withDensity_mul μ hfG (hk.comp hτ)
  rw [h1, map_withDensity_comp _ hτ hk, hfT]
  exact (withDensity_mul volume hfTm hk).symm

-- Two measures on `ℝ` with densities agree on `univ`: the densities have the same integral.
private lemma lintegral_eq_of_map_eq {μ : Measure G} {f : G → ℝ≥0∞} {τ : G → ℝ}
    (hτ : Measurable τ) {k : ℝ → ℝ≥0∞} (h : (μ.withDensity f).map τ = volume.withDensity k) :
    ∫⁻ g, f g ∂μ = ∫⁻ x, k x := by
  have h' := congrArg (fun m : Measure ℝ => m Set.univ) h
  simpa only [Measure.map_apply hτ MeasurableSet.univ, Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using h'

-- On a level set of `τ`, a nonzero finite denominator `ρG g₂` cancels the common factor.
omit [MeasurableSpace G] in
private lemma fiber_ratio {fG : G → ℝ≥0∞} {τ : G → ℝ} {fT ρT : ℝ → ℝ≥0∞} {g₁ g₂ : G}
    (h : τ g₁ = τ g₂) (h0 : conditionalCalibratedPrior fG τ fT ρT g₂ ≠ 0)
    (htop : conditionalCalibratedPrior fG τ fT ρT g₂ ≠ ∞) :
    fG g₂ ≠ 0 ∧ fG g₂ ≠ ∞ ∧
      conditionalCalibratedPrior fG τ fT ρT g₁ / conditionalCalibratedPrior fG τ fT ρT g₂ =
        fG g₁ / fG g₂ := by
  simp only [conditionalCalibratedPrior, h] at h0 htop ⊢
  have hf0 := left_ne_zero_of_mul h0
  have hk0 := right_ne_zero_of_mul h0
  refine ⟨hf0, fun ht => htop (by rw [ht, ENNReal.top_mul hk0]), ?_⟩
  exact ENNReal.mul_div_mul_right _ _ hk0 (fun ht => htop (by rw [ht, ENNReal.mul_top hf0]))

-- Dividing the multiplicative product by its positive finite mass `Z` normalizes it.
private lemma normalized_product (μ : Measure G) {fG : G → ℝ≥0∞} (hfG : Measurable fG)
    {τ : G → ℝ} (hτ : Measurable τ) {fT : ℝ → ℝ≥0∞} (hfTm : Measurable fT)
    (hfT : (μ.withDensity fG).map τ = volume.withDensity fT)
    {ρT : ℝ → ℝ≥0∞} (hρT : Measurable ρT) {Z : ℝ≥0∞}
    (hZ : ∫⁻ g, fG g * ρT (τ g) ∂μ = Z) (hZ0 : Z ≠ 0) (hZt : Z ≠ ∞) :
    ∫⁻ x, fT x * ρT x = Z ∧ ∫⁻ g, fG g * ρT (τ g) / Z ∂μ = 1 ∧
      (μ.withDensity (fun g => fG g * ρT (τ g) / Z)).map τ =
        volume.withDensity (fun x => fT x * ρT x / Z) := by
  have hprod := marginal_mul μ hfG hτ hfTm hfT hρT
  have hnorm := marginal_mul μ hfG hτ hfTm hfT (hρT.div_const Z)
  simp only [← mul_div_assoc] at hnorm
  refine ⟨(lintegral_eq_of_map_eq hτ hprod).symm.trans hZ, ?_, hnorm⟩
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hZ0), hZ, ENNReal.mul_inv_cancel hZ0 hZt]

-- The tagged pendant edge of a Yule tree (death rate `0`, complete sampling) has density
-- `2 λ exp(-2 λ t)`.
private lemma yule_attachment (p : Phylogenetics.Reconstructed.Parameters) (hd : p.death = 0)
    (hs : (p.sampling : ℝ) = 1) (n : ℕ) (i : Fin (n + 2)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (Phylogenetics.Reconstructed.taggedPendantCDF p i)
      (2 * p.birth * Real.exp (-(2 * p.birth * t))) (Set.Ici 0) t := by
  rw [Phylogenetics.Reconstructed.taggedPendantCDF_eq p i]
  have hb : p.birth ≠ 0 := by
    have h := p.supercritical
    rw [hd] at h
    exact h.ne'
  have hE : Real.exp (p.birth * t) ≠ 0 := (Real.exp_pos _).ne'
  have hval : 2 * p.birth * Real.exp (-(2 * p.birth * t)) =
      2 * p.sampledBirth * p.growth ^ 3 * Real.exp (p.growth * t) /
        (p.sampledBirth * Real.exp (p.growth * t) -
          (p.death - p.birth * (1 - p.sampling))) ^ 3 := by
    simp only [Phylogenetics.Reconstructed.Parameters.sampledBirth,
      Phylogenetics.Reconstructed.Parameters.growth, hd, hs, sub_zero, one_mul, sub_self,
      mul_zero]
    rw [show -(2 * p.birth * t) = -(p.birth * t + p.birth * t) by ring, Real.exp_neg,
      Real.exp_add, eq_div_iff (pow_ne_zero 3 (mul_ne_zero hb hE))]
    calc 2 * p.birth * (Real.exp (p.birth * t) * Real.exp (p.birth * t))⁻¹ *
          (p.birth * Real.exp (p.birth * t)) ^ 3
        = 2 * p.birth * p.birth ^ 3 * Real.exp (p.birth * t) *
          ((Real.exp (p.birth * t) * Real.exp (p.birth * t))⁻¹ *
            (Real.exp (p.birth * t) * Real.exp (p.birth * t))) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (mul_ne_zero hE hE), mul_one]
  rw [hval]
  exact Phylogenetics.Reconstructed.pendant_density p (by omega) ht

/-- **Conditional construction of a calibrated tree prior** (Heled–Drummond, Eq. 4).

Let `μ` be a reference measure on the tree space `G`, `fG` a tree prior density with
`∫⁻ fG ∂μ = 1`, `τ` the (measurable) calibrated age, `fT` a Lebesgue density of the law of `τ`
under `fG`, and `ρT` a calibration density with `∫⁻ ρT = 1` that vanishes almost everywhere
where `fT` does. Then `ρG = conditionalCalibratedPrior fG τ fT ρT` satisfies:

* `∫⁻ ρG ∂μ = 1`;
* (I) the law of `τ` under `ρG` has Lebesgue density `ρT`;
* (II) if `τ g₁ = τ g₂` then `ρG g₁ * fG g₂ = ρG g₂ * fG g₁`; if moreover the denominator
  `ρG g₂` is nonzero and finite, then so is `fG g₂`, and `ρG g₁ / ρG g₂ = fG g₁ / fG g₂`
  (without that hypothesis the denominator is `0` or `∞`, where division in `ℝ≥0∞` is
  degenerate, and the quotients need not agree);
* (contrast) the law of `τ` under the multiplicative product `fG g * ρT (τ g)` has density
  `fT * ρT`; if its total mass `Z` is nonzero and finite, then `Z = ∫⁻ fT * ρT`, the normalized
  product `fG g * ρT (τ g) / Z` has total mass `1`, and its `τ`-marginal has density
  `fT * ρT / Z`, not `ρT`;
* (Yule special case) for linear birth–death parameters `p` with death rate `0` and sampling
  probability `1`, so birth rate `λ = p.birth > 0`, in a reconstructed tree with at least two
  tips the CDF `taggedPendantCDF p i` of the age at which a specified tip `i` attaches (its
  tagged pendant-edge length) has derivative `2 λ exp(-2 λ t)` within `[0, ∞)` at every
  `t ≥ 0`. -/
public theorem conditionalCalibratedPrior_spec (μ : Measure G)
    {fG : G → ℝ≥0∞} (hfG : Measurable fG) (hfG1 : ∫⁻ g, fG g ∂μ = 1)
    {τ : G → ℝ} (hτ : Measurable τ)
    {fT : ℝ → ℝ≥0∞} (hfTm : Measurable fT)
    (hfT : (μ.withDensity fG).map τ = volume.withDensity fT)
    {ρT : ℝ → ℝ≥0∞} (hρT : Measurable ρT) (hρT1 : ∫⁻ x, ρT x = 1)
    (hsupp : ∀ᵐ x, fT x = 0 → ρT x = 0) :
    (∫⁻ g, conditionalCalibratedPrior fG τ fT ρT g ∂μ = 1) ∧
    (μ.withDensity (conditionalCalibratedPrior fG τ fT ρT)).map τ = volume.withDensity ρT ∧
    (∀ g₁ g₂, τ g₁ = τ g₂ →
      conditionalCalibratedPrior fG τ fT ρT g₁ * fG g₂ =
        conditionalCalibratedPrior fG τ fT ρT g₂ * fG g₁) ∧
    (∀ g₁ g₂, τ g₁ = τ g₂ → conditionalCalibratedPrior fG τ fT ρT g₂ ≠ 0 →
      conditionalCalibratedPrior fG τ fT ρT g₂ ≠ ∞ →
      fG g₂ ≠ 0 ∧ fG g₂ ≠ ∞ ∧
        conditionalCalibratedPrior fG τ fT ρT g₁ / conditionalCalibratedPrior fG τ fT ρT g₂ =
          fG g₁ / fG g₂) ∧
    (μ.withDensity (fun g => fG g * ρT (τ g))).map τ =
      volume.withDensity (fun x => fT x * ρT x) ∧
    (∀ Z, ∫⁻ g, fG g * ρT (τ g) ∂μ = Z → Z ≠ 0 → Z ≠ ∞ →
      ∫⁻ x, fT x * ρT x = Z ∧ ∫⁻ g, fG g * ρT (τ g) / Z ∂μ = 1 ∧
      (μ.withDensity (fun g => fG g * ρT (τ g) / Z)).map τ =
        volume.withDensity (fun x => fT x * ρT x / Z)) ∧
    (∀ p : Phylogenetics.Reconstructed.Parameters, p.death = 0 → (p.sampling : ℝ) = 1 →
      ∀ (n : ℕ) (i : Fin (n + 2)) (t : ℝ), 0 ≤ t →
        HasDerivWithinAt (Phylogenetics.Reconstructed.taggedPendantCDF p i)
          (2 * p.birth * Real.exp (-(2 * p.birth * t))) (Set.Ici 0) t) := by
  -- `fT` is the density of a probability measure, hence finite almost everywhere.
  have hfT1 : ∫⁻ x, fT x = 1 := (lintegral_eq_of_map_eq hτ hfT).symm.trans hfG1
  have hfin : ∀ᵐ x, fT x < ∞ := ae_lt_top hfTm (by rw [hfT1]; exact ENNReal.one_ne_top)
  have hk : Measurable fun x => ρT x / fT x := hρT.div hfTm
  have hI : (μ.withDensity (conditionalCalibratedPrior fG τ fT ρT)).map τ =
      volume.withDensity ρT := by
    change (μ.withDensity fun g => fG g * (ρT (τ g) / fT (τ g))).map τ = _
    rw [marginal_mul μ hfG hτ hfTm hfT hk]
    refine withDensity_congr_ae ?_
    filter_upwards [hfin, hsupp] with x hx hs
    by_cases h0 : fT x = 0
    · rw [h0, hs h0, zero_mul]
    · exact ENNReal.mul_div_cancel h0 hx.ne
  refine ⟨(lintegral_eq_of_map_eq hτ hI).trans hρT1, hI, ?_, ?_,
    marginal_mul μ hfG hτ hfTm hfT hρT, ?_, ?_⟩
  · intro g₁ g₂ h
    simp only [conditionalCalibratedPrior, h]
    ring
  · exact fun g₁ g₂ h h0 htop => fiber_ratio h h0 htop
  · exact fun Z hZ hZ0 hZt => normalized_product μ hfG hτ hfTm hfT hρT hZ hZ0 hZt
  · exact fun p hd hs n i t ht => yule_attachment p hd hs n i ht

end Domains.Biology.Phylogenetics.ConditionalConstructionOfACalibratedTreePrior
