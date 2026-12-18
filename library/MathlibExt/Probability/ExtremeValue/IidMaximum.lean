/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

/-!
# Maxima of independent, identically distributed samples

Target statements about the maximum `M_n` of `n` independent real random variables with a
common distribution function `F`: its exact law `F ^ n`, the moving-cutoff criterion
`P(M_n ≤ t_n) → e^{-τ} ↔ n (1 - F t_n) → τ`, and the endpoint limit `e^x` of `n (M_n - 1)`
for uniform observations on `[0, 1]`.

## References

* R. A. Davis, *Extreme Value Theory in Time Series Analysis*, lecture slides, Strasbourg,
  June 2008, <https://irma.math.unistra.fr/~guillou/meeting/Davis1.pdf>.
* M. R. Leadbetter and H. Rootzén, *Extremal Theory for Stochastic Processes*, preprint 1987
  no. 5, Institute of Mathematical Statistics, University of Copenhagen,
  <https://www.math.ku.dk/bibliotek/arkivet/preprints-fra-ims/1987/preprint_1987_-_no_5_leadbetter__m.r.__rootz_n__holger_-_extremal_theory_for_stochastic_processes.pdf>.
-/

@[expose] public section

universe u

open MeasureTheory ProbabilityTheory Filter Topology

namespace MathlibExt.Probability.IidMaximumWanted

/-- For independent real random variables indexed by a nonempty finite type, the probability that
their maximum is at most `t` is the product of the probabilities that each is at most `t`. -/
private lemma measureReal_iSup_le_eq_prod {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] {Y : ι → Ω → ℝ} (hind : iIndepFun Y P) (t : ℝ) :
    P.real {ω | ⨆ i, Y i ω ≤ t} = ∏ i, P.real {ω | Y i ω ≤ t} := by
  have hset : {ω | ⨆ i, Y i ω ≤ t} = ⋂ i ∈ (Finset.univ : Finset ι), Y i ⁻¹' Set.Iic t := by
    ext ω
    simp [ciSup_le_iff (Set.finite_range _).bddAbove]
  rw [measureReal_def, hset,
    hind.measure_inter_preimage_eq_mul Finset.univ (fun _ _ => measurableSet_Iic),
    ENNReal.toReal_prod]
  rfl


set_option linter.unusedVariables false in
/-- **The exact law of a sample maximum.** Let `X 1, …, X n` (indexed by `Fin n`, `n ≥ 1`) be
mutually independent real random variables, each with the distribution of the first, so they
share the distribution function `F t = P(X₁ ≤ t)`. For the maximum `M_n = ⨆ i, X i` and every
real `t`, `P(M_n ≤ t) = F t ^ n`. Consequently, for a centering `b` and a scale `a > 0`,
`P((M_n - b) / a ≤ x) = F (b + a x) ^ n` for every real `x`.

Source: R. A. Davis, *Extreme Value Theory in Time Series Analysis*, Strasbourg slides, June
2008, slides 4–5 (“Classical Extreme Value Theory” and “Extremal Types Theorem”),
https://irma.math.unistra.fr/~guillou/meeting/Davis1.pdf. -/
theorem iid_maximum_cdf {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (hn : 1 ≤ n) (X : Fin n → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X ⟨0, hn⟩) P P) :
    (∀ t : ℝ, P.real {ω | ⨆ i, X i ω ≤ t} = P.real {ω | X ⟨0, hn⟩ ω ≤ t} ^ n) ∧
      ∀ (b a : ℝ), 0 < a → ∀ x : ℝ,
        P.real {ω | ((⨆ i, X i ω) - b) / a ≤ x} = P.real {ω | X ⟨0, hn⟩ ω ≤ b + a * x} ^ n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hF : ∀ t i, P.real {ω | X i ω ≤ t} = P.real {ω | X ⟨0, hn⟩ ω ≤ t} := fun t i => by
    simp only [measureReal_def]
    exact congrArg ENNReal.toReal ((hident i).measure_mem_eq measurableSet_Iic)
  have h1 : ∀ t : ℝ, P.real {ω | ⨆ i, X i ω ≤ t} = P.real {ω | X ⟨0, hn⟩ ω ≤ t} ^ n := by
    intro t
    rw [measureReal_iSup_le_eq_prod hind t, Finset.prod_congr rfl fun i _ => hF t i,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine ⟨h1, fun b a ha x => ?_⟩
  have hset : {ω | ((⨆ i, X i ω) - b) / a ≤ x} = {ω | ⨆ i, X i ω ≤ b + a * x} := by
    ext ω
    simp only [Set.mem_ofPred_eq, div_le_iff₀ ha]
    constructor <;> intro h <;> linarith
  rw [hset, h1]

set_option linter.unusedVariables false in
/-- **A moving cutoff for an IID maximum.** Let `X 0, X 1, …` be mutually independent real
random variables, each with the distribution of `X 0`, whose distribution function is
`F t = P(X 0 ≤ t)`, and let `M_n` be the maximum of the first `n` of them. For every sequence of
real cutoffs `t n` and every finite `τ ≥ 0`, `P(M_n ≤ t n) → e^{-τ}` if and only if
`n (1 - F (t n)) → τ`. (The term `n = 0`, an empty maximum, does not affect either limit.)

Source: M. R. Leadbetter and H. Rootzén, *Extremal Theory for Stochastic Processes*,
preprint 1987 no. 5, Institute of Mathematical Statistics, University of Copenhagen, §1.2,
Lemma 1.2.2, equations (1.2.2)–(1.2.3); R. A. Davis, *Extreme Value Theory in Time Series
Analysis*, Strasbourg slides, June 2008, slide 4,
https://irma.math.unistra.fr/~guillou/meeting/Davis1.pdf. -/
theorem iid_maximum_tendsto_exp_neg_iff {Ω : Type u} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (t : ℕ → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) :
    Tendsto (fun n : ℕ => P.real {ω | ⨆ i : Fin n, X i ω ≤ t n}) atTop (𝓝 (Real.exp (-τ))) ↔
      Tendsto (fun n : ℕ => (n : ℝ) * (1 - P.real {ω | X 0 ω ≤ t n})) atTop (𝓝 τ) := by
  set F : ℕ → ℝ := fun n => P.real {ω | X 0 ω ≤ t n} with hFdef
  have hF0 : ∀ n, 0 ≤ F n := fun n => measureReal_nonneg
  have hF1 : ∀ n, F n ≤ 1 := fun n => measureReal_le_one
  have hev : (fun n : ℕ => P.real {ω | ⨆ i : Fin n, X i ω ≤ t n}) =ᶠ[atTop]
      fun n => F n ^ n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [measureReal_iSup_le_eq_prod (hind.precomp Fin.val_injective) (t n),
      Finset.prod_congr rfl fun i _ => ?_, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp only [hFdef, measureReal_def]
    exact congrArg ENNReal.toReal ((hident i).measure_mem_eq measurableSet_Iic)
  rw [tendsto_congr' hev]
  constructor
  · intro hp
    have hpos : ∀ᶠ n in atTop, 0 < F n ^ n := hp.eventually (lt_mem_nhds (Real.exp_pos _))
    have hFpos : ∀ᶠ n in atTop, 0 < F n := by
      filter_upwards [hpos, eventually_ge_atTop 1] with n hn hn1
      rcases (hF0 n).lt_or_eq with h | h
      · exact h
      · rw [← h, zero_pow (by omega)] at hn
        exact absurd hn (lt_irrefl 0)
    -- `v n = -log (F n)` satisfies `n v n → τ`
    have hlog : Tendsto (fun n : ℕ => (n : ℝ) * -Real.log (F n)) atTop (𝓝 τ) := by
      have h := (hp.log (Real.exp_pos _).ne').neg
      rw [Real.log_exp, neg_neg] at h
      refine h.congr' ?_
      filter_upwards [hFpos] with n hn
      rw [Real.log_pow, mul_neg]
    have hv0 : Tendsto (fun n : ℕ => -Real.log (F n)) atTop (𝓝 0) := by
      refine (hlog.div_atTop tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      field_simp
    have hlow : Tendsto (fun n : ℕ => (n : ℝ) * -Real.log (F n) * Real.exp (Real.log (F n)))
        atTop (𝓝 τ) := by
      have hlog0 : Tendsto (fun n : ℕ => Real.log (F n)) atTop (𝓝 0) := by
        simpa using hv0.neg
      have h := hlog.mul ((Real.continuous_exp.tendsto 0).comp hlog0)
      simpa [Function.comp_def] using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hlog ?_ ?_
    · filter_upwards [hFpos] with n hn
      have hexp := Real.exp_log hn
      rw [hexp]
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have key : -Real.log (F n) * F n ≤ 1 - F n := by
        have h2 := Real.add_one_le_exp (-Real.log (F n))
        have h3 : Real.exp (-Real.log (F n)) = (F n)⁻¹ := by rw [Real.exp_neg, hexp]
        rw [h3] at h2
        have h4 : (-Real.log (F n) + 1) * F n ≤ 1 := by
          calc (-Real.log (F n) + 1) * F n ≤ (F n)⁻¹ * F n :=
                mul_le_mul_of_nonneg_right h2 hn.le
            _ = 1 := inv_mul_cancel₀ hn.ne'
        linarith
      calc (n : ℝ) * -Real.log (F n) * F n = n * (-Real.log (F n) * F n) := by ring
        _ ≤ n * (1 - F n) := mul_le_mul_of_nonneg_left key hn0
    · filter_upwards [hFpos] with n hn
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have key : 1 - F n ≤ -Real.log (F n) := by
        have h := Real.log_le_sub_one_of_pos hn
        linarith
      exact mul_le_mul_of_nonneg_left key hn0
  · intro hu
    have h : Tendsto (fun n : ℕ => (n : ℝ) * (-(1 - F n))) atTop (𝓝 (-τ)) := by
      simpa only [mul_neg] using hu.neg
    have h2 := Real.tendsto_one_add_pow_exp_of_tendsto h
    refine h2.congr fun n => ?_
    congr 1
    ring

set_option linter.unusedVariables false in
/-- **Endpoint scaling of a uniform maximum.** Let `X 0, X 1, …` be mutually independent, each
uniformly distributed on `[0, 1]`, and let `M_n` be the maximum of the first `n` of them. For
every fixed `x ≤ 0`, `P(n (M_n - 1) ≤ x) → e^x` as `n → ∞`. (The term `n = 0` does not affect
the limit.)

Source: R. A. Davis, *Extreme Value Theory in Time Series Analysis*, Strasbourg slides, June
2008, slide 7, example 1 (uniform law, `a_n = 1/n`, `b_n = 1`),
https://irma.math.unistra.fr/~guillou/meeting/Davis1.pdf. -/
theorem uniform_maximum_endpoint_limit {Ω : Type u} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hunif : ∀ i, pdf.IsUniform (X i) (Set.Icc (0 : ℝ) 1) P) (x : ℝ) (hx : x ≤ 0) :
    Tendsto (fun n : ℕ => P.real {ω | (n : ℝ) * ((⨆ i : Fin n, X i ω) - 1) ≤ x}) atTop
      (𝓝 (Real.exp x)) := by
  have hvol : MeasureTheory.volume (Set.Icc (0 : ℝ) 1) = 1 := by simp
  have hcdf : ∀ i, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → P.real {ω | X i ω ≤ s} = s := by
    intro i s hs0 hs1
    have h := (hunif i).measure_preimage (measurableSet_Iic (a := s))
    have hset : Set.Icc (0 : ℝ) 1 ∩ Set.Iic s = Set.Icc 0 s := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
      constructor
      · rintro ⟨⟨h0, -⟩, h⟩
        exact ⟨h0, h⟩
      · rintro ⟨h0, h⟩
        exact ⟨⟨h0, h.trans hs1⟩, h⟩
    rw [hset, Real.volume_Icc, hvol, div_one, sub_zero] at h
    rw [measureReal_def]
    change (P (X i ⁻¹' Set.Iic s)).toReal = s
    rw [h, ENNReal.toReal_ofReal hs0]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, -x ≤ N := exists_nat_ge (-x)
  refine (Real.tendsto_one_add_div_pow_exp x).congr' ?_
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnN : N ≤ n := le_of_max_le_left hn
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hnN
  have hs0 : 0 ≤ 1 + x / n := by
    have : -1 ≤ x / n := by
      rw [le_div_iff₀ hnpos]
      linarith
    linarith
  have hs1 : 1 + x / n ≤ 1 := by
    have : x / n ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx hnpos.le
    linarith
  have hset : {ω | (n : ℝ) * ((⨆ i : Fin n, X i ω) - 1) ≤ x} =
      {ω | ⨆ i : Fin n, X i ω ≤ 1 + x / n} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [← sub_le_iff_le_add', le_div_iff₀ hnpos, mul_comm]
  rw [hset, measureReal_iSup_le_eq_prod (hind.precomp Fin.val_injective) _,
    Finset.prod_congr rfl fun (i : Fin n) _ => hcdf (i : ℕ) _ hs0 hs1, Finset.prod_const,
    Finset.card_univ,
    Fintype.card_fin]

end MathlibExt.Probability.IidMaximumWanted
