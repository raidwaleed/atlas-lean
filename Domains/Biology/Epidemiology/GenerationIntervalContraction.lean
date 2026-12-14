/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.EulerLotka
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.ConditionalProbability

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Mean generation interval contraction under competing infectious contacts

Proves Lemma 1 of Kenah, Lipsitch, and Robins (2007): under escape-probability selection weighting
by an antitone survival function $S : (0, \infty) \to [0, 1]$, the mean observed generation
interval $\mathbb{E}[G \mid \text{transmission}]$ is at most the mean intrinsic infectious-contact
interval $\mathbb{E}[\tau \mid \tau < \infty]$, with equality when $\tau$ is a.s. constant or
$S = 1$ a.s. on finite contacts.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace WantedExt.Biology.GenerationIntervalContractionWanted

private lemma integral_antitone_mul_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (S : ℝ → ℝ)
    (hX_meas : Measurable X) (hX_pos : ∀ᵐ ω ∂P, 0 < X ω)
    (hX_int : Integrable X P)
    (hS_meas : Measurable S) (hS_range : ∀ x, 0 ≤ S x ∧ S x ≤ 1)
    (hS_anti : AntitoneOn S (Set.Ioi 0)) :
    ∫ ω, S (X ω) * X ω ∂P ≤ (∫ ω, S (X ω) ∂P) * (∫ ω, X ω ∂P) := by
  have hSX_bdd : ∀ ω, ‖S (X ω)‖ ≤ 1 := fun ω => by
    rw [Real.norm_of_nonneg (hS_range (X ω)).1]
    exact (hS_range (X ω)).2
  have hSX_int : Integrable (fun ω => S (X ω)) P :=
    Integrable.of_bound (hS_meas.comp hX_meas).aestronglyMeasurable 1 (ae_of_all P hSX_bdd)
  have hSXX_int : Integrable (fun ω => S (X ω) * X ω) P :=
    hX_int.bdd_mul (hS_meas.comp hX_meas).aestronglyMeasurable (ae_of_all P hSX_bdd)
  have hprod_nonpos : ∀ᵐ p : Ω × Ω ∂(P.prod P),
      (S (X p.1) - S (X p.2)) * (X p.1 - X p.2) ≤ 0 := by
    have hp1 : ∀ᵐ p : Ω × Ω ∂(P.prod P), 0 < X p.1 := Measure.quasiMeasurePreserving_fst.ae hX_pos
    have hp2 : ∀ᵐ p : Ω × Ω ∂(P.prod P), 0 < X p.2 := Measure.quasiMeasurePreserving_snd.ae hX_pos
    filter_upwards [hp1, hp2] with p h1 h2
    rcases le_total (X p.1) (X p.2) with hle | hle
    · have hS : S (X p.2) ≤ S (X p.1) := hS_anti h1 h2 hle
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hS) (sub_nonpos.mpr hle)
    · have hS : S (X p.1) ≤ S (X p.2) := hS_anti h2 h1 hle
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hS) (sub_nonneg.mpr hle)
  have hint_nonpos : ∫ p : Ω × Ω, (S (X p.1) - S (X p.2)) * (X p.1 - X p.2) ∂(P.prod P) ≤ 0 :=
    integral_nonpos_of_ae hprod_nonpos
  have h_eq :
      ∫ p : Ω × Ω, (S (X p.1) - S (X p.2)) * (X p.1 - X p.2) ∂(P.prod P) =
        2 * (∫ ω, S (X ω) * X ω ∂P - (∫ ω, S (X ω) ∂P) * (∫ ω, X ω ∂P)) := by
    have h1 : Integrable (fun p : Ω × Ω => S (X p.1) * X p.1) (P.prod P) :=
      hSXX_int.comp_fst (ν := P)
    have h2 : Integrable (fun p : Ω × Ω => S (X p.1) * X p.2) (P.prod P) :=
      hSX_int.mul_prod hX_int
    have h3 : Integrable (fun p : Ω × Ω => S (X p.2) * X p.1) (P.prod P) :=
      (hX_int.mul_prod hSX_int).congr (ae_of_all _ fun p => mul_comm _ _)
    have h4 : Integrable (fun p : Ω × Ω => S (X p.2) * X p.2) (P.prod P) :=
      hSXX_int.comp_snd (μ := P)
    have hi12 : Integrable (fun p : Ω × Ω => S (X p.1) * X p.1 - S (X p.1) * X p.2) (P.prod P) :=
      h1.sub h2
    have hi123 : Integrable
        (fun p : Ω × Ω => S (X p.1) * X p.1 - S (X p.1) * X p.2 - S (X p.2) * X p.1)
        (P.prod P) := hi12.sub h3
    have hexp :
        (fun p : Ω × Ω => (S (X p.1) - S (X p.2)) * (X p.1 - X p.2)) =
          fun p : Ω × Ω =>
            S (X p.1) * X p.1 - S (X p.1) * X p.2 - S (X p.2) * X p.1 + S (X p.2) * X p.2 := by
      ext p; ring
    rw [hexp, integral_add hi123 h4, integral_sub hi12 h3, integral_sub h1 h2]
    have hfst : (∫ p : Ω × Ω, S (X p.1) * X p.1 ∂(P.prod P)) = ∫ ω, S (X ω) * X ω ∂P := by
      rw [integral_prod _ h1]
      simp [integral_const, probReal_univ]
    have hsnd : (∫ p : Ω × Ω, S (X p.2) * X p.2 ∂(P.prod P)) = ∫ ω, S (X ω) * X ω ∂P := by
      rw [integral_prod_symm _ h4]
      simp [integral_const, probReal_univ]
    rw [hfst, hsnd, integral_prod_mul (f := fun ω => S (X ω)) (g := X),
      show (∫ p : Ω × Ω, S (X p.2) * X p.1 ∂(P.prod P)) =
          (∫ ω, X ω ∂P) * (∫ ω, S (X ω) ∂P) from by
        simp_rw [mul_comm (S (X _)) (X _)]
        exact integral_prod_mul (f := X) (g := fun ω => S (X ω))]
    ring
  linarith

/-- **Mean generation interval contraction under competing infectious contacts.**
For a fixed ordered pair in the general stochastic SIR model, `τ` is the positive
infectious-contact interval, with `∞` denoting no contact, and `transmission` is the event
that the first individual infects the second. On this event the generation interval `G`
equals `τ`. The function `S x` is the probability of escaping all competing contacts,
including importations, between the first individual's infection and time `x` later.

The source's escape-weighting mechanism is expressed by `hselection`: the unnormalized
contact-interval law on actual transmissions is the finite-contact law weighted by `S`.
This identity is required after marginalizing the random recovery period. Measurability,
positive conditioning probabilities and integrability make both conditional means finite.
Finite recovery almost surely alone does not imply integrability.

The observed mean is at most the intrinsic mean. Equality holds if the finite contact
interval is almost surely constant or there is no competition (`S = 1` almost surely on
finite contacts). Constancy only within recovery strata does not imply unconditional
equality, since transmission can change the distribution of recovery periods.

Global prevalence and rapid transmission within contact clusters supply global and local
competition, respectively. The source's discussion of fastest contraction and the effect
on estimates using a fixed generation or serial interval distribution is qualitative.
Generation laws can be used with
`MathlibExt.Biology.Epidemiology.EulerLotka.reproductionNumber`; no ordering of those
reproduction-number estimates follows from a mean comparison alone.

Source: E. Kenah, M. Lipsitch and J. M. Robins, "Generation interval contraction and epidemic
data analysis" (2007), Sections 2–3, Lemma 1,
https://doi.org/10.48550/arXiv.0706.2024. -/
theorem mean_generationInterval_le_mean_contactInterval
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (τ : Ω → ℝ≥0∞) (G : Ω → ℝ) (transmission : Set Ω) (S : ℝ → ℝ)
    (hτ : Measurable τ) (hτpos : ∀ᵐ ω ∂μ, 0 < τ ω)
    (htransmission : MeasurableSet transmission)
    (hfinite : transmission ⊆ {ω | τ ω < ∞})
    (hcfinite : 0 < μ {ω | τ ω < ∞}) (hctransmission : 0 < μ transmission)
    (hG : ∀ᵐ ω ∂μ.restrict transmission, G ω = (τ ω).toReal)
    (hS : Measurable S) (hSrange : ∀ x, 0 ≤ S x ∧ S x ≤ 1)
    (hSanti : AntitoneOn S (Set.Ioi 0))
    (hselection :
      Measure.map (fun ω => (τ ω).toReal) (μ.restrict transmission) =
        (Measure.map (fun ω => (τ ω).toReal) (μ.restrict {ω | τ ω < ∞})).withDensity
          (fun x => ENNReal.ofReal (S x)))
    (hcontactMean : Integrable (fun ω => (τ ω).toReal) μ[|{ω | τ ω < ∞}])
    (hgenerationMean : Integrable G μ[|transmission]) :
    (∫ ω, G ω ∂μ[|transmission]) ≤ ∫ ω, (τ ω).toReal ∂μ[|{ω | τ ω < ∞}] ∧
      ((∃ c : ℝ, ∀ᵐ ω ∂μ[|{ω | τ ω < ∞}], (τ ω).toReal = c) →
        (∫ ω, G ω ∂μ[|transmission]) = ∫ ω, (τ ω).toReal ∂μ[|{ω | τ ω < ∞}]) ∧
      ((∀ᵐ ω ∂μ[|{ω | τ ω < ∞}], S (τ ω).toReal = 1) →
        (∫ ω, G ω ∂μ[|transmission]) = ∫ ω, (τ ω).toReal ∂μ[|{ω | τ ω < ∞}]) := by
  let F : Set Ω := {ω | τ ω < ∞}
  let X : Ω → ℝ := fun ω => (τ ω).toReal
  have _ := htransmission
  have _ := hfinite
  have _ := hgenerationMean
  have hF_meas : MeasurableSet F := hτ measurableSet_Iio
  have hX_meas : Measurable X := ENNReal.measurable_toReal.comp hτ
  have hF_ne_top : μ F ≠ ∞ := measure_ne_top μ F
  have hT_ne_top : μ transmission ≠ ∞ := measure_ne_top μ transmission
  have : IsProbabilityMeasure μ[|F] := cond_isProbabilityMeasure hcfinite.ne'
  have : IsProbabilityMeasure μ[|transmission] := cond_isProbabilityMeasure hctransmission.ne'
  have hX_pos_F : ∀ᵐ ω ∂μ[|F], 0 < X ω := by
    have h1 : ∀ᵐ ω ∂(μ.restrict F), 0 < τ ω := ae_restrict_of_ae hτpos
    have h2 : ∀ᵐ ω ∂(μ.restrict F), τ ω < ∞ := ae_restrict_mem hF_meas
    have h3 : ∀ᵐ ω ∂(μ.restrict F), 0 < X ω := by
      filter_upwards [h1, h2] with ω hpos hlt
      exact ENNReal.toReal_pos hpos.ne' hlt.ne
    rw [ProbabilityTheory.cond, ae_iff, smul_apply, smul_eq_mul, ae_iff.mp h3, mul_zero]
  have hSX_bdd : ∀ ω, ‖S (X ω)‖ ≤ 1 := fun ω => by
    rw [Real.norm_of_nonneg (hSrange (X ω)).1]
    exact (hSrange (X ω)).2
  have hSX_int : Integrable (fun ω => S (X ω)) μ[|F] :=
    Integrable.of_bound (hS.comp hX_meas).aestronglyMeasurable 1 (ae_of_all _ hSX_bdd)
  have hSXX_int : Integrable (fun ω => S (X ω) * X ω) μ[|F] :=
    hcontactMean.bdd_mul (hS.comp hX_meas).aestronglyMeasurable (ae_of_all _ hSX_bdd)
  have h_mass : ∫ ω, S (X ω) ∂μ[|F] = (μ transmission).toReal / (μ F).toReal := by
    have hsel_univ := congr_arg (fun m : Measure ℝ => m Set.univ) hselection
    rw [Measure.map_apply hX_meas MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      lintegral_map hS.ennreal_ofReal hX_meas] at hsel_univ
    have hlin : (∫⁻ ω, ENNReal.ofReal (S (X ω)) ∂(μ.restrict F)).toReal =
        (μ transmission).toReal := congr_arg ENNReal.toReal hsel_univ.symm
    have hSX_int_res : Integrable (fun ω => S (X ω)) (μ.restrict F) :=
      Integrable.of_bound (hS.comp hX_meas).aestronglyMeasurable 1 (ae_of_all _ hSX_bdd)
    have h_eq_res : (∫⁻ ω, ENNReal.ofReal (S (X ω)) ∂(μ.restrict F)).toReal =
        ∫ ω, S (X ω) ∂(μ.restrict F) :=
      (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => (hSrange (X ω)).1)
        (hS.comp hX_meas).aestronglyMeasurable).symm
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
      ← h_eq_res, hlin, div_eq_inv_mul]
  have h_mass_pos : 0 < ∫ ω, S (X ω) ∂μ[|F] := by
    rw [h_mass]
    exact div_pos (ENNReal.toReal_pos hctransmission.ne' hT_ne_top)
      (ENNReal.toReal_pos hcfinite.ne' hF_ne_top)
  have h_num : ∫ ω, S (X ω) * X ω ∂μ[|F] =
      (∫ ω, G ω ∂μ[|transmission]) * (∫ ω, S (X ω) ∂μ[|F]) := by
    have hG_cond : ∀ᵐ ω ∂μ[|transmission], G ω = X ω := by
      rw [ProbabilityTheory.cond, ae_iff, smul_apply, smul_eq_mul, ae_iff.mp hG, mul_zero]
    rw [integral_congr_ae hG_cond, h_mass]
    have h1 : ∫ ω, X ω ∂μ[|transmission] =
        (μ transmission).toReal⁻¹ * ∫ ω, X ω ∂(μ.restrict transmission) := by
      rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    have h2 : ∫ ω, X ω ∂(μ.restrict transmission) =
        ∫ x, x ∂(Measure.map X (μ.restrict transmission)) :=
      (integral_map hX_meas.aemeasurable aestronglyMeasurable_id).symm
    have h3 : ∫ x, x ∂(Measure.map X (μ.restrict F)).withDensity (fun x => ENNReal.ofReal (S x)) =
        ∫ x, S x * x ∂(Measure.map X (μ.restrict F)) := by
      rw [integral_withDensity_eq_integral_toReal_smul hS.ennreal_ofReal
        (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [smul_eq_mul, ENNReal.toReal_ofReal (hSrange x).1]
    have h4 : ∫ x, S x * x ∂(Measure.map X (μ.restrict F)) =
        ∫ ω, S (X ω) * X ω ∂(μ.restrict F) :=
      integral_map hX_meas.aemeasurable ((hS.mul measurable_id).aestronglyMeasurable)
    have h5 : ∫ ω, S (X ω) * X ω ∂μ[|F] =
        (μ F).toReal⁻¹ * ∫ ω, S (X ω) * X ω ∂(μ.restrict F) := by
      rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    rw [h5, ← h4, ← h3, ← hselection, ← h2, h1]
    have hT_pos : (μ transmission).toReal ≠ 0 :=
      (ENNReal.toReal_pos hctransmission.ne' hT_ne_top).ne'
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · have hcheb := integral_antitone_mul_le μ[|F] X S hX_meas hX_pos_F hcontactMean hS hSrange hSanti
    rw [h_num, mul_comm (∫ ω, S (X ω) ∂μ[|F])] at hcheb
    exact le_of_mul_le_mul_right hcheb h_mass_pos
  · rintro ⟨c, hc⟩
    have hX_int_eq : ∫ ω, X ω ∂μ[|F] = c := by
      rw [integral_congr_ae hc, integral_const, probReal_univ, one_smul]
    have hSXX_eq : ∫ ω, S (X ω) * X ω ∂μ[|F] = c * ∫ ω, S (X ω) ∂μ[|F] := by
      have hc' : ∀ᵐ ω ∂μ[|F], S (X ω) * X ω = c * S (X ω) := by
        filter_upwards [hc] with ω hω
        have hω' : X ω = c := hω
        rw [hω', mul_comm]
      rw [integral_congr_ae hc', integral_const_mul]
    rw [h_num, mul_comm c] at hSXX_eq
    rw [mul_comm (∫ ω, S (X ω) ∂μ[|F]) c] at hSXX_eq
    exact (mul_right_cancel₀ h_mass_pos.ne' hSXX_eq).trans hX_int_eq.symm
  · intro hS1
    have hmass1 : ∫ ω, S (X ω) ∂μ[|F] = 1 := by
      rw [integral_congr_ae hS1, integral_const, probReal_univ, one_smul]
    have hSXX_eq : ∫ ω, S (X ω) * X ω ∂μ[|F] = ∫ ω, X ω ∂μ[|F] := by
      refine integral_congr_ae ?_
      filter_upwards [hS1] with ω hω
      rw [hω, one_mul]
    rw [h_num, hmass1, mul_one] at hSXX_eq
    dsimp only [X, F] at hSXX_eq
    exact hSXX_eq

end WantedExt.Biology.GenerationIntervalContractionWanted
