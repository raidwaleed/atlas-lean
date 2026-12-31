/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform

open scoped BigOperators

namespace Cslib.Security.QuantitativeInformationFlow

/-!
# Min-entropy leakage

Vulnerability, posterior vulnerability and min-entropy leakage for finite
secrets and observations, with the `log2 |O|` upper bound and the exact
leakage of deterministic channels under the uniform prior.

## References

The formalized notions follow Geoffrey Smith, *On the Foundations of
Quantitative Information Flow*, FoSSaCS 2009:

- `vulnerability`: prior vulnerability, the maximum prior mass of any secret.
- `posteriorVulnerability`: posterior vulnerability, the sum over observations
  of the maximum joint mass of any secret with that observation.
- `minEntropyLeakage`: min-entropy leakage, the binary log of posterior over
  prior vulnerability.
- `posterior_le_card_mul` and `leakage_le_log_card`: the `|O|` bound on
  posterior vulnerability and the resulting `log2 |O|` bound on leakage.
- `posterior_det_uniform` and `leakage_det_uniform`: exact posterior and
  leakage of deterministic channels under the uniform prior.
- `posterior_const_channel` and `leakage_const_channel`: channels independent
  of the secret preserve vulnerability and leak nothing.
-/

noncomputable section

/-- Prior vulnerability: the maximum prior mass of any secret. -/
@[expose] public def vulnerability {X : Type*} [Fintype X] [Nonempty X]
  (pi : PMF X) : Real :=
  Finset.univ.sup' Finset.univ_nonempty fun x => (pi x).toReal

/-- Posterior vulnerability: total over observations of the maximum joint
mass of any secret with that observation. -/
@[expose] public def posteriorVulnerability {X Y : Type*} [Fintype X]
  [Nonempty X] [Fintype Y] (pi : PMF X) (C : X → PMF Y) : Real :=
  ∑ y, Finset.univ.sup' Finset.univ_nonempty
    fun x => (pi x).toReal * ((C x y).toReal)

/-- Min-entropy leakage: binary log of posterior over prior vulnerability. -/
@[expose] public def minEntropyLeakage {X Y : Type*} [Fintype X] [Nonempty X]
  [Fintype Y] (pi : PMF X) (C : X → PMF Y) : Real :=
  Real.logb 2 (posteriorVulnerability pi C / vulnerability pi)

/-- Every secret has mass `1 / |X|` under the uniform prior. -/
public theorem uniformFintype_apply_toReal (X : Type*) [Fintype X]
  [Nonempty X] (x : X) :
  ((PMF.uniformFintype X x).toReal) = 1 / (Fintype.card X : Real) := by
  simp [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    one_div]

/-- Vulnerability of the uniform prior is `1 / |X|`. -/
public theorem vulnerability_uniformFintype (X : Type*) [Fintype X]
  [Nonempty X] :
  vulnerability (PMF.uniformFintype X) = 1 / (Fintype.card X : Real) :=
  Finset.sup'_eq_of_forall _ _ fun x _ => uniformFintype_apply_toReal X x

/-- A single real mass of a `PMF` is at most one. -/
theorem PMF_toReal_le_one {X : Type*} (p : PMF X) (x : X) :
  (p x).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)

/-- The real masses of a `PMF` on a finite type sum to one. -/
theorem PMF_sum_toReal_eq_one (Y : Type*) [Fintype Y] (p : PMF Y) :
  (∑ y, (p y).toReal) = 1 := by
  rw [← ENNReal.toReal_sum fun y _ => p.apply_ne_top y,
    (tsum_fintype _).symm.trans p.tsum_coe, ENNReal.toReal_one]

/-- Posterior vulnerability is at most `|Y|` times the prior. -/
public theorem posterior_le_card_mul {X Y : Type*} [Fintype X]
  [Nonempty X] [Fintype Y] (pi : PMF X) (C : X → PMF Y) :
  posteriorVulnerability pi C ≤
  (Fintype.card Y : Real) * vulnerability pi := by
  rw [posteriorVulnerability, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun y _ => Finset.sup'_mono_fun fun x _ =>
    mul_le_of_le_one_right ENNReal.toReal_nonneg (PMF_toReal_le_one (C x) y)

/-- Min-entropy leakage is at most `log2 |Y|`. -/
public theorem leakage_le_log_card {X Y : Type*} [Fintype X]
  [Nonempty X] [Fintype Y] [Nonempty Y] (pi : PMF X) (C : X → PMF Y)
  (hv : 0 < vulnerability pi) :
  minEntropyLeakage pi C ≤ Real.logb 2 (Fintype.card Y) := by
  obtain ⟨x, hx⟩ := Finset.univ_nonempty (α := X)
  have hpost : 0 ≤ posteriorVulnerability pi C :=
    Finset.sum_nonneg fun y _ => Finset.le_sup'_of_le _ hx
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  rcases (div_nonneg hpost hv.le).eq_or_lt with h | h
  · rw [minEntropyLeakage, ← h, Real.logb_zero]
    exact Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos (α := Y))
  · exact Real.logb_le_logb_of_le one_lt_two h
      ((div_le_iff₀ hv).mpr (posterior_le_card_mul pi C))

/-- Posterior of a deterministic channel under the uniform prior. -/
public theorem posterior_det_uniform {X Y : Type*} [Fintype X]
  [Nonempty X] [Fintype Y] [DecidableEq Y] (f : X → Y) :
  posteriorVulnerability (PMF.uniformFintype X) (fun x => PMF.pure (f x)) =
  (Finset.card (Finset.image f Finset.univ) : Real) *
  (1 / (Fintype.card X : Real)) := by
  unfold posteriorVulnerability
  rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_ite_mem_eq (Finset.univ.image f)]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with hy
  · apply le_antisymm
    · refine Finset.sup'_le _ _ fun x _ => ?_
      rw [← uniformFintype_apply_toReal X x]
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg (PMF_toReal_le_one (PMF.pure (f x)) y)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      refine Finset.le_sup'_of_le _ hx ?_
      rw [PMF.pure_apply_self, ENNReal.toReal_one, mul_one, uniformFintype_apply_toReal]
  · refine Finset.sup'_eq_of_forall _ _ fun x hx => ?_
    have hne : y ≠ f x := fun h => hy (Finset.mem_image.mpr ⟨x, hx, h.symm⟩)
    rw [PMF.pure_apply_of_ne _ _ hne, ENNReal.toReal_zero, mul_zero]

/-- Leakage of a deterministic channel under the uniform prior. -/
public theorem leakage_det_uniform {X Y : Type*} [Fintype X] [Nonempty X]
  [Fintype Y] [DecidableEq Y] (f : X → Y) :
  minEntropyLeakage (PMF.uniformFintype X) (fun x => PMF.pure (f x)) =
  Real.logb 2 (Finset.card (Finset.image f Finset.univ)) := by
  rw [minEntropyLeakage, posterior_det_uniform, vulnerability_uniformFintype,
    mul_div_cancel_right₀ _ (one_div_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))]

/-- A channel independent of the secret preserves vulnerability. -/
public theorem posterior_const_channel {X Y : Type*} [Fintype X]
  [Nonempty X] [Fintype Y] (pi : PMF X) (C : X → PMF Y) (x0 : X)
  (hC : ∀ x, C x = C x0) :
  posteriorVulnerability pi C = vulnerability pi := by
  rw [show C = fun _ => C x0 from funext hC]
  simp only [posteriorVulnerability, ← Finset.sup'_mul₀ ENNReal.toReal_nonneg]
  rw [← Finset.mul_sum, PMF_sum_toReal_eq_one, mul_one, vulnerability]

/-- A channel independent of the secret leaks nothing. -/
public theorem leakage_const_channel {X Y : Type*} [Fintype X]
  [Nonempty X] [Fintype Y] (pi : PMF X) (C : X → PMF Y) (x0 : X)
  (hC : ∀ x, C x = C x0) (hv : 0 < vulnerability pi) :
  minEntropyLeakage pi C = 0 := by
  rw [minEntropyLeakage, posterior_const_channel pi C x0 hC, div_self hv.ne', Real.logb_one]

end

end Cslib.Security.QuantitativeInformationFlow
