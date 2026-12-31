/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Resources.CapitalResourceBalancedGrowth
import Mathlib.Tactic.Linarith

/-!
# Tests for balanced growth in the capital–resource economy

* In a competitive equilibrium with a constant number of resource varieties the augmented ratio has
  the derivative `σ f(x) β N`.
* No balanced growth equilibrium has a constant number of resource varieties: the interest rate would
  be `0`.
-/

open Set WantedExt.Economics.CapitalResourceDirectedTechnicalChangeWanted

variable (γ β σ : ℝ) (C : EconomyPath → Prop) (p : EconomyPath)

/-- With a constant number of resource varieties there is no resource-augmenting progress. -/
private theorem resourceProgress_eq_zero {m₀ : ℝ} (hm : ∀ t ∈ Ici (0 : ℝ), p.m t = m₀) {t : ℝ}
    (ht : t ∈ Ici (0 : ℝ)) : resourceProgress β p t = 0 := by
  have h : ∀ s ∈ Ici (0 : ℝ), augmentation β p.m s = m₀ ^ ((1 - β) / β) := fun s hs => by
    rw [augmentation, hm s hs]
  rw [resourceProgress, growthRate, derivWithin_congr h (h t ht)]
  simp

example (hp : (capitalResourceDirectedTechnicalChange γ β σ C).1.1 p) (hC : C p) {m₀ : ℝ}
    (hm : ∀ t ∈ Ici (0 : ℝ), p.m t = m₀) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (augmentedRatio β p)
      (σ * intensiveOutput γ σ (augmentedRatio β p t) * (β * augmentation β p.n t)) (Ici 0) t := by
  have h := (balancedGrowth_requires_purelyResourceAugmenting γ β σ C).1 p hp hC t ht
  have hprod := ((capitalResourceDirectedTechnicalChange γ β σ C).2.1 p).1 hp
  have hr := hprod.rental_rate t ht
  have hr0 := (hprod.interior t ht).2.2.2.2.2.2.1
  have hf : deriv (intensiveOutput γ σ) (augmentedRatio β p t) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hr
    exact hr0.ne' hr
  rw [resourceProgress_eq_zero β p hm ht, sub_zero] at h
  refine h.congr_deriv ?_
  rw [div_mul_eq_mul_div, div_eq_iff hf]
  ring

example {m₀ : ℝ} (hm : ∀ t ∈ Ici (0 : ℝ), p.m t = m₀) :
    ¬ (capitalResourceDirectedTechnicalChange γ β σ C).1.2 p := fun hp => by
  have h := ((balancedGrowth_requires_purelyResourceAugmenting γ β σ C).2.2 p hp).2.1 0 self_mem_Ici
  have hprod := ((capitalResourceDirectedTechnicalChange γ β σ C).2.1 p).1
    (((capitalResourceDirectedTechnicalChange γ β σ C).2.2 p).1 hp).1
  have hr0 := (hprod.interior 0 self_mem_Ici).2.2.2.2.2.2.1
  rw [resourceProgress_eq_zero β p hm self_mem_Ici] at h
  linarith
