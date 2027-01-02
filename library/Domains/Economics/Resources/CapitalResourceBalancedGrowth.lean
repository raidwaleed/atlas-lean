/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Resources.CapitalResourceDirectedTechnicalChange
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Balanced growth in the capital–resource economy

We use the capital–resource economy with directed technical change of
`Domains.Economics.Resources.CapitalResourceDirectedTechnicalChange`, with elasticity of
substitution `0 < σ < 1`. The augmentations are `N` and `M`, `x = N K / (M R)` is the augmented
capital–resource ratio, `f` the intensive-output function and `r` the interest rate, `K` is
capital, `R` the resource extracted, `0 < γ < 1` the weight of the capital-intensive good and `0 <
β < 1` the exponent with which varieties are aggregated.

## Main result

* `balancedGrowth_requires_purelyResourceAugmenting`: at every `t ≥ 0` of a competitive equilibrium
  `x' = σ f(x) / f'(x) * (β N f'(x) - M' / M)`. In a balanced growth equilibrium `x`, `N` and `r`
  are constant and `M' / M = r`.

## Proof

The resource price `q = β M (1 - γ) f(x) ^ (1 / σ)` gives `f(x)` in terms of `q` and `M`, so with
`q' / q = r` the derivative of `f(x)` along the path is `σ f(x) (r - M' / M)`
(`hasDerivWithinAt_output`). Since `f(x) ^ s = γ x ^ s + 1 - γ` with `s = (σ - 1) / σ`, the ratio
`x` is a differentiable function of `f(x)`, and the chain rule gives `x'`, where `f'(x) ≠ 0`
because `r = β N f'(x)` is positive (`hasDerivWithinAt_ratio`).

In balanced growth let `g` and `k` be the growth rates of `x` and `f(x)`. The derivative of the same
relation gives `(k - g) γ x ^ s = -k (1 - γ)`. If `k = g`, then `g = 0`. Otherwise `x` is constant,
and `g = 0` again (`ratio_const`). Then `x' = 0` gives `M' / M = β N f'(x) = r`. The growth rate of
`M` is constant, so `r` is, and `N = r / (β f'(x))` is constant.

## References

* [C. Di Maria and S. Valente, *Hicks meets Hotelling: the direction of technical change in
  capital–resource economies* (Lemma 1, Propositions 1 and 2)][dimaria2008hicks] (not read;
  unverified)
-/

public section

open Set

namespace WantedExt.Economics.CapitalResourceDirectedTechnicalChangeWanted

variable {γ β σ : ℝ} {p : EconomyPath}

/-- The augmented ratio is positive under the production-side conditions. -/
private theorem ratio_pos (h : ProductionConditions γ β σ p) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    0 < augmentation β p.n t ∧ 0 < augmentation β p.m t ∧ 0 < augmentedRatio β p t := by
  obtain ⟨hK, hR, hn, hm, -⟩ := h.interior t ht
  have h1 : 0 < augmentation β p.n t := Real.rpow_pos_of_pos hn _
  have h2 : 0 < augmentation β p.m t := Real.rpow_pos_of_pos hm _
  exact ⟨h1, h2, div_pos (mul_pos h1 hK) (mul_pos h2 hR)⟩

/-- For `x > 0`, `f(x) > 0` and `f(x) ^ ((σ - 1) / σ) = γ x ^ ((σ - 1) / σ) + 1 - γ`. -/
private theorem intensive_rpow (hγ : 0 < γ ∧ γ < 1) (hσ : 0 < σ ∧ σ < 1) {x : ℝ} (hx : 0 < x) :
    0 < intensiveOutput γ σ x ∧
      intensiveOutput γ σ x ^ ((σ - 1) / σ) = γ * x ^ ((σ - 1) / σ) + 1 - γ := by
  have hb : 0 < γ * x ^ ((σ - 1) / σ) + 1 - γ := by
    have := mul_pos hγ.1 (Real.rpow_pos_of_pos hx ((σ - 1) / σ))
    linarith [hγ.2]
  refine ⟨Real.rpow_pos_of_pos hb _, ?_⟩
  have h1 : σ / (σ - 1) * ((σ - 1) / σ) = 1 := by
    have := hσ.1.ne'
    have h2 : σ - 1 ≠ 0 := by linarith [hσ.2]
    field_simp
  rw [intensiveOutput, ← Real.rpow_mul hb.le, h1, Real.rpow_one]

/-- The derivative of intensive output along a path that satisfies the production-side
conditions. -/
private theorem hasDerivWithinAt_output (h : ProductionConditions γ β σ p) {t : ℝ}
    (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun t => intensiveOutput γ σ (augmentedRatio β p t))
      (σ * intensiveOutput γ σ (augmentedRatio β p t) * (p.r t - resourceProgress β p t))
      (Ici 0) t := by
  have hσ := h.sigma_bounds
  have hγ1 : 0 < 1 - γ := by linarith [h.gamma_bounds.2]
  have hβ := h.beta_bounds.1
  have hform : ∀ s ∈ Ici (0 : ℝ), intensiveOutput γ σ (augmentedRatio β p s) =
      (p.q s / (β * augmentation β p.m s * (1 - γ))) ^ σ := fun s hs => by
    obtain ⟨-, hM, hx⟩ := ratio_pos h hs
    have hf := (intensive_rpow h.gamma_bounds hσ hx).1
    have hne : β * augmentation β p.m s * (1 - γ) ≠ 0 := (mul_pos (mul_pos hβ hM) hγ1).ne'
    rw [h.resource_price s hs, mul_div_cancel_left₀ _ hne, ← Real.rpow_mul hf.le,
      one_div_mul_cancel hσ.1.ne', Real.rpow_one]
  obtain ⟨-, hM, hx⟩ := ratio_pos h ht
  have hq : 0 < p.q t := (h.interior t ht).2.2.2.2.2.2.2
  have hbase : 0 < p.q t / (β * augmentation β p.m t * (1 - γ)) :=
    div_pos hq (mul_pos (mul_pos hβ hM) hγ1)
  have dq := (h.price_differentiable t ht).hasDerivWithinAt
  have dM := (h.resource_progress_differentiable t ht).hasDerivWithinAt
  have hot := h.hotelling t ht
  rw [growthRate, div_eq_iff hq.ne'] at hot
  have d := ((dq.div ((dM.const_mul β).mul_const (1 - γ))
    (mul_pos (mul_pos hβ hM) hγ1).ne').rpow_const (p := σ) (Or.inl hbase.ne'))
  refine (d.congr hform (hform t ht)).congr_deriv ?_
  rw [hform t ht, resourceProgress, growthRate, hot]
  simp only [Pi.div_apply]
  rw [Real.rpow_sub_one hbase.ne']
  have := hβ.ne'
  have := hM.ne'
  have := hγ1.ne'
  have := hq.ne'
  field_simp

/-- The law of motion of the augmented ratio. -/
private theorem hasDerivWithinAt_ratio (h : ProductionConditions γ β σ p) {t : ℝ}
    (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (augmentedRatio β p)
      (σ * intensiveOutput γ σ (augmentedRatio β p t) /
          deriv (intensiveOutput γ σ) (augmentedRatio β p t) *
        (β * augmentation β p.n t * deriv (intensiveOutput γ σ) (augmentedRatio β p t) -
          resourceProgress β p t)) (Ici 0) t := by
  have hσ := h.sigma_bounds
  have hγ := h.gamma_bounds
  set s : ℝ := (σ - 1) / σ with hs
  have hs0 : s ≠ 0 := div_ne_zero (by linarith [hσ.2]) hσ.1.ne'
  have hform : ∀ u ∈ Ici (0 : ℝ), augmentedRatio β p u =
      ((intensiveOutput γ σ (augmentedRatio β p u) ^ s - 1 + γ) / γ) ^ (1 / s) := fun u hu => by
    have hx := (ratio_pos h hu).2.2
    rw [(intensive_rpow hγ hσ hx).2, show (γ * augmentedRatio β p u ^ s + 1 - γ - 1 + γ) / γ =
      augmentedRatio β p u ^ s by field_simp [hγ.1.ne']; ring, ← Real.rpow_mul hx.le,
      mul_one_div_cancel hs0, Real.rpow_one]
  have hx := (ratio_pos h ht).2.2
  have hf := intensive_rpow hγ hσ hx
  have hbase : 0 < (intensiveOutput γ σ (augmentedRatio β p t) ^ s - 1 + γ) / γ := by
    rw [hf.2]
    refine div_pos ?_ hγ.1
    linarith [mul_pos hγ.1 (Real.rpow_pos_of_pos hx s)]
  have d := (((((hasDerivWithinAt_output h ht).rpow_const (p := s) (Or.inl hf.1.ne')).sub_const
    1).add_const γ).div_const γ).rpow_const (p := 1 / s) (Or.inl hbase.ne')
  have dx := d.congr hform (hform t ht)
  have hr := h.rental_rate t ht
  have hr0 : 0 < p.r t := (h.interior t ht).2.2.2.2.2.2.1
  have hf' : deriv (intensiveOutput γ σ) (augmentedRatio β p t) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hr
    exact hr0.ne' hr
  have dchain := (h.intensive_differentiable t ht).hasDerivAt.comp_hasDerivWithinAt t dx
  have huniq := (uniqueDiffOn_Ici (0 : ℝ) t ht).eq_deriv _ dchain (hasDerivWithinAt_output h ht)
  refine dx.congr_deriv ?_
  rw [← hr]
  exact (eq_div_of_mul_eq hf' ((mul_comm _ _).trans huniq)).trans (div_mul_eq_mul_div _ _ _).symm

/-- A function with derivative zero within `[0, ∞)` at each `t ≥ 0` is constant there. -/
private theorem eq_of_deriv_zero {z : ℝ → ℝ}
    (h : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z 0 (Ici 0) t) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    z t = z 0 := by
  have := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) h
    (fun _ _ => by simp) self_mem_Ici ht
  simpa [sub_eq_zero] using this

/-- In a balanced growth equilibrium the augmented ratio has derivative zero. -/
private theorem ratio_const (h : ProductionConditions γ β σ p)
    (hb : BalancedGrowthConditions γ β σ p) :
    ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (augmentedRatio β p) 0 (Ici 0) t := by
  have hσ := h.sigma_bounds
  have hγ := h.gamma_bounds
  set s : ℝ := (σ - 1) / σ with hs
  have hs0 : s ≠ 0 := div_ne_zero (by linarith [hσ.2]) hσ.1.ne'
  obtain ⟨g, hg⟩ := hb.1 (augmentedRatio β p) (Or.inl (by simp [aggregatePaths]))
  obtain ⟨k, hk⟩ := hb.1 (fun t => intensiveOutput γ σ (augmentedRatio β p t))
    (Or.inl (by simp [aggregatePaths]))
  -- the growth rates of the two powers
  have key : ∀ t ∈ Ici (0 : ℝ), (k - g) * γ * augmentedRatio β p t ^ s = -(k * (1 - γ)) := by
    intro t ht
    have hx := (ratio_pos h ht).2.2
    have hf := intensive_rpow hγ hσ hx
    have d1 := (hk t ht).2.rpow_const (p := s) (Or.inl hf.1.ne')
    have d2 := ((((hg t ht).2.rpow_const (p := s) (Or.inl hx.ne')).const_mul γ).add_const
      1).sub_const γ
    have d3 := d2.congr (fun u hu => (intensive_rpow hγ hσ (ratio_pos h hu).2.2).2) hf.2
    have huniq := (uniqueDiffOn_Ici (0 : ℝ) t ht).eq_deriv _ d1 d3
    rw [Real.rpow_sub_one hf.1.ne', Real.rpow_sub_one hx.ne', hf.2] at huniq
    have h1 := hf.1.ne'
    have h2 := hx.ne'
    field_simp at huniq
    linear_combination huniq
  have hg0 : g = 0 := by
    by_cases hkg : k = g
    · have := key 0 self_mem_Ici
      rw [hkg, sub_self, zero_mul, zero_mul] at this
      have h1 : g * (1 - γ) = 0 := by linarith
      exact (mul_eq_zero.1 h1).resolve_right (by linarith [hγ.2])
    · have hne : (k - g) * γ ≠ 0 := mul_ne_zero (sub_ne_zero.2 hkg) hγ.1.ne'
      have hconst : ∀ t ∈ Ici (0 : ℝ), augmentedRatio β p t = augmentedRatio β p 0 := by
        intro t ht
        have h1 : augmentedRatio β p t ^ s = augmentedRatio β p 0 ^ s :=
          mul_left_cancel₀ hne ((key t ht).trans (key 0 self_mem_Ici).symm)
        exact (Real.rpow_left_inj (ratio_pos h ht).2.2.le
          (ratio_pos h self_mem_Ici).2.2.le hs0).1 h1
      have d := (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (augmentedRatio β p 0)).congr hconst rfl
      have := (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ (hg 0 self_mem_Ici).2 d
      exact (mul_eq_zero.1 this).resolve_right (hg 0 self_mem_Ici).1
  intro t ht
  have := (hg t ht).2
  rwa [hg0, zero_mul] at this

/-- **Balanced growth requires purely resource-augmenting progress.** Consider the
capital–resource economy with directed technical change given by
`capitalResourceDirectedTechnicalChange γ β σ C`. Time is $t \ge 0$, every claim below is made for
each such $t$, and a dot is the time derivative within nonnegative time (one-sided at $t = 0$).
Final output is a CES aggregate of a capital-intensive and a resource-intensive good, with weight
$\gamma$ on the capital-intensive good and elasticity of substitution $\sigma$, and each of the two
goods aggregates a continuum of varieties with exponent $\beta$. Write $K$ for capital, $R$ for
resource extraction, $n$ and $m$ for the numbers of capital and resource varieties,
$N = n^{(1-\beta)/\beta}$ and $M = m^{(1-\beta)/\beta}$ for the capital and resource
augmentations, $x = NK/(MR)$ for the augmented capital–resource ratio,
$f(x) = (\gamma x^{(\sigma-1)/\sigma} + 1 - \gamma)^{\sigma/(\sigma-1)}$ for the intensive-output
function, $f_x$ for its derivative, and $r$ for the interest rate. The model's production-side
conditions include $0 < \gamma < 1$, $0 < \beta < 1$ and $0 < \sigma < 1$, so $\sigma$ is below
one; for parameters outside these ranges no path satisfies them, and the three claims below hold
vacuously. A competitive equilibrium is a path satisfying the production-side conditions together
with the remaining equilibrium conditions $C$. A balanced growth equilibrium is a competitive
equilibrium in which every aggregate level and every additional endogenous level grows at a
finite constant rate, and each variety's output, input and price does so on the times when the
variety is active. Di Maria and Valente (2008, Lemma 1 and Propositions 1 and 2; not read;
unverified) state that:

1. in every competitive equilibrium the augmented capital–resource ratio evolves by

    $$\dot x = \frac{\sigma f(x)}{f_x(x)}\Bigl(\beta N f_x(x) - \frac{\dot M}{M}\Bigr);$$

2. in a balanced growth equilibrium $x$ is constant;
3. in a balanced growth equilibrium technical progress is purely resource-augmenting:
   $\dot N/N = 0$ and $\dot M/M = r$, and the interest rate $r$ is constant.

Source: as stated on the repository page
`balanced-growth-requires-purely-resource-augmenting-progress.md` in the folder
`resource-augmenting-technical-change` under
`graph/roadmap/Economics/environmental-and-resource-economics/growth-and-resources`,
which credits [C. Di Maria and S. Valente, *Hicks meets Hotelling: the direction of technical
change in capital–resource economies* (Lemma 1, equations (21)–(23); Proposition 1, equations
(24)–(26); Proposition 2, equations (27)–(28) and, in its proof, the constancy of the interest
rate, p. 702)][dimaria2008hicks] (not read; unverified). -/
theorem balancedGrowth_requires_purelyResourceAugmenting
    (γ β σ : ℝ) (C : EconomyPath → Prop) :
    (∀ p, (capitalResourceDirectedTechnicalChange γ β σ C).1.1 p → C p →
      ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt (augmentedRatio β p)
          (σ * intensiveOutput γ σ (augmentedRatio β p t) /
              deriv (intensiveOutput γ σ) (augmentedRatio β p t) *
            (β * augmentation β p.n t * deriv (intensiveOutput γ σ) (augmentedRatio β p t) -
              resourceProgress β p t))
          (Set.Ici 0) t) ∧
    (∀ p, (capitalResourceDirectedTechnicalChange γ β σ C).1.2 p →
      ∃ x₀ : ℝ, ∀ t ∈ Set.Ici (0 : ℝ), augmentedRatio β p t = x₀) ∧
    (∀ p, (capitalResourceDirectedTechnicalChange γ β σ C).1.2 p →
      (∀ t ∈ Set.Ici (0 : ℝ), capitalProgress β p t = 0) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), resourceProgress β p t = p.r t) ∧
      ∃ r₀ : ℝ, ∀ t ∈ Set.Ici (0 : ℝ), p.r t = r₀) := by
  have h1 := (capitalResourceDirectedTechnicalChange γ β σ C).2.1
  have h2 := (capitalResourceDirectedTechnicalChange γ β σ C).2.2
  refine ⟨fun p hp _ t ht => hasDerivWithinAt_ratio ((h1 p).1 hp) ht, fun p hp => ?_,
    fun p hp => ?_⟩
  · obtain ⟨hp1, -, hb⟩ := (h2 p).1 hp
    exact ⟨_, fun t ht => eq_of_deriv_zero (ratio_const ((h1 p).1 hp1) hb) ht⟩
  obtain ⟨hp1, -, hb⟩ := (h2 p).1 hp
  have h := (h1 p).1 hp1
  have hx0 := ratio_const h hb
  have hprog : ∀ t ∈ Ici (0 : ℝ), resourceProgress β p t = p.r t := by
    intro t ht
    have hx := (ratio_pos h ht).2.2
    have hf := (intensive_rpow h.gamma_bounds h.sigma_bounds hx).1
    have hr := h.rental_rate t ht
    have hf' : deriv (intensiveOutput γ σ) (augmentedRatio β p t) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hr
      exact (h.interior t ht).2.2.2.2.2.2.1.ne' hr
    have h3 := (uniqueDiffOn_Ici (0 : ℝ) t ht).eq_deriv _ (hasDerivWithinAt_ratio h ht) (hx0 t ht)
    have h4 := (mul_eq_zero.1 h3).resolve_left
      (div_ne_zero (mul_ne_zero h.sigma_bounds.1.ne' hf.ne') hf')
    rw [hr]
    linarith
  obtain ⟨μ, hμ⟩ := hb.1 (augmentation β p.m) (Or.inl (by simp [aggregatePaths]))
  have hr : ∀ t ∈ Ici (0 : ℝ), p.r t = μ := fun t ht => by
    rw [← hprog t ht, resourceProgress, growthRate,
      (hμ t ht).2.derivWithin (uniqueDiffOn_Ici (0 : ℝ) t ht), mul_div_cancel_right₀ _ (hμ t ht).1]
  refine ⟨fun t ht => ?_, hprog, μ, hr⟩
  have hN : ∀ t ∈ Ici (0 : ℝ), augmentation β p.n t = augmentation β p.n 0 := by
    intro t ht
    have e1 := h.rental_rate t ht
    have e2 := h.rental_rate 0 self_mem_Ici
    rw [hr t ht, eq_of_deriv_zero hx0 ht] at e1
    rw [hr 0 self_mem_Ici] at e2
    have hμ0 : 0 < μ := by
      rw [← hr 0 self_mem_Ici]
      exact (h.interior 0 self_mem_Ici).2.2.2.2.2.2.1
    have hne : β * deriv (intensiveOutput γ σ) (augmentedRatio β p 0) ≠ 0 := fun h0 => by
      have : μ = augmentation β p.n 0 *
          (β * deriv (intensiveOutput γ σ) (augmentedRatio β p 0)) := by rw [e2]; ring
      rw [h0, mul_zero] at this
      exact hμ0.ne' this
    refine mul_right_cancel₀ hne ?_
    linear_combination e2 - e1
  rw [capitalProgress, growthRate, derivWithin_congr hN (hN t ht)]
  simp

end WantedExt.Economics.CapitalResourceDirectedTechnicalChangeWanted
