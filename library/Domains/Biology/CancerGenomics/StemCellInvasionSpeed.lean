/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.StemCellSlowManifold
import Domains.Biology.CancerGenomics.StemCellInvasionSpeed.Sandwich

/-!
# Convergence of cancer stem cell invasion to the minimal front

Shyntar, Patel, Rhodes, Enderling and Hillen reduce their cancer stem cell model to the scalar
equation `u_τ = d u_xx + f(u)` on the slow manifold, with `f(u) = F(u + v_α(u)) u`
(`Domains.Biology.CancerGenomics.StemCellSlowManifold.reaction`), and show (Theorem 1) that
invasion initial data converge to a travelling front of minimal speed
`σ*(α) = 2 √(d min(α, 1))` (`invasionSpeed`). The Fisher–KPP structure of `f`
(`reaction_fisherKPP`), the linear determinacy condition `f(u) ≤ f'(0) u` (`reaction_le_mul`), the
formula for `σ*` and its dependence on `α` (`invasionSpeed_eq`, `invasionSpeed_paradox`), and the
absence of fronts with `σ² < 4 d f'(0)` (`not_isTravellingFront_of_sq_lt`) need no PDE theory.
The existence of fronts at every speed `σ ≥ σ*` and the convergence of solutions rest on
parabolic theory: `invasion_converges_to_minimal_front`. The theorem `invasion_paradox` collects
the shape of the slow manifold, the minimal speed and this convergence, for every volume-limitation
function, without continuity of `F'`.

## References

* A. Shyntar, A. Patel, M. Rhodes, H. Enderling and T. Hillen, "The tumor invasion paradox in
  cancer stem cell-driven solid tumors", Bulletin of Mathematical Biology 84(12) (2022), 139,
  <https://doi.org/10.1007/s11538-022-01086-4>, open access as PMC9613767: Definition 2,
  Theorem 1 and its proof.
-/

open Set Filter Topology
open Domains.Biology.CancerGenomics.StemCellSlowManifold
open Domains.Biology.CancerGenomics.StemCellInvasionSpeed

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.StemCellInvasionSpeedWanted

/-- **Invasion paradox on the cancer stem cell slow manifold** (Shyntar et al., Theorem 1). Let
`F` be a volume-limitation function (`VolumeLimitation`: `F(0) = 1`, `F = 0` on `[1, ∞)`,
`F' < 0` on `[0, 1]`) that is moreover continuously differentiable on `[0, 1]`, let `α > 0` be the
tumour-cell death rate and `d > 0` the stem-cell motility, and let `f(u) = F(u + v_α(u)) u` be the
reaction term of the reduced equation `u_τ = d u_xx + f(u)` on the slow manifold. Write
`σ* = 2 √(d min(α, 1))` (`invasionSpeed d α`), that is `2 √(d α)` for `α < 1` and `2 √d` for
`α ≥ 1`. Then:

1. **Minimal front speed.** A travelling front `u(x, τ) = φ(x - σ τ)` with `0 < φ < 1`,
   `φ(-∞) = 1` and `φ(∞) = 0` (`IsTravellingFront`) exists exactly for `σ ≥ σ*`.
2. **Convergence to the minimal front.** Every classical solution `u` with values in `[0, 1]`
   (`IsReducedSolution`) whose initial data `u₀` are invasion data (`IsInvasionData`: continuous,
   nonincreasing, `u₀(-∞) = 1`, `u₀ = 0` to the right of some `x*`) converges in shape to a front
   `φ` of the minimal speed `σ*`: there is a position `m(τ)` with `m(τ) / τ → σ*` such that
   `u(x + m(τ), τ) → φ(x)` uniformly in `x ∈ ℝ` as `τ → ∞`.

So the invasion speed `σ*` increases with `α` up to `α = 1` and is constant beyond it
(`invasionSpeed_paradox`). Item 2 is the sense given here to "converges to a travelling wave
with minimum wave speed" in Theorem 1 of Shyntar et al., who derive the minimal speed
`2 √(d f'(0))` from the linear determinacy condition `f(u) ≤ f'(0) u`,
`f'(0) = F(v*_α) = min(α, 1)`. The continuity of `F'` on `[0, 1]` is a regularity hypothesis
added for the parabolic theory behind both statements; assumption A3 of Shyntar et al. asks for
differentiability with `F' < 0`. The nonexistence of fronts with `σ² < 4 d f'(0)` is
`not_isTravellingFront_of_sq_lt`.

Source: Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767),
Definition 2 and Theorem 1. -/
public theorem invasion_converges_to_minimal_front (F : VolumeLimitation)
    (hF : ContDiffOn ℝ 1 F (Icc 0 1)) {α d : ℝ} (hα : 0 < α) (hd : 0 < d) :
    (∀ σ : ℝ, (∃ φ : ℝ → ℝ, IsTravellingFront F α d σ φ) ↔ invasionSpeed d α ≤ σ) ∧
      ∀ (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ), IsInvasionData u₀ → IsReducedSolution F α d u₀ u →
        ∃ φ : ℝ → ℝ, IsTravellingFront F α d (invasionSpeed d α) φ ∧ ∃ m : ℝ → ℝ,
          Tendsto (fun τ ↦ m τ / τ) atTop (𝓝 (invasionSpeed d α)) ∧
          ∀ ε > 0, ∀ᶠ τ in atTop, ∀ x, |u (x + m τ) τ - φ x| < ε := by
  -- Only continuity of `F` from the given regularity is used for the slope limit.
  refine ⟨front_speeds F hα hd, ?_⟩
  intro u₀ u h₀ hu
  obtain ⟨P, rfl, _, hs, he⟩ := exists_law F hF.continuousOn hα hd
  obtain ⟨U, hU, m, _, hm, hlim⟩ := (Evolution.of_reduced he h₀ hu).converges
  rw [← hs]
  exact ⟨U.u, hU.travelling he, m, hm, hlim⟩

end WantedExt.Biology.CancerGenomics.StemCellInvasionSpeedWanted

namespace Domains.Biology.CancerGenomics.StemCellInvasionSpeed

/-- **Slow manifold and invasion paradox of the cancer stem cell model.** Let `F` be a
volume-limitation function (`VolumeLimitation`: `F(0) = 1`, `F = 0` on `[1, ∞)`, differentiable on
`[0, 1]` with `F' < 0` there), let `α > 0` be the death rate of non-stem cells and `d > 0` the
motility of stem cells. Write `M = {(u, v) : α v = F(u + v) (u + v)}` (`slowManifold`), `v_α` for
`slowManifoldGraph F α`, `f(u) = F(u + v_α(u)) u` (`reaction`) and `σ* = invasionSpeed d α`.

1. `(u, v) ∈ M` if and only if `F(u + v) u + F(u + v) v - α v = 0`, that is, if and only if `v` is
   a steady state of the equation `v_t = F(u + v) u + F(u + v) v - α v` with `u` held fixed.
2. For `0 ≤ u ≤ 1` and `v ≥ 0`, the pair `(u, v)` lies in `M` and, when `α < 1`, is not `(0, 0)`,
   if and only if `v = v_α(u)`.
3. `v_α(1) = 0`, and `v_α` is differentiable on `[0, 1]` if `α ≠ 1` and on `(0, 1]` if `α = 1`,
   with one-sided derivatives at the endpoints.
4. If `α < 1`, then `v_α(0) ∈ (0, 1)` and `F(v_α(0)) = α`. If `α ≥ 1`, then `v_α(0) = 0`.
5. If `β > α`, then `v_β(u) < v_α(u)` for `0 < u < 1`.
6. The total density `u + v_α(u)` is strictly increasing on `[0, 1]`.
7. `σ* = 2 √(d α)` if `α < 1`, and `σ* = 2 √d` if `α ≥ 1`.
8. The reduced equation `u_τ = d u_xx + f(u)` has a travelling front `φ(x - σ τ)` with
   `0 < φ < 1`, `φ(-∞) = 1` and `φ(∞) = 0` (`IsTravellingFront`) if and only if `σ ≥ σ*`.
9. Let `u₀` be nonincreasing with `u₀(-∞) = 1` and `u₀ = 0` to the right of some `x*`, and let `u`
   be a classical solution of the reduced equation from `u₀` with values in `[0, 1]`
   (`IsReducedSolution`). Then there are a travelling front `φ` of speed `σ*` and positions `m(τ)`
   with `m(τ) / τ → σ*` such that `u(x + m(τ), τ) → φ(x)` uniformly in `x ∈ ℝ` as `τ → ∞`.
10. As a function of the death rate, `σ*` is strictly increasing on `(0, 1]` and continuous on `ℝ`.

The limit `ε → 0` that leads from the two-equation model to the reduced equation is not stated.
The existence of the solution in item 9 is a hypothesis.

Source: Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767),
equations (4)–(11), Lemmas 1–4 and Theorem 1 (not read; unverified). The cases `α = 1` in item 3 and
`(0, 0)` in item 2 are derived here, and so is the sense given to convergence in item 9. -/
theorem invasion_paradox (F : VolumeLimitation) {α d : ℝ} (hα : 0 < α) (hd : 0 < d) :
    (∀ u v : ℝ, (u, v) ∈ slowManifold F α ↔ F (u + v) * u + F (u + v) * v - α * v = 0) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ v, 0 ≤ v →
        ((u, v) ∈ slowManifold F α ∧ (α < 1 → (u, v) ≠ (0, 0)) ↔ v = slowManifoldGraph F α u)) ∧
      (slowManifoldGraph F α 1 = 0 ∧
        (α ≠ 1 → DifferentiableOn ℝ (slowManifoldGraph F α) (Icc 0 1)) ∧
        (α = 1 → DifferentiableOn ℝ (slowManifoldGraph F α) (Ioc 0 1))) ∧
      ((α < 1 → slowManifoldGraph F α 0 ∈ Ioo (0 : ℝ) 1 ∧ F (slowManifoldGraph F α 0) = α) ∧
        (1 ≤ α → slowManifoldGraph F α 0 = 0)) ∧
      (∀ β, α < β → ∀ u ∈ Ioo (0 : ℝ) 1, slowManifoldGraph F β u < slowManifoldGraph F α u) ∧
      StrictMonoOn (fun u ↦ u + slowManifoldGraph F α u) (Icc 0 1) ∧
      ((α < 1 → invasionSpeed d α = 2 * √(d * α)) ∧ (1 ≤ α → invasionSpeed d α = 2 * √d)) ∧
      (∀ σ : ℝ, (∃ φ : ℝ → ℝ, IsTravellingFront F α d σ φ) ↔ invasionSpeed d α ≤ σ) ∧
      (∀ (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ), Antitone u₀ → Tendsto u₀ atBot (𝓝 1) →
        (∃ xStar, ∀ x, xStar < x → u₀ x = 0) → IsReducedSolution F α d u₀ u →
        ∃ φ : ℝ → ℝ, IsTravellingFront F α d (invasionSpeed d α) φ ∧ ∃ m : ℝ → ℝ,
          Tendsto (fun τ ↦ m τ / τ) atTop (𝓝 (invasionSpeed d α)) ∧
          ∀ ε > 0, ∀ᶠ τ in atTop, ∀ x, |u (x + m τ) τ - φ x| < ε) ∧
      StrictMonoOn (invasionSpeed d) (Ioc 0 1) ∧ Continuous (invasionSpeed d) := by
  obtain ⟨h0, h1, -⟩ := slowManifoldGraph_endpoints F hα
  obtain ⟨hlt, hge, -⟩ := vStar_spec F hα
  obtain ⟨-, -, hs, hs'⟩ := invasionSpeed_eq F hd hα
  refine ⟨fun u v ↦ ?_, fun u hu v hv ↦ ?_, ⟨h1, fun h u hu ↦ ?_, fun _ u hu ↦ ?_⟩,
    ⟨fun h ↦ h0 ▸ hlt h, fun h ↦ h0.trans (hge h)⟩,
    fun β hβ u hu ↦ slowManifoldGraph_lt_of_lt F hα hβ hu, (totalDensity_strictMonoOn F hα).1,
    ⟨hs, hs'⟩, front_speeds F hα hd, fun u₀ u hanti hbot hx hu ↦ ?_,
    (invasionSpeed_paradox hd).1, (invasionSpeed_paradox hd).2.2.2.1⟩
  · change α * v = F (u + v) * (u + v) ↔ _
    constructor <;> intro h <;> linarith
  · rcases hu.1.eq_or_lt with rfl | hu0
    · rw [mem_slowManifold_zero_iff F hα hv, h0]
      constructor
      · rintro ⟨h | h, hne⟩
        · subst h
          exact (hge (not_lt.1 fun hlt' ↦ hne hlt' rfl)).symm
        · exact h
      · rintro rfl
        exact ⟨Or.inr rfl, fun h he ↦ (hlt h).1.1.ne' (Prod.ext_iff.1 he).2⟩
    · rw [mem_slowManifold_iff F hα ⟨hu0, hu.2⟩ hv]
      exact and_iff_left fun _ he ↦ hu0.ne' (Prod.ext_iff.1 he).1
  · exact (hasDerivWithinAt_slowManifoldGraph F hα hu (.inr h)).2.2.2.differentiableWithinAt
  · exact ((hasDerivWithinAt_slowManifoldGraph F hα (Ioc_subset_Icc_self hu)
      (.inl hu.1.ne')).2.2.2.differentiableWithinAt).mono Ioc_subset_Icc_self
  · obtain ⟨xStar, hx⟩ := hx
    have hdata : IsInvasionData u₀ := by
      refine ⟨?_, hanti, fun x ↦ ⟨?_, hanti.ge_of_tendsto hbot x⟩, hbot, xStar, hx⟩
      · have hc : ContinuousOn (fun x : ℝ ↦ u x 0) univ :=
          hu.1.comp (continuous_id.prodMk continuous_const).continuousOn fun x _ ↦
            ⟨mem_univ _, mem_Ici.2 le_rfl⟩
        exact (continuousOn_univ.1 hc).congr hu.2.1
      · rw [← hx (max x xStar + 1) (by linarith [le_max_right x xStar])]
        exact hanti (by linarith [le_max_left x xStar])
    obtain ⟨P, rfl, _, hs, he⟩ := exists_law F F.differentiableOn.continuousOn hα hd
    obtain ⟨U, hU, m, _, hm, hlim⟩ := (Evolution.of_reduced he hdata hu).converges
    rw [← hs]
    exact ⟨U.u, hU.travelling he, m, hm, hlim⟩

end Domains.Biology.CancerGenomics.StemCellInvasionSpeed
