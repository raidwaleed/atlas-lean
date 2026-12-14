/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.BoundaryESSStabilityTendstoOfPos
public import Domains.Biology.Ecology.EvolutionaryFolkTheoremAsymptoticallyStable
public import Domains.Biology.Ecology.EvolutionaryFolkTheoremLyapunovStable
public import Domains.Biology.Ecology.EvolutionaryFolkTheoremReplicatorFieldEqZero
import Domains.Biology.Dynamics.ReplicatorStability
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Instances.Matrix

/-!
# The folk theorem of evolutionary game dynamics (part c)

Proves part (c) of the folk theorem of Hofbauer and Sigmund (2003, §2.3): for a finite symmetric
matrix game $A$ and the replicator equation $\dot{x}_i = x_i ((A x)_i - x \cdot A x)$ on the
simplex $\Delta$, if a forward solution starts in the interior of $\Delta$ ($x_i(0) > 0$ for all
$i$) and converges to $p$ as $t \to \infty$, then $p$ is a symmetric Nash equilibrium of $A$.

Together with parts (a), (b), and (d) in the sibling modules
`Domains.Biology.Ecology.EvolutionaryFolkTheoremReplicatorFieldEqZero`,
`Domains.Biology.Ecology.EvolutionaryFolkTheoremAsymptoticallyStable`, and
`Domains.Biology.Ecology.EvolutionaryFolkTheoremLyapunovStable`, this completes all four parts of
the folk theorem.

## References

* Josef Hofbauer and Karl Sigmund, *Evolutionary game dynamics*, Bull. Amer. Math. Soc. (N.S.)
  40 (2003), no. 4, 479–519, §2.3(c), p. 482, and §2.1, eq. (2), p. 481.
-/

namespace WantedExt.Biology.Ecology.EvolutionaryFolkTheoremWanted

open Matrix Filter Topology
open WantedExt.Biology.Ecology.BoundaryESSStabilityWanted
open MathlibExt.Biology.Dynamics.Replicator
  (continuous_mulVec_fitness meanFitness_mulVec)

variable {ι : Type*} [Fintype ι]

/-- **Folk theorem (c)** (Hofbauer and Sigmund 2003, §2.3). For every payoff matrix `A`, if a
solution `x` of the replicator equation starts at an interior state (`x 0 ∈ Δ` and `x 0 i > 0`
for all `i`) and converges to `p` as `t → ∞`, then `p` is a Nash equilibrium of `A`.

Source: Hofbauer and Sigmund (2003), §2.3, p. 482. -/
public theorem isNash_of_tendsto {A : Matrix ι ι ℝ} {x : ℝ → ι → ℝ} {p : ι → ℝ}
    (hx : IsReplicatorSolution A x) (hx₀ : x 0 ∈ simplex ι) (hpos : ∀ i, 0 < x 0 i)
    (hlim : Tendsto x atTop (𝓝 p)) : IsNash A p := by
  classical
  have hf := continuous_mulVec_fitness A
  have hxsol := isReplicatorSolution_iff_isSolution_mulVec.mp hx
  have hxmem : ∀ t, 0 ≤ t → x t ∈ simplex ι := fun t ht =>
    hxsol.mem_simplex hf hx₀.1 hx₀.2 ht
  have hp : p ∈ simplex ι := by
    refine ⟨fun i => ?_, ?_⟩
    · exact ge_of_tendsto ((continuous_apply i).continuousAt.tendsto.comp hlim)
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => (hxmem t ht).1 i)
    · have hsum_lim : Tendsto (fun t => ∑ i : ι, x t i) atTop (𝓝 (∑ i : ι, p i)) :=
        (by fun_prop : Continuous fun y : ι → ℝ => ∑ i : ι, y i).continuousAt.tendsto.comp hlim
      have hsum_one : Tendsto (fun t => ∑ i : ι, x t i) atTop (𝓝 1) :=
        tendsto_const_nhds.congr'
          ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => (hxmem t ht).2.symm)
      exact tendsto_nhds_unique hsum_lim hsum_one
  refine isNash_iff_forall_pure_payoff_le.mpr ⟨hp, fun i => ?_⟩
  by_contra! hi
  let gain (y : ι → ℝ) : ℝ := (A *ᵥ y) i - y ⬝ᵥ A *ᵥ y
  let c : ℝ := gain p / 2
  have hc : 0 < c := half_pos (sub_pos.mpr hi)
  have hcp : c < gain p := half_lt_self (sub_pos.mpr hi)
  have hgain : Continuous gain :=
    ((continuous_apply i).comp hf).sub (continuous_id.dotProduct hf)
  have hgain_lim : Tendsto (fun t => gain (x t)) atTop (𝓝 (gain p)) :=
    hgain.continuousAt.tendsto.comp hlim
  have hev : ∀ᶠ t in atTop, c < gain (x t) :=
    hgain_lim.eventually (Ioi_mem_nhds hcp)
  obtain ⟨T₀', hT₀'⟩ := eventually_atTop.mp hev
  let T₀ : ℝ := max T₀' 0
  have hT₀_ge0 : 0 ≤ T₀ := le_max_right _ _
  have hgrow : ∀ t, T₀ ≤ t → c ≤ gain (x t) := fun t ht =>
    (hT₀' t ((le_max_left _ _).trans ht)).le
  have hxi : ∀ t, 0 ≤ t → 0 < x t i := fun t ht => hxsol.pos_of_pos hf (hpos i) ht
  have hxle : ∀ t, 0 ≤ t → x t i ≤ 1 := fun t ht => by
    have hle : x t i ≤ ∑ j : ι, x t j :=
      Finset.single_le_sum (fun j _ => (hxmem t ht).1 j) (Finset.mem_univ i)
    linarith [(hxmem t ht).2]
  have hlog : ∀ t, 0 ≤ t → HasDerivAt (fun u => Real.log (x u i)) (gain (x t)) t := fun t ht => by
    have hd := (hxsol.hasDerivAt i t ht).log (hxi t ht).ne'
    rwa [meanFitness_mulVec, mul_div_cancel_left₀ _ (hxi t ht).ne'] at hd
  have hbound := (convex_Ici T₀).mul_sub_le_image_sub_of_le_deriv
    (f := fun t => Real.log (x t i))
    (fun t ht => (hlog t (hT₀_ge0.trans ht)).continuousAt.continuousWithinAt)
    (fun t ht =>
      (hlog t (hT₀_ge0.trans (interior_subset ht))).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have ht' := interior_subset ht
      rw [(hlog t (hT₀_ge0.trans ht')).deriv]
      exact hgrow t ht')
  have hlog_le : ∀ t, 0 ≤ t → Real.log (x t i) ≤ 0 := fun t ht =>
    Real.log_nonpos (hxi t ht).le (hxle t ht)
  let T : ℝ := T₀ + (1 - Real.log (x T₀ i)) / c
  have hT_ge : T₀ ≤ T := by
    have : 0 ≤ (1 - Real.log (x T₀ i)) / c := div_nonneg (by linarith [hlog_le T₀ hT₀_ge0]) hc.le
    linarith
  have hcT : c * (T - T₀) = 1 - Real.log (x T₀ i) := by
    simp only [T, add_sub_cancel_left]
    field_simp [hc.ne']
  have hgrowth := hbound T₀ le_rfl T hT_ge hT_ge
  rw [hcT] at hgrowth
  linarith [hlog_le T (hT₀_ge0.trans hT_ge)]

end WantedExt.Biology.Ecology.EvolutionaryFolkTheoremWanted
