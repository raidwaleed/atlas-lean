/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationDynamics.GaussianImitation
public import Domains.Biology.PopulationDynamics.CyclicImitation

/-!
**Imitation rankings in finite games.** A four-individual matrix game with a constant payoff
advantage ranks the first strategy higher for every positive Fermi intensity. A four-player
Gaussian imitation game gives opposite stationary rankings at weak and strong selection.
The three-strategy theorem admits the ordinary Fermi function at the prescribed intensity one.
-/

namespace DomainsTest.Biology.PopulationDynamics.ImitationRanking

open Domains.Biology.Ecology.PairwiseComparisonRanking
open Domains.Biology.PopulationDynamics.GaussianImitation
open Domains.Biology.PopulationDynamics.CyclicImitation
open Filter Matrix Finset Real
open scoped Topology

/-- **Fermi ranking in a constant-advantage game.** Four individuals use payoffs $1$ for the
first strategy and $0$ for the second, independently of the opponent. For every $\beta>0$ the
stationary abundances satisfy $z_1>z_2$.

Source: [B. Wu, J. García, C. Hauert and A. Traulsen, *Extrapolating weak selection in
evolutionary games* (Results, Games with two strategies; Supplement, §3)][wuEtAl2013weak]
(not read; unverified), for the Fermi criterion. The game and its ranking are derived here. -/
public theorem fermi_four (β : ℝ) (hβ : 0 < β) (z : Fin 2 → ℝ) (hp : ∀ i, 0 ≤ z i)
    (hs : ∑ i, z i = 1)
    (hz : z ᵥ* embeddedChain 1 (twoStrategyFixation sigmoid β 4
      (matrixAdvantage !![1, 1; 0, 0] 4 0 1)) = z) : z 1 < z 0 := by
  have h := ((fermi_rank_invariance (N := 4) (by decide) _ one_pos le_rfl).2.2.2 β).2 z hp hs hz
  apply ((h.2.2 hβ).1).mpr
  norm_num [show Ico 1 4 = {1, 2, 3} by decide, matrixAdvantage,
    Domains.Biology.Ecology.MoranGameGraphShapes.fitA,
    Domains.Biology.Ecology.MoranGameGraphShapes.fitB]

/-- **Opposite stationary rankings under Gaussian imitation.** For $N=4$, $\mu=1$, the four-player
game with advantages $(2,-1,-5/4)$ has $z_1<z_2$ for all sufficiently small positive intensities
and $z_1>z_2$ for all sufficiently large intensities.

Source: [B. Wu, J. García, C. Hauert and A. Traulsen, *Extrapolating weak selection in
evolutionary games* (Figure 2; Supplement, §§2–3)][wuEtAl2013weak] (not read; unverified), for
Gaussian imitation and the abundance criterion. The four-player reversal is derived here. -/
public theorem gaussian_four (z : ℝ → Fin 2 → ℝ) (hz : ∀ β, (∀ i, 0 ≤ z β i) ∧ ∑ i, z β i = 1 ∧
    z β ᵥ* embeddedChain 1 (twoStrategyFixation gaussianImitation β 4 fourPlayerAdvantage) = z β) :
    (∀ᶠ β in 𝓝[>] 0, z β 0 < z β 1) ∧ (∀ᶠ β in atTop, z β 1 < z β 0) := by
  have hp (x : ℝ) : 0 < gaussianImitation x := by
    have h := (ProbabilityTheory.erf_mem_Icc (x - 1)).1.trans_lt
      (ProbabilityTheory.strictMono_erf (sub_lt_self x one_pos))
    unfold gaussianImitation
    linarith
  have hstat (β : ℝ) := (((fermi_rank_invariance (N := 4) (by decide) fourPlayerAdvantage
    one_pos le_rfl).1 gaussianImitation hp β).2.2.2 (z β) (hz β).1 (hz β).2.1 (hz β).2.2)
  have hpos (β : ℝ) (d : ℕ → ℝ) := fixation_pos (N := 4) (β := β) (Δ := d) hp (by decide)
  constructor
  · filter_upwards [gaussian_rank_reversal.2.2.1] with β hβ
    obtain ⟨h0, h1, _⟩ := hstat β
    rw [h0, h1, div_lt_div_iff_of_pos_right (add_pos (hpos _ _) (hpos _ _))]
    exact (div_lt_one (hpos _ _)).mp ((log_neg_iff (div_pos (hpos _ _) (hpos _ _))).mp hβ)
  · filter_upwards [gaussian_rank_reversal.2.2.2] with β hβ
    exact (hstat β).2.2.mpr ((one_lt_div (hpos _ _)).mp
      ((log_pos_iff (div_pos (hpos _ _) (hpos _ _)).le).mp hβ))

/-- **Fermi reversal at unit intensity.** With $f(x)=1/(1+e^{-x})$, $\mu=1$ and $\beta^*=1$,
for all sufficiently large $N$ a three-strategy game has $z(0)=\lim_{\beta\to\infty}z(\beta)$
uniform and has opposite strict rankings on the two sides of $1$.

Source: specialization of [B. Wu, J. García, C. Hauert and A. Traulsen, *Extrapolating weak
selection in evolutionary games* (Theorem 1)][wuEtAl2013weak] (not read; unverified). -/
public theorem fermi_three_at_one :
    ∀ᶠ N in atTop, ∃ A : Matrix (Fin 3) (Fin 3) ℝ, ∀ z : ℝ → Fin 3 → ℝ,
    (∀ β, (∀ i, 0 ≤ z β i) ∧ ∑ i, z β i = 1 ∧
      z β ᵥ* embeddedChain 1 (fun i j => fixation sigmoid β N (matrixAdvantage A N i j)) = z β) →
    z 0 = (fun _ => 1 / 3) ∧ Tendsto z atTop (𝓝 fun _ => 1 / 3) ∧
      ∃ i j : Fin 3, ∃ ε > 0, (∀ β ∈ Set.Ioo (1 - ε) 1, z β i < z β j) ∧
        ∀ β ∈ Set.Ioo 1 (1 + ε), z β j < z β i := by
  apply exists_rank_change_three_strategy _ (contDiff_sigmoid.of_le (by simp))
    tendsto_sigmoid_atBot tendsto_sigmoid_atTop one_pos le_rfl one_pos
  intro x
  rw [deriv_sigmoid]
  exact mul_pos (sigmoid_pos x) (sub_pos.mpr (sigmoid_lt_one x))

/-- **Fermi rank reversal with two individuals.** With $N=2$, $\mu=1$, and $\beta^*=1$,
there is a three-strategy game with uniform $z(0)=\lim_{\beta\to\infty}z(\beta)$ and a pair
with $z_i<z_j$ immediately below $1$ and $z_j<z_i$ immediately above $1$.

Source: [B. Wu, J. García, C. Hauert and A. Traulsen, *Extrapolating weak selection in
evolutionary games* (Theorem 1; Methods)][wuEtAl2013weak] (not read; unverified), for the model.
The two-individual case uses the population bound derived here. -/
public theorem fermi_three_population_two :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, ∀ z : ℝ → Fin 3 → ℝ,
    (∀ β, (∀ i, 0 ≤ z β i) ∧ ∑ i, z β i = 1 ∧
      z β ᵥ* embeddedChain 1 (fun i j => fixation sigmoid β 2 (matrixAdvantage A 2 i j)) = z β) →
    z 0 = (fun _ => 1 / 3) ∧ Tendsto z atTop (𝓝 fun _ => 1 / 3) ∧
      ∃ i j : Fin 3, ∃ ε > 0, (∀ β ∈ Set.Ioo (1 - ε) 1, z β i < z β j) ∧
        ∀ β ∈ Set.Ioo 1 (1 + ε), z β j < z β i := by
  apply exists_rank_change_three_strategy_of_two_le _ (contDiff_sigmoid.of_le (by simp))
    tendsto_sigmoid_atBot tendsto_sigmoid_atTop one_pos le_rfl one_pos 2 le_rfl
  intro x
  rw [deriv_sigmoid]
  exact mul_pos (sigmoid_pos x) (sub_pos.mpr (sigmoid_lt_one x))

end DomainsTest.Biology.PopulationDynamics.ImitationRanking
