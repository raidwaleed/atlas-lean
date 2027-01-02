/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BayesianCostGame

/-!
# Smoothness extends to pure Bayes–Nash equilibria

For a Bayesian cost game with independent finite types, a smoothness inequality in
Roughgarden's sense bounds the expected social cost of every pure Bayes–Nash equilibrium
by `lam / (1 - mu)` times the expected optimum. Each type of each player considers
deviating to the optimal choice function evaluated at a freshly drawn profile of the
others' types; by independence the fresh profile is distributed as a type profile and is
independent of the others' equilibrium actions, so summing the equilibrium conditions and
applying smoothness to each pair of profiles gives the estimate. The optimality of
`cStar` and the positivity of `lam` are part of the pinned interface but are not needed
for the estimate itself; the proof uses the smoothness hypothesis, the equilibrium
hypothesis and `mu < 1`.

## References

* Tim Roughgarden, *The Price of Anarchy in Games of Incomplete Information*,
  Proceedings of the 13th ACM Conference on Electronic Commerce (EC 2012), 2012.
* Vasilis Syrgkanis and Eva Tardos, *Composable and Efficient Mechanisms*,
  Proceedings of the 45th Annual ACM Symposium on Theory of Computing (STOC 2013), 2013.
-/

public section

open scoped BigOperators
open Finset

namespace MathlibExt.GameTheory.BayesianSmoothnessWanted

/-- Averaging a real constant under a probability mass function on a finite type returns it. -/
private theorem sum_pmf_mul_const {α : Type*} [Fintype α] (p : PMF α) (c : ℝ) :
    ∑ x, (p x).toReal * c = c := by
  rw [← sum_mul, ← ENNReal.toReal_sum fun x _ ↦ p.apply_ne_top x,
    ← tsum_fintype (L := .unconditional _), p.tsum_coe, ENNReal.toReal_one, one_mul]

section

variable {ι : Type*} {Θ S : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Θ i)]
  (G : IndependentBayesianCostGame ι Θ S)

open scoped Classical in
/-- In a Bayesian cost game with finitely many players, decidable player equality and independent
finite types, split the expectation of a real function of the profile by player `i`'s type.
The inner sum uses only the opponents' marginal weights. -/
private theorem sum_joint_eq_sum_fibers (i : ι) (H : (∀ j, Θ j) → ℝ) :
    ∑ φ, (G.jointPrior φ).toReal * H φ = ∑ t, (G.prior i t).toReal *
      ∑ φ : ∀ j, Θ j with φ i = t, (∏ j ∈ univ.erase i, G.prior j (φ j)).toReal * H φ := by
  rw [← sum_fiberwise univ (fun φ ↦ φ i)]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun φ hφ ↦ ?_
  rw [G.jointPrior_apply φ, ← mul_prod_erase _ _ (mem_univ i), ENNReal.toReal_mul,
    (mem_filter.mp hφ).2, mul_assoc]

open scoped Classical in
/-- In a Bayesian cost game with finitely many players, decidable player equality and independent
finite types, suppose a real function of the profile is invariant under changes to player `i`'s
type. Averaging over opponents with that type fixed at any `t`, even one of zero mass, gives
the full expectation. -/
private theorem sum_fiber_eq_sum_joint (i : ι) (t : Θ i) (H : (∀ j, Θ j) → ℝ)
    (hH : ∀ φ u, H (Function.update φ i u) = H φ) :
    ∑ φ : ∀ j, Θ j with φ i = t, (∏ j ∈ univ.erase i, G.prior j (φ j)).toReal * H φ =
      ∑ φ, (G.jointPrior φ).toReal * H φ := by
  have hfiber (u : Θ i) :
      ∑ φ : ∀ j, Θ j with φ i = u, (∏ j ∈ univ.erase i, G.prior j (φ j)).toReal * H φ =
        ∑ φ : ∀ j, Θ j with φ i = t, (∏ j ∈ univ.erase i, G.prior j (φ j)).toReal * H φ := by
    refine sum_nbij' (Function.update · i t) (Function.update · i u) (by simp) (by simp)
      (fun φ hφ ↦ by simp [← (mem_filter.mp hφ).2]) (fun φ hφ ↦ by simp [← (mem_filter.mp hφ).2])
      fun φ _ ↦ ?_
    rw [hH]
    have hprod : ∏ j ∈ univ.erase i, G.prior j (Function.update φ i t j) =
        ∏ j ∈ univ.erase i, G.prior j (φ j) :=
      prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_erase hj)]
    rw [hprod]
  simp only [sum_joint_eq_sum_fibers G i H, hfiber, sum_pmf_mul_const]

variable (σ : ∀ i, Θ i → S i) (cStar : (∀ i, Θ i) → ∀ i, S i)

private theorem expected_cost_eq_sum_interim (i : ι) :
    ∑ θ, (G.jointPrior θ).toReal * G.cost i (θ i) (fun j ↦ σ j (θ j))
      = ∑ t, (G.prior i t).toReal * G.interimCost σ i t (σ i t) := by
  classical
  rw [sum_joint_eq_sum_fibers G i]
  refine sum_congr rfl fun t _ ↦ congrArg _ ?_
  rw [G.interimCost_eq_sum]
  refine sum_congr rfl fun φ hφ ↦ ?_
  rw [← (mem_filter.mp hφ).2, Function.update_eq_self i fun j ↦ σ j (φ j)]

open scoped Classical in
private theorem sum_interim_le_sum_deviation (hσ : G.IsPureBayesNash σ) (i : ι) :
    ∑ t, (G.prior i t).toReal * G.interimCost σ i t (σ i t)
      ≤ ∑ t, (G.prior i t).toReal *
          ∑ ψ : ∀ j, Θ j with ψ i = t, (∏ j ∈ univ.erase i, G.prior j (ψ j)).toReal
            * G.interimCost σ i t (cStar ψ i) := by
  refine sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  calc
    _ = ∑ ψ : ∀ j, Θ j with ψ i = t, (∏ j ∈ univ.erase i, G.prior j (ψ j)).toReal
          * G.interimCost σ i t (σ i t) := by
      rw [sum_fiber_eq_sum_joint G i t (fun _ ↦ G.interimCost σ i t (σ i t)) (fun _ _ ↦ rfl),
        sum_pmf_mul_const]
    _ ≤ _ := sum_le_sum fun ψ _ ↦ mul_le_mul_of_nonneg_left
      ((G.isPureBayesNash_iff σ).mp hσ i t (cStar ψ i)) ENNReal.toReal_nonneg

open scoped Classical in
private theorem sum_deviation_eq (i : ι) :
    ∑ t, (G.prior i t).toReal *
        ∑ ψ : ∀ j, Θ j with ψ i = t, (∏ j ∈ univ.erase i, G.prior j (ψ j)).toReal
          * G.interimCost σ i t (cStar ψ i)
      = ∑ ψ, (G.jointPrior ψ).toReal *
          ∑ φ, (G.jointPrior φ).toReal *
            G.cost i (ψ i) (Function.update (fun j ↦ σ j (φ j)) i (cStar ψ i)) := by
  rw [sum_joint_eq_sum_fibers G i]
  refine sum_congr rfl fun t _ ↦ congrArg _ ?_
  refine sum_congr rfl fun ψ hψ ↦ congrArg _ ?_
  rw [(mem_filter.mp hψ).2, G.interimCost_eq_sum]
  refine sum_fiber_eq_sum_joint G i t _ fun φ u ↦ ?_
  rw [funext (Function.apply_update σ φ i u), Function.update_idem]

private theorem sum_deviation_le (lam mu : ℝ)
    (hsmooth : ∀ (θ φ : ∀ i, Θ i) (a : ∀ i, S i),
      (∑ i, G.cost i (θ i) (Function.update a i (cStar θ i))) ≤
        lam * G.socialCost θ (cStar θ) + mu * G.socialCost φ a) :
    ∑ i, ∑ ψ, (G.jointPrior ψ).toReal *
        ∑ φ, (G.jointPrior φ).toReal *
          G.cost i (ψ i) (Function.update (fun j ↦ σ j (φ j)) i (cStar ψ i))
      ≤ lam * (∑ θ, (G.jointPrior θ).toReal * G.socialCost θ (cStar θ))
        + mu * ∑ θ, (G.jointPrior θ).toReal
          * G.socialCost θ (fun i ↦ σ i (θ i)) := by
  calc
    _ = ∑ ψ, (G.jointPrior ψ).toReal * ∑ φ, (G.jointPrior φ).toReal *
        ∑ i, G.cost i (ψ i) (Function.update (fun j ↦ σ j (φ j)) i (cStar ψ i)) := by
      rw [sum_comm]
      simp only [mul_sum]
      exact sum_congr rfl fun ψ _ ↦ sum_comm
    _ ≤ ∑ ψ, (G.jointPrior ψ).toReal * ∑ φ, (G.jointPrior φ).toReal *
        (lam * G.socialCost ψ (cStar ψ) + mu * G.socialCost φ (fun i ↦ σ i (φ i))) := by
      gcongr with ψ _ φ _
      exact hsmooth ψ φ _
    _ = _ := by
      simp only [mul_add, sum_add_distrib, sum_pmf_mul_const]
      rw [mul_sum, mul_sum]
      congr 1 <;> exact sum_congr rfl fun _ _ ↦ mul_left_comm ..

private theorem expected_socialCost_eq :
    ∑ θ, (G.jointPrior θ).toReal * G.socialCost θ (fun i ↦ σ i (θ i))
      = ∑ i, ∑ θ, (G.jointPrior θ).toReal
        * G.cost i (θ i) (fun j ↦ σ j (θ j)) := by
  simp only [G.socialCost_eq_sum, mul_sum]
  exact sum_comm

end

open scoped Classical in
/-- **Smoothness extends to pure Bayes–Nash equilibria with independent types.**
For finitely many players with independent finite types and fixed action sets, let `cStar`
minimize ex-post social cost at every type profile. If `lam > 0`, `mu < 1`, and the smoothness
inequality holds for every pair of type profiles `θ`, `φ` and every action profile `a`, then
every pure Bayes–Nash equilibrium has expected social cost at most `lam / (1 - mu)` times
the expected optimum. Expectations use the product prior `G.jointPrior`; the optimum at `θ`
is `G.socialCost θ (cStar θ)`.

Sources: Tim Roughgarden, *The Price of Anarchy in Games of Incomplete Information*,
Proceedings of EC 2012; Vasilis Syrgkanis and Éva Tardos, *Composable and Efficient Mechanisms*,
Proceedings of STOC 2013. -/
public theorem expected_socialCost_le_of_smooth
    {ι : Type*} {Θ S : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (Θ i)] (G : IndependentBayesianCostGame ι Θ S)
    (cStar : (∀ i, Θ i) → ∀ i, S i)
    (hopt : ∀ (θ : ∀ i, Θ i) (a : ∀ i, S i),
      G.socialCost θ (cStar θ) ≤ G.socialCost θ a)
    (lam mu : ℝ) (hlam : 0 < lam) (hmu : mu < 1)
    (hsmooth : ∀ (θ φ : ∀ i, Θ i) (a : ∀ i, S i),
      (∑ i, G.cost i (θ i) (Function.update a i (cStar θ i))) ≤
        lam * G.socialCost θ (cStar θ) + mu * G.socialCost φ a)
    (σ : ∀ i, Θ i → S i) (hσ : G.IsPureBayesNash σ) :
    (∑ θ, (G.jointPrior θ).toReal * G.socialCost θ (fun i ↦ σ i (θ i))) ≤
      lam / (1 - mu) * ∑ θ, (G.jointPrior θ).toReal * G.socialCost θ (cStar θ) := by
  have _hopt : ∀ θ, G.socialCost θ (cStar θ)
      ≤ G.socialCost θ (fun i ↦ σ i (θ i)) := fun θ ↦ hopt θ _
  have _hlam : 0 < lam / (1 - mu) := div_pos hlam (sub_pos.mpr hmu)
  have hchain : (∑ θ, (G.jointPrior θ).toReal
          * G.socialCost θ (fun i ↦ σ i (θ i)))
      ≤ lam * (∑ θ, (G.jointPrior θ).toReal * G.socialCost θ (cStar θ))
        + mu * ∑ θ, (G.jointPrior θ).toReal
          * G.socialCost θ (fun i ↦ σ i (θ i)) := by
    calc _ = ∑ i, ∑ θ, (G.jointPrior θ).toReal
            * G.cost i (θ i) (fun j ↦ σ j (θ j)) :=
            expected_socialCost_eq G σ
      _ = ∑ i, ∑ t, (G.prior i t).toReal * G.interimCost σ i t (σ i t) := by
            refine sum_congr rfl fun i _ ↦ expected_cost_eq_sum_interim G σ i
      _ ≤ ∑ i, ∑ t, (G.prior i t).toReal *
            ∑ ψ ∈ univ.filter (fun ψ : ∀ j, Θ j ↦ ψ i = t),
              (∏ j ∈ univ.erase i, G.prior j (ψ j)).toReal
                * G.interimCost σ i t (cStar ψ i) := by
            refine sum_le_sum fun i _ ↦ sum_interim_le_sum_deviation G σ cStar hσ i
      _ = ∑ i, ∑ ψ, (G.jointPrior ψ).toReal *
            ∑ φ, (G.jointPrior φ).toReal *
              G.cost i (ψ i)
                (Function.update (fun j ↦ σ j (φ j)) i (cStar ψ i)) := by
            refine sum_congr rfl fun i _ ↦ sum_deviation_eq G σ cStar i
      _ ≤ lam * (∑ θ, (G.jointPrior θ).toReal * G.socialCost θ (cStar θ))
          + mu * ∑ θ, (G.jointPrior θ).toReal
            * G.socialCost θ (fun i ↦ σ i (θ i)) :=
            sum_deviation_le G σ cStar lam mu hsmooth
  have hpos : (0 : ℝ) < 1 - mu := sub_pos.mpr hmu
  have hmul : (∑ θ, (G.jointPrior θ).toReal
          * G.socialCost θ (fun i ↦ σ i (θ i)))
        * (1 - mu)
      ≤ lam * (∑ θ, (G.jointPrior θ).toReal * G.socialCost θ (cStar θ)) := by
    have heq : (∑ θ, (G.jointPrior θ).toReal
            * G.socialCost θ (fun i ↦ σ i (θ i)))
          * (1 - mu)
        = (∑ θ, (G.jointPrior θ).toReal
            * G.socialCost θ (fun i ↦ σ i (θ i)))
          - mu * (∑ θ, (G.jointPrior θ).toReal
            * G.socialCost θ (fun i ↦ σ i (θ i))) := by
      ring
    rw [heq]
    linarith [hchain]
  have hdiv : (∑ θ, (G.jointPrior θ).toReal
          * G.socialCost θ (fun i ↦ σ i (θ i)))
      ≤ lam * (∑ θ, (G.jointPrior θ).toReal * G.socialCost θ (cStar θ))
        / (1 - mu) :=
    (le_div_iff₀ hpos).mpr hmul
  have hform : lam * (∑ θ, (G.jointPrior θ).toReal * G.socialCost θ (cStar θ))
        / (1 - mu)
      = lam / (1 - mu)
        * (∑ θ, (G.jointPrior θ).toReal * G.socialCost θ (cStar θ)) := by
    ring
  rw [hform] at hdiv
  exact hdiv

end MathlibExt.GameTheory.BayesianSmoothnessWanted
