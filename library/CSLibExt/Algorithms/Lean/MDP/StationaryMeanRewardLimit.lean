/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ReturnMixingTime
public import CSLibExt.Algorithms.Lean.MDP.AverageReward
public import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import CSLibExt.Algorithms.Lean.MDP.StochasticShortestPath

/-!
# The mean rewards of a stationary policy converge

For a stochastic MDP with finitely many states and actions and a deterministic stationary policy
$\sigma$, the mean reward over $N$ steps from $s$ is $\frac1N \sum_{t<N} (P_\sigma^t r_\sigma)(s)$
(`MDP.expectedReward_ofStationary`). These Cesàro means converge for every stochastic matrix, with
no aperiodicity or uniqueness assumption, so the upper average reward of a stationary policy
(`upperGain`) is a limit (`tendsto_meanReward_ofStationary`).

* `exists_tendsto_cesaro_of_norm_le`: for a linear map $T$ on a finite-dimensional real normed space
  with $\lVert T v \rVert \le \lVert v \rVert$ for every $v$, the means
  $\frac1n \sum_{k<n} T^k v$ converge for every $v$.
* `tendsto_meanReward_ofStationary`, `upperGain_ofStationary_eq_liminf`: for a stochastic MDP with
  finitely many states and actions, decidable equality of states, a deterministic stationary policy
  and a start state, the mean rewards over $N$ steps converge as $N \to \infty$ to their upper
  limit, which equals their lower limit.

**Reading.** In a finite stochastic MDP with decidable equality of states, the expected mean
rewards of a deterministic stationary policy converge from each start state without an
aperiodicity assumption.

## References

* J. von Neumann, *Proof of the quasi-ergodic hypothesis*, Proceedings of the National Academy of
  Sciences 18 (1932), 70–82.
* M. L. Puterman, *Markov Decision Processes*, Wiley, 1994.
-/

@[expose] public section

open Filter Topology Finset Matrix

namespace Cslib.Algorithms.Lean.MarkovDecision

/-- **Cesàro means of a linear contraction converge in finite dimension. For a linear map $T$ on a
finite-dimensional real normed space with $\lVert T v \rVert \le \lVert v \rVert$ for every $v$, the
means $\frac1n \sum_{k<n} T^k v$ converge for every $v$.**

Source: J. von Neumann, *Proof of the quasi-ergodic hypothesis*, Proceedings of the National Academy
of Sciences 18 (1932), 70–82, in substance; derived here from Mathlib's mean ergodic theorem, with
the decomposition into fixed vectors and the range of $T - 1$ in finite dimension. -/
theorem exists_tendsto_cesaro_of_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] E) (hT : ∀ v, ‖T v‖ ≤ ‖v‖) (v : E) :
    ∃ x, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ range n, (T ^ k) v) atTop (𝓝 x) := by
  set K := LinearMap.eqLocus T 1
  set D : E →ₗ[ℝ] E := T - 1 with hD
  have hpow : ∀ (n : ℕ) (w : E), ‖(T ^ n) w‖ ≤ ‖w‖ := by
    intro n
    induction n with
    | zero => intro w; simp
    | succ n ih => intro w; rw [pow_succ', mul_apply_eq_comp]; exact (hT _).trans (ih w)
  -- telescoping
  have htel : ∀ (n : ℕ) (y : E), ∑ k ∈ range n, (T ^ k) (D y) = (T ^ n) y - y := by
    intro n y
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, pow_succ, mul_apply_eq_comp]
      simp only [hD, LinearMap.sub_apply, one_apply_eq_self, map_sub]
      abel
  have hfix : ∀ x ∈ K, ∀ k : ℕ, (T ^ k) x = x := by
    intro x hx k
    have hTx : T x = x := by simpa [K, LinearMap.mem_eqLocus] using hx
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, hTx]
  -- the fixed vectors and the range of `T - 1` are complementary
  have hdisj : Disjoint K (LinearMap.range D) := by
    rw [Submodule.disjoint_def]
    intro x hxK hxR
    obtain ⟨y, hy⟩ := hxR
    have hn : ∀ n : ℕ, (n : ℝ) • x = (T ^ n) y - y := by
      intro n
      rw [← htel n y, hy, sum_congr rfl fun k _ ↦ hfix x hxK k]
      simp [Nat.cast_smul_eq_nsmul]
    by_contra hx0
    have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    obtain ⟨n, hn'⟩ := exists_nat_gt ((‖y‖ + ‖y‖) / ‖x‖)
    have h1 : ‖(n : ℝ) • x‖ ≤ ‖y‖ + ‖y‖ := by
      rw [hn n]
      exact (norm_sub_le _ _).trans (add_le_add (hpow n y) le_rfl)
    rw [norm_smul, Real.norm_natCast] at h1
    rw [div_lt_iff₀ hpos] at hn'
    linarith
  have hcompl : IsCompl K (LinearMap.range D) := by
    refine (Submodule.isCompl_iff_disjoint _ _ ?_).2 hdisj
    have := LinearMap.finrank_range_add_finrank_ker D
    have hKD : K = LinearMap.ker D := LinearMap.eqLocus_eq_ker_sub T 1
    rw [hKD]
    omega
  -- the mean ergodic theorem with the projection onto the fixed vectors along the range
  let g : E →L[ℝ] K := LinearMap.toContinuousLinearMap (Submodule.projectionOnto K _ hcompl)
  have hlip : LipschitzWith 1 T := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
    exact hT _
  have hg_ker : (g.ker : Set E) ⊆ closure (LinearMap.range (T - 1)) := by
    have : (g.ker : Set E) = LinearMap.range D := by
      change ((LinearMap.ker (Submodule.projectionOnto K _ hcompl) : Submodule ℝ E) : Set E) = _
      rw [Submodule.ker_projectionOnto]
    rw [this]
    exact subset_closure
  refine ⟨g v, ?_⟩
  have h := T.tendsto_birkhoffAverage_of_ker_subset_closure hlip g
    (fun x ↦ Submodule.projectionOnto_apply_left hcompl x) hg_ker v
  refine h.congr fun n ↦ ?_
  simp only [birkhoffAverage, birkhoffSum, id, pow_apply_eq_iterate]

universe u

variable {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S]

omit [Fintype A] in
-- the powers of the linear map of a matrix are the linear maps of its powers
private theorem mulVecLin_pow_apply (P : Matrix S S ℝ) (k : ℕ) (v : S → ℝ) :
    (Matrix.mulVecLin P ^ k) v = (P ^ k) *ᵥ v := by
  rw [← Matrix.toLin'_apply, Matrix.toLin'_pow]
  rfl

omit [Fintype A] [DecidableEq S] in
-- a stochastic transition matrix does not increase the largest absolute value
private theorem norm_mulVec_le {M : MDP S A ℝ} (hM : M.Stochastic) (σ : S → A) (v : S → ℝ) :
    ‖Matrix.mulVecLin (transitionMatrix M σ) v‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun s ↦ ?_
  rw [Matrix.mulVecLin_apply, Real.norm_eq_abs]
  have h := abs_mulVec_le_rowSum_mul (Q := transitionMatrix M σ) (fun s s' ↦ hM.1 s (σ s) s')
    (fun s' ↦ (Real.norm_eq_abs (v s')).symm.le.trans (norm_le_pi_norm v s')) s
  simpa [transitionMatrix, hM.2 s (σ s)] using h

-- the mean rewards of a stationary policy converge
private theorem exists_tendsto_meanReward_ofStationary {M : MDP S A ℝ} (hM : M.Stochastic)
    (σ : S → A) (s₀ : S) :
    ∃ g, Tendsto (fun N : ℕ ↦ meanReward M hM (HistoryPolicy.ofStationary σ) s₀ N) atTop
      (𝓝 g) := by
  obtain ⟨x, hx⟩ := exists_tendsto_cesaro_of_norm_le
    (Matrix.mulVecLin (transitionMatrix M σ)) (norm_mulVec_le hM σ) (fun s ↦ M.reward s (σ s))
  refine ⟨x s₀, (((continuous_apply s₀).tendsto x).comp hx).congr fun N ↦ ?_⟩
  simp only [Function.comp_apply, meanReward, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    MDP.expectedReward_ofStationary hM, mulVecLin_pow_apply]
  rw [div_eq_inv_mul]

/-- **The mean rewards of a stationary policy converge to its upper average reward. For a
stochastic MDP with finitely many states and actions, decidable equality of states, rewards $r$, a
deterministic stationary policy $\sigma$ and a start state $s_0$, the mean rewards
$\frac1N \sum_{t<N} \mathbb{E}[r(s_t, \sigma(s_t))]$ over $N$ steps from $s_0$ (read as $0$ for
$N = 0$) converge as $N \to \infty$ to their upper limit.**

Source: M. L. Puterman, *Markov Decision Processes*, Wiley, 1994, in substance. -/
theorem tendsto_meanReward_ofStationary {M : MDP S A ℝ} (hM : M.Stochastic) (σ : S → A)
    (s₀ : S) :
    Tendsto (fun N : ℕ ↦ meanReward M hM (HistoryPolicy.ofStationary σ) s₀ N) atTop
      (𝓝 (upperGain M hM (HistoryPolicy.ofStationary σ) s₀)) := by
  obtain ⟨g, hg⟩ := exists_tendsto_meanReward_ofStationary hM σ s₀
  rwa [upperGain, hg.limsup_eq]

/-- **The upper average reward of a stationary policy is also its lower average reward. For a
stochastic MDP with finitely many states and actions, decidable equality of states, rewards $r$, a
deterministic stationary policy $\sigma$ and a start state $s_0$, the upper limit of the mean
rewards $\frac1N \sum_{t<N} \mathbb{E}[r(s_t, \sigma(s_t))]$ over $N$ steps from $s_0$ (read as $0$
for $N = 0$) equals their lower limit as $N \to \infty$.**

Source: derived here. -/
theorem upperGain_ofStationary_eq_liminf {M : MDP S A ℝ} (hM : M.Stochastic) (σ : S → A)
    (s₀ : S) :
    upperGain M hM (HistoryPolicy.ofStationary σ) s₀ =
      liminf (fun N : ℕ ↦ meanReward M hM (HistoryPolicy.ofStationary σ) s₀ N) atTop :=
  (tendsto_meanReward_ofStationary hM σ s₀).liminf_eq.symm

end Cslib.Algorithms.Lean.MarkovDecision
