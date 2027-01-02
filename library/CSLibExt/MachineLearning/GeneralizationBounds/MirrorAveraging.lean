/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.ExpConcaveAggregation
public import MathlibExt.Analysis.Convex.StdSimplexHull

/-!
# Mirror averaging with uniform initial weights

For $M\ge1$, mirror averaging combines $M$ candidates using weights on the simplex
$\Delta_M = \{u \in \mathbb R^M : u_j \ge 0,\ \sum_j u_j = 1\}$. After $i$ observations
$Z_1, \dots, Z_i$, candidate $j$ has the cumulative loss $S_{ij} = \sum_{r \le i} Q(Z_r, e_j)$ at
the vertex $e_j$, and the weights are $w_{ij} = e^{-S_{ij}/\beta} / \sum_k e^{-S_{ik}/\beta}$ for a
temperature $\beta$, with division by zero taken as zero. For $n\ge1$ the mirror average is
$\widehat\theta_n=\frac1n\sum_{i<n}w_i$, which uses only $Z_1,\dots,Z_{n-1}$.

* `CSLibExt.MachineLearning.GeneralizationBounds.mirrorWeight`: the weights $w_i$, the exponential
  weights of `CSLibExt.MachineLearning.ExpConcaveAggregation` with the uniform prior, the rate
  $1/\beta$ and the losses $Q(Z_r, e_j)$ of the vertices.
* `CSLibExt.MachineLearning.GeneralizationBounds.mirrorAverage`: the mirror average
  $\widehat\theta_n$.
* `CSLibExt.MachineLearning.GeneralizationBounds.mirrorWeight_eq`: the formula for $w_{ij}$.
* `CSLibExt.MachineLearning.GeneralizationBounds.mirrorWeight_zero`: $w_{0j} = 1/M$.
* `CSLibExt.MachineLearning.GeneralizationBounds.mirrorWeight_mem` and
  `CSLibExt.MachineLearning.GeneralizationBounds.mirrorAverage_mem`: $w_i$ and, for $n \ge 1$,
  $\widehat\theta_n$ are weight vectors of the simplex.
* `CSLibExt.MachineLearning.GeneralizationBounds.mirrorAverage_one`: $\widehat\theta_1 = w_0$.

In Lean the observations are a sequence $Z_0, Z_1, \dots$ whose term $Z_r$ is the observation
$Z_{r+1}$ of the text, and the loss is defined on $\mathcal Z \times \mathbb R^M$; only its values
at the vertices enter the weights.

## References

* A. Juditsky, P. Rigollet and A. B. Tsybakov, *Learning by mirror averaging*, The Annals of
  Statistics 36(5) (2008), 2183–2206, <https://doi.org/10.1214/07-AOS546>.
-/

@[expose] public section

open Finset Real Convexity

namespace CSLibExt.MachineLearning.GeneralizationBounds

variable {𝒵 : Type*} {M : ℕ}

/-- **Weights of mirror averaging: for integers $M \ge 1$ and $i \ge 0$, a loss
$Q : \mathcal Z \times \mathbb R^M \to \mathbb R$, a temperature $\beta \ne 0$ and observations
$Z_1, Z_2, \dots \in \mathcal Z$, the weight vector after $i$ observations is
$w_{ij} = \frac1M e^{-S_{ij}/\beta} / \sum_k \frac1M e^{-S_{ik}/\beta}$, $j \le M$, where
$S_{ij} = \sum_{r \le i} Q(Z_r, e_j)$ and $e_j$ is the $j$th vertex of the simplex.** These are the
exponential weights with the uniform prior $1/M$ and the rate $1/\beta$, of $M$ experts of which
expert $j$ predicts $e_j$ with the losses $Q(Z_r, \cdot)$. In Lean the observation $Z_r$ of the
text is the term $Z_{r-1}$ of the sequence, the vertex $e_j$ is the indicator vector of $j$, and
$\beta = 0$ gives the rate $0$.

Source: A. Juditsky, P. Rigollet and A. B. Tsybakov, *Learning by mirror averaging*, The Annals of
Statistics 36(5) (2008), 2183–2206, <https://doi.org/10.1214/07-AOS546>, Section 3; introduced
here, as notation. -/
noncomputable def mirrorWeight (Q : 𝒵 → (Fin M → ℝ) → ℝ) (β : ℝ) (Z : ℕ → 𝒵) (i : ℕ) :
    Fin M → ℝ :=
  ExpConcaveAggregation.weight (fun _ ↦ (M : ℝ)⁻¹) β⁻¹ (fun r u ↦ Q (Z r) u)
    (fun _ j ↦ Pi.single j 1) i

/-- **Mirror average: for integers $M \ge 1$ and $n \ge 1$, a loss
$Q : \mathcal Z \times \mathbb R^M \to \mathbb R$, a temperature $\beta$ and observations
$Z_1, Z_2, \dots \in \mathcal Z$, the mirror average is the mean
$\widehat\theta_n = \frac1n \sum_{i < n} w_i$ of the weight vectors $w_0, \dots, w_{n-1}$ of
mirror averaging, which uses $Z_1, \dots, Z_{n-1}$.** For $n = 0$ it is the zero vector.

Source: A. Juditsky, P. Rigollet and A. B. Tsybakov, *Learning by mirror averaging*, The Annals of
Statistics 36(5) (2008), 2183–2206, <https://doi.org/10.1214/07-AOS546>, Section 3; introduced
here, as notation. -/
noncomputable def mirrorAverage (Q : 𝒵 → (Fin M → ℝ) → ℝ) (β : ℝ) (n : ℕ) (Z : ℕ → 𝒵) :
    Fin M → ℝ :=
  (n : ℝ)⁻¹ • ∑ i ∈ range n, mirrorWeight Q β Z i

variable {Q : 𝒵 → (Fin M → ℝ) → ℝ} {β : ℝ} {Z : ℕ → 𝒵}


/-- **For an integer $M \ge 1$, a loss $Q : \mathcal Z \times \mathbb R^M \to \mathbb R$, a
temperature $\beta$, observations $Z_1, Z_2, \dots \in \mathcal Z$, an integer $i \ge 0$ and
$j \le M$, the weight of mirror averaging is
$w_{ij} = e^{-S_{ij}/\beta} / \sum_{k \le M} e^{-S_{ik}/\beta}$ with
$S_{ij} = \sum_{r \le i} Q(Z_r, e_j)$.**

Source: derived here. -/
theorem mirrorWeight_eq [NeZero M] (i : ℕ) (j : Fin M) :
    mirrorWeight Q β Z i j = exp (-(∑ r ∈ range i, Q (Z r) (Pi.single j 1)) / β) /
      ∑ k, exp (-(∑ r ∈ range i, Q (Z r) (Pi.single k 1)) / β) := by
  have hM : (M : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne M))
  simp only [mirrorWeight, ExpConcaveAggregation.weight, ExpConcaveAggregation.cumLoss, ← mul_sum,
    mul_div_mul_left _ _ hM, div_eq_inv_mul, mul_neg]

/-- **For an integer $M \ge 1$, a loss $Q : \mathcal Z \times \mathbb R^M \to \mathbb R$, a
temperature $\beta$, observations $Z_1, Z_2, \dots \in \mathcal Z$ and $j \le M$, the weight of
mirror averaging before any observation is $w_{0j} = 1/M$.**

Source: derived here. -/
theorem mirrorWeight_zero [NeZero M] (j : Fin M) : mirrorWeight Q β Z 0 j = 1 / M := by
  rw [mirrorWeight_eq]
  simp

/-- **For an integer $M \ge 1$, a loss $Q : \mathcal Z \times \mathbb R^M \to \mathbb R$, a
temperature $\beta$, observations $Z_1, Z_2, \dots \in \mathcal Z$ and an integer $i \ge 0$, the
weight vector $w_i$ of mirror averaging lies in the simplex: its entries are nonnegative and sum to
$1$.**

Source: derived here. -/
theorem mirrorWeight_mem [NeZero M] (i : ℕ) :
    mirrorWeight Q β Z i ∈ Set.range (fun t : StdSimplex ℝ (Fin M) ↦ ⇑t.weights) := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne M))
  unfold mirrorWeight
  refine MathlibExt.Analysis.Convex.StdSimplexHull.mem_range_weights_iff.2 ⟨?_, ?_⟩
  · intro j
    exact (ExpConcaveAggregation.weight_pos (ρ := fun _ : Fin M ↦ (M : ℝ)⁻¹)
      (fun _ ↦ inv_pos.2 hM) i j).le
  · exact ExpConcaveAggregation.sum_weight (fun _ ↦ inv_pos.2 hM) i

/-- **For integers $M \ge 1$ and $n \ge 1$, a loss
$Q : \mathcal Z \times \mathbb R^M \to \mathbb R$, a temperature $\beta$ and observations
$Z_1, Z_2, \dots \in \mathcal Z$, the mirror average $\widehat\theta_n = \frac1n \sum_{i < n} w_i$
lies in the simplex.**

Source: derived here. -/
theorem mirrorAverage_mem [NeZero M] {n : ℕ} (hn : 0 < n) :
    mirrorAverage Q β n Z ∈ Set.range (fun t : StdSimplex ℝ (Fin M) ↦ ⇑t.weights) := by
  have hmem := fun i ↦ MathlibExt.Analysis.Convex.StdSimplexHull.mem_range_weights_iff.1
    (mirrorWeight_mem (Q := Q) (β := β) (Z := Z) i)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine MathlibExt.Analysis.Convex.StdSimplexHull.mem_range_weights_iff.2 ⟨fun j ↦ ?_, ?_⟩
  · simp only [mirrorAverage, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hn'.le) (sum_nonneg fun i _ ↦ (hmem i).1 j)
  · simp only [mirrorAverage, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← mul_sum]
    rw [sum_comm, sum_congr rfl fun i _ ↦ (hmem i).2, sum_const, card_range, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ hn'.ne']

/-- **For an integer $M \ge 1$, a loss $Q : \mathcal Z \times \mathbb R^M \to \mathbb R$, a
temperature $\beta$ and observations $Z_1, Z_2, \dots \in \mathcal Z$, the mirror average after one
step is the first weight vector: $\widehat\theta_1 = w_0$.**

Source: derived here. -/
theorem mirrorAverage_one : mirrorAverage Q β 1 Z = mirrorWeight Q β Z 0 := by
  simp [mirrorAverage]

end CSLibExt.MachineLearning.GeneralizationBounds
