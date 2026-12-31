/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.KruskalUniqueness

/-!
# Kruskal's rank criterion for three-variable latent class models

A latent class model with $r$ classes and three observed variables has a class distribution
$\pi$ and, for each variable, a row-stochastic matrix of conditional laws. When the class
weights are positive and the row Kruskal ranks of the three matrices sum to at least $2r + 2$,
the observed joint law determines the parameters up to a common permutation of the classes.

## Main statement

* `MathlibExt.Probability.LatentClass.kruskal_criterion`: identifiability of a three-variable
  latent class model up to a permutation of the classes.

## References

* [E. S. Allman, C. Matias and J. A. Rhodes, *Identifiability of parameters in latent structure
  models with many observed variables*][allman2009identifiability] (§4, Theorem 1 and Corollary 2
  (arXiv pp. 11–12), and §8, proof of Corollary 2 (arXiv p. 21)) (not read; unverified)
-/

public section

open WantedExt.Biology.ComputationalBiology.KruskalIdentifiabilityWanted

namespace MathlibExt.Probability.LatentClass

variable {r : ℕ}

/-- Rescaling the rows by nonzero scalars keeps the exact row Kruskal rank. -/
private lemma isKruskalRank_smul {κ : ℕ} {M : Fin r → Fin κ → ℝ} {I : ℕ}
    (h : IsKruskalRank M I) {c : Fin r → ℝ} (hc : ∀ i, c i ≠ 0) :
    IsKruskalRank (fun i ↦ c i • M i) I := by
  obtain ⟨hI, hind, hdep⟩ := h
  let w : Fin r → ℝˣ := fun i ↦ Units.mk0 (c i) (hc i)
  have key (s : Finset (Fin r)) :
      LinearIndependent ℝ (fun i : s ↦ c i • M i) ↔ LinearIndependent ℝ (fun i : s ↦ M i) :=
    LinearIndependent.units_smul_iff (fun i : s ↦ M i) (fun i : s ↦ w i)
  refine ⟨hI, fun s hs ↦ (key s).2 (hind s hs), fun hlt ↦ ?_⟩
  obtain ⟨s, hs, hnot⟩ := hdep hlt
  exact ⟨s, hs, fun hli ↦ hnot ((key s).1 hli)⟩

/-- **Kruskal's rank criterion for three-variable latent class models.** Let
$r, \kappa_1, \kappa_2, \kappa_3$ be positive integers, and fix the number $r$ of latent
classes. A parameter tuple consists of a probability vector $\pi = (\pi_1, \ldots, \pi_r)$ and
three real matrices $M_j$ of size $r \times \kappa_j$, for $j = 1, 2, 3$, with nonnegative
entries and row sums one. Its observed joint law is

$$
P(x_1, x_2, x_3) = \sum_{i=1}^r \pi_i \prod_{j=1}^3 M_j(i, x_j).
$$

Suppose $\pi_i > 0$ for every $i$, and let $I_j$ be the row Kruskal rank of $M_j$: the largest
$t \le r$ such that every $t$ distinct rows of $M_j$ are linearly independent over $\mathbb{R}$.
If $I_1 + I_2 + I_3 \ge 2r + 2$, then $P$ determines the parameter tuple up to a common
permutation of the classes: if another parameter tuple $(\pi', M'_1, M'_2, M'_3)$ gives the same
$P$, then there is a permutation $\sigma$ of the classes with $\pi'_i = \pi_{\sigma(i)}$ and
$M'_j(i, u) = M_j(\sigma(i), u)$ for all $i$, $j$ and $u$.

In the statement below, classes and outcomes are indexed from $0$ (`Fin r` and `Fin κⱼ`), and
the row Kruskal rank of $M_j$ is the $I_j$ with `IsKruskalRank Mⱼ Iⱼ`: the exact rank (every
$I_j$ rows linearly independent and, if $I_j < r$, some $I_j + 1$ rows dependent), which is
the page's largest $t$ because linear independence passes to subsets. The positivity of $r$
and the $\kappa_j$, the nonnegativity of the weights and entries, and the unit sums of $\pi$
and $\pi'$ are hypotheses of the page that the proof does not use: Kruskal's theorem needs
only the rank condition, and the row sums of the matrices already fix its rescaling factors
and force $\pi' = \pi \circ \sigma$.

Source: as stated on the repository page
`graph/roadmap/Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/`
`likelihood-and-maximum-likelihood-estimators/hidden-markov-and-latent-structure-models/`
`kruskal-criterion-for-three-variable-latent-class-models.md`, which credits [E. S. Allman,
C. Matias and J. A. Rhodes, *Identifiability of parameters in latent structure models with many
observed variables*][allman2009identifiability], §4, Theorem 1 and Corollary 2 (arXiv
pp. 11–12), and §8, proof of Corollary 2 (arXiv p. 21) (not read; unverified). -/
@[nolint unusedArguments]
theorem kruskal_criterion {κ₁ κ₂ κ₃ : ℕ} (_hr : 0 < r) (_hκ₁ : 0 < κ₁) (_hκ₂ : 0 < κ₂)
    (_hκ₃ : 0 < κ₃) (π : Fin r → ℝ) (M₁ : Fin r → Fin κ₁ → ℝ) (M₂ : Fin r → Fin κ₂ → ℝ)
    (M₃ : Fin r → Fin κ₃ → ℝ) (_hπ_nonneg : ∀ i, 0 ≤ π i) (_hπ_sum : ∑ i, π i = 1)
    (_hM₁_nonneg : ∀ i u, 0 ≤ M₁ i u) (hM₁_sum : ∀ i, ∑ u, M₁ i u = 1)
    (_hM₂_nonneg : ∀ i u, 0 ≤ M₂ i u) (hM₂_sum : ∀ i, ∑ u, M₂ i u = 1)
    (_hM₃_nonneg : ∀ i u, 0 ≤ M₃ i u) (hM₃_sum : ∀ i, ∑ u, M₃ i u = 1)
    (hπ_pos : ∀ i, 0 < π i) {I₁ I₂ I₃ : ℕ} (h₁ : IsKruskalRank M₁ I₁)
    (h₂ : IsKruskalRank M₂ I₂) (h₃ : IsKruskalRank M₃ I₃) (hsum : 2 * r + 2 ≤ I₁ + I₂ + I₃)
    (π' : Fin r → ℝ) (M₁' : Fin r → Fin κ₁ → ℝ) (M₂' : Fin r → Fin κ₂ → ℝ)
    (M₃' : Fin r → Fin κ₃ → ℝ) (_hπ'_nonneg : ∀ i, 0 ≤ π' i) (_hπ'_sum : ∑ i, π' i = 1)
    (_hM₁'_nonneg : ∀ i u, 0 ≤ M₁' i u) (hM₁'_sum : ∀ i, ∑ u, M₁' i u = 1)
    (_hM₂'_nonneg : ∀ i u, 0 ≤ M₂' i u) (hM₂'_sum : ∀ i, ∑ u, M₂' i u = 1)
    (_hM₃'_nonneg : ∀ i u, 0 ≤ M₃' i u) (hM₃'_sum : ∀ i, ∑ u, M₃' i u = 1)
    (hP : ∀ x₁ x₂ x₃, ∑ i, π' i * M₁' i x₁ * M₂' i x₂ * M₃' i x₃ =
      ∑ i, π i * M₁ i x₁ * M₂ i x₂ * M₃ i x₃) :
    ∃ σ : Equiv.Perm (Fin r), ∀ i, π' i = π (σ i) ∧ (∀ u, M₁' i u = M₁ (σ i) u) ∧
      (∀ u, M₂' i u = M₂ (σ i) u) ∧ ∀ u, M₃' i u = M₃ (σ i) u := by
  -- Absorb the class weights into the first matrix; positive weights keep its Kruskal rank, and
  -- main's `kruskal_theorem` then gives a permutation and rescaling factors.
  have hA₁ : IsKruskalRank (fun i ↦ π i • M₁ i) I₁ :=
    isKruskalRank_smul h₁ fun i ↦ (hπ_pos i).ne'
  obtain ⟨σ, c₁, c₂, c₃, hc, hN⟩ := kruskal_theorem (fun i ↦ π i • M₁ i) M₂ M₃ hA₁ h₂ h₃ hsum
    (fun i ↦ π' i • M₁' i) M₂' M₃' fun u v w ↦ by
      simpa only [tensorEntry, Pi.smul_apply, smul_eq_mul] using hP u v w
  -- The unit row sums of the second and third matrices force their rescaling factors, hence
  -- all three, to be `1`.
  have hc₂ (i : Fin r) : c₂ i = 1 := by
    have h := hM₂'_sum i
    simp only [(hN i).2.1, ← Finset.mul_sum, hM₂_sum, mul_one] at h
    exact h
  have hc₃ (i : Fin r) : c₃ i = 1 := by
    have h := hM₃'_sum i
    simp only [(hN i).2.2, ← Finset.mul_sum, hM₃_sum, mul_one] at h
    exact h
  have hc₁ (i : Fin r) : c₁ i = 1 := by
    simpa only [hc₂ i, hc₃ i, mul_one] using hc i
  have hrow (i : Fin r) (u : Fin κ₁) : π' i * M₁' i u = π (σ i) * M₁ (σ i) u := by
    simpa only [Pi.smul_apply, smul_eq_mul, hc₁ i, one_mul] using (hN i).1 u
  have hπ' (i : Fin r) : π' i = π (σ i) := by
    have h := Finset.sum_congr rfl fun u (_ : u ∈ Finset.univ) ↦ hrow i u
    simpa only [← Finset.mul_sum, hM₁'_sum, hM₁_sum, mul_one] using h
  refine ⟨σ, fun i ↦ ⟨hπ' i, fun u ↦ ?_, fun v ↦ ?_, fun w ↦ ?_⟩⟩
  · have h := hrow i u
    rw [hπ' i] at h
    exact mul_left_cancel₀ (hπ_pos (σ i)).ne' h
  · rw [(hN i).2.1 v, hc₂ i, one_mul]
  · rw [(hN i).2.2 w, hc₃ i, one_mul]

end MathlibExt.Probability.LatentClass
