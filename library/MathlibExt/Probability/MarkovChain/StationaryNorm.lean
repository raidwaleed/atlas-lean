/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.AbsoluteSpectralGap
public import MathlibExt.Probability.MarkovChain.WeightedSquares

/-!
# A transition matrix is nonexpansive in the stationary norm

For a stochastic matrix $P$ on a finite set $S$ and stationary weights $\pi$, $\pi P = \pi$, put
$Q(v) = \sum_i \pi_i v_i^2$. Then $Q(v) - Q(Pv)$ is exactly
$\sum_{i,j} \pi_i P_{ij} (v_j - (Pv)_i)^2$. For nonnegative weights this is nonnegative and
$\lVert v \rVert_D = \sqrt{Q(v)}$ is a seminorm, a norm when all weights are positive. Thus
$\lVert P^n v \rVert_D \le \lVert v \rVert_D$ for $n \ge 0$ without reversibility when $\pi \ge 0$.

* `MathlibExt.Probability.AbsoluteSpectralGap.weightedPairing_sub_weightedPairing_mulVec`: the
  identity for $Q(v)-Q(Pv)$, valid even for signed weights.
* `MathlibExt.Probability.AbsoluteSpectralGap.sqrt_weightedPairing_pow_mulVec_le`: the powers of
  $P$ do not increase the stationary seminorm for $\pi \ge 0$.
* `MathlibExt.Probability.AbsoluteSpectralGap.abs_weightedPairing_mulVec_le_of_stationary`:
  $|\sum_i \pi_i f_i (Pf)_i| \le \lVert f \rVert_D^2$ for $\pi \ge 0$.
* `MathlibExt.Probability.AbsoluteSpectralGap.sqrt_weightedPairing_add_le` and
  `MathlibExt.Probability.AbsoluteSpectralGap.sqrt_weightedPairing_smul`: for nonnegative weights,
  $\lVert \cdot \rVert_D$ satisfies the triangle inequality and
  $\lVert a v \rVert_D = |a| \lVert v \rVert_D$.

The quadratic form $Q(v)$ is the weighted pairing of $v$ with itself from
`MathlibExt.Probability.MarkovChain.AbsoluteSpectralGap`; for $\pi\ge0$ it is $\lVert v\rVert_D^2$.
The general identity, Jensen's inequality for nonnegative weights and the bound for nonnegative
stationary weights come from `MathlibExt.Probability.MarkovChain.WeightedSquares`. The reversible
cases of `MathlibExt.Probability.PoincareMixing` and `AbsoluteSpectralGap` follow from them; this
file states the results with the weighted pairing.
-/

@[expose] public section

open Matrix Finset

namespace MathlibExt.Probability.AbsoluteSpectralGap

variable {S : Type*} [Fintype S] [DecidableEq S] {π : S → ℝ} {P : Matrix S S ℝ}

/-- **For a finite set $S$, a stochastic matrix $P$ on $S$ (nonnegative entries, rows summing to
$1$) and a real vector $\pi$ with $\pi P = \pi$, put $Q(v)=\sum_i \pi_i v_i^2$. Every real vector
$v$ on $S$ satisfies $Q(v)-Q(Pv)=\sum_{i,j \in S} \pi_i P_{ij} (v_j-(Pv)_i)^2$, where
$(Pv)_i = \sum_j P_{ij} v_j$.** The identity holds for weights of any sign. For $\pi \ge 0$,
$Q(v)$ is the square of the stationary seminorm.

Source: derived here. -/
theorem weightedPairing_sub_weightedPairing_mulVec (hP : P ∈ rowStochastic ℝ S)
    (hπ : π ᵥ* P = π) (v : S → ℝ) :
    weightedPairing π v v - weightedPairing π (P *ᵥ v) (P *ᵥ v) =
      ∑ i, ∑ j, π i * P i j * (v j - (P *ᵥ v) i) ^ 2 := by
  have hstat : ∀ j, ∑ i, π i * P i j = π j := fun j ↦ by
    simpa [vecMul, dotProduct] using congrFun hπ j
  have h := WeightedSquares.sum_mul_sq_sub_sum_mul_mulVec_sq (sum_row_of_mem_rowStochastic hP) π v
  simp only [hstat] at h
  simpa only [weightedPairing_eq_sum, mul_assoc, ← sq] using h

/-- **For a finite set $S$, a stochastic matrix $P$ on $S$, a vector $\pi$ on $S$ with nonnegative
entries and $\pi P = \pi$, every integer $n \ge 0$ and every real vector $v$ on $S$,
$\lVert P^n v \rVert_D \le \lVert v \rVert_D$, where
$\lVert v \rVert_D = (\sum_i \pi_i v_i^2)^{1/2}$ and $P^0$ is the identity.** No reversibility
is assumed.

Source: derived here. -/
theorem sqrt_weightedPairing_pow_mulVec_le (hπ0 : ∀ i, 0 ≤ π i)
    (hP : P ∈ rowStochastic ℝ S) (hπ : π ᵥ* P = π) (n : ℕ) (v : S → ℝ) :
    √(weightedPairing π (P ^ n *ᵥ v) (P ^ n *ᵥ v)) ≤ √(weightedPairing π v v) := by
  refine Real.sqrt_le_sqrt ?_
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec]
    refine le_trans ?_ ih
    have h := weightedPairing_sub_weightedPairing_mulVec hP hπ (P ^ n *ᵥ v)
    have h0 : 0 ≤ ∑ i, ∑ j, π i * P i j * ((P ^ n *ᵥ v) j - (P *ᵥ (P ^ n *ᵥ v)) i) ^ 2 :=
      sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦
        mul_nonneg (mul_nonneg (hπ0 i) (nonneg_of_mem_rowStochastic hP)) (sq_nonneg _)
    linarith

omit [DecidableEq S] in
-- The Euclidean norm of the weighted coordinates is the weighted seminorm.
private theorem norm_weightedEmb (hπ0 : ∀ s, 0 ≤ π s) (v : S → ℝ) :
    ‖WeightedSquares.weightedEmb π v‖ = √(weightedPairing π v v) := by
  rw [← Real.sqrt_sq (norm_nonneg _), WeightedSquares.norm_weightedEmb_sq hπ0,
    weightedPairing_eq_sum]
  simp only [mul_assoc, ← sq]

omit [DecidableEq S] in
/-- **For a finite set $S$, a vector $\pi$ on $S$ with nonnegative entries and real vectors $v, w$
on $S$, $\lVert v + w \rVert_D \le \lVert v \rVert_D + \lVert w \rVert_D$, where
$\lVert v \rVert_D = (\sum_i \pi_i v_i^2)^{1/2}$.**

Source: derived here. -/
theorem sqrt_weightedPairing_add_le (hπ0 : ∀ s, 0 ≤ π s) (v w : S → ℝ) :
    √(weightedPairing π (v + w) (v + w)) ≤
      √(weightedPairing π v v) + √(weightedPairing π w w) := by
  rw [← norm_weightedEmb hπ0, ← norm_weightedEmb hπ0, ← norm_weightedEmb hπ0, map_add]
  exact norm_add_le _ _

omit [DecidableEq S] in
/-- **For a finite set $S$, a vector $\pi$ on $S$ with nonnegative entries, a real $a$ and a real
vector $v$ on $S$, $\lVert a v \rVert_D = |a| \lVert v \rVert_D$, where
$\lVert v \rVert_D = (\sum_i \pi_i v_i^2)^{1/2}$.**

Source: derived here. -/
theorem sqrt_weightedPairing_smul (hπ0 : ∀ s, 0 ≤ π s) (a : ℝ) (v : S → ℝ) :
    √(weightedPairing π (a • v) (a • v)) = |a| * √(weightedPairing π v v) := by
  rw [← norm_weightedEmb hπ0, ← norm_weightedEmb hπ0, map_smul, norm_smul, Real.norm_eq_abs]

/-- **For a finite set $S$, a stochastic matrix $P$ on $S$, a vector $\pi$ on $S$ with nonnegative
entries and $\pi P = \pi$, and a real vector $f$ on $S$,
$|\sum_i \pi_i f_i (Pf)_i| \le \sum_i \pi_i f_i^2$.** No reversibility is assumed.

Source: derived here. -/
theorem abs_weightedPairing_mulVec_le_of_stationary (hπ0 : ∀ s, 0 ≤ π s)
    (hP : P ∈ rowStochastic ℝ S) (hπ : π ᵥ* P = π) (f : S → ℝ) :
    |weightedPairing π f (P *ᵥ f)| ≤ weightedPairing π f f := by
  have hstat : ∀ j, ∑ i, π i * P i j = π j := fun j ↦ by
    simpa [vecMul, dotProduct] using congrFun hπ j
  simpa only [weightedPairing_eq_sum, mul_assoc, ← sq] using
    WeightedSquares.abs_sum_mul_mul_mulVec_le hP hπ0 hstat f

end MathlibExt.Probability.AbsoluteSpectralGap
