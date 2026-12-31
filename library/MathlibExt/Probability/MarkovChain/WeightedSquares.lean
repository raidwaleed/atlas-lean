/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Weighted sums of squares under a stochastic matrix

Let $P$ be a real square matrix on a finite set $S$ whose rows sum to $1$, and $w$ real weights
on $S$. Moving a vector $v$ by $P$ changes the weighted sum of squares by an explicit sum of
squared deviations:
$$\sum_t (wP)_t v_t^2 - \sum_s w_s (Pv)_s^2 = \sum_{s,t} w_s P_{st} (v_t - (Pv)_s)^2.$$
For nonnegative weights and a stochastic matrix the right side is nonnegative, which is Jensen's
inequality for the rows of $P$; for stationary weights, $wP = w$, it says that $P$ does not
increase the weighted seminorm, and gives $|\sum_s w_s f_s (Pf)_s| \le \sum_s w_s f_s^2$.

* `MathlibExt.Probability.WeightedSquares.sum_mul_sq_sub_sum_mul_mulVec_sq`: the identity.
* `MathlibExt.Probability.WeightedSquares.sum_mul_mulVec_sq_le_of_nonneg`: Jensen's inequality,
  for a rectangular matrix with nonnegative entries and unit row sums, and
  `MathlibExt.Probability.WeightedSquares.sum_mul_mulVec_sq_le` for a stochastic matrix.
* `MathlibExt.Probability.WeightedSquares.abs_sum_mul_mul_mulVec_le`: the bound for stationary
  weights.
* `MathlibExt.Probability.WeightedSquares.weightedEmb`: the linear map
  $v \mapsto (\sqrt{w_s}\,v_s)_s$ into Euclidean space, which carries weighted sums of products
  to inner products, with
  `MathlibExt.Probability.WeightedSquares.inner_weightedEmb`,
  `MathlibExt.Probability.WeightedSquares.norm_weightedEmb_sq` and
  `MathlibExt.Probability.WeightedSquares.eq_zero_of_norm_weightedEmb`.

No reversibility is assumed. The identity and Jensen's inequality hold for a rectangular matrix
$D$ on $S \times X$ with rows summing to $1$, weights on $S$ and a vector on $X$.
-/

@[expose] public section

open Matrix Finset

namespace MathlibExt.Probability.WeightedSquares

variable {S : Type*} [Fintype S]

/-- **Weighted coordinates. For a finite set $S$ and real weights $d$ on $S$, the linear map from
$\mathbb R^S$ to the Euclidean space on $S$ that sends $x$ to $(\sqrt{d_s}\,x_s)_s$.**

Source: derived here. -/
noncomputable def weightedEmb (d : S → ℝ) : (S → ℝ) →ₗ[ℝ] EuclideanSpace ℝ S where
  toFun x := WithLp.toLp 2 fun s => √(d s) * x s
  map_add' x y := by ext s; simp [mul_add]
  map_smul' c x := by ext s; simp; ring

/-- **For a finite set $S$, nonnegative weights $d$ on $S$ and real vectors $x, y$ on $S$, the
inner product of $(\sqrt{d_s}\,x_s)_s$ and $(\sqrt{d_s}\,y_s)_s$ is $\sum_s d_s x_s y_s$.**

Source: derived here. -/
theorem inner_weightedEmb {d : S → ℝ} (hd : ∀ s, 0 ≤ d s) (x y : S → ℝ) :
    inner ℝ (weightedEmb d x) (weightedEmb d y) = ∑ s, d s * x s * y s := by
  simp only [weightedEmb, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply]
  refine sum_congr rfl fun s _ => ?_
  simp only [RCLike.inner_apply, conj_trivial]
  have := Real.mul_self_sqrt (hd s)
  linear_combination (x s * y s) * this

/-- **For a finite set $S$, nonnegative weights $d$ on $S$ and a real vector $x$ on $S$, the
squared Euclidean norm of $(\sqrt{d_s}\,x_s)_s$ is $\sum_s d_s x_s^2$.**

Source: derived here. -/
theorem norm_weightedEmb_sq {d : S → ℝ} (hd : ∀ s, 0 ≤ d s) (x : S → ℝ) :
    ‖weightedEmb d x‖ ^ 2 = ∑ s, d s * x s ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_weightedEmb hd]
  simp [sq, mul_assoc]

/-- **For a finite set $S$, positive weights $d$ on $S$ and a real vector $x$ on $S$, if
$(\sqrt{d_s}\,x_s)_s$ has norm $0$, then $x = 0$.**

Source: derived here. -/
theorem eq_zero_of_norm_weightedEmb {d : S → ℝ} (hd : ∀ s, 0 < d s) {x : S → ℝ}
    (h : ‖weightedEmb d x‖ = 0) : x = 0 := by
  have h2 : ∑ s, d s * x s ^ 2 = 0 := by
    rw [← norm_weightedEmb_sq (fun s => (hd s).le), h]
    simp
  funext s
  have h3 := (sum_eq_zero_iff_of_nonneg fun s _ => mul_nonneg (hd s).le (sq_nonneg (x s))).1 h2 s
    (mem_univ s)
  have h4 := (mul_eq_zero.1 h3).resolve_left (hd s).ne'
  simpa using h4

/-- **Weighted squares under a matrix with unit row sums. For finite sets $S$ and $X$, a real
$S \times X$ matrix $P$ whose rows sum to $1$, real weights $w$ on $S$ of any sign and a real
vector $v$ on $X$, with $(Pv)_s = \sum_t P_{st} v_t$,
$$\sum_t \Bigl(\sum_s w_s P_{st}\Bigr) v_t^2 - \sum_s w_s (Pv)_s^2
= \sum_{s,t} w_s P_{st} (v_t - (Pv)_s)^2.$$**

Source: derived here. -/
theorem sum_mul_sq_sub_sum_mul_mulVec_sq {X : Type*} [Fintype X] {P : Matrix S X ℝ}
    (hP : ∀ s, ∑ t, P s t = 1) (w : S → ℝ) (v : X → ℝ) :
    ∑ t, (∑ s, w s * P s t) * v t ^ 2 - ∑ s, w s * (P *ᵥ v) s ^ 2 =
      ∑ s, ∑ t, w s * P s t * (v t - (P *ᵥ v) s) ^ 2 := by
  have h1 : ∑ t, (∑ s, w s * P s t) * v t ^ 2 = ∑ s, ∑ t, w s * P s t * v t ^ 2 := by
    simp only [sum_mul]
    exact sum_comm
  have h2 : ∀ s, ∑ t, w s * P s t * (v t - (P *ᵥ v) s) ^ 2 =
      ∑ t, w s * P s t * v t ^ 2 - w s * (P *ᵥ v) s ^ 2 := fun s ↦ by
    have hm : (P *ᵥ v) s = ∑ t, P s t * v t := rfl
    have e : ∀ t, w s * P s t * (v t - (P *ᵥ v) s) ^ 2 = w s * P s t * v t ^ 2 -
        2 * (w s * (P *ᵥ v) s) * (P s t * v t) + w s * (P *ᵥ v) s ^ 2 * P s t := fun t ↦ by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← hm, hP s]
    ring
  rw [h1, sum_congr rfl fun s _ ↦ h2 s, sum_sub_distrib]

/-- **Jensen's inequality for the rows of a matrix. For finite sets $S$ and $X$, a real
$S \times X$ matrix $P$ with nonnegative entries whose rows sum to $1$, nonnegative weights $w$ on
$S$ and a real vector $x$ on $X$, $\sum_s w_s (Px)_s^2 \le \sum_t (\sum_s w_s P_{st}) x_t^2$.**

Source: derived here. -/
theorem sum_mul_mulVec_sq_le_of_nonneg {X : Type*} [Fintype X] {P : Matrix S X ℝ}
    (hP0 : ∀ s t, 0 ≤ P s t) (hP1 : ∀ s, ∑ t, P s t = 1) {w : S → ℝ} (hw : ∀ s, 0 ≤ w s)
    (x : X → ℝ) : ∑ s, w s * (P *ᵥ x) s ^ 2 ≤ ∑ t, (∑ s, w s * P s t) * x t ^ 2 := by
  have h := sum_mul_sq_sub_sum_mul_mulVec_sq hP1 w x
  have h0 : 0 ≤ ∑ s, ∑ t, w s * P s t * (x t - (P *ᵥ x) s) ^ 2 :=
    sum_nonneg fun s _ ↦ sum_nonneg fun t _ ↦
      mul_nonneg (mul_nonneg (hw s) (hP0 s t)) (sq_nonneg _)
  linarith

/-- **Jensen's inequality for the rows of a stochastic matrix. For a finite set $S$, a stochastic
matrix $P$ on $S$, nonnegative weights $w$ on $S$ and a real vector $x$ on $S$,
$\sum_s w_s (Px)_s^2 \le \sum_t (\sum_s w_s P_{st}) x_t^2$.**

Source: derived here. -/
theorem sum_mul_mulVec_sq_le [DecidableEq S] {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (x : S → ℝ) :
    ∑ s, w s * (P *ᵥ x) s ^ 2 ≤ ∑ t, (∑ s, w s * P s t) * x t ^ 2 :=
  sum_mul_mulVec_sq_le_of_nonneg (fun _ _ ↦ nonneg_of_mem_rowStochastic hP)
    (sum_row_of_mem_rowStochastic hP) hw x

/-- **For a finite set $S$, a stochastic matrix $P$ on $S$, nonnegative weights $w$ on $S$ with
$\sum_s w_s P_{st} = w_t$ for every $t$, and a real vector $f$ on $S$,
$|\sum_s w_s f_s (Pf)_s| \le \sum_s w_s f_s^2$.** No reversibility is assumed.

Source: derived here. -/
theorem abs_sum_mul_mul_mulVec_le [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P ∈ rowStochastic ℝ S) {w : S → ℝ} (hw : ∀ s, 0 ≤ w s)
    (hwP : ∀ t, ∑ s, w s * P s t = w t) (f : S → ℝ) :
    |∑ s, w s * f s * (P *ᵥ f) s| ≤ ∑ s, w s * f s ^ 2 := by
  have hJ := sum_mul_mulVec_sq_le hP hw f
  simp only [hwP] at hJ
  have hnorm : ‖weightedEmb w (P *ᵥ f)‖ ≤ ‖weightedEmb w f‖ := by
    have h2 : ‖weightedEmb w (P *ᵥ f)‖ ^ 2 ≤ ‖weightedEmb w f‖ ^ 2 := by
      rw [norm_weightedEmb_sq hw, norm_weightedEmb_sq hw]
      exact hJ
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h2
  rw [← inner_weightedEmb hw, ← norm_weightedEmb_sq hw, sq]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))

end MathlibExt.Probability.WeightedSquares
