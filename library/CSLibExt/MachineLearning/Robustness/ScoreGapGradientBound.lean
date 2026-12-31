/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A fixed-ball gradient bound for a competing score

If a competing score overtakes the top score somewhere in a closed $\ell_p$-ball around $x$, the
top score's margin at $x$ is at most the distance to that point times the largest $\ell_q$-norm of
the gradient gap on the ball, for Hölder-conjugate exponents $p$ and $q$.

## Main statement

* `Cslib.MachineLearning.Robustness.score_gap_le_norm_mul_max_grad`

## References

* As stated on the repository page `fixed-ball-score-gap-gradient-bound.md` in the folder
  `distribution-shift-and-robustness/` of `graph/roadmap/ComputerScience/machine-learning/`,
  which credits [M. Hein and M. Andriushchenko, *Formal guarantees on the robustness of a
  classifier against adversarial manipulation*][hein2017formal] (Section 2.1, proof of
  Theorem 2.1, p. 3) (not read; unverified).
-/

public section

open scoped ENNReal

namespace Cslib.MachineLearning.Robustness

private theorem abs_sum_mul_le {d : ℕ} {p q : ℝ≥0∞} [hpq : p.HolderConjugate q] (hq : q ≠ ∞)
    (v a : Fin d → ℝ) :
    |∑ i, v i * a i| ≤ ‖WithLp.toLp p v‖ * ‖WithLp.toLp q a‖ := by
  have habs : |∑ i, v i * a i| ≤ ∑ i, |v i| * |a i| := by
    simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun i ↦ v i * a i) Finset.univ
  refine habs.trans ?_
  rcases eq_or_ne p ∞ with rfl | hp
  · have hq1 : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q).mp rfl
    subst hq1
    calc ∑ i, |v i| * |a i| ≤ ∑ i, ‖WithLp.toLp ∞ v‖ * |a i| := by
          gcongr with i
          simpa using PiLp.norm_apply_le (WithLp.toLp ∞ v) i
      _ = ‖WithLp.toLp ∞ v‖ * ‖WithLp.toLp 1 a‖ := by
          rw [← Finset.mul_sum]
          congr 1
          rw [PiLp.norm_eq_sum (p := 1) (by norm_num)]
          simp [Real.norm_eq_abs]
  · have hpR : 0 < p.toReal := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero p q) hp
    have hqR : 0 < q.toReal := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero q p) hq
    rw [PiLp.norm_eq_sum hpR, PiLp.norm_eq_sum hqR]
    simpa [Real.norm_eq_abs, abs_abs] using
      Real.inner_le_Lp_mul_Lq Finset.univ (fun i ↦ |v i|) (fun i ↦ |a i|)
        (ENNReal.HolderConjugate.toReal_of_ne_top hp hq)

private theorem fderiv_apply_eq_sum {d : ℕ} (g : (Fin d → ℝ) → ℝ) (u v : Fin d → ℝ) :
    fderiv ℝ g u v = ∑ i, v i * fderiv ℝ g u (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  congr 2
  ext j
  simp [Pi.single_apply, eq_comm]

/-- **A fixed-ball gradient bound for a competing score.** Let $d \ge 1$ and $K \ge 2$ be integers.
Let $1 < p \le \infty$ and let $q \in [1, \infty)$ satisfy $1/p + 1/q = 1$, with $1/\infty = 0$. For
$1 \le r < \infty$ and $v \in \mathbb{R}^d$, write $\|v\|_r = (\sum_{i=1}^d |v_i|^r)^{1/r}$, and
write $\|v\|_\infty = \max_{1 \le i \le d} |v_i|$. Let $f_1, \ldots, f_K : \mathbb{R}^d \to
\mathbb{R}$ be continuously differentiable scores, and fix $x \in \mathbb{R}^d$ and $R > 0$. Suppose
$c \in \{1, \ldots, K\}$ uniquely maximizes the scores at $x$. Set $B = \{u \in \mathbb{R}^d : \|u -
x\|_p \le R\}$. For any $j \in \{1, \ldots, K\} \setminus \{c\}$ and any $z \in B$ such that $f_j(z)
\ge f_c(z)$, one has

$$
f_c(x) - f_j(x) \le \|z - x\|_p \max_{u \in B} \|\nabla f_c(u) - \nabla f_j(u)\|_q.
$$

The maximum exists because the gradient difference is continuous and $B$ is nonempty and
compact.

Here $\mathbb R^d$ is the space of functions from $\{0, \dots, d - 1\}$ to $\mathbb R$, the
classes are the numbers $0, \dots, K - 1$, and the exponents $p$ and $q$ are extended nonnegative
reals with $1/p + 1/q = 1$ and $q$ finite. The norm $\|v\|_r$ is the norm of $v$ in the $\ell^r$
product of $d$ copies of $\mathbb R$, which is given by the formulas above, and $\nabla f(u)$ is
the vector of the values of the derivative of $f$ at $u$ on the coordinate vectors. The maximum
is stated by a point $u_0 \in B$ at which the gradient gap $\|\nabla f_c(u) - \nabla f_j(u)\|_q$
is largest on $B$, and the bound by the value of the gradient gap at any such point. This
encoding is introduced here. The hypotheses $d \ge 1$, $K \ge 2$, $1 < p$, $j \ne c$ and that $c$
uniquely maximizes the scores at $x$ are the page's. The proof does not use them: the bound holds
for any two scores and any $z \in B$ at which the second is at least the first.

Source: as stated on the repository page `fixed-ball-score-gap-gradient-bound.md` in the folder
`distribution-shift-and-robustness/` of `graph/roadmap/ComputerScience/machine-learning/`, which
credits [M. Hein and M. Andriushchenko, *Formal guarantees on the robustness of a classifier
against adversarial manipulation*][hein2017formal] (Section 2.1, proof of Theorem 2.1, p. 3)
(not read; unverified). -/
theorem score_gap_le_norm_mul_max_grad {d K : ℕ} (_hd : 1 ≤ d) (_hK : 2 ≤ K) {p q : ℝ≥0∞}
    [p.HolderConjugate q] (_hp : 1 < p) (hq : q ≠ ∞) (f : Fin K → (Fin d → ℝ) → ℝ)
    (hf : ∀ k, ContDiff ℝ 1 (f k)) (x : Fin d → ℝ) {R : ℝ} (hR : 0 < R) (c : Fin K)
    (_hc : ∀ k, k ≠ c → f k x < f c x) :
    let B : Set (Fin d → ℝ) := {u | ‖WithLp.toLp p (u - x)‖ ≤ R}
    let grad : ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → Fin d → ℝ :=
      fun g u i ↦ fderiv ℝ g u (Pi.single i 1)
    ∀ j, j ≠ c →
      (∃ u₀ ∈ B, IsMaxOn (fun u ↦ ‖WithLp.toLp q (grad (f c) u - grad (f j) u)‖) B u₀) ∧
      ∀ z ∈ B, f c z ≤ f j z → ∀ u₀ ∈ B,
        IsMaxOn (fun u ↦ ‖WithLp.toLp q (grad (f c) u - grad (f j) u)‖) B u₀ →
        f c x - f j x ≤
          ‖WithLp.toLp p (z - x)‖ * ‖WithLp.toLp q (grad (f c) u₀ - grad (f j) u₀)‖ := by
  intro B grad j _hj
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  set g : (Fin d → ℝ) → ℝ := fun u ↦ f c u - f j u with hgdef
  have hg : ContDiff ℝ 1 g := (hf c).sub (hf j)
  have hgd : ∀ u, fderiv ℝ g u = fderiv ℝ (f c) u - fderiv ℝ (f j) u := by
    intro u
    exact fderiv_sub ((hf c).differentiable one_ne_zero u) ((hf j).differentiable one_ne_zero u)
  have hgrad : ∀ u, grad (f c) u - grad (f j) u = grad g u := by
    intro u
    ext i
    simp [grad, hgd]
  set N : (Fin d → ℝ) → ℝ := fun u ↦ ‖WithLp.toLp q (grad (f c) u - grad (f j) u)‖ with hNdef
  have hNcont : Continuous N := by
    have h1 : Continuous fun u ↦ grad g u := by
      refine continuous_pi fun i ↦ ?_
      exact (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have h2 : Continuous fun u ↦ WithLp.toLp q (grad g u) := (PiLp.continuous_toLp q _).comp h1
    have hNeq : N = fun u ↦ ‖WithLp.toLp q (grad g u)‖ := by
      funext u
      simp only [hNdef, hgrad]
    rw [hNeq]
    exact h2.norm
  have hBeq : B = (fun w : PiLp p (fun _ : Fin d ↦ ℝ) ↦ WithLp.ofLp w + x) ''
      Metric.closedBall 0 R := by
    ext u
    constructor
    · intro hu
      have hu' : ‖WithLp.toLp p (u - x)‖ ≤ R := hu
      refine ⟨WithLp.toLp p (u - x), ?_, by simp⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hu'
    · rintro ⟨w, hw, rfl⟩
      simpa [B, Metric.mem_closedBall, dist_zero_right] using hw
  have hBc : IsCompact B := by
    rw [hBeq]
    exact (isCompact_closedBall 0 R).image ((PiLp.continuous_ofLp p _).add continuous_const)
  have hxB : x ∈ B := by simp [B, hR.le]
  refine ⟨hBc.exists_isMaxOn ⟨x, hxB⟩ hNcont.continuousOn, ?_⟩
  intro z hz hzc u₀ _hu₀ hmax
  -- the segment from `x` to `z` stays in `B`
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (z - x) ∈ B := by
    intro t ht
    change ‖WithLp.toLp p (x + t • (z - x) - x)‖ ≤ R
    rw [add_sub_cancel_left, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg ht.1]
    calc t * ‖WithLp.toLp p (z - x)‖ ≤ 1 * R := by
          gcongr
          · exact ht.2
          · exact hz
      _ = R := one_mul R
  set φ : ℝ → ℝ := fun t ↦ g (x + t • (z - x)) with hφdef
  set C : ℝ := ‖WithLp.toLp p (z - x)‖ * N u₀ with hCdef
  have hderiv : ∀ t, HasDerivAt φ (fderiv ℝ g (x + t • (z - x)) (z - x)) t := by
    intro t
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • (z - x)) (z - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (z - x)).const_add x
    exact ((hg.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t hline
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖fderiv ℝ g (x + t • (z - x)) (z - x)‖ ≤ C := by
    intro t ht
    have hmem := hseg t (Set.Ico_subset_Icc_self ht)
    rw [Real.norm_eq_abs, fderiv_apply_eq_sum]
    calc |∑ i, (z - x) i * fderiv ℝ g (x + t • (z - x)) (Pi.single i 1)|
        ≤ ‖WithLp.toLp p (z - x)‖ * ‖WithLp.toLp q (grad g (x + t • (z - x)))‖ :=
          abs_sum_mul_le hq _ _
      _ ≤ C := by
          rw [hCdef, ← hgrad]
          exact mul_le_mul_of_nonneg_left (hmax hmem) (norm_nonneg _)
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := φ) (f' := fun t ↦ fderiv ℝ g (x + t • (z - x)) (z - x))
    (fun t _ ↦ (hderiv t).hasDerivWithinAt) hbound
  have hφ0 : φ 0 = f c x - f j x := by simp [hφdef, hgdef]
  have hφ1 : φ 1 = f c z - f j z := by simp [hφdef, hgdef]
  rw [hφ0, hφ1, Real.norm_eq_abs] at hmv
  have := neg_abs_le (f c z - f j z - (f c x - f j x))
  linarith

end Cslib.MachineLearning.Robustness
