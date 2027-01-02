/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.NearlyOrthogonalVectors
import Mathlib.Tactic

/-!
# Strict packing by normalized signs

How many unit vectors of $\mathbb{R}^n$ with all coordinates equal to $\pm 1/\sqrt n$ can have
pairwise inner products less than $\gamma$ in absolute value? For $n \ge 4 \log k / \gamma^2$ there
are $k$ of them, so about $e^{n \gamma^2 / 4}$; for $\gamma \le 1$ no two of them are equal or
opposite.

* `ne_and_ne_neg_of_abs_inner_lt`: a unit vector $u$ and a vector $v$ with
  $|\langle u, v \rangle| < \gamma \le 1$ are neither equal nor opposite.
* `exists_normalized_sign_vectors_abs_inner_lt`: for $n, k \ge 1$, $\gamma > 0$ and
  $n \ge 4 \log k / \gamma^2$, there are unit vectors $v_1, \dots, v_k \in \mathbb{R}^n$ with
  $|\langle v_a, v_b \rangle| < \gamma$ for $a \ne b$ and coordinates $\pm 1/\sqrt n$; for
  $\gamma \le 1$, vectors at distinct indices are neither equal nor opposite. It is
  `exists_unit_vectors_abs_inner_lt` with this last clause.
* `exists_normalized_sign_vectors_abs_inner_lt_floor`: the same with
  $k = \lfloor e^{n \gamma^2 / 4} \rfloor$.

**Reading.** For $\gamma = 1/2$ and $n = 64$, there are $\lfloor e^4 \rfloor = 54$ such vectors in
$\mathbb{R}^{64}$ with pairwise inner products less than $1/2$ in absolute value. For $k = 1$ there
is no pair to compare; for $\gamma > 1$ the vectors may repeat (tests).

## References

* G. Weisz, P. Amortila and Cs. Szepesvári, *Exponential Lower Bounds for Planning in MDPs With
  Linearly-Realizable Optimal Action-Value Functions*, ALT 2021.
-/

@[expose] public section

open Real
open scoped InnerProductSpace

namespace Cslib.MachineLearning.Rademacher

variable {k n : ℕ}

/-- **A unit vector and a vector with a small inner product are neither equal nor opposite: for a
unit vector $u$ and a vector $v$ of a real inner product space and a real $\gamma \le 1$ with
$|\langle u, v \rangle| < \gamma$: $u \ne v$ and $u \ne -v$.**

Source: derived here. -/
theorem ne_and_ne_neg_of_abs_inner_lt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (hu : ‖u‖ = 1) {γ : ℝ} (hγ : γ ≤ 1) (h : |⟪u, v⟫_ℝ| < γ) : u ≠ v ∧ u ≠ -v := by
  refine ⟨fun he => ?_, fun he => ?_⟩
  · rw [← he, real_inner_self_eq_norm_sq, hu, one_pow, abs_one] at h
    linarith
  · have hv : v = -u := by rw [he, neg_neg]
    rw [hv, inner_neg_right, real_inner_self_eq_norm_sq, hu, one_pow, abs_neg, abs_one] at h
    linarith

/-- **Strict packing by normalized signs: for integers $n, k \ge 1$ and a real $\gamma > 0$ with
$n \ge 4 \log k / \gamma^2$, with the natural logarithm, there are vectors
$v_1, \dots, v_k \in \mathbb{R}^n$ with $\lVert v_a \rVert = 1$, with
$|\langle v_a, v_b \rangle| < \gamma$ for all $a \ne b$ and with every coordinate equal to
$1 / \sqrt n$ or $-1 / \sqrt n$, such that, when $\gamma \le 1$, $v_a \ne v_b$ and $v_a \ne -v_b$
for all $a \ne b$.** The first three properties are those of the packing of nearly orthogonal
normalized sign vectors, and the last one follows from them.

Source: derived here; in substance, G. Weisz, P. Amortila and Cs. Szepesvári, *Exponential Lower
Bounds for Planning in MDPs With Linearly-Realizable Optimal Action-Value Functions*, ALT 2021,
with a larger constant and a bound that is not strict. -/
theorem exists_normalized_sign_vectors_abs_inner_lt (hk : 1 ≤ k) (hn : 1 ≤ n) {γ : ℝ}
    (hγ : 0 < γ) (h : 4 / γ ^ 2 * Real.log k ≤ n) :
    ∃ v : Fin k → EuclideanSpace ℝ (Fin n), (∀ a, ‖v a‖ = 1) ∧
      (∀ a b, a ≠ b → |⟪v a, v b⟫_ℝ| < γ) ∧
      (∀ a m, v a m = 1 / √n ∨ v a m = -(1 / √n)) ∧
      (γ ≤ 1 → ∀ a b, a ≠ b → v a ≠ v b ∧ v a ≠ -v b) := by
  obtain ⟨v, hnorm, hinner, hcoord⟩ := exists_unit_vectors_abs_inner_lt hk hn hγ h
  exact ⟨v, hnorm, hinner, hcoord, fun hγ1 a b hab =>
    ne_and_ne_neg_of_abs_inner_lt (hnorm a) hγ1 (hinner a b hab)⟩

/-- **Exponentially many normalized sign vectors: for an integer $n \ge 1$, a real $\gamma > 0$ and
$k = \lfloor e^{n \gamma^2 / 4} \rfloor$, there are vectors $v_1, \dots, v_k \in \mathbb{R}^n$ with
$\lVert v_a \rVert = 1$, with $|\langle v_a, v_b \rangle| < \gamma$ for all $a \ne b$ and with
every coordinate equal to $1 / \sqrt n$ or $-1 / \sqrt n$, such that, when $\gamma \le 1$,
$v_a \ne v_b$ and $v_a \ne -v_b$ for all $a \ne b$.**

Source: derived here; in substance, G. Weisz, P. Amortila and Cs. Szepesvári, *Exponential Lower
Bounds for Planning in MDPs With Linearly-Realizable Optimal Action-Value Functions*, ALT 2021,
with a larger constant. -/
theorem exists_normalized_sign_vectors_abs_inner_lt_floor (hn : 1 ≤ n) {γ : ℝ} (hγ : 0 < γ) :
    ∃ v : Fin ⌊exp (n * γ ^ 2 / 4)⌋₊ → EuclideanSpace ℝ (Fin n), (∀ a, ‖v a‖ = 1) ∧
      (∀ a b, a ≠ b → |⟪v a, v b⟫_ℝ| < γ) ∧
      (∀ a m, v a m = 1 / √n ∨ v a m = -(1 / √n)) ∧
      (γ ≤ 1 → ∀ a b, a ≠ b → v a ≠ v b ∧ v a ≠ -v b) := by
  have hpos : 0 ≤ n * γ ^ 2 / 4 := by positivity
  have hk : 1 ≤ ⌊exp (n * γ ^ 2 / 4)⌋₊ := Nat.le_floor (by simpa using one_le_exp hpos)
  refine exists_normalized_sign_vectors_abs_inner_lt hk hn hγ ?_
  have hk0 : (0 : ℝ) < ⌊exp (n * γ ^ 2 / 4)⌋₊ := by exact_mod_cast hk
  have hlog : Real.log ⌊exp (n * γ ^ 2 / 4)⌋₊ ≤ n * γ ^ 2 / 4 := by
    rw [Real.log_le_iff_le_exp hk0]
    exact Nat.floor_le (exp_pos _).le
  have hγ2 : 0 < γ ^ 2 := by positivity
  calc 4 / γ ^ 2 * Real.log ⌊exp (n * γ ^ 2 / 4)⌋₊ ≤ 4 / γ ^ 2 * (n * γ ^ 2 / 4) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = n := by field_simp

end Cslib.MachineLearning.Rademacher
