/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import CSLibExt.MachineLearning.Backpropagation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Logic.Function.Iterate

open Cslib.MachineLearning.Backpropagation

/-! Iterated tent map as a feedforward ReLU network.

Counting convention: widths alternate `1, 2, 1, 2, ...` (width `1` at
even indices, `2` at odd indices). One tent block is two layers: `R^1`
to `R^2` computing the two shifted ReLUs, then `R^2` to `R^1` forming
their outer ReLU combination. So `forward (2 * k)` traverses `2 * k`
layers with `3 * k` ReLU nodes, counting the readout ReLU of each
block. -/
@[expose] public section
namespace Cslib.MachineLearning.DepthSeparation

/-- **Rectified linear unit.** For real $x$, the rectified linear unit is
$\mathrm{relu}(x) = \max(x, 0)$. -/
noncomputable def relu (x : ℝ) : ℝ := max x 0

/-- The tent map: `2 * x` on `[0, 1 / 2]`, `2 - 2 * x` on `[1 / 2, 1]`, else `0`. -/
noncomputable def tent (x : ℝ) : ℝ :=
  2 * relu x - 4 * relu (x - 1 / 2) + 2 * relu (x - 1)

/-- The `k`-fold iterate of the tent map; `tentIter 0` is the identity. -/
noncomputable def tentIter (k : ℕ) : ℝ → ℝ := tent^[k]

theorem tent_eq_two_mul (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    tent x = 2 * x := by
  unfold tent relu
  grind

theorem tent_eq_two_sub (x : ℝ) (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    tent x = 2 - 2 * x := by
  unfold tent relu
  grind

theorem tent_eq_zero_of_nonpos (x : ℝ) (hx : x ≤ 0) : tent x = 0 := by
  unfold tent relu
  grind

theorem tent_eq_zero_of_ge_one (x : ℝ) (hx : 1 ≤ x) : tent x = 0 := by
  unfold tent relu
  grind

theorem tent_nonneg (x : ℝ) : 0 ≤ tent x := by
  unfold tent relu
  grind

theorem tent_le_one (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : tent x ≤ 1 := by
  unfold tent relu
  grind

/-- **The tent map as a composition of ReLUs.** For every real $x$, the tent map satisfies
$\mathrm{tent}(x) = \mathrm{relu}(2\,\mathrm{relu}(x) - 4\,\mathrm{relu}(x - 1/2))$, where
$\mathrm{relu}(t) = \max(t, 0)$ is the ReLU.

Source: M. Telgarsky, Deep learning theory lecture notes, version 2021-10-27 v0.0-e7150f2d (alpha),
https://mjt.cs.illinois.edu/dlt/index.pdf, Section 5.1, Remark 5.3, for the construction with two
inner units on $[0, 1]$. -/
theorem tent_eq_relu (x : ℝ) :
    tent x = relu (2 * relu x - 4 * relu (x - 1 / 2)) := by
  unfold tent relu
  grind

theorem tentIter_zero (x : ℝ) : tentIter 0 x = x :=
  Function.iterate_zero_apply tent x

theorem tentIter_succ (k : ℕ) (x : ℝ) :
    tentIter (k + 1) x = tentIter k (tent x) :=
  Function.iterate_succ_apply tent k x

private theorem tentIter_succ_left (k : ℕ) (x : ℝ) :
    tentIter (k + 1) x = tent (tentIter k x) :=
  Function.iterate_succ_apply' tent k x

theorem tentIter_mem (k : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ tentIter k x ∧ tentIter k x ≤ 1 := by
  induction k generalizing x with
  | zero => exact ⟨hx0, hx1⟩
  | succ k ih => exact ih (tent x) (tent_nonneg x) (tent_le_one x hx0 hx1)

theorem tent_one_sub (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    tent (1 - x) = tent x := by
  unfold tent relu
  grind

/-- **Iterated tent map via the fractional part.** For every natural $k$ and $0 \le x \le 1$, the
$(k+1)$-fold tent iterate at $x$ equals the tent map at the fractional part of $2^k x$.

Source: M. Telgarsky, Deep learning theory lecture notes, version 2021-10-27 v0.0-e7150f2d (alpha),
https://mjt.cs.illinois.edu/dlt/index.pdf, Section 5.1, Proposition 5.1, whose proof treats
$x \in [0, 1]$; after M. Telgarsky, "Benefits of depth in neural networks", COLT 2016,
arXiv:1602.04485, Lemma 3.11. -/
theorem tentIter_succ_eq_tent_fract (k : ℕ) (x : ℝ) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) :
    tentIter (k + 1) x = tent (Int.fract ((2 : ℝ) ^ k * x)) := by
  induction k generalizing x with
  | zero =>
    rw [tentIter_succ, tentIter_zero, pow_zero, one_mul]
    rcases hx1.lt_or_eq with hlt | rfl
    · rw [Int.fract_eq_self.mpr ⟨hx0, hlt⟩]
    · rw [tent_eq_zero_of_ge_one 1 le_rfl, Int.fract_one, tent_eq_zero_of_nonpos 0 le_rfl]
  | succ k ih =>
    rw [tentIter_succ, ih (tent x) (tent_nonneg x) (tent_le_one x hx0 hx1)]
    rcases le_total x (1 / 2) with hle | hle
    · rw [tent_eq_two_mul x hx0 hle, show (2 : ℝ) ^ k * (2 * x) = 2 ^ (k + 1) * x by ring]
    · rw [tent_eq_two_sub x hle hx1, show (2 : ℝ) ^ k * (2 - 2 * x) =
        -(2 ^ (k + 1) * x) + ((2 ^ (k + 1) : ℕ) : ℝ) by push_cast; ring, Int.fract_add_natCast]
      by_cases hf : Int.fract ((2 : ℝ) ^ (k + 1) * x) = 0
      · rw [hf, Int.fract_neg_eq_zero.mpr hf]
      · rw [Int.fract_neg hf]
        exact tent_one_sub _ (Int.fract_nonneg _) (Int.fract_lt_one _).le

/-- Layer widths: `1` at even indices, `2` at odd indices. -/
def tentWidths : ℕ → ℕ := fun n => if n % 2 = 0 then 1 else 2

theorem tentWidths_of_odd (k : ℕ) (hk : k % 2 ≠ 0) : tentWidths k = 2 :=
  ite_eq_right hk

theorem tentWidths_succ_of_even (k : ℕ) (hk : k % 2 = 0) :
    tentWidths (k + 1) = 2 :=
  ite_eq_right (by omega)

instance tentWidths_neZero (n : ℕ) : NeZero (tentWidths n) := by
  constructor
  change tentWidths n ≠ 0
  change (if n % 2 = 0 then (1 : ℕ) else 2) ≠ 0
  by_cases h : n % 2 = 0
  · rw [ite_eq_left h]; norm_num
  · rw [ite_eq_right h]; norm_num

/-- The vector in `EuclideanSpace ℝ (Fin 1)` with coordinate `x`. -/
def single (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 => x

/-- **ReLU network for iterated tent maps.** At even layer indices the network maps $x$ to
$(\mathrm{relu}(x), \mathrm{relu}(x - 1/2))$; at odd layer indices it maps $(y_0, y_1)$ to
$\mathrm{relu}(2y_0 - 4y_1)$. -/
noncomputable def tentNet : Net tentWidths where
  layer := fun k v =>
    dite (k % 2 = 0)
      (fun hk =>
        have hk2 : tentWidths (k + 1) = 2 := tentWidths_succ_of_even k hk
        WithLp.toLp 2 fun j : Fin (tentWidths (k + 1)) =>
          ![relu (v 0), relu (v 0 - 1 / 2)]
            (Fin.cast hk2 j))
      (fun hk =>
        have hk1 : tentWidths k = 2 := tentWidths_of_odd k hk
        have h0 : 0 < tentWidths k := by omega
        have h1 : 1 < tentWidths k := by omega
        WithLp.toLp 2 fun _ : Fin (tentWidths (k + 1)) =>
          relu (2 * v ⟨0, h0⟩ - 4 * v ⟨1, h1⟩))

/-- **The tent network computes the iterated tent map.** For every natural $k$ and real $x$, the
output of the first $2k$ layers of the tent network on input $x$ is the $k$-fold tent iterate at
$x$.

Source: M. Telgarsky, Deep learning theory lecture notes, version 2021-10-27 v0.0-e7150f2d (alpha),
https://mjt.cs.illinois.edu/dlt/index.pdf, Section 5.2, Theorem 5.1, for the computation part of its
construction, at $k = L^2 + 2$ with $L \ge 2$; after M. Telgarsky, "Benefits of depth in neural
networks", COLT 2016, arXiv:1602.04485, Lemma 3.11 and Corollary 3.9. -/
theorem tentNet_forward (k : ℕ) (x : ℝ) :
    (tentNet.forward (2 * k) (single x)) 0 = tentIter k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hblock (v : EuclideanSpace ℝ (Fin (tentWidths (2 * k)))) :
        (tentNet.layer (2 * k + 1) (tentNet.layer (2 * k) v)) 0 = tent (v 0) := by
      simp only [tentNet, dite_eq_left (show (2 * k) % 2 = 0 by omega),
        dite_eq_right (show ¬ (2 * k + 1) % 2 = 0 by omega)]
      exact (tent_eq_relu (v 0)).symm
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring]
    simp only [Net.forward]
    rw [hblock, ih, tentIter_succ_left]

end Cslib.MachineLearning.DepthSeparation
