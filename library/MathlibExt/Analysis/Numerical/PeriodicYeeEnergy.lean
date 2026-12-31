/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import MathlibExt.Analysis.Numerical.PeriodicLeapfrogStencil
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic staggered-grid energy stability of the leapfrog update

## i. Overview

On a periodic grid of `N` cells with spacing `h`, this module studies
the staggered leapfrog update from
`MathlibExt.Analysis.Numerical.PeriodicLeapfrogStencil`. For a pair
`(u, v)` of grid functions it defines the squared weighted grid norm
`weightedNormSq`, the squared pair norm `pairNormSq` and its square
root `pairNorm`, the scaled forward difference
`scaledForwardDifference` given by `A = c * dt * Dplus`, and the
quadratic energy
`Q(u, v) = normSq(u) + normSq(v) - inner(u, A * v)`, where `inner` is
the weighted inner product of the stencil module. It also defines
`leapfrogIterate`, the iterates of the update from an initial pair.

The one-step invariance proof expands the weighted norms of the two
components of the update and cancels the cross terms, using the
identity for the weighted inner product against the forward
difference obtained from the transposed difference matrix. The
coercivity proof bounds that cross term by weighted Cauchy-Schwarz
together with a bound on the weighted norm of the forward difference,
which gives the trap between `(1 - rho)` and `(1 + rho)` times the
squared pair norm under the Courant bound `c * dt / h <= rho`; the
lower bound is coercive when `rho < 1`.
The bound for every iterate follows by combining exact preservation
of the energy at each step with the trap at the initial and current
pairs. At Courant number at least one on an even grid, the alternating
grid mode makes the energy nonpositive on a nonzero pair, so no
positive coercivity constant exists there.

## ii. Key results

- `yeeEnergy_zero`: the energy of the zero pair is zero.
- `pairNormSq_nonneg`: the squared pair norm is nonnegative at a
  positive grid spacing.
- `leapfrogStep_yeeEnergy`: one leapfrog step preserves the energy
  exactly.
- `yeeEnergy_pairNormSq_bounds`: under the Courant bound
  `c * dt / h ≤ rho`, the energy is trapped between `(1 - rho)` and
  `(1 + rho)` times the squared pair norm (coercive when `rho < 1`).
- `staggeredLeapfrog_energyStable`: one-step energy preservation
  together with the two-sided trap.
- `leapfrogIterate_yeeEnergy`: every iterate has the same energy as
  the initial pair.
- `leapfrogIterate_pairNorm_le`: every iterate has pair norm at most
  `sqrt((1 + rho) / (1 - rho))` times the initial pair norm.
- `no_positive_coercivity_of_courant_ge_one`: at Courant number at
  least one on an even grid, no positive constant traps the energy
  below by the squared pair norm.

## iii. Table of contents

- A. Grid norms, scaled difference and energy
- B. Auxiliary identities
- C. Energy invariance and coercivity
- D. All iterates
- E. Courant boundary

## iv. References

- K. S. Yee, Numerical solution of initial boundary value problems
  involving Maxwell's equations in isotropic media, *IEEE
  Transactions on Antennas and Propagation* 14 (1966), no. 3,
  302-307.
- A. Taflove and S. C. Hagness, *Computational Electrodynamics: The
  Finite-Difference Time-Domain Method*, 3rd ed., Artech House, 2005,
  Chapter 3.
-/

@[expose] public section

open Matrix

namespace MathlibExt.Analysis.Numerical.PeriodicYeeEnergy

open MathlibExt.Analysis.Numerical.PeriodicLeapfrogStencil

/-! ## A. Grid norms, scaled difference and energy -/

/-- Weighted sum of squares `h * ∑ⱼ wⱼ²`, defined for every `h`; for `0 ≤ h` it is the square
of the weighted grid norm, and for `h < 0` it can be negative. -/
def weightedNormSq {N : ℕ} (h : ℝ) (w : Fin N → ℝ) : ℝ :=
  weightedInner h w w

/-- Squared pair norm: the sum of the two squared grid norms. -/
def pairNormSq {N : ℕ} (h : ℝ) (u v : Fin N → ℝ) : ℝ :=
  weightedNormSq h u + weightedNormSq h v

/-- Pair norm: the square root of the squared pair norm. For `h ≥ 0` this is `√h` times the
Euclidean norm of the concatenated vector `(u, v)`, not a product maximum norm. -/
noncomputable def pairNorm {N : ℕ} (h : ℝ) (u v : Fin N → ℝ) : ℝ :=
  Real.sqrt (pairNormSq h u v)

/-- The scaled forward difference `A = c * dt * Dplus`. -/
noncomputable def scaledForwardDifference {N : ℕ} (h c dt : ℝ)
    (v : Fin N → ℝ) : Fin N → ℝ :=
  (c * dt) • dPlus h v

/-- The quadratic energy
`Q(u, v) = normSq(u) + normSq(v) - inner(u, A * v)`. -/
noncomputable def yeeEnergy {N : ℕ} (h c dt : ℝ) (u v : Fin N → ℝ) : ℝ :=
  weightedNormSq h u + weightedNormSq h v -
    weightedInner h u (scaledForwardDifference h c dt v)

/-- Iterates of the leapfrog update from an initial pair:
the zeroth iterate is the initial pair and each successor applies
one update step. -/
noncomputable def leapfrogIterate {N : ℕ} (h c dt : ℝ) (u0 v0 : Fin N → ℝ) :
    ℕ → (Fin N → ℝ) × (Fin N → ℝ)
  | 0 => (u0, v0)
  | n + 1 =>
      leapfrogStep h c dt (leapfrogIterate h c dt u0 v0 n).1
        (leapfrogIterate h c dt u0 v0 n).2

/-! ## B. Auxiliary identities -/

private theorem periodicSucc_eq_finRotate {N : ℕ} (j : Fin N) :
    periodicSucc j = finRotate N j := by
  simp [Fin.ext_iff, periodicSucc, Fin.val_add, Nat.add_mod]

private theorem sum_periodicSucc {N : ℕ} (f : Fin N → ℝ) :
    ∑ j, f (periodicSucc j) = ∑ j, f j := by
  simpa only [periodicSucc_eq_finRotate] using Equiv.sum_comp (finRotate N) f

private theorem weightedInner_eq {N : ℕ} (h : ℝ) (u v : Fin N → ℝ) :
    weightedInner h u v = h * (u ⬝ᵥ v) := rfl

private theorem weightedNormSq_eq {N : ℕ} (h : ℝ) (w : Fin N → ℝ) :
    weightedNormSq h w = h * (w ⬝ᵥ w) := rfl

private theorem weightedInner_scaledForwardDifference {N : ℕ}
    (h c dt : ℝ) (u v : Fin N → ℝ) :
    weightedInner h u (scaledForwardDifference h c dt v) =
      weightedInner h ((c * dt) • dPlusAdjoint h u) v := by
  rw [weightedInner_eq, weightedInner_eq, scaledForwardDifference, ← dPlusMatrix_mulVec,
    dotProduct_smul, dotProduct_mulVec, smul_dotProduct, dPlusAdjoint, mulVec_transpose]

private theorem weightedNormSq_nonneg {N : ℕ} (h : ℝ) (hh : 0 < h)
    (w : Fin N → ℝ) :
    0 ≤ weightedNormSq h w :=
  mul_nonneg hh.le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

private theorem weightedInner_sq_le {N : ℕ} (h : ℝ)
    (u w : Fin N → ℝ) :
    (weightedInner h u w) ^ 2 ≤
      weightedNormSq h u * weightedNormSq h w := by
  have hcs := mul_le_mul_of_nonneg_left
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u w) (sq_nonneg h)
  unfold weightedNormSq weightedInner
  simp only [← sq]
  linarith

private theorem weightedNormSq_dPlus_le {N : ℕ} (h : ℝ) (hh : 0 < h)
    (v : Fin N → ℝ) :
    weightedNormSq h (dPlus h v) ≤
      (4 / h ^ 2) * weightedNormSq h v := by
  unfold weightedNormSq weightedInner dPlus
  calc _ ≤ h * ∑ j, 2 / h ^ 2 * (v (periodicSucc j) * v (periodicSucc j) + v j * v j) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hh.le
        exact sub_nonneg.1 ((sq_nonneg ((v (periodicSucc j) + v j) / h)).trans_eq (by ring))
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_periodicSucc fun j => v j * v j]
        ring

private theorem abs_weightedInner_scaled_le {N : ℕ} (h c dt : ℝ)
    (hh : 0 < h) (ha : 0 ≤ c * dt) (u v : Fin N → ℝ) :
    |weightedInner h u (scaledForwardDifference h c dt v)| ≤
      (c * dt / h) * pairNormSq h u v := by
  have hX := weightedNormSq_nonneg h hh u
  have hY := weightedNormSq_nonneg h hh v
  have hcross : |weightedInner h u (dPlus h v)| ≤ pairNormSq h u v / h := by
    unfold pairNormSq
    refine abs_le_of_sq_le_sq ((weightedInner_sq_le h u _).trans
      ((mul_le_mul_of_nonneg_left (weightedNormSq_dPlus_le h hh v) hX).trans ?_)) (by positivity)
    exact sub_nonneg.1
      ((sq_nonneg ((weightedNormSq h u - weightedNormSq h v) / h)).trans_eq (by ring))
  calc _ = c * dt * |weightedInner h u (dPlus h v)| := by
        rw [weightedInner_eq, weightedInner_eq, scaledForwardDifference, dotProduct_smul,
          smul_eq_mul, mul_left_comm, abs_mul, abs_of_nonneg ha]
    _ ≤ c * dt * (pairNormSq h u v / h) := by gcongr
    _ = _ := by ring

/-! ## C. Energy invariance and coercivity -/

/-- The energy of the zero pair is zero. Here, for `N` cells, real `h`, `c`, `dt` and
`u v : Fin N → ℝ`, the forward difference is `(D₊ v)_j = (v_{j+1} - v_j) / h`, with indices mod
`N` and `a / 0 = 0`, and the energy is
`Q(u, v) = h ∑ⱼ uⱼ² + h ∑ⱼ vⱼ² - h ∑ⱼ uⱼ (c * dt * D₊ v)ⱼ`. The claim is `Q(0, 0) = 0`. -/
theorem yeeEnergy_zero {N : ℕ} (h c dt : ℝ) :
    yeeEnergy (N := N) h c dt 0 0 = 0 := by
  unfold yeeEnergy
  simp [weightedNormSq_eq, weightedInner_eq]

/-- The squared pair norm is nonnegative at a positive weight. -/
theorem pairNormSq_nonneg {N : ℕ} (h : ℝ) (hh : 0 < h) (u v : Fin N → ℝ) :
    0 ≤ pairNormSq h u v := by
  exact add_nonneg (weightedNormSq_nonneg h hh u) (weightedNormSq_nonneg h hh v)

/-- **One-step energy invariance.** The leapfrog update preserves
the quadratic energy exactly. -/
theorem leapfrogStep_yeeEnergy {N : ℕ} (h c dt : ℝ) (u v : Fin N → ℝ) :
    yeeEnergy h c dt (leapfrogStep h c dt u v).1
        (leapfrogStep h c dt u v).2 =
      yeeEnergy h c dt u v := by
  have hadj := weightedInner_scaledForwardDifference h c dt u
  simp only [weightedInner_eq] at hadj
  have h2 : (leapfrogStep h c dt u v).2 = v - (c * dt) • dPlusAdjoint h u := by
    simp [leapfrogStep]
  have h1 : (leapfrogStep h c dt u v).1 =
      u + scaledForwardDifference h c dt (leapfrogStep h c dt u v).2 := by
    simp [leapfrogStep, scaledForwardDifference]
  unfold yeeEnergy
  simp only [h1, weightedNormSq_eq, weightedInner_eq, add_dotProduct, dotProduct_add, mul_add,
    dotProduct_comm (scaledForwardDifference h c dt _) u, hadj]
  simp only [h2, sub_dotProduct, dotProduct_sub, dotProduct_comm v (_ • dPlusAdjoint h u)]
  ring

/-- **Two-sided energy bound under a Courant bound.** With
`c * dt / h ≤ rho`, the energy is trapped between `(1 - rho)` and
`(1 + rho)` times the squared pair norm; the lower bound is coercive
when `rho < 1`. -/
theorem yeeEnergy_pairNormSq_bounds {N : ℕ} (h c dt rho : ℝ)
    (hh : 0 < h) (hc : 0 < c) (hdt : 0 < dt)
    (hr : c * dt / h ≤ rho) (u v : Fin N → ℝ) :
    (1 - rho) * pairNormSq h u v ≤ yeeEnergy h c dt u v ∧
      yeeEnergy h c dt u v ≤ (1 + rho) * pairNormSq h u v := by
  have habs := abs_le.1 (abs_weightedInner_scaled_le h c dt hh (mul_nonneg hc.le hdt.le) u v)
  have hle := mul_le_mul_of_nonneg_right hr (pairNormSq_nonneg h hh u v)
  unfold yeeEnergy pairNormSq at *
  constructor <;> linarith

/-- **Staggered-grid energy stability.** The leapfrog update
preserves the quadratic energy, and under the Courant bound
`c * dt / h ≤ rho` the energy is trapped between `(1 - rho)` and
`(1 + rho)` times the squared pair norm. -/
theorem staggeredLeapfrog_energyStable {N : ℕ}
    (h c dt rho : ℝ) (hh : 0 < h) (hc : 0 < c) (hdt : 0 < dt)
    (hr : c * dt / h ≤ rho) (u v : Fin N → ℝ) :
    yeeEnergy h c dt (leapfrogStep h c dt u v).1
          (leapfrogStep h c dt u v).2 =
        yeeEnergy h c dt u v ∧
      (1 - rho) * pairNormSq h u v ≤ yeeEnergy h c dt u v ∧
        yeeEnergy h c dt u v ≤ (1 + rho) * pairNormSq h u v := by
  exact ⟨leapfrogStep_yeeEnergy h c dt u v,
    yeeEnergy_pairNormSq_bounds h c dt rho hh hc hdt hr u v⟩

/-! ## D. All iterates -/

/-- Every iterate has the same energy as the initial pair. Here, for `N` cells, real `h`, `c`,
`dt` and `u v : Fin N → ℝ`, the forward difference is `(D₊ v)_j = (v_{j+1} - v_j) / h`, with
indices mod `N` and `a / 0 = 0`. One leapfrog step is `v' = v - c * dt * D₊ᵀ u`,
`u' = u + c * dt * D₊ v'`, and the energy is
`Q(u, v) = h ∑ⱼ uⱼ² + h ∑ⱼ vⱼ² - h ∑ⱼ uⱼ (c * dt * D₊ v)ⱼ`. If `(u_n, v_n)` is the `n`-th
iterate from `(u_0, v_0)`, then `Q(u_n, v_n) = Q(u_0, v_0)` for every `n`. -/
theorem leapfrogIterate_yeeEnergy {N : ℕ} (h c dt : ℝ)
    (u0 v0 : Fin N → ℝ) (n : ℕ) :
    yeeEnergy h c dt (leapfrogIterate h c dt u0 v0 n).1
        (leapfrogIterate h c dt u0 v0 n).2 =
      yeeEnergy h c dt u0 v0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (leapfrogStep_yeeEnergy h c dt _ _).trans ih

/-- **Uniform pair-norm bound.** Every iterate has pair norm at
most `sqrt((1 + rho) / (1 - rho))` times the initial pair norm. -/
theorem leapfrogIterate_pairNorm_le {N : ℕ}
    (h c dt rho : ℝ) (hh : 0 < h) (hc : 0 < c) (hdt : 0 < dt)
    (hr : c * dt / h ≤ rho) (hrho : rho < 1) (u0 v0 : Fin N → ℝ)
    (n : ℕ) :
    pairNorm h (leapfrogIterate h c dt u0 v0 n).1
        (leapfrogIterate h c dt u0 v0 n).2 ≤
      Real.sqrt ((1 + rho) / (1 - rho)) * pairNorm h u0 v0 := by
  have h1rho : 0 < 1 - rho := by linarith
  have hr0 : 0 ≤ c * dt / h := by positivity
  unfold pairNorm
  rw [← Real.sqrt_mul (div_nonneg (by linarith) h1rho.le), div_mul_eq_mul_div]
  refine Real.sqrt_le_sqrt ((le_div_iff₀' h1rho).2 ?_)
  have hbn := (yeeEnergy_pairNormSq_bounds h c dt rho hh hc hdt hr
    (leapfrogIterate h c dt u0 v0 n).1 (leapfrogIterate h c dt u0 v0 n).2).1
  rw [leapfrogIterate_yeeEnergy] at hbn
  exact hbn.trans (yeeEnergy_pairNormSq_bounds h c dt rho hh hc hdt hr u0 v0).2

/-! ## E. Courant boundary -/

/-- At Courant number at least one on an even grid, no positive
coercivity constant exists: for every positive `eps` some pair has
energy below `eps` times its squared pair norm. The strict margin
is therefore necessary for this argument, and at `r = 1` the lower
factor `1 - rho` degenerates to zero. -/
theorem no_positive_coercivity_of_courant_ge_one {N : ℕ} (hN : 2 ≤ N)
    (hNeven : Even N) (h c dt : ℝ) (hh : 0 < h) (hr : 1 ≤ c * dt / h) :
    ¬ ∃ eps : ℝ, 0 < eps ∧
      ∀ u v : Fin N → ℝ, eps * pairNormSq h u v ≤ yeeEnergy h c dt u v := by
  rintro ⟨eps, heps, hforall⟩
  -- the alternating grid mode
  let w : Fin N → ℝ := fun j => (-1 : ℝ) ^ j.val
  have hsucc_w (j : Fin N) : w (periodicSucc j) = -w j := by
    change (-1 : ℝ) ^ ((j.val + 1) % N) = -(-1) ^ j.val
    rw [neg_one_pow_eq_pow_mod_two, Nat.mod_mod_of_dvd _ hNeven.two_dvd,
      ← neg_one_pow_eq_pow_mod_two, pow_succ, mul_neg_one]
  have hw : w ⬝ᵥ w = N := by simp [dotProduct, w, ← mul_pow]
  have hscaled : scaledForwardDifference h c dt (-w) = (2 * (c * dt / h)) • w := by
    funext j
    unfold scaledForwardDifference dPlus
    simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, hsucc_w]
    ring
  have hspec := hforall w (-w)
  unfold pairNormSq yeeEnergy at hspec
  simp only [weightedNormSq_eq, weightedInner_eq, hscaled, dotProduct_smul, smul_eq_mul,
    neg_dotProduct_neg, hw] at hspec
  have hpos : 0 < h * (N : ℝ) := mul_pos hh (by exact_mod_cast (by omega : 0 < N))
  linarith [mul_pos heps hpos, mul_le_mul_of_nonneg_right hr hpos.le]

end MathlibExt.Analysis.Numerical.PeriodicYeeEnergy
