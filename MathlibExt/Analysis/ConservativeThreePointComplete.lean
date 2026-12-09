/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Topology.Algebra.InfiniteSum.Ring

namespace MathlibExt.Analysis.FiniteVolume

/-- The updated value at cell `j` is `U j - ratio * (F (U j, U (j + 1)) - F (U (j - 1), U j))`.
The flux difference is outgoing minus incoming. Integer indices and finite periodic grids are
examples. -/
@[expose] public def threePointUpdate {ι : Type*} [AddGroupWithOne ι]
    (F : ℝ × ℝ → ℝ) (ratio : ℝ) (U : ι → ℝ) (j : ι) : ℝ :=
  U j - ratio * (F (U j, U (j + 1)) - F (U (j - 1), U j))

set_option linter.unusedVariables false in
/-- **Conservative three-point finite-volume scheme and discrete mass conservation.**
For the scalar law `u_t + f(u)_x = 0`, the continuous numerical flux `F` witnesses
conservation form through `threePointUpdate`, with mesh ratio `Δt / Δx`. The diagonal
condition `F (u, u) = f u` expresses consistency; adding `LocallyLipschitz F` gives
locally Lipschitz consistency.

For integer-indexed cell averages, local Lipschitz continuity, an `ℓ¹` current state
(expressed by unordered real summability), and `f 0 = 0` ensure summable interface fluxes,
exact telescoping, a summable updated state, and conservation of width-weighted mass.
On a finite periodic grid the interface fluxes telescope and mass is conserved without
these additional assumptions. `NeZero N` specifies a nonempty periodic grid.

Source: R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge University
Press, 2002, §4.1, pp. 64–67, and §12.9, pp. 237–239,
https://doi.org/10.1017/CBO9780511791253. -/
public theorem threePoint_mass_eq
    (f : ℝ → ℝ) (hf : Continuous f)
    (F : ℝ × ℝ → ℝ) (hF : Continuous F)
    (hconsistent : ∀ u : ℝ, F (u, u) = f u)
    (Δx Δt : ℝ) (hΔx : 0 < Δx) (hΔt : 0 < Δt) :
    (∀ (hlocal : LocallyLipschitz F) (hzero : f 0 = 0)
        (U : ℕ → ℤ → ℝ) (n : ℕ) (hU : Summable (U n))
        (hupdate : ∀ j : ℤ,
          U (n + 1) j = threePointUpdate F (Δt / Δx) (U n) j),
      Summable (fun j : ℤ => F (U n j, U n (j + 1))) ∧
      (∑' j : ℤ, (F (U n j, U n (j + 1)) - F (U n (j - 1), U n j))) = 0 ∧
      Summable (U (n + 1)) ∧
      (∑' j : ℤ, U (n + 1) j * Δx) = ∑' j : ℤ, U n j * Δx) ∧
    (∀ (N : ℕ) [NeZero N] (U : ℕ → ZMod N → ℝ) (n : ℕ)
        (hupdate : ∀ j : ZMod N,
          U (n + 1) j = threePointUpdate F (Δt / Δx) (U n) j),
      (∑ j : ZMod N, (F (U n j, U n (j + 1)) - F (U n (j - 1), U n j))) = 0 ∧
      (∑ j : ZMod N, U (n + 1) j * Δx) = ∑ j : ZMod N, U n j * Δx) := by
  have _ := hf
  have _ := hF
  have _ := hΔx
  have _ := hΔt
  constructor
  · intro hlocal hzero U n hU hupdate
    have hF0 : F (0, 0) = 0 := by rw [hconsistent 0, hzero]
    obtain ⟨K, t, ht_nhds, hLip⟩ := hlocal (0, 0)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp ht_nhds
    have hU_shift : Summable (fun j : ℤ => U n (j + 1)) :=
      (Equiv.addRight (1 : ℤ)).summable_iff.mpr hU
    have hU_small : ∀ᶠ j : ℤ in Filter.cofinite, ‖U n j‖ < r :=
      (Metric.tendsto_nhds.mp hU.tendsto_cofinite_zero r hr_pos).mono fun j hj => by
        simpa [dist_zero_right] using hj
    have hU1_small : ∀ᶠ j : ℤ in Filter.cofinite, ‖U n (j + 1)‖ < r :=
      (Metric.tendsto_nhds.mp hU_shift.tendsto_cofinite_zero r hr_pos).mono fun j hj => by
        simpa [dist_zero_right] using hj
    have hF_bd : ∀ᶠ j : ℤ in Filter.cofinite,
        ‖F (U n j, U n (j + 1))‖ ≤ (K : ℝ) * (‖U n j‖ + ‖U n (j + 1)‖) := by
      filter_upwards [hU_small, hU1_small] with j hj0 hj1
      have hmem : (U n j, U n (j + 1)) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r := by
        rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
        exact max_lt hj0 hj1
      have h0mem : ((0 : ℝ), (0 : ℝ)) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r :=
        Metric.mem_ball_self hr_pos
      have hdist := hLip.dist_le_mul _ (hr_sub hmem) _ (hr_sub h0mem)
      rw [hF0, dist_zero_right, Prod.dist_eq, dist_zero_right, dist_zero_right] at hdist
      calc ‖F (U n j, U n (j + 1))‖
          ≤ (K : ℝ) * max ‖U n j‖ ‖U n (j + 1)‖ := hdist
        _ ≤ (K : ℝ) * (‖U n j‖ + ‖U n (j + 1)‖) :=
            mul_le_mul_of_nonneg_left
              (max_le (le_add_of_nonneg_right (norm_nonneg _))
                (le_add_of_nonneg_left (norm_nonneg _)))
              K.coe_nonneg
    have hU_norm : Summable (fun j : ℤ => ‖U n j‖) := by
      simpa only [Real.norm_eq_abs] using hU.abs
    have hU_shift_norm : Summable (fun j : ℤ => ‖U n (j + 1)‖) := by
      simpa only [Real.norm_eq_abs] using hU_shift.abs
    have hdom_sum : Summable (fun j : ℤ => (K : ℝ) * (‖U n j‖ + ‖U n (j + 1)‖)) :=
      (hU_norm.add hU_shift_norm).mul_left (K : ℝ)
    have hF_sum : Summable (fun j : ℤ => F (U n j, U n (j + 1))) :=
      Summable.of_norm_bounded_eventually hdom_sum hF_bd
    have hF_prev_sum : Summable (fun j : ℤ => F (U n (j - 1), U n j)) := by
      have h := (Equiv.addRight (-1 : ℤ)).summable_iff.mpr hF_sum
      convert h using 1
      ext j
      simp [sub_eq_add_neg]
    have hF_eq : (∑' j : ℤ, F (U n (j - 1), U n j)) =
        ∑' j : ℤ, F (U n j, U n (j + 1)) := by
      have h := Equiv.tsum_eq (Equiv.addRight (-1 : ℤ))
        (fun j : ℤ => F (U n j, U n (j + 1)))
      simpa [sub_eq_add_neg, add_assoc] using h
    have htelescope :
        (∑' j : ℤ, (F (U n j, U n (j + 1)) - F (U n (j - 1), U n j))) = 0 := by
      rw [hF_sum.tsum_sub hF_prev_sum, hF_eq, sub_self]
    have hU_next_eq : U (n + 1) = fun j : ℤ =>
        U n j - (Δt / Δx) * (F (U n j, U n (j + 1)) - F (U n (j - 1), U n j)) := by
      ext j
      exact hupdate j
    have hdiff_sum :
        Summable (fun j : ℤ =>
          (Δt / Δx) * (F (U n j, U n (j + 1)) - F (U n (j - 1), U n j))) :=
      (hF_sum.sub hF_prev_sum).mul_left (Δt / Δx)
    have hU_next_sum : Summable (U (n + 1)) := by
      rw [hU_next_eq]
      exact hU.sub hdiff_sum
    have hmass : (∑' j : ℤ, U (n + 1) j * Δx) = ∑' j : ℤ, U n j * Δx := by
      rw [tsum_mul_right, tsum_mul_right]
      congr 1
      rw [hU_next_eq, hU.tsum_sub hdiff_sum, tsum_mul_left, htelescope, mul_zero, sub_zero]
    exact ⟨hF_sum, htelescope, hU_next_sum, hmass⟩
  · intro N _ U n hupdate
    have hF_eq : (∑ j : ZMod N, F (U n (j - 1), U n j)) =
        ∑ j : ZMod N, F (U n j, U n (j + 1)) := by
      have h := Equiv.sum_comp (Equiv.addRight (-1 : ZMod N))
        (fun j : ZMod N => F (U n j, U n (j + 1)))
      simpa [sub_eq_add_neg, add_assoc] using h
    have htelescope :
        (∑ j : ZMod N, (F (U n j, U n (j + 1)) - F (U n (j - 1), U n j))) = 0 := by
      rw [Finset.sum_sub_distrib, hF_eq, sub_self]
    have hmass : (∑ j : ZMod N, U (n + 1) j * Δx) = ∑ j : ZMod N, U n j * Δx := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 1
      simp_rw [hupdate, threePointUpdate]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, htelescope, mul_zero, sub_zero]
    exact ⟨htelescope, hmass⟩

end MathlibExt.Analysis.FiniteVolume
