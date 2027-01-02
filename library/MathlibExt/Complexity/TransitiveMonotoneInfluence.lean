/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeSpectral
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

/-- **Influence bound from monotonicity and symmetry.** Suppose that a monotone Boolean
function with values in $[-1,1]$ is invariant under coordinate permutations acting transitively
on its inputs' positions. With $n$ input bits, each coordinate has influence at most
$1/\sqrt n$ under the uniform input law.

The cited proposition is the special case of a sign-valued ($\pm 1$-valued) function.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §2.2, Proposition 2.22, p. 48. -/
theorem transitive_monotone_influence {n : ℕ} (f : BoolCube n → ℝ)
    (sign : ∀ x, |f x| ≤ 1) (mono : Monotone f)
    (trans : ∀ i j : Fin n, ∃ e : Equiv.Perm (Fin n), e i = j ∧ ∀ x, f (x ∘ e) = f x)
    (i : Fin n) : boolInfluence f i ≤ 1 / Real.sqrt n := by
  classical
  let a := boolFourierCoeff n f
  have eq (j : Fin n) : a {j} = a {i} := by
    obtain ⟨e,hi,inv⟩ := trans i j
    let E : BoolCube n ≃ BoolCube n := Equiv.arrowCongr e.symm (Equiv.refl Bool)
    have b := Fintype.expect_equiv E (fun x => f x * cubeVal (x j))
      (fun x => f x * cubeVal (x i)) (fun x => by
        change _ = f (x ∘ e) * cubeVal (x (e i)); rw [hi,inv])
    simpa only [a,boolFourierCoeff_eq_expect,cubeChi_singleton] using b
  have norm : ∑ S, a S ^ 2 ≤ 1 := by
    rw [← expect_sq_eq_sum_boolFourierCoeff_sq]
    have sq x : f x ^ 2 ≤ 1 := by
      have h := abs_le.mp (sign x); nlinarith [h.1, h.2]
    calc 𝔼 x, f x ^ 2 ≤ 𝔼 _x : BoolCube n, (1 : ℝ) := Finset.expect_le_expect fun x _ => sq x
      _ = 1 := by simp
  have bound : (n : ℝ) * (a {i})^2 ≤ 1 := by
    refine le_trans ?_ norm
    calc _ = ∑ j : Fin n, (a {j})^2 := by simp [eq]
         _ = ∑ S ∈ univ.image (fun j : Fin n => ({j} : Finset (Fin n))), a S^2 := by
           rw [sum_image]; intro j _ k _ e; simpa using e
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
           (fun _ _ _ => sq_nonneg _)
  -- Monotone and `[-1,1]`-valued: `Inf_i[f] ≤ f̂({i})`.
  have infl : boolInfluence f i ≤ a {i} := by
    have hle : ∀ y : BoolCube n, y i = false → f y ≤ f (flipCoord y i) := by
      intro y hy
      refine mono fun j => ?_
      by_cases hj : j = i
      · subst hj
        simp [hy]
      · simp [flipCoord_apply_of_ne _ hj]
    have hpt : ∀ x : BoolCube n, ((f x - f (flipCoord x i)) / 2) ^ 2 ≤
        (f x - f (flipCoord x i)) / 2 * cubeVal (x i) := by
      intro x
      have b1 := abs_le.mp (sign x)
      have b2 := abs_le.mp (sign (flipCoord x i))
      cases hxi : x i
      · have h := hle x hxi
        rw [cubeVal_false]
        nlinarith [mul_nonneg (sub_nonneg.2 h)
          (show 0 ≤ 2 - (f (flipCoord x i) - f x) by linarith [b1.1, b2.2])]
      · have h := hle (flipCoord x i) (by simp [hxi])
        rw [flipCoord_flipCoord] at h
        rw [cubeVal_true]
        nlinarith [mul_nonneg (sub_nonneg.2 h)
          (show 0 ≤ 2 - (f x - f (flipCoord x i)) by linarith [b1.2, b2.1])]
    have hflip : 𝔼 x, f (flipCoord x i) * cubeVal (x i) = -𝔼 x, f x * cubeVal (x i) := by
      have h := expect_comp_flipCoord (fun x => f x * cubeVal (x i)) i
      simp only [flipCoord_apply_self, cubeVal_not] at h
      rw [← h, ← Finset.expect_neg_distrib]
      refine Finset.expect_congr rfl fun x _ => ?_
      ring
    have hsplit : ∀ x : BoolCube n, (f x - f (flipCoord x i)) / 2 * cubeVal (x i) =
        (1 / 2) * (f x * cubeVal (x i)) - (1 / 2) * (f (flipCoord x i) * cubeVal (x i)) :=
      fun x => by ring
    calc boolInfluence f i
        ≤ 𝔼 x, (f x - f (flipCoord x i)) / 2 * cubeVal (x i) := by
          rw [boolInfluence]; exact Finset.expect_le_expect fun x _ => hpt x
      _ = a {i} := by
          simp only [a, boolFourierCoeff_eq_expect, cubeChi_singleton]
          simp_rw [hsplit, Finset.expect_sub_distrib, ← Finset.mul_expect, hflip]
          ring
  have hn : 0 < n := by have := i.isLt; omega
  have pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have sq := Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity)
  refine infl.trans ?_
  rw [le_div_iff₀ pos]
  have le : (a {i} * Real.sqrt n)^2 ≤ 1 := by rw [mul_pow,sq,mul_comm]; exact bound
  nlinarith [sq_nonneg (a {i} * Real.sqrt n - 1)]

end BooleanCube
