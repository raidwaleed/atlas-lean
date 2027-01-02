/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

/-- **Removing the bias term from a balanced threshold.** Suppose real scores on the Boolean
cube take equal absolute values at antipodal points and are strictly separated by an affine
form. Their uniform mean vanishes exactly when that same form, with its constant term deleted,
still strictly separates them. Signs (scores equal to `1` or `-1`) are a special case.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 5.2(a,c), p. 134, asks for balance with zero offset and for
existence of a zero-offset representation for balanced threshold functions; these are the
special case of sign-valued scores. The equivalence using the very same linear coefficients of
the supplied strict separator, and its extension to real scores with equal absolute values at
antipodal points, are proved here. -/
theorem unbiased_threshold_no_offset {n : ℕ} (f : BoolCube n → ℝ)
    (hf : ∀ x, |f (fun i => !(x i))| = |f x|) (w : Fin n → ℝ) (b : ℝ)
    (sep : ∀ x, 0 < f x * (b + ∑ i, w i * cubeVal (x i))) :
    (𝔼 x, f x) = 0 ↔ ∀ x, 0 < f x * ∑ i, w i * cubeVal (x i) := by
  classical
  let rev (x : BoolCube n) (i : Fin n) := !(x i)
  let L (x : BoolCube n) := ∑ i, w i * cubeVal (x i)
  have flip x : L (rev x) = -L x := by simp [L,rev,mul_neg]
  have mean : (𝔼 x, f (rev x)) = 𝔼 x, f x := by
    let e : BoolCube n ≃ BoolCube n := ⟨rev,rev,fun x => by funext i; simp [rev],
      fun x => by funext i; simp [rev]⟩
    exact Fintype.expect_equiv e _ _ fun _ => rfl
  have signs x : 0 < f x * (b + L x) ∧ 0 < f (rev x) * (b - L x) :=
    ⟨sep x,by
      have s : 0 < f (rev x) * (b + L (rev x)) := sep _
      simpa only [flip,sub_eq_add_neg] using s⟩
  constructor
  · intro zero
    have sumzero : (∑ x : BoolCube n, (f x + f (rev x))) = 0 := by
      have avg : (𝔼 x : BoolCube n, (f x + f (rev x))) = 0 := by
        rw [expect_add_distrib,mean,zero,add_zero]
      rw [Fintype.expect_eq_sum_div_card,div_eq_zero_iff] at avg
      exact avg.resolve_right (by simp [BoolCube])
    have side (x) : (0 ≤ b → 0 ≤ f x + f (rev x)) ∧ (b ≤ 0 → f x + f (rev x) ≤ 0) := by
      obtain ⟨u,v⟩ := signs x
      have hm : |f (rev x)| = |f x| := hf x
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos u with ⟨a1,a2⟩|⟨a1,a2⟩ <;>
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos v with ⟨c1,c2⟩|⟨c1,c2⟩ <;>
      rcases abs_cases (f x) with ⟨e1,_⟩|⟨e1,_⟩ <;>
      rcases abs_cases (f (rev x)) with ⟨e2,_⟩|⟨e2,_⟩ <;> rw [e1,e2] at hm <;>
        constructor <;> intro hb <;> linarith
    have opp (x) : f x + f (rev x) = 0 := by
      rcases le_total 0 b with h|h
      · exact (sum_eq_zero_iff_of_nonneg (fun y _ => (side y).1 h)).mp sumzero x (mem_univ x)
      · exact (sum_eq_zero_iff_of_nonpos (fun y _ => (side y).2 h)).mp sumzero x (mem_univ x)
    intro x; obtain ⟨u,v⟩ := signs x; have e := opp x
    change 0 < f x * L x
    have t : f (rev x) = -f x := by linarith
    rw [t] at v; nlinarith
  · intro h
    have odd x : f (rev x) = -f x := by
      have hx : 0 < f x * L x := h x
      have hy : 0 < f (rev x) * L (rev x) := h _; rw [flip] at hy
      have hm : |f (rev x)| = |f x| := hf x
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hx with ⟨a1,a2⟩|⟨a1,a2⟩ <;>
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hy with ⟨c1,c2⟩|⟨c1,c2⟩ <;>
      rcases abs_cases (f x) with ⟨e1,_⟩|⟨e1,_⟩ <;>
      rcases abs_cases (f (rev x)) with ⟨e2,_⟩|⟨e2,_⟩ <;> rw [e1,e2] at hm <;> linarith
    simp_rw [odd,expect_neg_distrib] at mean; linarith

end BooleanCube
