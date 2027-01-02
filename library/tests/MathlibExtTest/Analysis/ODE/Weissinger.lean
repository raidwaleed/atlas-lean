/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.Weissinger
import MathlibExt.Analysis.Calculus.IterateLipschitzNullFixedPoint

/-! # Fixed points for maps that become constant after two steps -/

namespace MathlibExtTest.Analysis.ODE.Weissinger

open Filter MathlibExt.Analysis.ODE

-- The first Lipschitz bound can exceed one, and the zeroth coefficient can be negative.
-- The error bound must vanish from the second step onward.
example {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [Norm X]
    (core : NormedSpace.Core 𝕜 X) :
    letI := NormedAddCommGroup.ofCore core
    ∀ [CompleteSpace X] (C : Set X), IsClosed C → C.Nonempty →
    ∀ K : C → C, (∀ x y, ‖(K x).val - (K y).val‖ ≤ 2 * ‖x.val - y.val‖) →
      (∀ x y, K (K x) = K (K y)) →
      ∃ p, K p = p ∧ (∀ z, K z = z → z = p) ∧ ∀ x, K (K x) = p := by
  let := NormedAddCommGroup.ofCore core
  intro _ C hc hne K hfirst hsecond
  let q : ℕ → ℝ := fun n => if n = 0 then -1 else if n = 1 then 2 else 0
  have hzero (n : ℕ) (hn : 2 ≤ n) : q n = 0 := by
    simp [q, show n ≠ 0 by omega, show n ≠ 1 by omega]
  have hs : Summable q := summable_zero.congr_atTop <|
    (eventually_ge_atTop 2).mono fun n hn => (hzero n hn).symm
  have hq (n : ℕ) (hn : 0 < n) : 0 ≤ q n := by
    by_cases h : n = 1
    · simp [h, q]
    · rw [hzero n (by omega)]
  have hLip (n : ℕ) (hn : 0 < n) (x y : C) :
      ‖(K^[n] x : C).val - (K^[n] y : C).val‖ ≤ q n * ‖x.val - y.val‖ := by
    by_cases h : n = 1
    · subst n
      simpa [q] using hfirst x y
    have h2 : 2 ≤ n := by omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h2
    rw [hzero _ h2, Function.iterate_add_apply, Function.iterate_add_apply]
    simp [Function.iterate_succ_apply, hsecond (K^[j] x) (K^[j] y)]
  obtain ⟨p, hp, hu, htail⟩ := weissinger core C hc hne K q hq hs hLip
  refine ⟨p, hp, hu, fun x => Subtype.ext ?_⟩
  have h := htail x 2 (by decide)
  have hz (j : ℕ) : q (2 + j) = 0 := hzero _ (by omega)
  simpa [hz, Function.iterate_succ_apply, sub_eq_zero] using h

/-! ## A noncontracting first iterate and an exact error bound -/

open Function Set Filter Topology
open scoped NNReal

private def C : Set ℝ := {0, 1, 2}
private def z : C := ⟨0, by simp [C]⟩
private def one : C := ⟨1, by simp [C]⟩
private def two : C := ⟨2, by simp [C]⟩
private noncomputable def K (x : C) : C := if (x : ℝ) = 2 then one else z
private def θ (n : ℕ) : ℝ≥0 := if n = 1 then 1 else 0

private lemma fixed : K z = z := by simp [K, z]

private lemma two_steps {n : ℕ} (hn : 2 ≤ n) (x : C) : K^[n] x = z := by
  have h₂ : K^[2] x = z := by
    change K (K x) = z
    by_cases hx : (x : ℝ) = 2 <;> simp [K, hx, one, z]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  rw [hm, Nat.add_comm 2, iterate_add_apply, h₂]
  exact (show IsFixedPt K z from fixed).iterate m

private lemma step_le (x y : C) : ‖(K x : ℝ) - (K y : ℝ)‖ ≤ ‖(x : ℝ) - (y : ℝ)‖ := by
  have hx : (x : ℝ) = 0 ∨ (x : ℝ) = 1 ∨ (x : ℝ) = 2 := x.2
  have hy : (y : ℝ) = 0 ∨ (y : ℝ) = 1 ∨ (y : ℝ) = 2 := y.2
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> norm_num [K, hx, hy, one, z]

private lemma all_steps (n : ℕ) (hn : 1 ≤ n) (x y : C) :
    ‖(K^[n] x : ℝ) - (K^[n] y : ℝ)‖ ≤ θ n * ‖(x : ℝ) - (y : ℝ)‖ := by
  rcases eq_or_lt_of_le hn with h | h
  · subst n
    simpa [θ] using step_le x y
  · rw [two_steps h x, two_steps h y]
    simp [θ, Nat.ne_of_gt h]

-- `weissinger` takes its distance from the axioms of a norm, not from the metric that `ℝ` already
-- has. The next two lemmas show that on `ℝ` the two distances agree.
private lemma real_core : NormedSpace.Core ℝ ℝ :=
  ⟨⟨norm_nonneg, norm_smul, norm_add_le⟩, fun _ ↦ norm_eq_zero⟩

private lemma real_core_dist : (NormedAddCommGroup.ofCore real_core).toPseudoMetricSpace =
    Real.pseudoMetricSpace :=
  PseudoMetricSpace.ext (Dist.ext (funext₂ fun x y ↦ (NormedAddCommGroup.dist_eq x y).symm))

-- Starting at 2, the error at n = 1 equals the tail estimate, not the tail starting at n + 1.
-- At n = 2, a zero tail forces exact arrival. The set is closed but not convex.
example : ∃ p : C, K p = p ∧ (∀ q, K q = q → q = p) ∧
    ‖(K two : ℝ) - (p : ℝ)‖ = (∑' j : ℕ, (θ (1 + j) : ℝ)) * ‖(K two : ℝ) - (two : ℝ)‖ ∧
    K^[2] two = p := by
  have hclosed : IsClosed C := (show C.Finite by simp [C]).isClosed
  have hcomplete : @CompleteSpace ℝ
      (NormedAddCommGroup.ofCore real_core).toPseudoMetricSpace.toUniformSpace := by
    rw [real_core_dist]
    infer_instance
  have hclosed' : @IsClosed ℝ
      (NormedAddCommGroup.ofCore real_core).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      C := by
    rw [real_core_dist]
    exact hclosed
  have hs : Summable (fun i : ℕ ↦ (θ i : ℝ)) := by
    apply summable_of_ne_finset_zero (s := {1})
    intro i hi
    simp only [Finset.mem_singleton] at hi
    simp [θ, hi]
  obtain ⟨p, hp, hu, he⟩ := @weissinger ℝ ℝ _ _ _ _ real_core hcomplete C hclosed'
    ⟨z, z.2⟩ K (fun n ↦ θ n) (fun n _ ↦ (θ n).coe_nonneg) hs all_steps
  have h₁ := he two 1 (by decide)
  have h₂ := he two 2 (by decide)
  have tail₁ : (∑' j : ℕ, (θ (1 + j) : ℝ)) = 1 := by
    rw [tsum_eq_single 0 (fun j hj ↦ by simp [θ, hj])]
    norm_num [θ]
  have tail₂ : (∑' j : ℕ, (θ (2 + j) : ℝ)) = 0 := by simp [θ, show ∀ j : ℕ, 2 + j ≠ 1 by omega]
  refine ⟨p, hp, hu, le_antisymm (by simpa using h₁) ?_, ?_⟩
  · rw [tail₁, ← hu z fixed]
    norm_num [K, two, one, z]
  · rw [tail₂, zero_mul, norm_le_zero_iff, sub_eq_zero] at h₂
    exact Subtype.ext h₂

-- Source: Existence and uniqueness are posed as an exercise in Jiří Lebl, Basic Analysis I,
-- v6.3, §7.6, Exercise 7.6.11, p. 300, https://www.jirka.org/ra/. No vector space is assumed.
open MathlibExt.Analysis.Calculus.IterateLipschitzNullFixedPointWanted in
example {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] (f : X → X) (k : ℕ → ℝ)
    (hk : ∀ n ≥ 1, 0 < k n) (hs : Summable fun j : ℕ ↦ k (j + 1))
    (hf : ∀ n ≥ 1, ∀ x y, dist (f^[n] x) (f^[n] y) ≤ k n * dist x y) : ∃! p, f p = p := by
  let q (n : ℕ) := if n = 0 then 1 else k n
  have hq (n : ℕ) (hn : 1 ≤ n) : q n = k n := by simp [q, show n ≠ 0 by omega]
  have h0 := ((summable_nat_add_iff 1).mp hs).tendsto_atTop_zero
  have hq0 : Tendsto q atTop (𝓝 0) := h0.congr' ((eventually_ge_atTop 1).mono
    (fun n hn ↦ (hq n hn).symm))
  have : ∀ n, 0 ≤ q n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [q]
    · rw [hq n hn]; exact (hk n hn).le
  have hLip (n : ℕ+) (x y : X) : dist (f^[n] x) (f^[n] y) ≤ q n * dist x y := by
    simpa only [hq n n.2] using hf n n.2 x y
  obtain ⟨p, hp⟩ : ∃ p, f p = p := by
    apply exists_fixedPoint_of_iterate_lipschitz_tendsto_zero X f q <;> assumption
  refine ⟨p, hp, ?_⟩
  intro y hy
  obtain ⟨n, hn, hlt⟩ := ((eventually_ge_atTop 1).and (h0.eventually_lt_const zero_lt_one)).exists
  have h := hf n hn y p
  rw [(show IsFixedPt f y from hy).iterate n, (show IsFixedPt f p from hp).iterate n] at h
  by_contra hne
  exact (mul_lt_of_lt_one_left (dist_pos.mpr hne) hlt).not_ge h

end MathlibExtTest.Analysis.ODE.Weissinger
