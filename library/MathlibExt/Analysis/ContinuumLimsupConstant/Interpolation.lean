/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Small values at prescribed distances

Interpolate on points at equally spaced distances from the center, allowing arbitrary angles.
The radial separation controls the Lagrange denominators. Dividing the remainder by its roots
and applying the maximum principle gives a bound throughout the small disk.
-/

open Finset Metric Polynomial
noncomputable section
namespace MathlibExt.Analysis.ContinuumLimsupConstantWanted.Band

variable {n : ℕ} {r R E M : ℝ} {w z : ℂ} {v : ℕ → ℂ} {f : ℂ → ℂ}

private lemma radial_factorial (i n : ℕ) (hi : i ≤ n) :
    ∏ j ∈ (range (n + 1)).erase i, |(i : ℝ) - j| =
      (i.factorial : ℝ) * (n - i).factorial := by
  let p := fun i j : ℕ => if j = i then (1 : ℝ) else |(i : ℝ) - j|
  have hp (k m : ℕ) (hk : k ≤ m) :
      ∏ j ∈ range (m + 1), p k j = (k.factorial : ℝ) * (m - k).factorial := by
    induction k generalizing m with
    | zero =>
      rw [prod_range_succ']
      have hz (j : ℕ) : p 0 (j + 1) = ↑(j + 1 : ℕ) := by
        simp only [p, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_zero, zero_sub, abs_neg,
          Nat.abs_cast]
      simp_rw [hz]
      rw [← Nat.cast_prod, prod_range_add_one_eq_factorial]
      simp [p]
    | succ k ih =>
      obtain _ | m := m
      · omega
      have he (j : ℕ) : p (k + 1) (j + 1) = p k j := by
        simp [p, add_sub_add_right_eq_sub]
      rw [prod_range_succ']
      simp_rw [he]
      rw [ih _ (by omega), Nat.succ_sub_succ_eq_sub, Nat.factorial_succ]
      have hzero : p (k + 1) 0 = ↑(k + 1 : ℕ) := by
        simp only [p, (Nat.succ_pos k).ne, ↓reduceIte, Nat.cast_zero,
          sub_zero, Nat.abs_cast]
      rw [hzero, Nat.cast_mul]
      ring
  rw [← hp i n hi, ← prod_erase _ (f := p i) (a := i) (by simp [p])]
  refine prod_congr rfl fun j hj => ?_
  simp [p, (mem_erase.mp hj).1]

private lemma factorial_ratio {i : ℕ} (hi : i ≤ n) :
    (n : ℝ) ^ n ≤ 6 ^ n * ((i.factorial : ℝ) * (n - i).factorial) := by
  have h : (n : ℝ) ^ n / n.factorial ≤ 3 ^ n := by
    refine (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg n) n).trans ?_
    rw [← mul_one (n : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have hm : (n.factorial : ℝ) ≤ 2 ^ n * ((i.factorial : ℝ) * (n - i).factorial) := by
    have hc : (n.choose i : ℝ) * i.factorial * (n - i).factorial = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
    rw [← hc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_two_pow n i) (by positivity)
  refine ((div_le_iff₀ (by positivity : (0 : ℝ) < n.factorial)).mp h).trans ?_
  rw [show (6 : ℝ) = 3 * 2 by norm_num, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

private lemma basis_bound (hr : 0 < r) (hn : 0 < n) (hR : r ≤ R)
    (hv : ∀ i ∈ range (n + 1), ‖v i - w‖ = (i : ℝ) * (r / n))
    (hz : ‖z - w‖ ≤ R) {i : ℕ} (hi : i ∈ range (n + 1)) :
    ‖(Lagrange.basis (range (n + 1)) v i).eval z‖ ≤ (12 * R / r) ^ n := by
  let S := (range (n + 1)).erase i
  have hcard : S.card = n := by simp [S, card_erase_of_mem hi]
  have hp : 0 < (n : ℝ) := by positivity
  have hR' := hr.trans_le hR
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have hden : ((i.factorial : ℝ) * (n - i).factorial) * (r / n) ^ n ≤
      ∏ j ∈ S, ‖v i - v j‖ := by
    calc
      _ = ∏ j ∈ S, |(i : ℝ) - j| * (r / n) := by
        rw [prod_mul_distrib, prod_const, hcard, ← radial_factorial _ _ hi']
      _ ≤ _ := by
        refine prod_le_prod₀ (fun j _ => by positivity) fun j hj => ?_
        have h := abs_norm_sub_norm_le (v i - w) (v j - w)
        rw [hv i hi, hv j (mem_erase.mp hj).2, sub_sub_sub_cancel_right, ← sub_mul,
          abs_mul, abs_of_pos (div_pos hr hp)] at h
        exact h
  have hnum : (∏ j ∈ S, ‖z - v j‖) ≤ (2 * R) ^ n := by
    calc
      _ ≤ ∏ _j ∈ S, 2 * R := by
        refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => ?_
        have hj' := (mem_erase.mp hj).2
        have hjn : (j : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj')
        have hjr : ‖v j - w‖ ≤ r := by
          rw [hv j hj', ← mul_div_assoc, div_le_iff₀ hp]
          nlinarith
        have h := norm_sub_le (z - w) (v j - w)
        rw [sub_sub_sub_cancel_right] at h
        linarith
      _ = _ := by rw [prod_const, hcard]
  rw [Lagrange.basis, eval_prod, norm_prod]
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, inv_mul_eq_div,
    norm_div, prod_div_distrib]
  have hpos : 0 < ((i.factorial : ℝ) * (n - i).factorial) * (r / n) ^ n := by positivity
  refine ((div_le_div_of_nonneg_right hnum (hpos.trans_le hden).le).trans
    (div_le_div_of_nonneg_left (by positivity) hpos hden)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  calc
    _ = (2 * R / n) ^ n * (n : ℝ) ^ n := by rw [← mul_pow, div_mul_cancel₀ _ hp.ne']
    _ ≤ (2 * R / n) ^ n * (6 ^ n * ((i.factorial : ℝ) * (n - i).factorial)) :=
      mul_le_mul_of_nonneg_left (factorial_ratio hi') (by positivity)
    _ = _ := by
      rw [← mul_assoc, ← mul_pow, mul_comm ((i.factorial : ℝ) * _),
        ← mul_assoc ((12 * R / r) ^ n), ← mul_pow]
      have he : 2 * R / n * 6 = 12 * R / r * (r / n) := by field_simp; ring
      rw [he]

private lemma interpolant_bound (hr : 0 < r) (hn : 0 < n) (hR : r ≤ R) (hE : 0 ≤ E)
    (hv : ∀ i ∈ range (n + 1), ‖v i - w‖ = (i : ℝ) * (r / n))
    (he : ∀ i ∈ range (n + 1), ‖f (v i)‖ ≤ E) (hz : ‖z - w‖ ≤ R) :
    ‖(Lagrange.interpolate (range (n + 1)) v (f ∘ v)).eval z‖ ≤ (24 * R / r) ^ n * E := by
  have hR' := hr.trans_le hR
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (E * (12 * R / r) ^ n) ?_).trans ?_
  · intro i hi
    rw [eval_mul, eval_C, norm_mul]
    exact mul_le_mul (he i hi) (basis_bound hr hn hR hv hz hi) (norm_nonneg _) hE
  · rw [card_range, nsmul_eq_mul]
    have hc : (↑(n + 1 : ℕ) : ℝ) ≤ 2 ^ n := by
      exact_mod_cast (show n + 1 ≤ 2 ^ n from Nat.lt_two_pow_self)
    refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ E * (12 * R / r) ^ n)).trans ?_
    rw [show 24 * R / r = 2 * (12 * R / r) by ring, mul_pow]
    exact le_of_eq (by ring)

private lemma zero_bound (hr : 0 < r) (hR : 4 * r ≤ R) (hM : 0 ≤ M)
    (hf : Differentiable ℂ f) (hb : ∀ u : ℂ, ‖u - w‖ = R → ‖f u‖ ≤ M)
    {s : Finset ℕ} (hinj : Set.InjOn v s) (hv : ∀ i ∈ s, ‖v i - w‖ ≤ r)
    (hzero : ∀ i ∈ s, f (v i) = 0) (hz : ‖z - w‖ ≤ r) :
    ‖f z‖ ≤ (4 * r / R) ^ s.card * M := by
  have hR' : 0 < R := by linarith
  induction s using Finset.induction_on generalizing f M with
  | empty =>
    rw [card_empty, pow_zero, one_mul]
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := w) (r := R))
      hf.differentiableOn.diffContOnCl ?_ ?_
    · rw [frontier_ball w hR'.ne']
      exact fun u hu => hb _ (mem_sphere_iff_norm.mp hu)
    · exact subset_closure (mem_ball_iff_norm.mpr (by linarith))
  | @insert i s hi ih =>
    have hi' := mem_insert_self i s
    have hvi := hv i hi'
    have hfac (u) : (u - v i) * dslope f (v i) u = f u :=
      sub_smul_dslope_of_zero (hzero i hi') u
    have hd : Differentiable ℂ (dslope f (v i)) := differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn)
    have hb' (u : ℂ) (hu : ‖u - w‖ = R) : ‖dslope f (v i) u‖ ≤ 2 * M / R := by
      have hn : R ≤ 2 * ‖u - v i‖ := by
        have h := norm_sub_le (u - v i) (w - v i)
        rw [sub_sub_sub_cancel_right, norm_sub_rev w] at h
        linarith
      have h := hb u hu
      rw [← hfac u, norm_mul] at h
      rw [le_div_iff₀ hR']
      nlinarith [mul_le_mul_of_nonneg_left hn (norm_nonneg (dslope f (v i) u))]
    have hzero' (j) (hj : j ∈ s) : dslope f (v i) (v j) = 0 := by
      have hj' : j ∈ insert i s := mem_insert_of_mem hj
      have hne := hinj.ne hj' hi' (show j ≠ i by rintro rfl; contradiction)
      exact (mul_eq_zero.mp ((hfac (v j)).trans (hzero j hj'))).resolve_left (sub_ne_zero.mpr hne)
    have h := ih (by positivity) hd hb' (hinj.mono (coe_subset.mpr (subset_insert _ _)))
      (fun j hj => hv j (mem_insert_of_mem hj)) hzero'
    have hdist : ‖z - v i‖ ≤ 2 * r := by
      have h' := norm_sub_le (z - w) (v i - w)
      rw [sub_sub_sub_cancel_right] at h'
      linarith
    rw [← hfac z, norm_mul, card_insert_of_notMem hi, pow_succ]
    exact (mul_le_mul hdist h (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma combine_bounds (hr : 0 < r) (hR : 4 * r ≤ R) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hn : 0 < n) :
    (4 * r / R) ^ (n + 1) * (M + (24 * R / r) ^ n * E) + (24 * r / r) ^ n * E ≤
      (4 * r / R) ^ n * M + 192 ^ n * E := by
  have hp : 0 < R := by linarith
  have h : (4 * r / R) ^ (n + 1) ≤ (4 * r / R) ^ n := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hp).mpr hR)
  refine (add_le_add (mul_le_mul_of_nonneg_right h (by positivity)) le_rfl).trans ?_
  rw [mul_add, ← mul_assoc _ _ E, ← mul_pow, show 4 * r / R * (24 * R / r) = 96 by field_simp; ring,
    mul_div_cancel_right₀ _ hr.ne', add_assoc, ← add_mul]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hE)
  have h₂ : (2 : ℝ) ≤ 2 ^ n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
  calc
    _ ≤ 2 * (96 : ℝ) ^ n := by
      have hle : (24 : ℝ) ^ n ≤ 96 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
      linarith
    _ ≤ 2 ^ n * 96 ^ n := mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

/-- Let `f` be entire and `0 < 4r ≤ R`. Suppose `‖f‖ ≤ M` on the circle of radius `R` about
`w` and each distance in `[0,r]` from `w` is attained at a point where `‖f‖ ≤ E`, with
`M,E ≥ 0`. Throughout the closed disk of radius `r`, the modulus is bounded by
`(4r/R)^n M + 192^n E` for every positive integer `n`. -/
public theorem disk_interpolate (hr : 0 < r) (hR : 4 * r ≤ R) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hf : Differentiable ℂ f) (hb : ∀ u : ℂ, ‖u - w‖ = R → ‖f u‖ ≤ M)
    (hs : ∀ d ∈ Set.Icc (0 : ℝ) r, ∃ u : ℂ, ‖u - w‖ = d ∧ ‖f u‖ ≤ E)
    (hn : 0 < n) (hz : ‖z - w‖ ≤ r) : ‖f z‖ ≤ (4 * r / R) ^ n * M + 192 ^ n * E := by
  have hp : 0 < (n : ℝ) := by positivity
  have hh (i : ℕ) (hi : i ∈ range (n + 1)) : (i : ℝ) * (r / n) ∈ Set.Icc (0 : ℝ) r := by
    have hi' : (i : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    refine ⟨by positivity, ?_⟩
    rw [← mul_div_assoc, div_le_iff₀ hp, mul_comm r]
    exact mul_le_mul_of_nonneg_right hi' hr.le
  choose! v hv he using fun i hi => hs _ (hh i hi)
  have hinj : Set.InjOn v (range (n + 1) : Finset ℕ) := by
    intro i hi j hj hij
    have h : (i : ℝ) * (r / n) = (j : ℝ) * (r / n) := by rw [← hv i hi, ← hv j hj, hij]
    exact_mod_cast mul_right_cancel₀ (by positivity : (r / n) ≠ 0) h
  let P := Lagrange.interpolate (range (n + 1)) v (f ∘ v)
  have hP : Differentiable ℂ P.eval := P.differentiable
  have hzero (i : ℕ) (hi : i ∈ range (n + 1)) : (f - P.eval) (v i) = 0 := by
    rw [Pi.sub_apply, show P.eval (v i) = f (v i) from
      Lagrange.eval_interpolate_at_node (f ∘ v) hinj hi, sub_self]
  have houter (u : ℂ) (hu : ‖u - w‖ = R) :
      ‖(f - P.eval) u‖ ≤ M + (24 * R / r) ^ n * E :=
    (norm_sub_le _ _).trans (add_le_add (hb u hu)
      (interpolant_bound hr hn (by linarith) hE hv he hu.le))
  have hR' : 0 < R := by linarith
  have h := zero_bound hr hR (by positivity) (hf.sub hP) houter hinj
    (fun i hi => (hv i hi).le.trans (hh i hi).2) hzero hz
  rw [card_range, Pi.sub_apply] at h
  refine le_trans ?_ (combine_bounds hr hR hM hE hn)
  exact (norm_le_norm_sub_add (f z) (P.eval z)).trans
    (add_le_add h (interpolant_bound hr hn le_rfl hE hv he hz))

end MathlibExt.Analysis.ContinuumLimsupConstantWanted.Band
