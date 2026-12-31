/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.AntitheticIntegralFeedback.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sign of the static gain without any assumption on the entries of the rate matrix -/

noncomputable section

namespace WantedExt.Biology.Biophysics.AntitheticIntegralFeedbackWanted.Internal.Problem

open Matrix Set

variable {d K : ℕ} (P : Problem d K)

private lemma minimum (v : Vec d) {M : ℝ} (hm : 0 ≤ M) :
    ∃ x ∈ P.S, ∀ y ∈ P.S, P.u x ^ 2 + M * linForm v x ≤ P.u y ^ 2 + M * linForm v y := by
  let f (x : CountVec d) := P.u x ^ 2 + M * linForm v x
  obtain ⟨z,hz⟩ := P.ne
  obtain ⟨B, _, hb⟩ := lin_bound P.hv v
  obtain ⟨D, hd, he⟩ := P.size_bound
  obtain ⟨A, ha⟩ := absorb (show (0 : ℝ) < 1 by norm_num) (M*B+1)
  have hs : {x | x ∈ P.S ∧ f x ≤ f z}.Finite := by
    refine (proper_counts (D * (A + f z))).subset fun x hx => ?_
    refine (he x).trans (mul_le_mul_of_nonneg_left ?_ hd.le)
    have hi := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (hb x)) hm
    have hx' := hx.2
    unfold f at hx' ⊢
    linarith only [hi, ha (P.u x), hx']
  obtain ⟨x,hx,hmin⟩ := hs.toFinset.exists_min_image f ⟨z,hs.mem_toFinset.mpr ⟨hz,le_rfl⟩⟩
  obtain ⟨hx',hxz⟩ := hs.mem_toFinset.mp hx
  refine ⟨x,hx',fun y hy => ?_⟩
  rcases le_total (f y) (f z) with hl | hl
  · exact hmin y (hs.mem_toFinset.mpr ⟨hy,hl⟩)
  · exact hxz.trans hl

private lemma u_square (a : ℕ) : ∃ C, ∀ x ∈ P.S,
    gen P.q (fun y => P.u y.1 ^ 2) (x, a, 0) ≤ C := by
  obtain ⟨e,he,hg⟩ := P.margin
  obtain ⟨B,_,hb⟩ := P.square P.v 0
  let b := P.v ⬝ᵥ P.b + P.k * a * P.v 0
  obtain ⟨C,hc⟩ := absorb he (2*b+B)
  refine ⟨C + B*(1+a),fun x hx => ?_⟩
  have hi := hb (x, a, 0) ⟨hx,mem_univ _⟩
  have eq (y : State d) : max (obs P.v 0 y) 0 = P.u y.1 := by
    rw [obs, zero_mul, add_zero, max_eq_left (P.unn _)]
  simp_rw [eq] at hi
  rw [P.gen_obs _ _ _ ⟨hx,mem_univ _⟩, zero_mul, add_zero] at hi
  have hm := mul_le_mul_of_nonneg_left (hg x) (P.unn x)
  have ht := mul_nonneg P.hc.le (sq_nonneg (P.u x))
  have hq := mul_nonneg he.le (sq_nonneg (P.u x))
  have hh := hc (P.u x)
  dsimp only [b] at hh
  dsimp only at hi
  linarith only [hi, hm, ht, hq, hh]

-- Hold the controller coordinates fixed while testing a minimum in the open variables.
private lemma no_negative (v : Vec d) (a : ℕ)
    (hd : ∀ x ∈ P.S, gen P.q (obs v 0) (x, a, 0) ≤ -1) : False := by
  obtain ⟨C,hc⟩ := P.u_square a
  let M := |C| + 1
  have hm : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨x,hx,hmin⟩ := P.minimum v hm
  let f (p : State d) := P.u p.1 ^ 2 + M * obs v 0 p
  have h0 : 0 ≤ gen P.q f (x, a, 0) := by
    apply tsum_nonneg
    intro y
    rcases (P.rates.nn (x, a, 0) y).eq_or_lt with he | he
    · rw [← he, zero_mul]
    apply mul_nonneg he.le
    apply sub_nonneg.mpr
    simpa only [f, obs, zero_mul, add_zero] using hmin y.1 (P.stays _ ⟨hx,mem_univ _⟩ y he).1
  dsimp only [f] at h0
  rw [gen_add P.rates, gen_mul] at h0
  have hi := mul_le_mul_of_nonneg_left (hd x hx) hm
  dsimp only [M] at hi h0
  linarith only [hi, h0, hc x hx, le_abs_self C]

private lemma large_input (v : Vec d) (hv : v 0 < 0)
    (hn : ∀ x ∈ P.S, v ⬝ᵥ (P.A *ᵥ realVec x) ≤ 0) : False := by
  have hk : 0 < -(P.k * v 0) := neg_pos.mpr (mul_neg_of_pos_of_neg P.hk hv)
  obtain ⟨a,ha⟩ := exists_nat_gt ((1 + v ⬝ᵥ P.b) / (-(P.k * v 0)))
  have hh := (div_lt_iff₀ hk).mp ha
  apply P.no_negative v a
  intro x hx
  rw [P.gen_obs v 0 _ ⟨hx, mem_univ _⟩, zero_mul, add_zero]
  dsimp only
  linarith only [hh, hn x hx]

public lemma gain : P.A⁻¹ P.ℓ 0 < 0 := by
  rcases lt_or_gt_of_ne P.ctrl with h | h
  · exact h
  exfalso
  apply P.large_input (-P.A⁻¹ P.ℓ) (neg_neg_of_pos h)
  intro x _
  rw [neg_dotProduct, P.inv_linear]
  exact neg_nonpos.mpr (Nat.cast_nonneg _)

public lemma output : ∃ x ∈ P.S, 0 < x P.ℓ := by
  by_contra! h
  apply P.large_input (P.A⁻¹ P.ℓ) P.gain
  intro x hx
  rw [P.inv_linear, Nat.eq_zero_of_le_zero (h x hx), Nat.cast_zero]

end WantedExt.Biology.Biophysics.AntitheticIntegralFeedbackWanted.Internal.Problem
