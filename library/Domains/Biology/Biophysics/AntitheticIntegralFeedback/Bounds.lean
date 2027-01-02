/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.AntitheticIntegralFeedback.Generator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Bounds on linear forms, rates and the drift of squared positive parts -/

@[expose] public noncomputable section

namespace WantedExt.Biology.Biophysics.AntitheticIntegralFeedbackWanted.Internal

open Matrix Set Filter

variable {d K : ℕ}

lemma lin_bound {v : Vec d} (hv : ∀ i, 0 < v i) (r : Vec d) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, |linForm r x| ≤ B * linForm v x := by
  obtain ⟨B, hb, he⟩ := exists_bound fun i => r i / v i
  refine ⟨B, hb, fun x => ?_⟩
  unfold linForm dotProduct realVec
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hi := he i
  rw [abs_div, abs_of_pos (hv i), div_le_iff₀ (hv i)] at hi
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (x i)), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)

lemma absorb {e : ℝ} (he : 0 < e) (b : ℝ) : ∃ C : ℝ, ∀ x : ℝ, b*x - e*x^2 ≤ C := by
  refine ⟨b^2 / (4*e), fun x => (le_div_iff₀ (by positivity)).mpr ?_⟩
  linarith only [sq_nonneg (b-2*e*x)]

namespace Problem

variable (P : Problem d K)

abbrev u := linForm P.v
abbrev m := P.c * P.v P.ℓ / P.θ
abbrev gap := P.m * P.μ - P.v ⬝ᵥ P.b

lemma unn (x) : 0 ≤ P.u x := by
  unfold u linForm dotProduct realVec
  exact Finset.sum_nonneg fun i _ => mul_nonneg (P.hv i).le (Nat.cast_nonneg _)

lemma mpos : 0 < P.m := div_pos (mul_pos P.hc (P.hv _)) P.hθ

lemma gap_pos : 0 < P.gap := by
  have hh := (div_lt_div_iff₀ (mul_pos P.hc (P.hv P.ℓ)) P.hθ).mp P.acc
  rw [gap, sub_pos, m, div_mul_eq_mul_div, lt_div_iff₀ P.hθ]
  change P.v ⬝ᵥ P.b * P.θ < _ at hh
  linarith only [hh]

lemma margin : ∃ e : ℝ, 0 < e ∧ ∀ x, P.v ⬝ᵥ (P.A *ᵥ realVec x) ≤ -P.c * P.u x - e * P.u x := by
  let w := -(P.v ᵥ* (P.A + P.c • (1 : Matrix _ _ ℝ)))
  have hw : ∀ i, 0 < w i := fun i => neg_pos.mpr (P.neg i)
  obtain ⟨B, hb, hh⟩ := lin_bound hw P.v
  refine ⟨B⁻¹, inv_pos.mpr hb, fun x => ?_⟩
  have hi := (le_abs_self (P.u x)).trans (hh x)
  have hj : B⁻¹ * P.u x ≤ linForm w x := (inv_mul_le_iff₀ hb).mpr hi
  have he : linForm w x = -(P.v ⬝ᵥ (P.A *ᵥ realVec x) + P.c * P.u x) := by
    simp only [linForm, w, neg_dotProduct, ← dotProduct_mulVec, add_mulVec,
      smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  linarith only [hj, he]

lemma size_bound : ∃ B : ℝ, 0 < B ∧ ∀ x : CountVec d, (∑ i, (x i : ℝ)) ≤ B * P.u x := by
  obtain ⟨B,hb,h⟩ := lin_bound P.hv (fun _ => 1)
  refine ⟨B,hb,fun x => ?_⟩
  simpa [linForm, dotProduct, realVec] using (le_abs_self _).trans (h x)

lemma costs : ∃ B : ℝ, 0 < B ∧ ∀ p ∈ P.space,
    P.freq p + (∑ i, (p.1 i : ℝ)) + p.2.1 ≤ B * (1 + P.u p.1 + p.2.1) := by
  let r := (fun _ : Fin K => (1 : ℝ)) ᵥ* P.W
  obtain ⟨L, hL, hl⟩ := lin_bound P.hv r
  obtain ⟨D, hD, hd⟩ := P.size_bound
  let B := (∑ j, P.w j) + P.μ + L + (P.θ + 1) * D + P.k + 1
  have hw : 0 ≤ ∑ j, P.w j := Finset.sum_nonneg fun j _ => P.hw j
  have hμ := P.hμ; have ht := P.hθ; have hk := P.hk
  refine ⟨B, by dsimp [B]; positivity, fun p hp => ?_⟩
  have he : P.total p.1 = linForm r p.1 + ∑ j, P.w j := by
    unfold total linForm r
    rw [← dotProduct_mulVec]
    simp only [dotProduct, one_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => P.lin j p.1 hp.1
  have hi := (le_abs_self _).trans (hl p.1)
  have hm := mul_le_mul_of_nonneg_left ((coord_le p.1 P.ℓ).trans (hd p.1)) ht.le
  have hv := P.unn p.1
  have ha := Nat.cast_nonneg (α := ℝ) p.2.1
  have hu : L + (P.θ + 1)*D ≤ B := by dsimp only [B]; linarith
  have hz : P.k+1 ≤ B := by dsimp only [B]; nlinarith
  have hc : (∑ j, P.w j) + P.μ ≤ B := by dsimp only [B]; nlinarith
  rw [freq, he]
  linarith only [hi, hm, hd p.1, hc, mul_le_mul_of_nonneg_right hu hv,
    mul_le_mul_of_nonneg_right hz ha]

private lemma variance (v : Vec d) (t : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ p,
    (∑' y, edge P.q p y * (obs v t y - obs v t p)^2) ≤ P.freq p * B := by
  obtain ⟨C,hc,hb⟩ := P.jump_bound v t
  refine ⟨C^2, sq_nonneg _, fun p => ?_⟩
  let g (y : State d) := if y = down p then 0 else C^2
  have hg (y : State d) : g y ≤ C^2 := by unfold g; split <;> first | exact le_rfl | positivity
  have hl (y : State d) : edge P.q p y * (obs v t y - obs v t p)^2 ≤ P.q p y * g y := by
    rcases (P.rates.nn p y).eq_or_lt with he | he
    · rw [← he, zero_mul]
      exact mul_nonneg (P.q_nn _ _) (by unfold g; split <;> positivity)
    have hh : edge P.q p y = P.q p y := by
      by_cases hy : y = p
      · simp [edge,hy] at he
      · exact ite_eq_right hy
    rw [hh]
    apply mul_le_mul_of_nonneg_left _ (P.q_nn _ _)
    unfold g
    split
    · rename_i hy; subst y
      have hdown : p.2.1 ≠ 0 ∧ p.2.2 ≠ 0 := by
        rcases P.cases_edge he with ⟨j,_,e⟩ | e | e | ⟨_,h⟩ | e
        · have e' := congrArg Prod.snd e
          exact False.elim (by apply he.ne'; simp [edge, show down p = p from Prod.ext rfl e'])
        · have e' := congrArg (fun z : State d => z.2.1) e; simp at e'
        · have e' := congrArg (fun z : State d => z.2.2) e; simp at e'
        · exact h
        · have e' := congrArg Prod.snd e
          exact False.elim (by apply he.ne'; simp [edge, show down p = p from Prod.ext rfl e'])
      have hd : diff (down p) = diff p := by
        simp only [diff, Nat.cast_sub (show 1 ≤ p.2.1 by omega),
          Nat.cast_sub (show 1 ≤ p.2.2 by omega)]
        ring
      simp [obs, hd]
    · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb p y he) _
  refine ((P.rates.sum p _).tsum_le_tsum hl (P.expand p g).summable).trans ?_
  rw [(P.expand p g).tsum_eq, show g (down p) = 0 by simp [g], mul_zero, add_zero,
    freq, total, add_mul, add_mul, add_mul, Finset.sum_mul]
  exact add_le_add (add_le_add (add_le_add (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (hg _) (P.net.prop_nonneg _ _)) (mul_le_mul_of_nonneg_left
    (hg _) P.hμ.le)) (mul_le_mul_of_nonneg_left (hg _) (mul_nonneg P.hθ.le (Nat.cast_nonneg _))))
    (mul_le_mul_of_nonneg_left (hg _) (mul_nonneg P.hk.le (Nat.cast_nonneg _)))

lemma square (v : Vec d) (t : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ P.space,
    gen P.q (fun y => max (obs v t y) 0 ^ 2) p ≤
      2 * max (obs v t p) 0 * gen P.q (obs v t) p + B * (1 + P.u p.1 + p.2.1) := by
  obtain ⟨C,hc,hh⟩ := P.variance v t
  obtain ⟨D,hd,he⟩ := P.costs
  refine ⟨D*C, by positivity, fun p hp => ?_⟩
  let f := obs v t
  have hcost : P.freq p ≤ D * (1 + P.u p.1 + p.2.1) :=
    le_trans (by have : 0 ≤ ∑ i, (p.1 i : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
                 linarith [Nat.cast_nonneg (α := ℝ) p.2.1]) (he p hp)
  have hlin := (P.rates.sum p (fun y => f y - f p)).mul_left (2 * max (f p) 0)
  have hsq := P.rates.sum p (fun y => (f y - f p)^2)
  have hh' := (P.rates.sum p (fun y => max (f y) 0 ^ 2 - max (f p) 0 ^ 2)).tsum_le_tsum
    (g := fun y => 2 * max (f p) 0 * (edge P.q p y * (f y - f p)) +
      edge P.q p y * (f y - f p)^2) (fun y => by
        linarith only [mul_le_mul_of_nonneg_left (plus_sq (f p) (f y)) (P.rates.nn p y)])
    (hlin.add hsq)
  rw [hlin.tsum_add hsq, tsum_mul_left] at hh'
  refine hh'.trans (add_le_add le_rfl ((hh p).trans ?_))
  linarith only [mul_le_mul_of_nonneg_right hcost hc]

end Problem
end WantedExt.Biology.Biophysics.AntitheticIntegralFeedbackWanted.Internal
