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

/-! # Stationary first moments -/

noncomputable section

namespace WantedExt.Biology.Biophysics.AntitheticIntegralFeedbackWanted.Internal.Problem

open Matrix

variable {d K : ℕ} (P : Problem d K) {π : State d → ℝ}

private lemma identity (h : Balance P.q π) (hs : ∀ x, 0 < π x ↔ x ∈ P.space)
    (v : Vec d) (t : ℝ) :
    HasSum (fun p => π p * (v ⬝ᵥ (P.A *ᵥ realVec p.1) + v ⬝ᵥ P.b +
      t * (P.μ - P.θ * p.1 P.ℓ) + P.k * p.2.1 * v 0)) 0 := by
  obtain ⟨B, _, he⟩ := P.jump_bound v t
  refine (h.increments (obs v t) he).congr_fun fun p => ?_
  rcases (h.nnπ p).eq_or_lt with hp | hp
  · rw [← hp, zero_mul, zero_mul]
  · rw [P.gen_obs v t p ((hs p).mp hp)]

public lemma means (h : Balance P.q π) (hs : ∀ x, 0 < π x ↔ x ∈ P.space)
    (hm : Summable (fun x => π x * size x)) :
    let z := limZ1 P.A P.b P.μ P.θ P.k P.ℓ
    let m := limX P.A P.b P.k z
    (∑' x, π x * (x.1 P.ℓ : ℝ)) = P.μ / P.θ ∧
    (∀ i, HasSum (fun x => π x * (x.1 i : ℝ)) (m i)) ∧
    HasSum (fun x => π x * (x.2.1 : ℝ)) z := by
  have hX (i : Fin (d + 1)) : Summable (fun x => π x * (x.1 i : ℝ)) := by
    refine .of_nonneg_of_le (fun x => mul_nonneg (h.nnπ x) (Nat.cast_nonneg _))
      (fun x => mul_le_mul_of_nonneg_left ?_ (h.nnπ x)) hm
    unfold size
    linarith [coord_le x.1 i, Nat.cast_nonneg (α := ℝ) x.2.1, Nat.cast_nonneg (α := ℝ) x.2.2]
  have hZ : Summable (fun x => π x * (x.2.1 : ℝ)) := by
    refine .of_nonneg_of_le (fun x => mul_nonneg (h.nnπ x) (Nat.cast_nonneg _))
      (fun x => mul_le_mul_of_nonneg_left ?_ (h.nnπ x)) hm
    unfold size
    exact le_trans (le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)))
      (le_add_of_nonneg_right (Nat.cast_nonneg _))
  let X (i : Fin (d + 1)) := ∑' x, π x * (x.1 i : ℝ)
  let Z := ∑' x, π x * (x.2.1 : ℝ)
  have ho : X P.ℓ = P.μ / P.θ := by
    have hh := P.identity h hs 0 1
    have he : HasSum (fun p => π p * (P.μ - P.θ * p.1 P.ℓ)) 0 := by
      simpa using hh
    have hx : 0 = 1 * P.μ - P.θ * X P.ℓ := he.unique
      (((h.prob.mul_right P.μ).sub ((hX P.ℓ).hasSum.mul_left P.θ)).congr_fun fun p => by ring)
    rw [eq_div_iff P.hθ.ne']
    linarith
  have eq (i) : 0 = X i + 1 * (P.A⁻¹ *ᵥ P.b) i + P.k * Z * P.A⁻¹ i 0 := by
    have hh := P.identity h hs (P.A⁻¹ i) 0
    refine hh.unique (((((hX i).hasSum.add (h.prob.mul_right ((P.A⁻¹ *ᵥ P.b) i))).add
      ((hZ.hasSum.mul_left P.k).mul_right (P.A⁻¹ i 0)))).congr_fun fun p => ?_)
    rw [P.inv_linear]
    change π p * ((p.1 i : ℝ) + (P.A⁻¹ *ᵥ P.b) i + _ + _) = _
    ring
  have hz : Z = limZ1 P.A P.b P.μ P.θ P.k P.ℓ := by
    rw [limZ1, eq_div_iff (mul_ne_zero P.hk.ne' P.ctrl)]
    have hh := eq P.ℓ
    rw [ho] at hh
    linarith
  refine ⟨ho, fun i => (hX i).hasSum_iff.mpr ?_, hZ.hasSum_iff.mpr hz⟩
  rw [← hz, limX, mulVec_add, mulVec_smul, mulVec_single_one, Pi.neg_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
  change X i = _
  linarith [eq i]

end WantedExt.Biology.Biophysics.AntitheticIntegralFeedbackWanted.Internal.Problem
