/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.RandomReshuffling
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.ENNReal.Inv

@[expose] public section

namespace RandomReshuffling

open scoped ENNReal

/-- **Order prefix.** For an order history `ω` of `T` epochs and an epoch boundary `t ≤ T`, the
orders `ω 0, …, ω (t - 1)` of the epochs before `t`; for `t = 0` it is the empty history. -/
def orderPrefix (n T : ℕ) (ω : Fin T → Equiv.Perm (Fin n)) (t : Fin (T + 1)) :
    Fin t.val → Equiv.Perm (Fin n) :=
  fun j => ω ⟨j.val, by omega⟩

private noncomputable def detStarts {n d T : ℕ}
    (epoch : (Fin d → ℝ) → Equiv.Perm (Fin n) → Fin (n + 1) → Fin d → ℝ)
    (x₀ : Fin d → ℝ) (π : Fin T → Equiv.Perm (Fin n)) : Fin (T + 1) → Fin d → ℝ :=
  Fin.induction x₀ (fun t x => epoch x (π t) (Fin.last n))

private theorem detStarts_zero {n d T : ℕ}
    (epoch : (Fin d → ℝ) → Equiv.Perm (Fin n) → Fin (n + 1) → Fin d → ℝ)
    (x₀ : Fin d → ℝ) (π : Fin T → Equiv.Perm (Fin n)) :
    detStarts epoch x₀ π 0 = x₀ :=
  Fin.induction_zero _ _

private theorem detStarts_succ {n d T : ℕ}
    (epoch : (Fin d → ℝ) → Equiv.Perm (Fin n) → Fin (n + 1) → Fin d → ℝ)
    (x₀ : Fin d → ℝ) (π : Fin T → Equiv.Perm (Fin n)) (t : Fin T) :
    detStarts epoch x₀ π t.succ =
      epoch (detStarts epoch x₀ π t.castSucc) (π t) (Fin.last n) :=
  Fin.induction_succ _ _ t

private theorem orders_apply (n d T : ℕ) [NeZero n] (f : Fin n → (Fin d → ℝ) → ℝ)
    (hf : ∀ k, Differentiable ℝ (f k)) (γ : ℝ) (hγ : 0 < γ) (x₀ : Fin d → ℝ)
    (π : Fin T → Equiv.Perm (Fin n)) :
    PMF.map Prod.fst (Cslib.MachineLearning.randomReshuffling f hf γ hγ x₀ T).val.law π =
      (↑(n.factorial ^ T) : ℝ≥0∞)⁻¹ := by
  let epoch := (Cslib.MachineLearning.randomReshuffling f hf γ hγ x₀ T).val.epoch
  let xs₀ := detStarts epoch x₀ π
  let ys₀ : Fin T → Fin (n + 1) → Fin d → ℝ := fun t => epoch (xs₀ t.castSucc) (π t)
  rw [PMF.map_apply, tsum_eq_single (π, xs₀, ys₀)]
  · simp only [↓reduceIte]
    rw [Cslib.MachineLearning.randomReshuffling_law_apply]
    have hcond : xs₀ 0 = x₀ ∧ ∀ t : Fin T,
        ys₀ t = epoch (xs₀ t.castSucc) (π t) ∧ xs₀ t.succ = ys₀ t (Fin.last n) :=
      ⟨detStarts_zero epoch x₀ π, fun t => ⟨rfl, detStarts_succ epoch x₀ π t⟩⟩
    split_ifs with h
    · rfl
    · exact absurd hcond h
  · rintro ⟨π', xs', ys'⟩ hne
    by_cases hπ : π = π'
    · subst hπ
      simp only [↓reduceIte]
      rw [Cslib.MachineLearning.randomReshuffling_law_apply]
      have hnot : ¬ (xs' 0 = x₀ ∧ ∀ t : Fin T,
          ys' t = epoch (xs' t.castSucc) (π t) ∧ xs' t.succ = ys' t (Fin.last n)) := by
        rintro ⟨h0, hstep⟩
        apply hne
        have hxs : xs' = xs₀ := by
          funext t
          induction t using Fin.induction with
          | zero => exact h0
          | succ t ih =>
            rw [(hstep t).2, (hstep t).1, ih]
            exact (detStarts_succ epoch x₀ π t).symm
        have hys : ys' = ys₀ := by
          funext t
          rw [(hstep t).1, hxs]
        exact Prod.ext rfl (Prod.ext hxs hys)
      split_ifs with h
      · exact absurd h hnot
      · rfl
    · simp [hπ]

private theorem orderPrefix_update_eq {n T : ℕ} (ω : Fin T → Equiv.Perm (Fin n))
    (t : Fin T) (τ : Equiv.Perm (Fin n)) :
    orderPrefix n T (Function.update ω t τ) t.castSucc = orderPrefix n T ω t.castSucc := by
  funext j
  simp only [orderPrefix]
  have hne : (⟨j.val, by omega⟩ : Fin T) ≠ t := by
    intro h
    have := congrArg Fin.val h
    exact Nat.ne_of_lt j.isLt this
  exact Function.update_of_ne hne τ ω

/-- **Conditional law of the next reshuffling order.** Let `n ≥ 1`, let `f k : ℝ^d → ℝ` be
differentiable for each label `k : Fin n` (label `k + 1` in one-based notation), and fix a step
size `γ > 0`, an initial point `x₀` and a number `T` of epochs. In the random reshuffling run
`Cslib.MachineLearning.randomReshuffling f hf γ hγ x₀ T`, take the law of its order history
(the first component of its joint law). For every epoch `t < T` and every history of the
orders before `t` with positive probability, each order `σ` of the `n` labels is the order of
epoch `t` with conditional probability `1 / n!`, the joint mass of the history and `σ` divided
by the mass of the history.

Source: K. Mishchenko, A. Khaled and P. Richtárik, *Random Reshuffling: Simple Analysis with
Vast Improvements*, Advances in Neural Information Processing Systems 33 (2020), equation (1)
and §1.1, p. 2, Algorithm 1. Mishchenko, Khaled and Richtárik assume after (1) that each
component is "differentiable and smooth"; the fresh draw of each epoch's order in §1.1,
Algorithm 1, does not use smoothness. -/
theorem epoch_iteration (n d T : ℕ) [NeZero n] (f : Fin n → (Fin d → ℝ) → ℝ)
    (hf : ∀ k, Differentiable ℝ (f k)) (γ : ℝ) (hγ : 0 < γ) (x₀ : Fin d → ℝ) :
    let orders : PMF (Fin T → Equiv.Perm (Fin n)) :=
      PMF.map Prod.fst (Cslib.MachineLearning.randomReshuffling f hf γ hγ x₀ T).val.law
    ∀ t : Fin T,
      let past := fun ω : Fin T → Equiv.Perm (Fin n) => orderPrefix n T ω t.castSucc
      ∀ history : Fin t.val → Equiv.Perm (Fin n), 0 < PMF.map past orders history →
        ∀ σ : Equiv.Perm (Fin n),
          PMF.map (fun ω => (past ω, ω t)) orders (history, σ) / PMF.map past orders history =
            (Nat.factorial n : ℝ≥0∞)⁻¹ := by
  intro orders t past history hpos σ
  classical
  let p : ℝ≥0∞ := (↑(n.factorial ^ T) : ℝ≥0∞)⁻¹
  have hord : ∀ ω : Fin T → Equiv.Perm (Fin n), orders ω = p :=
    orders_apply n d T f hf γ hγ x₀
  let S_hist : Finset (Fin T → Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun ω => history = past ω
  let S_joint : Finset (Fin T → Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun ω => (history, σ) = (past ω, ω t)
  have hnum : PMF.map (fun ω => (past ω, ω t)) orders (history, σ) = (S_joint.card : ℝ≥0∞) * p := by
    rw [PMF.map_apply, tsum_fintype]
    simp_rw [hord]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hden : PMF.map past orders history = (S_hist.card : ℝ≥0∞) * p := by
    rw [PMF.map_apply, tsum_fintype]
    simp_rw [hord]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : S_hist.card = n.factorial * S_joint.card := by
    let e : {ω // ω ∈ S_hist} ≃ Equiv.Perm (Fin n) × {ω // ω ∈ S_joint} :=
      { toFun := fun ⟨ω, hω⟩ =>
          (ω t, ⟨Function.update ω t σ, by
            simp only [S_joint, S_hist, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
            exact Prod.ext (hω.trans (orderPrefix_update_eq ω t σ).symm)
              (Function.update_self t σ ω).symm⟩)
        invFun := fun ⟨τ, ⟨ω', hω'⟩⟩ =>
          ⟨Function.update ω' t τ, by
            simp only [S_joint, S_hist, Finset.mem_filter, Finset.mem_univ, true_and] at hω' ⊢
            exact (congrArg Prod.fst hω').trans (orderPrefix_update_eq ω' t τ).symm⟩
        left_inv := fun ⟨ω, _⟩ => by
          apply Subtype.ext
          simp only [Function.update_idem, Function.update_eq_self]
        right_inv := fun ⟨τ, ⟨ω', hω'⟩⟩ => by
          have hωt : ω' t = σ := by
            simp only [S_joint, Finset.mem_filter, Finset.mem_univ, true_and] at hω'
            exact (congrArg Prod.snd hω').symm
          apply Prod.ext
          · exact Function.update_self t τ ω'
          · apply Subtype.ext
            simp only [Function.update_idem, ← hωt, Function.update_eq_self] }
    have h1 := Fintype.card_congr e
    simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin] at h1
    exact h1
  have hp_ne_zero : p ≠ 0 := by
    simp only [p, ne_eq, ENNReal.inv_eq_zero]
    exact ENNReal.natCast_ne_top _
  have hp_ne_top : p ≠ ⊤ := by
    simp only [p, ne_eq, ENNReal.inv_eq_top, Nat.cast_eq_zero]
    exact pow_ne_zero T (Nat.factorial_ne_zero n)
  have hcard_ne_zero : (S_joint.card : ℝ≥0∞) ≠ 0 := by
    intro hc0
    rw [hden, hcard, Nat.cast_mul, hc0, mul_zero, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  have hcard_ne_top : (S_joint.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hcp_ne_zero : (S_joint.card : ℝ≥0∞) * p ≠ 0 := mul_ne_zero hcard_ne_zero hp_ne_zero
  have hcp_ne_top : (S_joint.card : ℝ≥0∞) * p ≠ ⊤ := ENNReal.mul_ne_top hcard_ne_top hp_ne_top
  rw [hnum, hden, hcard, Nat.cast_mul, mul_assoc]
  calc
    ((S_joint.card : ℝ≥0∞) * p) / ((n.factorial : ℝ≥0∞) * ((S_joint.card : ℝ≥0∞) * p)) =
        ((n.factorial : ℝ≥0∞) * ((S_joint.card : ℝ≥0∞) * p))⁻¹ *
          ((S_joint.card : ℝ≥0∞) * p) :=
      ENNReal.div_eq_inv_mul
    _ = ((n.factorial : ℝ≥0∞)⁻¹ * ((S_joint.card : ℝ≥0∞) * p)⁻¹) *
          ((S_joint.card : ℝ≥0∞) * p) := by
      rw [ENNReal.mul_inv (Or.inl (by simp [Nat.factorial_ne_zero n]))
        (Or.inl (ENNReal.natCast_ne_top _))]
    _ = (n.factorial : ℝ≥0∞)⁻¹ *
          (((S_joint.card : ℝ≥0∞) * p)⁻¹ * ((S_joint.card : ℝ≥0∞) * p)) := by
      rw [mul_assoc]
    _ = (n.factorial : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.inv_mul_cancel hcp_ne_zero hcp_ne_top, mul_one]

end RandomReshuffling
