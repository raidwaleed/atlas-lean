/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Actuarial.MarkovChainReserve

/-!
# Path loss with a constant discount factor

A path index `m` counts years from `τ`. The state payment `a k j` is due at date `k`,
whereas `b k j l` is paid at date `k + 1` on a move from `j` to `l` during year `k`.
This is the indexing of `MarkovChainContract.transitionPayment`.
-/

@[expose] public section

noncomputable section

namespace Domains.Economics.Actuarial

open Finset

variable {S : Type*} {n : ℕ} (a : Fin (n + 1) → S → ℝ) (b : Fin n → S → S → ℝ)

/-- With constant factor `v`, the yearly cash flow is the state payment plus the discounted
transition payment. The last date contributes only its state payment. -/
def flatPathLoss (v : ℝ) (τ : Fin (n + 1)) (x : Fin (n - τ + 1) → S) : ℝ :=
  (∑ m : Fin (n - τ), v ^ (m : ℕ) *
    (a ⟨τ + m, by omega⟩ (x m.castSucc) + v * b ⟨τ + m, by omega⟩ (x m.castSucc) (x m.succ))) +
    v ^ (n - τ) * a (Fin.last n) (x (Fin.last (n - τ)))

/-- Loss on a path starting at `τ`. The one-year discount `d k j` depends on the state `j`
at date `k`. Discount each state payment and each transition payment to `τ` from its own
due date, excluding any transition into the initial state. -/
def discountedPathLoss (d : Fin n → S → ℝ) (τ : Fin (n + 1)) (x : Fin (n - τ + 1) → S) : ℝ :=
  let D := Fin.partialProd (fun r : Fin (n - τ) => d ⟨τ + r, by omega⟩ (x r.castSucc))
  (∑ m : Fin (n - τ + 1), D m * a ⟨τ + m, by omega⟩ (x m)) +
    ∑ m : Fin (n - τ), D m.succ * b ⟨τ + m, by omega⟩ (x m.castSucc) (x m.succ)

private lemma last_date (τ : Fin (n + 1)) :
    (⟨τ + (Fin.last (n - τ) : ℕ), by omega⟩ : Fin (n + 1)) = Fin.last n :=
  Fin.ext (Nat.add_sub_of_le (Nat.le_of_lt_succ τ.isLt))

/-- When the one-year discounts are constant, the two payment sums equal the sum of yearly
cash flows discounted by powers of that constant, for every path. This identity is algebraic
and holds for all real factors and payments. -/
theorem discountedPathLoss_eq_flat (d : Fin n → S → ℝ) (v : ℝ) (hd : ∀ k j, d k j = v)
    (τ : Fin (n + 1)) : discountedPathLoss a b d τ = flatPathLoss a b v τ := by
  funext x
  have hp (m : Fin (n - τ + 1)) :
      Fin.partialProd (fun r : Fin (n - τ) => d ⟨τ + r, by omega⟩ (x r.castSucc)) m =
        v ^ (m : ℕ) := by
    induction m using Fin.inductionOn with
    | zero => simp
    | succ m ih => rw [Fin.partialProd_succ, ih, hd, Fin.val_succ, Fin.val_castSucc, pow_succ]
  unfold discountedPathLoss flatPathLoss
  dsimp only
  rw [Fin.sum_univ_castSucc, add_right_comm, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun m _ => ?_
    rw [hp, hp, Fin.val_succ, pow_succ, mul_assoc, mul_add]
    rfl
  · rw [hp, last_date, Fin.val_last]

namespace MarkovChainContract

variable {M : ℕ} (c : MarkovChainContract M n) (d : Fin n → Fin (M + 1) → ℝ)

/-- Reserve starting in state `s` at date `τ`, using the contract's payments and transition
probabilities but discounting by the schedule `d` instead of the contract's interest rate. -/
def discountedReserve (τ : Fin (n + 1)) (s : Fin (M + 1)) : ℝ :=
  ∑ y : Fin (n - τ) → Fin (M + 1),
    let x : Fin (n - τ + 1) → Fin (M + 1) := Fin.cons s y
    (∏ m : Fin (n - τ), (c.transition ⟨τ + m, by omega⟩).prob (x m.castSucc) (x m.succ)) *
      discountedPathLoss (fun k j => c.benefit k j - c.premium k j) c.transitionPayment d τ x

private theorem stateReserve_eq_discountedReserve (hd : ∀ k j, d k j = (1 + c.interest)⁻¹)
    (τ : Fin (n + 1)) (s : Fin (M + 1)) : c.stateReserve τ s = c.discountedReserve d τ s := by
  rw [c.stateReserve_eq, discountedReserve]
  simp only [discountedPathLoss_eq_flat _ _ d _ hd]
  refine sum_congr rfl fun y _ => congrArg (_ * ·) ?_
  rw [Fin.sum_univ_castSucc, flatPathLoss]
  congr 1
  · refine sum_congr rfl fun m _ => ?_
    rw [dite_eq_left (show (m.castSucc : ℕ) < n - τ from m.isLt)]
    rfl
  · rw [dite_eq_right (show ¬ (Fin.last (n - τ) : ℕ) < n - τ from lt_irrefl _), add_zero]
    rw [last_date, Fin.val_last]

/-- For a contract with constant positive discount `v`, every path loss equals the yearly
cash-flow formula. If `v` is the reciprocal of one plus the contract's interest rate, the
two reserves with the same path weights coincide at every date and state. Positivity is
part of the model but is not needed for the finite-sum identities. -/
theorem constant_discount_reserves (v : ℝ) (_hv : 0 < v) (hd : ∀ k j, d k j = v)
    (τ : Fin (n + 1)) :
    let net := fun k j => c.benefit k j - c.premium k j
    discountedPathLoss net c.transitionPayment d τ = flatPathLoss net c.transitionPayment v τ ∧
      (v = (1 + c.interest)⁻¹ → ∀ s, c.stateReserve τ s = c.discountedReserve d τ s) :=
  ⟨discountedPathLoss_eq_flat _ _ d v hd τ, fun hv =>
    c.stateReserve_eq_discountedReserve d (fun k j => (hd k j).trans hv) τ⟩

end MarkovChainContract

end Domains.Economics.Actuarial
