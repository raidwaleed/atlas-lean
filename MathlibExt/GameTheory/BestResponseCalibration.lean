/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Regret
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Swap regret of best-responding to calibrated binary forecasts

Proves the Kleinberg–Paes Leme–Schneider–Teng (COLT 2023, Theorem 12) and Foster–Vohra (1997)
bound relating the total swap regret of deterministic best-response play to the unnormalized
$\ell_1$ calibration error of binary forecasts: for utilities $u : A \times \{\mathrm{true},
\mathrm{false}\} \to [0, 1]$ and losses $\ell_t(a) = 1 - u(a, y_t)$,

$$\mathrm{swapRegret} \le 2 \sum_{v \in \mathrm{im}(p)}
  \bigl|\#\{t : p_t = v \wedge y_t = \mathrm{true}\} - v \cdot \#\{t : p_t = v\}\bigr|.$$

## References

* R. Kleinberg, R. Paes Leme, J. Schneider, and Y. Teng, *U-Calibration: Forecasting for an
  Unknown Agent*, COLT (2023), arXiv:2307.00168, Theorem 12.
* D. P. Foster and R. V. Vohra, *Calibrated Learning and Correlated Equilibrium*, Games and
  Economic Behavior 21 (1997), 40–55.
-/

open scoped BigOperators

namespace MathlibExt.GameTheory.Regret

open scoped Classical in
/-- Best responding to binary forecasts with a fixed selector on a finite nonempty action set
has total swap regret at most twice the unnormalized ℓ₁ calibration error. The sum runs over
distinct observed forecast values; its two counts are the number of positive outcomes and the
number of rounds at that value. Deterministic play is represented by `Pi.single`, and utilities
are converted to losses by `1 - u`.

Source: R. Kleinberg, R. Paes Leme, J. Schneider, and Y. Teng, *U-Calibration: Forecasting for an
Unknown Agent*, COLT (2023), arXiv:2307.00168, Theorem 12. Rescaling its utilities from `[-1, 1]`
to `[0, 1]` halves regret and changes the constant from `4` to `2`. See also D. P. Foster and
R. V. Vohra, *Calibrated Learning and Correlated Equilibrium*, Games and Economic Behavior 21
(1997). -/
public theorem swapRegret_bestResponse_le_two_mul_calibrationError
    {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] {T : ℕ}
    (y : Fin T → Bool) (p : Fin T → ℝ) (u : A → Bool → ℝ) (best : ℝ → A)
    (hp : ∀ t, p t ∈ Set.Icc 0 1) (hu : ∀ a b, u a b ∈ Set.Icc 0 1)
    (hbest : ∀ v ∈ Finset.univ.image p, ∀ a,
      v * u a true + (1 - v) * u a false ≤
        v * u (best v) true + (1 - v) * u (best v) false) :
    swapRegret (fun t => Pi.single (best (p t)) 1) (fun t a => 1 - u a (y t)) ≤
      2 * ∑ v ∈ Finset.univ.image p,
        |((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ) -
          v * ((Finset.univ.filter fun t => p t = v).card : ℝ)| := by
  have _ := hp
  obtain ⟨δ, -, hδ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun δ : A → A =>
      ∑ t : Fin T, ∑ a : A, (Pi.single (best (p t)) (1 : ℝ) : A → ℝ) a * (1 - u (δ a) (y t)))
  simp only [swapRegret, expectedLoss]
  rw [hδ]
  have hsingle : ∀ (t : Fin T) (f : A → ℝ),
      ∑ a : A, (Pi.single (best (p t)) (1 : ℝ) : A → ℝ) a * f a = f (best (p t)) := fun t f => by
    rw [Finset.sum_eq_single (best (p t))]
    · simp
    · intro a _ ha
      simp [Pi.single_eq_of_ne ha]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hlhs :
      (∑ t : Fin T, ∑ a : A, (Pi.single (best (p t)) (1 : ℝ) : A → ℝ) a * (1 - u a (y t))) -
        ∑ t : Fin T, ∑ a : A, (Pi.single (best (p t)) (1 : ℝ) : A → ℝ) a * (1 - u (δ a) (y t)) =
      ∑ t : Fin T, (u (δ (best (p t))) (y t) - u (best (p t)) (y t)) := by
    simp_rw [hsingle, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  rw [hlhs, Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := p) (t := Finset.univ.image p)
    (fun t _ => Finset.mem_image_of_mem p (Finset.mem_univ t))]
  refine Finset.sum_le_sum fun v hv => ?_
  set S := Finset.univ.filter fun t : Fin T => p t = v
  set Strue := Finset.univ.filter fun t : Fin T => p t = v ∧ y t = true
  set Sfalse := Finset.univ.filter fun t : Fin T => p t = v ∧ y t = false
  have hdisj : Disjoint Strue Sfalse := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    have h1 := (Finset.mem_filter.mp ht1).2.2
    have h2 := (Finset.mem_filter.mp ht2).2.2
    rw [h1] at h2
    exact Bool.noConfusion h2
  have hunion : Strue ∪ Sfalse = S := by
    ext t
    simp only [Strue, Sfalse, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases y t <;> simp
  have hcard_add : (Strue.card : ℝ) + (Sfalse.card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast (Finset.card_union_of_disjoint hdisj).symm.trans (congrArg Finset.card hunion)
  set a₁ := best v
  set a₂ := δ (best v)
  have hfiber :
      ∑ t ∈ S, (u (δ (best (p t))) (y t) - u (best (p t)) (y t)) =
        (Strue.card : ℝ) * (u a₂ true - u a₁ true) +
          (Sfalse.card : ℝ) * (u a₂ false - u a₁ false) := by
    rw [← hunion, Finset.sum_union hdisj]
    congr 1
    · calc ∑ t ∈ Strue, (u (δ (best (p t))) (y t) - u (best (p t)) (y t))
          = ∑ _t ∈ Strue, (u a₂ true - u a₁ true) := by
            refine Finset.sum_congr rfl fun t ht => ?_
            obtain ⟨hpt, hyt⟩ := (Finset.mem_filter.mp ht).2
            rw [hpt, hyt]
        _ = (Strue.card : ℝ) * (u a₂ true - u a₁ true) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    · calc ∑ t ∈ Sfalse, (u (δ (best (p t))) (y t) - u (best (p t)) (y t))
          = ∑ _t ∈ Sfalse, (u a₂ false - u a₁ false) := by
            refine Finset.sum_congr rfl fun t ht => ?_
            obtain ⟨hpt, hyt⟩ := (Finset.mem_filter.mp ht).2
            rw [hpt, hyt]
        _ = (Sfalse.card : ℝ) * (u a₂ false - u a₁ false) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  rw [hfiber]
  have hdecomp :
      (Strue.card : ℝ) * (u a₂ true - u a₁ true) +
          (Sfalse.card : ℝ) * (u a₂ false - u a₁ false) =
        ((Strue.card : ℝ) - v * (S.card : ℝ)) *
            ((u a₂ true - u a₁ true) - (u a₂ false - u a₁ false)) +
          (S.card : ℝ) *
            ((v * u a₂ true + (1 - v) * u a₂ false) -
              (v * u a₁ true + (1 - v) * u a₁ false)) := by
    have hsf : (Sfalse.card : ℝ) = (S.card : ℝ) - (Strue.card : ℝ) := by linarith
    rw [hsf]
    ring
  rw [hdecomp]
  have hsecond :
      (S.card : ℝ) *
        ((v * u a₂ true + (1 - v) * u a₂ false) -
          (v * u a₁ true + (1 - v) * u a₁ false)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr (hbest v hv a₂))
  have hdiff_le : |(u a₂ true - u a₁ true) - (u a₂ false - u a₁ false)| ≤ 2 := by
    have h1 := hu a₂ true
    have h2 := hu a₁ true
    have h3 := hu a₂ false
    have h4 := hu a₁ false
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  have hfirst :
      ((Strue.card : ℝ) - v * (S.card : ℝ)) *
          ((u a₂ true - u a₁ true) - (u a₂ false - u a₁ false)) ≤
        2 * |(Strue.card : ℝ) - v * (S.card : ℝ)| := by
    calc ((Strue.card : ℝ) - v * (S.card : ℝ)) *
            ((u a₂ true - u a₁ true) - (u a₂ false - u a₁ false))
        ≤ |((Strue.card : ℝ) - v * (S.card : ℝ)) *
            ((u a₂ true - u a₁ true) - (u a₂ false - u a₁ false))| := le_abs_self _
      _ = |(Strue.card : ℝ) - v * (S.card : ℝ)| *
            |(u a₂ true - u a₁ true) - (u a₂ false - u a₁ false)| := abs_mul _ _
      _ ≤ |(Strue.card : ℝ) - v * (S.card : ℝ)| * 2 :=
            mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg _)
      _ = 2 * |(Strue.card : ℝ) - v * (S.card : ℝ)| := mul_comm _ _
  linarith

end MathlibExt.GameTheory.Regret
