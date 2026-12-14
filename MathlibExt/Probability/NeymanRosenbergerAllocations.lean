/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Neyman and Rosenberger optimal binary-trial allocations

For a two-arm binary-response clinical trial with arm success probabilities $p_A, p_B \in (0, 1)$
and failure probabilities $q_A = 1 - p_A$, $q_B = 1 - p_B$, the asymptotic Wald variance of the
difference in sample proportions at treatment-A allocation $\rho \in (0, 1)$ is
$$V(\rho) = \frac{p_A q_A}{\rho} + \frac{p_B q_B}{1 - \rho},$$
and the expected-failure objective at fixed Wald variance is proportional to
$$F(\rho) = (\rho q_A + (1 - \rho) q_B) V(\rho).$$
This module proves `neyman_rosenberger_optimal_allocations`: strict convexity of $V$ on $(0, 1)$,
exact uniqueness of the Neyman minimizer $\rho_N = \sqrt{p_A q_A} / (\sqrt{p_A q_A} + \sqrt{p_B
q_B})$ and the Rosenberger minimizer $\rho_R = \sqrt{p_A} / (\sqrt{p_A} + \sqrt{p_B})$ via
algebraic sum-of-squares identities, the ordering $\rho_R > 1/2 \iff p_A > p_B$, and the
sample-size and expected-failure identities for every variance bound $v_0 > 0$.

## References

* W. F. Rosenberger, N. Stallard, A. Ivanova, C. N. Harper, and M. L. Ricks, *Optimal adaptive
  designs for binary response trials*, Biometrics 57(3) (2001), 909–913, Section 2.
* F. Hu and W. F. Rosenberger, *The Theory of Response-Adaptive Randomization in Clinical Trials*,
  Wiley (2006), Chapter 2.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Probability.NeymanRosenbergerAllocationsWanted

private lemma strictConvexOn_div_Ioo (a : ℝ) (ha : 0 < a) :
    StrictConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (fun ρ => a / ρ) := by
  refine ⟨convex_Ioo 0 1, ?_⟩
  intro x hx y hy hxy t s ht hs hts
  have htx : 0 < t * x + s * y := by nlinarith [hx.1, hy.1]
  have hdiff : t * (a / x) + s * (a / y) - a / (t * x + s * y) =
      a * t * s * (x - y) ^ 2 / (x * y * (t * x + s * y)) := by
    have hx0 : x ≠ 0 := ne_of_gt hx.1
    have hy0 : y ≠ 0 := ne_of_gt hy.1
    have htx0 : t * x + s * y ≠ 0 := ne_of_gt htx
    field_simp
    have hs_eq : s = 1 - t := by linarith
    subst hs_eq
    ring
  have hpos : 0 < a * t * s * (x - y) ^ 2 / (x * y * (t * x + s * y)) := by
    have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
    have hnum : 0 < a * t * s * (x - y) ^ 2 := by positivity
    have hden : 0 < x * y * (t * x + s * y) := by
      have hx1 : 0 < x := hx.1
      have hy1 : 0 < y := hy.1
      positivity
    exact div_pos hnum hden
  simp only [smul_eq_mul]
  linarith

private lemma strictConvexOn_div_one_sub_Ioo (b : ℝ) (hb : 0 < b) :
    StrictConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (fun ρ => b / (1 - ρ)) := by
  refine ⟨convex_Ioo 0 1, ?_⟩
  intro x hx y hy hxy t s ht hs hts
  have hx' : 0 < 1 - x := sub_pos.mpr hx.2
  have hy' : 0 < 1 - y := sub_pos.mpr hy.2
  have h1 : 1 - (t * x + s * y) = t * (1 - x) + s * (1 - y) := by linarith
  have htx' : 0 < 1 - (t * x + s * y) := by rw [h1]; nlinarith
  have hdiff : t * (b / (1 - x)) + s * (b / (1 - y)) - b / (1 - (t * x + s * y)) =
      b * t * s * (x - y) ^ 2 / ((1 - x) * (1 - y) * (1 - (t * x + s * y))) := by
    have hx0 : 1 - x ≠ 0 := ne_of_gt hx'
    have hy0 : 1 - y ≠ 0 := ne_of_gt hy'
    have htx0 : 1 - (t * x + s * y) ≠ 0 := ne_of_gt htx'
    field_simp
    have hs_eq : s = 1 - t := by linarith
    subst hs_eq
    ring
  have hpos : 0 < b * t * s * (x - y) ^ 2 / ((1 - x) * (1 - y) * (1 - (t * x + s * y))) := by
    have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
    have hnum : 0 < b * t * s * (x - y) ^ 2 := by positivity
    have hden : 0 < (1 - x) * (1 - y) * (1 - (t * x + s * y)) := by positivity
    exact div_pos hnum hden
  simp only [smul_eq_mul]
  linarith

private lemma ratio_mem_Ioo {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    u / (u + v) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨div_pos hu (add_pos hu hv), (div_lt_one (add_pos hu hv)).mpr (lt_add_of_pos_right u hv)⟩

/-- **Neyman and Rosenberger optimal binary-trial allocations.** For success probabilities
`pA, pB ∈ (0, 1)`, put `qA = 1 - pA`, `qB = 1 - pB`,
`V ρ = pA * qA / ρ + pB * qB / (1 - ρ)` and
`F ρ = (ρ * qA + (1 - ρ) * qB) * V ρ`.
On `(0, 1)`, `V` is strictly convex and has the unique global minimizer
`ρN = √(pA * qA) / (√(pA * qA) + √(pB * qB))`.
The unique global minimizer of `F` is
`ρR = √pA / (√pA + √pB)`, and `ρR > 1 / 2` if and only if `pA > pB`.
Both minimizers belong to `(0, 1)`.
For every positive variance bound `v₀` and interior allocation `ρ`, the real-valued
sample size `n = V ρ / v₀` is positive, satisfies `V ρ / n = v₀`, and has expected
failures `n * (ρ * qA + (1 - ρ) * qB) = F ρ / v₀`.
Fixed power is interpreted through this Wald variance surrogate.

Source: W. F. Rosenberger, N. Stallard, A. Ivanova, C. N. Harper, and M. L. Ricks,
"Optimal adaptive designs for binary response trials", Biometrics 57(3) (2001),
909–913, Section 2, https://doi.org/10.1111/j.0006-341X.2001.00909.x.

Source: F. Hu and W. F. Rosenberger, The Theory of Response-Adaptive Randomization in
Clinical Trials, Wiley (2006), Chapter 2, https://doi.org/10.1002/047005588X. -/
public theorem neyman_rosenberger_optimal_allocations
    (pA pB : ℝ) (hpA : pA ∈ Set.Ioo 0 1) (hpB : pB ∈ Set.Ioo 0 1) :
    let qA := 1 - pA
    let qB := 1 - pB
    let V : ℝ → ℝ := fun ρ => pA * qA / ρ + pB * qB / (1 - ρ)
    let F : ℝ → ℝ := fun ρ => (ρ * qA + (1 - ρ) * qB) * V ρ
    let ρN := Real.sqrt (pA * qA) / (Real.sqrt (pA * qA) + Real.sqrt (pB * qB))
    let ρR := Real.sqrt pA / (Real.sqrt pA + Real.sqrt pB)
    StrictConvexOn ℝ (Set.Ioo 0 1) V ∧
    (ρN ∈ Set.Ioo 0 1 ∧ IsMinOn V (Set.Ioo 0 1) ρN ∧
      ∀ ρ ∈ Set.Ioo 0 1, V ρ = V ρN ↔ ρ = ρN) ∧
    (ρR ∈ Set.Ioo 0 1 ∧ IsMinOn F (Set.Ioo 0 1) ρR ∧
      ∀ ρ ∈ Set.Ioo 0 1, F ρ = F ρR ↔ ρ = ρR) ∧
    ((1 : ℝ) / 2 < ρR ↔ pB < pA) ∧
    ∀ v₀ : ℝ, 0 < v₀ → ∀ ρ ∈ Set.Ioo 0 1,
      let n := V ρ / v₀
      0 < n ∧ V ρ / n = v₀ ∧ n * (ρ * qA + (1 - ρ) * qB) = F ρ / v₀ := by
  intro qA qB V F ρN ρR
  have hqA : 0 < qA := sub_pos.mpr hpA.2
  have hqB : 0 < qB := sub_pos.mpr hpB.2
  have hpqA : 0 < pA * qA := mul_pos hpA.1 hqA
  have hpqB : 0 < pB * qB := mul_pos hpB.1 hqB
  have hsA : 0 < Real.sqrt (pA * qA) := Real.sqrt_pos.mpr hpqA
  have hsB : 0 < Real.sqrt (pB * qB) := Real.sqrt_pos.mpr hpqB
  have hspA : 0 < Real.sqrt pA := Real.sqrt_pos.mpr hpA.1
  have hspB : 0 < Real.sqrt pB := Real.sqrt_pos.mpr hpB.1
  have hsqA : Real.sqrt (pA * qA) ^ 2 = pA * qA := Real.sq_sqrt hpqA.le
  have hsqB : Real.sqrt (pB * qB) ^ 2 = pB * qB := Real.sq_sqrt hpqB.le
  have hsqpA : Real.sqrt pA ^ 2 = pA := Real.sq_sqrt hpA.1.le
  have hsqpB : Real.sqrt pB ^ 2 = pB := Real.sq_sqrt hpB.1.le
  -- 1. Strict convexity of V on (0, 1)
  have hV_sc : StrictConvexOn ℝ (Set.Ioo 0 1) V :=
    (strictConvexOn_div_Ioo (pA * qA) hpqA).add (strictConvexOn_div_one_sub_Ioo (pB * qB) hpqB)
  -- 2. Neyman minimizer ρN
  have hρN_mem : ρN ∈ Set.Ioo (0 : ℝ) 1 := ratio_mem_Ioo hsA hsB
  have hV_ρN : V ρN = (Real.sqrt (pA * qA) + Real.sqrt (pB * qB)) ^ 2 := by
    have hsum : Real.sqrt (pA * qA) + Real.sqrt (pB * qB) ≠ 0 := ne_of_gt (add_pos hsA hsB)
    have h1m : 1 - ρN = Real.sqrt (pB * qB) / (Real.sqrt (pA * qA) + Real.sqrt (pB * qB)) := by
      dsimp only [ρN]; field_simp; ring
    dsimp only [V]
    rw [h1m]
    dsimp only [ρN]
    have hsA0 : Real.sqrt (pA * qA) ≠ 0 := ne_of_gt hsA
    have hsB0 : Real.sqrt (pB * qB) ≠ 0 := ne_of_gt hsB
    field_simp
    ring_nf
    rw [hsqA, hsqB]
    ring
  have hV_sub : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
      V ρ - V ρN = ((1 - ρ) * Real.sqrt (pA * qA) - ρ * Real.sqrt (pB * qB)) ^ 2 /
        (ρ * (1 - ρ)) := by
    intro ρ hρ
    rw [hV_ρN]
    dsimp only [V]
    have hρ0 : ρ ≠ 0 := ne_of_gt hρ.1
    have h1ρ0 : 1 - ρ ≠ 0 := ne_of_gt (sub_pos.mpr hρ.2)
    field_simp
    ring_nf
    rw [hsqA, hsqB]
    ring
  have hV_min : IsMinOn V (Set.Ioo 0 1) ρN := by
    intro ρ hρ
    have hden : 0 < ρ * (1 - ρ) := mul_pos hρ.1 (sub_pos.mpr hρ.2)
    have hnn : 0 ≤ V ρ - V ρN := by
      rw [hV_sub ρ hρ]
      exact div_nonneg (sq_nonneg _) hden.le
    exact sub_nonneg.mp hnn
  have hV_uniq : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, V ρ = V ρN ↔ ρ = ρN := by
    intro ρ hρ
    constructor
    · intro heq
      have hden : ρ * (1 - ρ) ≠ 0 := ne_of_gt (mul_pos hρ.1 (sub_pos.mpr hρ.2))
      have h0 : ((1 - ρ) * Real.sqrt (pA * qA) - ρ * Real.sqrt (pB * qB)) ^ 2 = 0 := by
        have hsub := hV_sub ρ hρ
        rw [heq, sub_self] at hsub
        exact (div_eq_zero_iff.mp hsub.symm).resolve_right hden
      have hlin : (1 - ρ) * Real.sqrt (pA * qA) = ρ * Real.sqrt (pB * qB) :=
        sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
      have hsum : Real.sqrt (pA * qA) + Real.sqrt (pB * qB) ≠ 0 := ne_of_gt (add_pos hsA hsB)
      dsimp only [ρN]
      field_simp
      linarith
    · rintro rfl; rfl
  -- 3. Rosenberger minimizer ρR
  have hρR_mem : ρR ∈ Set.Ioo (0 : ℝ) 1 := ratio_mem_Ioo hspA hspB
  have hF_ρR : F ρR = pA * qA ^ 2 + pB * qB ^ 2 +
      2 * qA * qB * Real.sqrt pA * Real.sqrt pB := by
    have hsum : Real.sqrt pA + Real.sqrt pB ≠ 0 := ne_of_gt (add_pos hspA hspB)
    have h1m : 1 - ρR = Real.sqrt pB / (Real.sqrt pA + Real.sqrt pB) := by
      dsimp only [ρR]; field_simp; ring
    dsimp only [F, V]
    rw [h1m]
    dsimp only [ρR]
    have hspA0 : Real.sqrt pA ≠ 0 := ne_of_gt hspA
    have hspB0 : Real.sqrt pB ≠ 0 := ne_of_gt hspB
    field_simp
    ring_nf
    rw [hsqpA, hsqpB]
    ring
  have hF_sub : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
      F ρ - F ρR = qA * qB * ((1 - ρ) * Real.sqrt pA - ρ * Real.sqrt pB) ^ 2 /
        (ρ * (1 - ρ)) := by
    intro ρ hρ
    rw [hF_ρR]
    dsimp only [F, V]
    have hρ0 : ρ ≠ 0 := ne_of_gt hρ.1
    have h1ρ0 : 1 - ρ ≠ 0 := ne_of_gt (sub_pos.mpr hρ.2)
    field_simp
    ring_nf
    rw [hsqpA, hsqpB]
    ring
  have hF_min : IsMinOn F (Set.Ioo 0 1) ρR := by
    intro ρ hρ
    have hden : 0 < ρ * (1 - ρ) := mul_pos hρ.1 (sub_pos.mpr hρ.2)
    have hnn : 0 ≤ F ρ - F ρR := by
      rw [hF_sub ρ hρ]
      exact div_nonneg (mul_nonneg (mul_pos hqA hqB).le (sq_nonneg _)) hden.le
    exact sub_nonneg.mp hnn
  have hF_uniq : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, F ρ = F ρR ↔ ρ = ρR := by
    intro ρ hρ
    constructor
    · intro heq
      have hden : ρ * (1 - ρ) ≠ 0 := ne_of_gt (mul_pos hρ.1 (sub_pos.mpr hρ.2))
      have hq0 : qA * qB ≠ 0 := ne_of_gt (mul_pos hqA hqB)
      have h0 : ((1 - ρ) * Real.sqrt pA - ρ * Real.sqrt pB) ^ 2 = 0 := by
        have hsub := hF_sub ρ hρ
        rw [heq, sub_self] at hsub
        have hmul := (div_eq_zero_iff.mp hsub.symm).resolve_right hden
        exact (mul_eq_zero.mp hmul).resolve_left hq0
      have hlin : (1 - ρ) * Real.sqrt pA = ρ * Real.sqrt pB :=
        sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
      have hsum : Real.sqrt pA + Real.sqrt pB ≠ 0 := ne_of_gt (add_pos hspA hspB)
      dsimp only [ρR]
      field_simp
      linarith
    · rintro rfl; rfl
  -- 4. Ordering: 1/2 < ρR ↔ pB < pA
  have hord : (1 : ℝ) / 2 < ρR ↔ pB < pA := by
    have hsum : 0 < Real.sqrt pA + Real.sqrt pB := add_pos hspA hspB
    have hstep : (1 : ℝ) / 2 < ρR ↔ Real.sqrt pB < Real.sqrt pA := by
      dsimp only [ρR]
      rw [div_lt_div_iff₀ (by norm_num) hsum]
      constructor <;> intro h <;> linarith
    rw [hstep, Real.sqrt_lt_sqrt_iff hpB.1.le]
  -- 5. Sample size & expected failures
  refine ⟨hV_sc, ⟨hρN_mem, hV_min, hV_uniq⟩, ⟨hρR_mem, hF_min, hF_uniq⟩, hord, ?_⟩
  intro v₀ hv₀ ρ hρ
  have hVpos : 0 < V ρ := add_pos (div_pos hpqA hρ.1) (div_pos hpqB (sub_pos.mpr hρ.2))
  refine ⟨div_pos hVpos hv₀, ?_, ?_⟩
  · have hV0 : V ρ ≠ 0 := ne_of_gt hVpos
    have hv0 : v₀ ≠ 0 := ne_of_gt hv₀
    field_simp
  · dsimp only [F]
    ring

end WantedExt.Probability.NeymanRosenbergerAllocationsWanted
