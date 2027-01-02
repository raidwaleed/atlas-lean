/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GeneralizationBounds.FiniteClass
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniform stability implies generalization in expectation

An algorithm `A` maps a sample `S = (z₁, …, zₙ)` to a predictor `A(S)`. It is `ε`-uniformly stable
if replacing one example of the sample changes the loss at any test point by at most `ε`
(M. Hardt, B. Recht and Y. Singer, *Train faster, generalize better: stability of stochastic
gradient descent*, ICML 2016, arXiv:1509.01240, Definition 2.1; O. Bousquet and A. Elisseeff,
*Stability and generalization*, JMLR 2 (2002)). For an i.i.d. sample, the expected generalization
gap `E_S[R̂_S(A(S)) - R(A(S))]` is then at most `ε` in absolute value (Hardt–Recht–Singer,
Theorem 2.2). The proof exchanges a training example with a fresh one: replacing the `i`-th
coordinate of `S` by an independent `z ~ ν` leaves the law of the sample unchanged
(`map_update_prod_pi`).

Unlike uniform-convergence bounds over a class
(`measureReal_exists_abs_empiricalRisk_sub_risk_ge_le`, Rademacher complexity), the bound
involves only the algorithm's sensitivity to its sample, not the size or complexity of the class
of predictors it may output.

## Main definitions

- `IsUniformlyStable L A ε`: replace-one uniform stability of a (deterministic) algorithm.

## Main results

- `map_update_prod_pi`: replacing one coordinate of an i.i.d. sample by an independent copy
  preserves its law.
- `abs_integral_empiricalRisk_sub_risk_le`: uniform stability bounds the expected generalization
  gap, for a jointly measurable bounded loss.

## Hypotheses

The source states Theorem 2.2 without regularity hypotheses. Here the loss profile
`(S, z) ↦ L (A S) z` is assumed jointly measurable and bounded. Joint measurability makes the
evaluation of the loss at a training point, `S ↦ L (A S) (S i)`, measurable; boundedness makes every
expectation in the proof finite.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace CSLibExt.MachineLearning.GeneralizationBounds

variable {𝒵 H : Type*} [MeasurableSpace 𝒵]

/-- **Uniform stability.** An algorithm `A`, mapping a sample `S : Fin n → 𝒵` to a predictor
`A S`, is `ε`-uniformly stable for the loss `L` if for every sample `S`, every index `i`, every
replacement example `z'` and every test example `z`,
`L (A S') z - L (A S) z ≤ ε` where `S' = Function.update S i z'` is `S` with its `i`-th example
replaced by `z'`. The samples `S` and `S'` range over all pairs differing in at most one example,
so the one-sided bound also holds with the roles of `S` and `S'` exchanged.

Source: M. Hardt, B. Recht and Y. Singer, *Train faster, generalize better: stability of
stochastic gradient descent*, ICML 2016, arXiv:1509.01240, Definition 2.1, for an algorithm without
internal randomness (for a randomized algorithm, take `L (A S) z` to be the expected loss over the
internal randomness). -/
def IsUniformlyStable {n : ℕ} (L : H → 𝒵 → ℝ) (A : (Fin n → 𝒵) → H) (ε : ℝ) : Prop :=
  ∀ (S : Fin n → 𝒵) (i : Fin n) (z' z : 𝒵), L (A (Function.update S i z')) z - L (A S) z ≤ ε

/-- **Replace-one sampling preserves the law of an i.i.d. sample.** If `S ~ ν^{⊗n}` and `z ~ ν`
are independent, then the sample `Function.update S i z`, which is `S` with its `i`-th example
replaced by `z`, again has law `ν^{⊗n}`.

Source: the exchange step in the proof of Theorem 2.2 of M. Hardt, B. Recht and Y. Singer,
*Train faster, generalize better: stability of stochastic gradient descent*, ICML 2016,
arXiv:1509.01240 (the sample `S⁽ⁱ⁾` built from independent samples `S` and `S'`). -/
theorem map_update_prod_pi {n : ℕ} (ν : Measure 𝒵) [IsProbabilityMeasure ν] (i : Fin n) :
    ((Measure.pi fun _ : Fin n => ν).prod ν).map (fun p => Function.update p.1 i p.2) =
      Measure.pi fun _ : Fin n => ν := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (Fin n → 𝒵) × 𝒵 => Function.update p.1 i p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (Function.update s i Set.univ) ×ˢ s i := by
    ext ⟨S, z⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, Function.forall_update_iff _
      fun j x => x ∈ s j, Function.forall_update_iff s fun j t => S j ∈ t, Set.mem_univ, true_and]
    exact and_comm
  rw [hpre, Measure.prod_prod, Measure.pi_pi, mul_comm,
    ← Finset.mul_prod_erase Finset.univ (fun j => ν (s j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, measure_univ,
    one_mul]
  exact congrArg _ (Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])

/-- **Uniform stability implies generalization in expectation.** Let `ν` be a probability measure
on the example space, let `S ~ ν^{⊗n}` be an i.i.d. sample of size `n ≥ 1`, and let the algorithm
`A` be `ε`-uniformly stable (`IsUniformlyStable`) for a loss `L` such that `(S, z) ↦ L (A S) z` is
jointly measurable and bounded. Then the expected generalization gap is at most `ε`:
`|E_S[R̂_S(A(S)) - R(A(S))]| ≤ ε`, where `R̂_S = empiricalRisk L S` and `R = risk L ν`.

Source: M. Hardt, B. Recht and Y. Singer, *Train faster, generalize better: stability of
stochastic gradient descent*, ICML 2016, arXiv:1509.01240, Theorem 2.2 (stated there without
regularity hypotheses; joint measurability and boundedness of the loss are added here so that
every expectation is defined and finite), after O. Bousquet and A. Elisseeff, *Stability and
generalization*, JMLR 2 (2002). -/
theorem abs_integral_empiricalRisk_sub_risk_le {ν : Measure 𝒵} [IsProbabilityMeasure ν] {n : ℕ}
    [NeZero n] {L : H → 𝒵 → ℝ} {A : (Fin n → 𝒵) → H}
    (hmeas : Measurable fun p : (Fin n → 𝒵) × 𝒵 => L (A p.1) p.2) {M : ℝ}
    (hbdd : ∀ S z, |L (A S) z| ≤ M) {ε : ℝ} (hstab : IsUniformlyStable L A ε) :
    |∫ S, (empiricalRisk L S (A S) - risk L ν (A S)) ∂(Measure.pi fun _ : Fin n => ν)| ≤ ε := by
  set P : Measure (Fin n → 𝒵) := Measure.pi fun _ : Fin n => ν
  -- measurability of the loss at a training point and at a replaced sample
  have hdiag i : Measurable fun S : Fin n → 𝒵 => L (A S) (S i) :=
    hmeas.comp (measurable_id.prodMk (measurable_pi_apply i))
  have hrepl i : Measurable fun p : (Fin n → 𝒵) × 𝒵 => L (A (Function.update p.1 i p.2)) p.2 :=
    hmeas.comp (measurable_update'.prodMk measurable_snd)
  have hgQ : Integrable (fun p : (Fin n → 𝒵) × 𝒵 => L (A p.1) p.2) (P.prod ν) :=
    .of_bound hmeas.aestronglyMeasurable M (.of_forall fun p => hbdd _ _)
  have hrQ i : Integrable (fun p : (Fin n → 𝒵) × 𝒵 => L (A (Function.update p.1 i p.2)) p.2)
      (P.prod ν) := .of_bound (hrepl i).aestronglyMeasurable M (.of_forall fun p => hbdd _ _)
  have hdiagP i : Integrable (fun S : Fin n → 𝒵 => L (A S) (S i)) P :=
    .of_bound (hdiag i).aestronglyMeasurable M (.of_forall fun S => hbdd S (S i))
  -- the exchange step: the training-point loss has the same mean as the replaced-sample loss
  have hmap i : (P.prod ν).map (fun p => Function.update p.1 i p.2) = P := map_update_prod_pi ν i
  have hexch i : ∫ S, L (A S) (S i) ∂P =
      ∫ p, L (A (Function.update p.1 i p.2)) p.2 ∂(P.prod ν) := by
    conv_lhs => rw [← hmap i]
    rw [integral_map measurable_update'.aemeasurable (hdiag i).aestronglyMeasurable]
    simp
  -- pointwise two-sided stability
  have hterm i : |∫ p, L (A (Function.update p.1 i p.2)) p.2 ∂(P.prod ν) -
      ∫ p, L (A p.1) p.2 ∂(P.prod ν)| ≤ ε := by
    rw [← integral_sub (hrQ i) hgQ, ← Real.norm_eq_abs, ← mul_one ε,
      ← probReal_univ (μ := P.prod ν)]
    refine norm_integral_le_of_norm_le_const (.of_forall ?_)
    rintro ⟨S, z⟩
    have h := hstab (Function.update S i z) i (S i) z
    rw [Function.update_idem, Function.update_eq_self] at h
    exact abs_le.2 ⟨by linarith, hstab S i z z⟩
  have hdecomp : ∫ S, (empiricalRisk L S (A S) - risk L ν (A S)) ∂P =
      (1 / n : ℝ) * ∑ i, (∫ p, L (A (Function.update p.1 i p.2)) p.2 ∂(P.prod ν) -
        ∫ p, L (A p.1) p.2 ∂(P.prod ν)) := by
    simp only [empiricalRisk, risk]
    rw [integral_sub ((integrable_finsetSum _ fun i _ => hdiagP i).const_mul _)
      hgQ.integral_prod_left, integral_const_mul, integral_finsetSum _ fun i _ => hdiagP i,
      ← integral_prod _ hgQ]
    simp [hexch, mul_sub, NeZero.ne n]
  rw [hdecomp, abs_mul, abs_of_nonneg (by positivity), one_div_mul_eq_div]
  refine div_le_of_le_mul₀ (by positivity) ((abs_nonneg _).trans (hterm 0)) ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hterm i).trans_eq ?_)
  simp [mul_comm]

end CSLibExt.MachineLearning.GeneralizationBounds
