/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Sphere.SuspensionQuotientMap

public section

open Metric

noncomputable section

namespace AlgebraicTopology

private theorem norm_sq_eq_finAdd (m : ℕ)
    (z : EuclideanSpace ℝ (Fin ((m + 1) + 1))) :
    ‖z‖ ^ 2 = ‖(EuclideanSpace.finAddEquivProd z).1‖ ^ 2 +
      |(EuclideanSpace.finAddEquivProd z).2 (0 : Fin 1)| ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rw [Fin.sum_univ_add]
  simp [EuclideanSpace.finAddEquivProd, EuclideanSpace.sumEquivProd,
    PiLp.norm_sq_eq_of_L2]

theorem sphereSuspensionQuotientMap_eq (m : ℕ)
    (p q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × unitInterval)
    (h : sphereSuspensionQuotientMap m p = sphereSuspensionQuotientMap m q) :
    p.2 = q.2 ∧ (p.2 = 0 ∨ p.2 = 1 ∨ p.1 = q.1) := by
  have hlast : 2 * p.2.1 - 1 = 2 * q.2.1 - 1 := by
    have h' := congrArg
      (fun z => (EuclideanSpace.finAddEquivProd z.1).2 (0 : Fin 1)) h
    simpa [sphereSuspensionQuotientMap] using h'
  have htval : p.2.1 = q.2.1 := by linarith
  have ht : p.2 = q.2 := Subtype.ext htval
  refine ⟨ht, ?_⟩
  rcases eq_or_ne p.2 (0 : unitInterval) with hp0 | hp0
  · exact Or.inl hp0
  rcases eq_or_ne p.2 (1 : unitInterval) with hp1 | hp1
  · exact Or.inr (Or.inl hp1)
  · right
    right
    have htpos : 0 < p.2.1 := lt_of_le_of_ne p.2.2.1 (by
      intro hz
      apply hp0
      apply Subtype.ext
      exact hz.symm)
    have htlt : p.2.1 < 1 := lt_of_le_of_ne p.2.2.2 (by
      intro h1
      apply hp1
      apply Subtype.ext
      exact h1)
    have hrad : 0 < p.2.1 * (1 - p.2.1) :=
      mul_pos htpos (sub_pos.mpr htlt)
    have hscale : 2 * Real.sqrt (p.2.1 * (1 - p.2.1)) ≠ 0 := by positivity
    have hfirst := congrArg
      (fun z => (EuclideanSpace.finAddEquivProd z.1).1) h
    have hsmul :
        (2 * Real.sqrt (p.2.1 * (1 - p.2.1))) • p.1.1 =
          (2 * Real.sqrt (p.2.1 * (1 - p.2.1))) • q.1.1 := by
      have hfirst' :
          (fun i => 2 * Real.sqrt (p.2.1 * (1 - p.2.1)) * p.1.1.ofLp i) =
            (fun i => 2 * Real.sqrt (q.2.1 * (1 - q.2.1)) * q.1.1.ofLp i) := by
        simpa [sphereSuspensionQuotientMap] using hfirst
      rw [← ht] at hfirst'
      apply PiLp.ext
      exact congrFun hfirst'
    apply Subtype.ext
    exact smul_right_injective _ hscale hsmul

open scoped Pointwise in
private theorem sphereSuspensionQuotientMap_surjective (m : ℕ) :
    Function.Surjective (sphereSuspensionQuotientMap m) := by
  intro z
  let e := EuclideanSpace.finAddEquivProd (n := m + 1) (m := 1) (𝕜 := ℝ)
  let y : EuclideanSpace ℝ (Fin (m + 1)) := (e z.1).1
  let a : ℝ := (e z.1).2 (0 : Fin 1)
  have hsum : ‖y‖ ^ 2 + a ^ 2 = 1 := by
    simpa [e, y, a] using (norm_sq_eq_finAdd m z.1).symm
  have haLower : -1 ≤ a := by nlinarith [sq_nonneg ‖y‖]
  have haUpper : a ≤ 1 := by nlinarith [sq_nonneg ‖y‖]
  let t : unitInterval := ⟨(a + 1) / 2, by linarith, by linarith⟩
  have hscale : 2 * Real.sqrt (t.1 * (1 - t.1)) = ‖y‖ := by
    have hsqrtSq := Real.sq_sqrt (mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2))
    dsimp only [t] at hsqrtSq ⊢
    nlinarith [norm_nonneg y, Real.sqrt_nonneg ((a + 1) / 2 * (1 - (a + 1) / 2))]
  obtain ⟨x, hx, hxy⟩ : y ∈ ‖y‖ • Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
    simp [smul_sphere]
  refine ⟨(⟨x, hx⟩, t), Subtype.ext (e.symm_apply_eq.mpr (Prod.ext ?_ ?_))⟩
  · exact (congrArg (· • x) hscale).trans hxy
  · ext i
    fin_cases i
    change 2 * ((a + 1) / 2) - 1 = a
    ring

theorem sphereSuspensionQuotientMap_isQuotientMap (m : ℕ) :
    Topology.IsQuotientMap (sphereSuspensionQuotientMap m) :=
  Topology.IsQuotientMap.of_surjective_continuous
    (sphereSuspensionQuotientMap_surjective m)
    (sphereSuspensionQuotientMap m).continuous

end AlgebraicTopology
