/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.LactateControlDependence.ElasticBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A velocity estimate at fixed time, uniform in the elastic coefficients -/

namespace Domains.Biology.CancerGenomics.LactateDamageControl.C2Domain

open MeasureTheory Set Filter
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.KornZero
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl
  (Tensor2 Tensor4 contract frobSq apply4)

variable {d : ℕ} {D : C2Domain d} {G H : E d → Tensor2 d}
  {A : Tensor4 d} {v f : E d → Fin d → ℝ}
local notation "μ" => volume.restrict D.carrier

private theorem coercive {α : ℝ} (hα : 0 < α)
    (ha : ∀ X : Tensor2 d, (∀ i j, X i j = X j i) → α * contract X X ≤ contract (apply4 A X) X)
    (X Y : Tensor2 d) :
    α ^ 2 * frobSq (symPart X) ≤ 2 * α * contract (apply4 A (symPart X) + Y) (symPart X) +
      frobSq Y := by
  let Z := symPart X
  have h₁ := mul_le_mul_of_nonneg_left (ha Z (symPart_symm X)) hα.le
  have h₂ : 0 ≤ α ^ 2 * contract Z Z + 2 * α * contract Y Z + contract Y Y := by
    simp only [contract, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    nlinarith only [sq_nonneg (α * Z i j + Y i j)]
  have he (B : Tensor2 d) : contract (B + Y) Z = contract B Z + contract Y Z := by
    simp only [contract, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  change α ^ 2 * contract Z Z ≤ 2 * α * contract (apply4 A Z + Y) Z + contract Y Y
  rw [he]
  linarith only [h₁, h₂]

private theorem body_bound (h : D.VelocitySlice A v G H f) (α P : ℝ) :
    8 * P * α * (∫ x, ∑ i, f x i * v x i ∂μ) ≤
      α ^ 2 * (∫ x, ∑ i, v x i ^ 2 ∂μ) + 16 * P ^ 2 * (∫ x, ∑ i, f x i ^ 2 ∂μ) := by
  have hi : Integrable (fun x => ∑ i, f x i * v x i) μ :=
    integrable_finsetSum _ fun i _ => (h.force i).integrable_mul (h.vel i)
  have hv : Integrable (fun x => ∑ i, v x i ^ 2) μ :=
    integrable_finsetSum _ fun i _ => (h.vel i).integrable_sq
  have hf : Integrable (fun x => ∑ i, f x i ^ 2) μ :=
    integrable_finsetSum _ fun i _ => (h.force i).integrable_sq
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hv.const_mul _) (hf.const_mul _)]
  apply integral_mono (hi.const_mul _) ((hv.const_mul _).add (hf.const_mul _))
  intro x
  simp only [Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith only [sq_nonneg (α * v x i - 4 * P * f x i)]

private theorem stress_bound {α : ℝ} (hα : 0 < α)
    (ha : ∀ X : Tensor2 d, (∀ i j, X i j = X j i) → α * contract X X ≤ contract (apply4 A X) X)
    (h : D.VelocitySlice A v G H f) :
    α ^ 2 * (∫ x, frobSq (G x) ∂μ) ≤ 4 * α * (∫ x, ∑ i, f x i * v x i ∂μ) +
      2 * ∫ x, frobSq (H x) ∂μ := by
  have hk : (∫ x, frobSq (G x) ∂μ) ≤ 2 * ∫ x, frobSq (symPart (G x)) ∂μ := by
    simpa only [frobSq, contract, symPart, sq] using korn (G := fun i j x => G x i j)
      (u := fun i x => v x i) h.grad h.weak h.trace
  have hg : Integrable (fun x => frobSq (symPart (G x))) μ :=
    h.grad.symPart_mem.contract_mem h.grad.symPart_mem
  have hy : Integrable (fun x => frobSq (H x)) μ := h.stress.contract_mem h.stress
  have hw := h.total.contract_mem h.grad.symPart_mem
  have he := integral_mono (hg.const_mul (α ^ 2)) ((hw.const_mul (2 * α)).add hy)
    (fun x => coercive hα ha (G x) (H x))
  rw [integral_const_mul, integral_add' (hw.const_mul _) hy, integral_const_mul,
    h.test_self] at he
  linarith only [he, mul_le_mul_of_nonneg_left hk (sq_nonneg α)]

private theorem vel_bound (h : D.VelocitySlice A v G H f) (hd : 0 < d)
    {R : ℝ} (hr : 0 ≤ R) (hb : ∀ x ∈ D.carrier, ‖x‖ ≤ R) :
    (∫ x, ∑ i, v x i ^ 2 ∂μ) ≤ 4 * R ^ 2 * ∫ x, frobSq (G x) ∂μ := by
  let j : Fin d := ⟨0, hd⟩
  have hG (i k) : Integrable (fun x => G x i k ^ 2) μ := (h.grad i k).integrable_sq
  have hv (i) : Integrable (fun x => v x i ^ 2) μ := (h.vel i).integrable_sq
  simp only [frobSq, contract, ← sq]
  rw [integral_finsetSum _ (fun i _ => hv i), integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun k _ => hG i k)), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [integral_finsetSum _ fun k _ => hG i k]
  refine (poincare D.isOpen hr hb (h.vel i) (G := fun k x => G x i k)
    (h.grad i) (h.weak i) (h.trace i) j).trans ?_
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun k => ∫ x, G x i k ^ 2 ∂μ) (fun _ _ => integral_nonneg fun _ => sq_nonneg _)
    (Finset.mem_univ j)) (by positivity)

/-- In positive dimension, for a model domain and a strictly positive definite viscosity
tensor, a single positive constant bounds the sum of the squared norms of the velocity and
its full gradient by the sum of the squared norms of the body force and the elastic stress
for every velocity slice. All matrix norms here are Frobenius norms. -/
public theorem velocity_bound (D : C2Domain d) (hd : 0 < d) (hA : IsStrictlyPosDefTensor A) :
    ∃ K > (0 : ℝ), ∀ {v : E d → Fin d → ℝ} {G H : E d → Tensor2 d} {f : E d → Fin d → ℝ},
      D.VelocitySlice A v G H f →
      (∫ x in D.carrier, ∑ i, v x i ^ 2) + (∫ x in D.carrier, frobSq (G x)) ≤
      K * ((∫ x in D.carrier, ∑ i, f x i ^ 2) + ∫ x in D.carrier, frobSq (H x)) := by
  obtain ⟨α, hα, ha⟩ := hA
  obtain ⟨R, hr, hb⟩ := D.isBounded.subset_ball_lt 0 0
  let P := 4 * R ^ 2
  have hp : 0 < P := by unfold P; positivity
  let K := (16 * P ^ 2 + 4 * P) / (P * α ^ 2)
  have hk : 0 < K := by unfold K; positivity
  refine ⟨(1 + P) * K, by positivity, ?_⟩
  intro v G H f h
  let V := ∫ x in D.carrier, ∑ i, v x i ^ 2
  let W := ∫ x in D.carrier, frobSq (G x)
  let F := ∫ x in D.carrier, ∑ i, f x i ^ 2
  let U := ∫ x in D.carrier, frobSq (H x)
  have hv : V ≤ P * W := vel_bound h hd hr.le fun x hx => by
    simpa only [Metric.mem_ball, dist_zero_right] using (Metric.mem_ball.mp (hb hx)).le
  have hF : 0 ≤ F := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hU : 0 ≤ U := integral_nonneg fun _ => contract_self_nonneg _
  have hw : W ≤ K * (F + U) := by
    unfold K
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h₁ := mul_le_mul_of_nonneg_left (stress_bound hα ha h) hp.le
    have h₂ := body_bound h α P
    have h₃ := mul_le_mul_of_nonneg_left hv (sq_nonneg α)
    change W * _ ≤ _
    linarith only [h₁, h₂, h₃, mul_nonneg hp.le hF, mul_nonneg (sq_nonneg P) hU]
  change V + W ≤ (1 + P) * K * (F + U)
  linarith only [hv, hw, mul_le_mul_of_nonneg_left hw hp.le]

end Domains.Biology.CancerGenomics.LactateDamageControl.C2Domain
