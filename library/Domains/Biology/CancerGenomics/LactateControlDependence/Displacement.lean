/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.LactateControlDependence.Mechanics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bounds for the displacement primitive

The initial displacement gradient is fixed once for all solutions. In a difference it
cancels, and no assumption about pointwise initial values of the chosen gradients is needed.
-/

namespace Domains.Biology.CancerGenomics.LactateDamageControl.Model

open MeasureTheory Set Filter Topology C2Domain
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.TimePrimitive

variable {d : ℕ} {P : Model d} {χ χ' : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)}
  {s s' : State d}
local notation "μ" => volume.restrict P.dom.carrier
local notation "ν" => volume.restrict (Ioc 0 P.T)

private theorem initial_gradient (hP : P.Hypotheses) :
    ∃ G : Fin d → Fin d → E d → ℝ, (∀ i j, MemLp (G i j) 2 μ) ∧
      ∀ {χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)} {s : State d}, P.IsWeakSolution χ s →
      ∀ᵐ t ∂ν, ∀ i j, ∀ᵐ x ∂μ, s.Du i j t x = G i j x + ∫ r in Ioc 0 t, s.Dw i j r x := by
  choose G hg using fun i => (hP.u₀_mem i).2.2
  refine ⟨G, fun i j => ((hg i).1 j).1, ?_⟩
  intro χ s hs
  exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    (hs.u_time i).partial (hP.u₀_mem i).2.1 ((hg i).1 j).1 ((hg i).1 j).2
      (hs.u_grad i j) (hs.w_grad i j)

private theorem sum_bound {U W : Fin d → Fin d → ℝ → E d → ℝ} {t : ℝ} (ht : t ∈ Ioc 0 P.T)
    (hW : ∀ i j, OnCylinder μ P.T (W i j)) {B : Fin d → Fin d → ℝ} {C : ℝ}
    (h : ∀ i j, P.dom.mass (U i j) t ≤ B i j + C * ∫ r in Ioc 0 t, P.dom.mass (W i j) r) :
    P.dom.matrixMass U t ≤ (∑ i, ∑ j, B i j) + C * ∫ r in Ioc 0 t, P.dom.matrixMass W r := by
  have h₁ (i) : (∫ r in Ioc 0 t, P.dom.gradientMass (W i) r) =
      ∑ j, ∫ r in Ioc 0 t, P.dom.mass (W i j) r :=
    integral_finsetSum _ fun j _ => mass_integrable (hW i j) ht.2
  have h₂ : (∫ r in Ioc 0 t, P.dom.matrixMass W r) =
      ∑ i, ∫ r in Ioc 0 t, P.dom.gradientMass (W i) r :=
    integral_finsetSum _ fun i _ => gradientMass_integrable (hW i) ht.2
  simp only [h₂, h₁, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j

/-- For a model satisfying (H1)–(H9), the squared spatial norm of the displacement
gradient of any weak solution is bounded at almost every time by a fixed nonnegative
constant plus `2T` times the accumulated squared norm of the velocity gradient. -/
public theorem displacement_bound (hP : P.Hypotheses) : ∃ B ≥ (0 : ℝ),
    ∀ {χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)} {s : State d}, P.IsWeakSolution χ s →
    ∀ᵐ t ∂ν, P.dom.matrixMass s.Du t ≤ B + 2 * P.T * ∫ r in Ioc 0 t, P.dom.matrixMass s.Dw r := by
  obtain ⟨G, hG, h⟩ := initial_gradient hP
  let A (i j) := 2 * ∫ x, G i j x ^ 2 ∂μ
  refine ⟨∑ i, ∑ j, A i j, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _), ?_⟩
  intro χ s hs
  have hw (i j) := (hs.w_grad i j).data.2.1
  filter_upwards [h hs, ae_restrict_mem measurableSet_Ioc,
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => slices (hs.u_grad i j).data.2.1]
    with t ht ht' hu
  refine sum_bound ht' hw ?_
  intro i j
  obtain ⟨hm, hb⟩ := primitive_bound (hw i j) (Ioc_subset_Icc_self ht')
  have h₁ : P.dom.mass (s.Du i j) t ≤ A i j +
      2 * (∫ x, (∫ r in Ioc 0 t, s.Dw i j r x) ^ 2 ∂μ) := by
    unfold mass A
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hG i j).integrable_sq.const_mul 2) (hm.integrable_sq.const_mul 2)]
    apply integral_mono_ae (hu i j).integrable_sq
      (((hG i j).integrable_sq.const_mul 2).add (hm.integrable_sq.const_mul 2))
    filter_upwards [ht i j] with x hx
    simp only [Pi.add_apply, hx]
    nlinarith only [sq_nonneg (G i j x - ∫ r in Ioc 0 t, s.Dw i j r x)]
  have hn : 0 ≤ ∫ r in Ioc 0 t, P.dom.mass (s.Dw i j) r :=
    integral_nonneg (P.dom.mass_nonneg _)
  change _ ≤ t * (∫ r in Ioc 0 t, P.dom.mass (s.Dw i j) r) at hb
  linarith only [h₁, hb, mul_le_mul_of_nonneg_right ht'.2 hn]

/-- Under (H1)–(H9), at almost every time the squared displacement-gradient difference
of two weak solutions of the same model is bounded by `T` times the accumulated squared
velocity-gradient difference. -/
public theorem displacement_difference (hP : P.Hypotheses) (hs : P.IsWeakSolution χ s)
    (hs' : P.IsWeakSolution χ' s') :
    ∀ᵐ t ∂ν, P.dom.matrixMass (s.Du - s'.Du) t ≤
      P.T * ∫ r in Ioc 0 t, P.dom.matrixMass (s.Dw - s'.Dw) r := by
  let : IsFiniteMeasure μ := P.dom.finite_volume
  obtain ⟨G, -, h⟩ := initial_gradient hP
  have hw (i j) : OnCylinder μ P.T ((s.Dw - s'.Dw) i j) :=
    ((hs.w_grad i j).sub (hs'.w_grad i j)).data.2.1
  filter_upwards [h hs, h hs', ae_restrict_mem measurableSet_Ioc] with t ht ht' hm
  have hbound (i j) : P.dom.mass ((s.Du - s'.Du) i j) t ≤
      0 + P.T * ∫ r in Ioc 0 t, P.dom.mass ((s.Dw - s'.Dw) i j) r := by
    have h₁ := (on_prefix (hs.w_grad i j).data.2.1 hm.2).integrable (by norm_num)
    have h₂ := (on_prefix (hs'.w_grad i j).data.2.1 hm.2).integrable (by norm_num)
    have he : P.dom.mass ((s.Du - s'.Du) i j) t =
        ∫ x, (∫ r in Ioc 0 t, (s.Dw - s'.Dw) i j r x) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [ht i j, ht' i j, h₁.prod_left_ae, h₂.prod_left_ae] with x hx hx' hi hj
      change IntegrableOn (fun r => s.Dw i j r x) (Ioc 0 t) at hi
      change IntegrableOn (fun r => s'.Dw i j r x) (Ioc 0 t) at hj
      simp only [Pi.sub_apply, hx, hx', integral_sub hi hj, add_sub_add_left_eq_sub]
    rw [he, zero_add]
    exact (primitive_bound (hw i j) (Ioc_subset_Icc_self hm)).2.trans
      (mul_le_mul_of_nonneg_right hm.2 (integral_nonneg (P.dom.mass_nonneg _)))
  simpa using sum_bound (U := s.Du - s'.Du) (W := s.Dw - s'.Dw)
    (B := fun _ _ => 0) (C := P.T) hm hw hbound

end Domains.Biology.CancerGenomics.LactateDamageControl.Model
