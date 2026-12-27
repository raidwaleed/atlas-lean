/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.LactateControlDependence.Tensor
import Domains.Biology.CancerGenomics.LactateControlDependence.Model
public import MathlibExt.Analysis.PDE.KornZero
import MathlibExt.Probability.Distributions.GaussianL2Limit
import Mathlib.Tactic.Ring

/-!
# Testing a spatial momentum balance by the velocity

The elastic part of the stress is treated as a given matrix field. This lets us use
the same equation for a solution and for the difference of two solutions.
-/

namespace Domains.Biology.CancerGenomics.LactateDamageControl.C2Domain

open MeasureTheory Set Filter Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.KornZero
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl
  (Tensor2 Tensor4 contract frobSq apply4)

variable {d : ℕ} {D : C2Domain d} {G G' H H' : E d → Tensor2 d}
  {A : Tensor4 d} {v v' f f' : E d → Fin d → ℝ}
local notation "μ" => volume.restrict D.carrier

/-- Each component of the given spatial matrix field belongs to `L²` on the model domain. -/
@[expose] public def MatrixL2 (D : C2Domain d) (G : E d → Tensor2 d) : Prop :=
  ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict D.carrier)

/-- Symmetrizing a square-integrable matrix field preserves square integrability. -/
public theorem MatrixL2.symPart_mem (h : D.MatrixL2 G) : D.MatrixL2 (fun x => symPart (G x)) := by
  intro i j
  simp only [symPart, div_eq_mul_inv]
  exact ((h i j).add (h j i)).mul_const _

/-- The contraction of two square-integrable spatial matrix fields is integrable. -/
public theorem MatrixL2.contract_mem (h : D.MatrixL2 G) (h' : D.MatrixL2 H) :
    Integrable (fun x => contract (G x) (H x)) μ :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (h i j).integrable_mul (h' i j)

/-- A velocity slice with zero trace and prescribed weak gradient `G`. The velocity,
body force `f`, gradient and elastic stress `H` are square integrable. The momentum balance
with viscosity tensor `A` holds against compact smooth interior vector tests. -/
public structure VelocitySlice (D : C2Domain d) (A : Tensor4 d) (v : E d → Fin d → ℝ)
    (G H : E d → Tensor2 d) (f : E d → Fin d → ℝ) : Prop where
  /-- Spatial velocity components. -/
  vel : ∀ i, MemLp (fun x => v x i) 2 (volume.restrict D.carrier)
  /-- Body force components. -/
  force : ∀ i, MemLp (fun x => f x i) 2 (volume.restrict D.carrier)
  /-- Gradient field. -/
  grad : D.MatrixL2 G
  /-- Elastic stress field. -/
  stress : D.MatrixL2 H
  /-- Spatial weak derivative identity. -/
  weak : ∀ i j, IsWeakPartialDerivOn D.carrier j (fun x => v x i) (fun x => G x i j)
  /-- Approximation by interior tests, with the specified gradients. -/
  trace : ∀ i, ZeroTrace D.carrier (fun x => v x i) (fun j x => G x i j)
  /-- Weak balance at this time. -/
  balance : ∀ Θ : Fin d → E d → ℝ, (∀ i, IsTestFunctionOn D.carrier (Θ i)) →
    (∫ x in D.carrier, contract (apply4 A (symPart (G x)) + H x)
      (symPart fun i j => partialDeriv j (Θ i) x)) =
      ∫ x in D.carrier, ∑ i, f x i * Θ i x

namespace VelocitySlice

/-- The sum of the viscous and elastic stresses of a velocity slice is square integrable. -/
public theorem total (h : D.VelocitySlice A v G H f) :
    D.MatrixL2 (fun x => apply4 A (symPart (G x)) + H x) := by
  intro i j
  exact (memLp_finsetSum _ (fun k _ => memLp_finsetSum _ fun l _ =>
    (h.grad.symPart_mem k l).const_mul (A i j k l))).add (h.stress i j)

private theorem test_mem {Θ : Fin d → E d → ℝ} (hΘ : ∀ i, IsTestFunctionOn D.carrier (Θ i)) :
    (∀ i, MemLp (Θ i) 2 μ) ∧
    D.MatrixL2 (fun x i j => partialDeriv j (Θ i) x) := by
  refine ⟨fun i => (hΘ i).1.continuous.memLp_of_hasCompactSupport (hΘ i).2.1, fun i j => ?_⟩
  exact (((hΘ i).1.continuous_fderiv (by simp)).clm_apply
    continuous_const).memLp_of_hasCompactSupport ((hΘ i).2.1.fderiv_apply ℝ _)

/-- Subtracting two velocity balances with the same viscosity tensor gives a balance
for the differences of the velocities, gradients, elastic stresses and body forces. -/
public theorem sub (h : D.VelocitySlice A v G H f) (h' : D.VelocitySlice A v' G' H' f') :
    D.VelocitySlice A (v - v') (G - G') (H - H') (f - f') := by
  refine ⟨fun i => (h.vel i).sub (h'.vel i), fun i => (h.force i).sub (h'.force i),
    fun i j => (h.grad i j).sub (h'.grad i j), fun i j => (h.stress i j).sub (h'.stress i j),
    fun i j => weak_sub (h.vel i) (h'.vel i) (h.grad i j) (h'.grad i j)
      (h.weak i j) (h'.weak i j), fun i => (h.trace i).sub (h'.trace i), ?_⟩
  intro Θ hΘ
  obtain ⟨hm, hg⟩ := test_mem hΘ
  let U x := symPart fun i j => partialDeriv j (Θ i) x
  let X x := apply4 A (symPart (G x)) + H x
  let Y x := apply4 A (symPart (G' x)) + H' x
  have h₁ := h.total.contract_mem hg.symPart_mem
  have h₂ := h'.total.contract_mem hg.symPart_mem
  have h₃ : Integrable (fun x => ∑ i, f x i * Θ i x) μ :=
    integrable_finsetSum _ fun i _ => (h.force i).integrable_mul (hm i)
  have h₄ : Integrable (fun x => ∑ i, f' x i * Θ i x) μ :=
    integrable_finsetSum _ fun i _ => (h'.force i).integrable_mul (hm i)
  have he (x : E d) :
      contract (apply4 A (symPart ((G - G') x)) + (H - H') x) (U x) =
      contract (X x) (U x) - contract (Y x) (U x) := by
    rw [Pi.sub_apply, Pi.sub_apply, symPart_sub, apply4_sub, sub_add_sub_comm]
    simp only [X, Y, contract, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  change (∫ x, contract (apply4 A (symPart ((G - G') x)) + (H - H') x) (U x) ∂μ) = _
  simp only [he]
  refine Eq.trans (integral_sub h₁ h₂) ?_
  rw [h.balance Θ hΘ, h'.balance Θ hΘ, ← integral_sub h₃ h₄]
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem test_limit {Θ : ℕ → Fin d → E d → ℝ}
    (h : D.VelocitySlice A v G H f) (hΘ : ∀ k i, IsTestFunctionOn D.carrier (Θ k i))
    (hv : ∀ i, Tendsto (fun k => eLpNorm (Θ k i - fun x => v x i) 2 μ) atTop (𝓝 0))
    (hg : ∀ i j, Tendsto (fun k => eLpNorm (partialDeriv j (Θ k i) - fun x => G x i j) 2 μ)
      atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x in D.carrier, contract (apply4 A (symPart (G x)) + H x)
        (symPart fun i j => partialDeriv j (Θ k i) x)) atTop
      (𝓝 (∫ x in D.carrier, contract (apply4 A (symPart (G x)) + H x) (symPart (G x)))) ∧
    Tendsto (fun k => ∫ x in D.carrier, ∑ i, f x i * Θ k i x) atTop
      (𝓝 (∫ x in D.carrier, ∑ i, f x i * v x i)) := by
  let B x := apply4 A (symPart (G x)) + H x
  let Z (k : ℕ) x i j := partialDeriv j (Θ k i) x
  have hz (k) : D.MatrixL2 (Z k) := (test_mem (hΘ k)).2
  have hs (i j) : Tendsto (fun k => eLpNorm ((fun x => symPart (Z k x) i j) -
      fun x => symPart (G x) i j) 2 μ) atTop (𝓝 0) := by
    have hh := ENNReal.Tendsto.const_mul (a := ‖(2:ℝ)⁻¹‖ₑ) ((hg i j).add (hg j i))
      (.inr (by finiteness))
    rw [add_zero, mul_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun _ => bot_le) fun k => ?_
    let Y i j := partialDeriv j (Θ k i) - fun x => G x i j
    have he : ((fun x => symPart (Z k x) i j) - fun x => symPart (G x) i j) =
        (2:ℝ)⁻¹ • (Y i j + Y j i) := by
      funext x
      simp only [symPart, Z, Y, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [he, eLpNorm_const_smul]
    exact mul_le_mul_right (eLpNorm_add_le (by norm_num)) _
  have hmat (W : E d → Tensor2 d) (hW : D.MatrixL2 W) :
      (∫ x in D.carrier, contract (B x) (symPart (W x))) =
        ∑ i, ∑ j, ∫ x in D.carrier, B x i j * symPart (W x) i j := by
    have hi (i j) : Integrable (fun x => B x i j * symPart (W x) i j) μ :=
      (h.total i j).integrable_mul (hW.symPart_mem i j)
    unfold contract
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hi i j
  have hvec (w : E d → Fin d → ℝ) (hw : ∀ i, MemLp (fun x => w x i) 2 μ) :
      (∫ x in D.carrier, ∑ i, f x i * w x i) = ∑ i, ∫ x in D.carrier, f x i * w x i :=
    integral_finsetSum _ fun i _ => (h.force i).integrable_mul (hw i)
  constructor
  · change Tendsto (fun k => ∫ x in D.carrier, contract (B x) (symPart (Z k x))) _ _
    rw [hmat _ h.grad]
    simp_rw [fun k => hmat (Z k) (hz k)]
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact ProbabilityTheory.tendsto_integral_mul_of_tendsto_eLpNorm (fun _ => h.total i j)
      (fun k => (hz k).symPart_mem i j) (h.total i j) (h.grad.symPart_mem i j) (by simp) (hs i j)
  · rw [hvec _ h.vel]
    have he (k) : (∫ x in D.carrier, ∑ i, f x i * Θ k i x) =
        ∑ i, ∫ x in D.carrier, f x i * Θ k i x := hvec (fun x i => Θ k i x) (test_mem (hΘ k)).1
    simp_rw [he]
    refine tendsto_finsetSum _ fun i _ => ?_
    exact ProbabilityTheory.tendsto_integral_mul_of_tendsto_eLpNorm (fun _ => h.force i)
      (fun k => (test_mem (hΘ k)).1 i) (h.force i) (h.vel i) (by simp) (hv i)

/-- Pairing the total stress of a velocity slice with its own symmetric gradient gives
the integral of the body force paired with the velocity. -/
public theorem test_self (h : D.VelocitySlice A v G H f) :
    (∫ x in D.carrier, contract (apply4 A (symPart (G x)) + H x) (symPart (G x))) =
      ∫ x in D.carrier, ∑ i, f x i * v x i := by
  have ha := h.trace
  unfold ZeroTrace at ha
  choose φ hφ hv hg using ha
  let Θ (k : ℕ) (i : Fin d) := φ i k
  obtain ⟨h₁, h₂⟩ := test_limit (Θ := Θ) h (fun k i => hφ i k) hv hg
  exact tendsto_nhds_unique (h₁.congr' (Eventually.of_forall fun k =>
    h.balance (Θ k) (fun i => hφ i k))) h₂

end VelocitySlice
end Domains.Biology.CancerGenomics.LactateDamageControl.C2Domain
