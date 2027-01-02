/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import MathlibExt.Geometry.HippocratesLunes
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Ring

/-!
# The oriented Melnikov integral

For a smooth planar field `f`, the intended `γ` is a nonconstant solution through
`γ 0` tending to the same hyperbolic saddle at both ends. The perturbation is
`ε • g τ x ε` with phase speed one and period `2π`. We use real representatives of
the phase offset. The formulas need only the values along the orbit, so they also
apply to a field extended outside an open neighborhood of the orbit.

The kernel alone does not supply decay. The analytic estimates below use explicit
bounds, with separate rates on the two ends of the orbit.
-/

open Filter MeasureTheory Set
open scoped Topology
open MathlibExt.Geometry.HippocratesLunesWanted.Geometry.HippocratesLunes (det2)

noncomputable section

namespace MathlibExt

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The integrating factor along a planar curve. Divergence is the trace of the
field derivative. The integral runs from zero to `s`, including for negative `s`.
No decay or convergence at infinity is part of the definition. -/
@[expose] public def melnikovWeight (f : E → E) (γ : ℝ → E) (s : ℝ) : ℝ :=
  Real.exp (-(∫ r in (0 : ℝ)..s, LinearMap.trace ℝ E (fderiv ℝ f (γ r)).toLinearMap))

/-- The signed kernel at orbit time `s` and real offset `t₀`. On a homoclinic
solution `γ` of the unperturbed planar field, the first column is its velocity.
The second is the forcing at phase `s - t₀` and parameter zero. The formula uses
no normalization by the speed and makes no assumptions on the supplied functions.

Source: ATLAS, *Homoclinic Melnikov integral with a phase shift*, displayed integrand. -/
@[expose] public def melnikovKernel (f : E → E) (g : ℝ → E → ℝ → E) (γ : ℝ → E)
    (s t₀ : ℝ) : ℝ :=
  let v := f (γ s)
  let w := g (s - t₀) (γ s) 0
  melnikovWeight f γ s * det2 (v 0, v 1) (w 0, w 1)

/-- The improper Melnikov integral has value `M` at offset `t₀` when the lower
endpoint tends to `-∞` and the upper endpoint to `+∞` independently. The offset
affects only the forcing. This limit relation does not assert existence or require
absolute convergence. For the smooth homoclinic setting the kernel is locally integrable.

Source: ATLAS, *Homoclinic Melnikov integral with a phase shift*, outer integral. -/
@[expose] public def HasMelnikovIntegral (f : E → E) (g : ℝ → E → ℝ → E) (γ : ℝ → E)
    (t₀ M : ℝ) : Prop :=
  Tendsto (fun p : ℝ × ℝ => ∫ s in p.1..p.2, melnikovKernel f g γ s t₀)
    (atBot ×ˢ atTop) (𝓝 M)

variable {f : E → E} {g : ℝ → E → ℝ → E} {γ : ℝ → E} {t M : ℝ}

/-- At the base point the weight is one for any planar field and curve. -/
@[simp] public theorem melnikovWeight_zero (f : E → E) (γ : ℝ → E) :
    melnikovWeight f γ 0 = 1 := by simp [melnikovWeight]

/-- Reversing the integration bounds cancels the minus sign, also for negative
orbit times. No regularity of the planar field or curve is needed for this identity. -/
public theorem melnikovWeight_reverse (f : E → E) (γ : ℝ → E) (s : ℝ) :
    melnikovWeight f γ s =
      Real.exp (∫ r in s..0, LinearMap.trace ℝ E (fderiv ℝ f (γ r)).toLinearMap) := by
  rw [melnikovWeight, intervalIntegral.integral_symm 0 s]

/-- Continuous divergence along the curve suffices for the integrating-factor
ODE at every real time `s`, without a sign restriction on `s`. -/
public theorem hasDerivAt_melnikovWeight
    (hd : Continuous fun r => LinearMap.trace ℝ E (fderiv ℝ f (γ r)).toLinearMap) (s : ℝ) :
    HasDerivAt (melnikovWeight f γ)
      (melnikovWeight f γ s * -LinearMap.trace ℝ E (fderiv ℝ f (γ s)).toLinearMap) s := by
  exact (intervalIntegral.integral_hasDerivAt_right (hd.intervalIntegrable 0 s)
    (hd.stronglyMeasurableAtFilter _ _) hd.continuousAt).neg.exp

/-- If the forcing at parameter zero is `2π`-periodic along the curve, then so is
the kernel as a function of the real offset for every fixed orbit time. -/
public theorem melnikovKernel_periodic
    (hg : ∀ s, Function.Periodic (fun u => g u (γ s) 0) (2 * Real.pi)) (s : ℝ) :
    Function.Periodic (melnikovKernel f g γ s) (2 * Real.pi) := by
  intro t
  have he : g (s - (t + 2 * Real.pi)) (γ s) 0 = g (s - t) (γ s) 0 := by
    rw [← sub_sub]
    exact (hg s).sub_eq _
  simp only [melnikovKernel, he]

/-- For `2π`-periodic forcing along the curve at parameter zero, offsets a period
apart give the same improper limit relation, even without absolute integrability. -/
public theorem hasMelnikovIntegral_periodic
    (hg : ∀ s, Function.Periodic (fun u => g u (γ s) 0) (2 * Real.pi)) :
    HasMelnikovIntegral f g γ (t + 2 * Real.pi) M ↔ HasMelnikovIntegral f g γ t M := by
  simp only [HasMelnikovIntegral, melnikovKernel_periodic (f := f) hg _ t]

/-- If the kernel is absolutely integrable at an offset, its independent-cutoff
limit exists and equals the whole-line integral. This does not assert the converse
for conditionally convergent integrals. -/
public theorem hasMelnikovIntegral_iff_of_integrable
    (hi : Integrable fun s => melnikovKernel f g γ s t) :
    HasMelnikovIntegral f g γ t M ↔ M = ∫ s, melnikovKernel f g γ s t := by
  have h : HasMelnikovIntegral f g γ t (∫ s, melnikovKernel f g γ s t) :=
    intervalIntegral_tendsto_integral hi tendsto_fst tendsto_snd
  exact ⟨fun hM => tendsto_nhds_unique hM h, fun he => he.symm ▸ h⟩

/-- Any lower and upper cutoff functions tending to their respective ends give the
same value under the independent limit hypothesis. The rates need not agree. -/
public theorem HasMelnikovIntegral.cutoffs (h : HasMelnikovIntegral f g γ t M)
    {ι : Type*} {l : Filter ι} {a b : ι → ℝ} (ha : Tendsto a l atBot) (hb : Tendsto b l atTop) :
    Tendsto (fun i => ∫ s in a i..b i, melnikovKernel f g γ s t) l (𝓝 M) :=
  Tendsto.comp h (ha.prodMk hb)

/-- If the two phase components at `γ s` are `C^j` at parameter zero, each
of the `j` offset derivatives contributes a minus sign. Only the forcing is
differentiated, with its position and the orbit time held fixed. -/
public theorem iteratedDeriv_melnikovKernel (f : E → E) (s t : ℝ) (j : ℕ)
    (hg : ∀ i : Fin 2, ContDiff ℝ j (fun u => g u (γ s) 0 i)) :
    iteratedDeriv j (melnikovKernel f g γ s) t =
      (-1 : ℝ) ^ j * melnikovWeight f γ s *
        (f (γ s) 0 * iteratedDeriv j (fun u => g u (γ s) 0 1) (s - t) -
          f (γ s) 1 * iteratedDeriv j (fun u => g u (γ s) 0 0) (s - t)) := by
  let a := fun u => f (γ s) 0 * g u (γ s) 0 1
  let b := fun u => f (γ s) 1 * g u (γ s) 0 0
  have ha : ContDiff ℝ j a := contDiff_const.mul (hg 1)
  have hb : ContDiff ℝ j b := contDiff_const.mul (hg 0)
  change iteratedDeriv j (fun u => melnikovWeight f γ s * (a - b) (s - u)) t = _
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_sub j (a - b) s]
  simp only [smul_eq_mul, iteratedDeriv_sub (n := j) ha.contDiffAt hb.contDiffAt]
  dsimp only [a, b]
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
  ring

/-- Analytic hypotheses for differentiating up to order `m` in the offset. The
forcing components along the curve are `C^m` in phase. Each kernel derivative
(including order zero) is measurable in orbit time up to null sets, and is bounded
uniformly in offset by exponentials with positive rates `α` at `+∞` and `β` at `-∞`.
These are hypotheses on the weighted determinant, not on the integrating factor
alone. They do not follow just from the definition of a homoclinic trajectory. -/
public structure MelnikovBounds (f : E → E) (g : ℝ → E → ℝ → E) (γ : ℝ → E)
    (m : ℕ) (C α β : ℝ) : Prop where
  /-- The positive-time rate is positive. -/
  right_pos : 0 < α
  /-- The negative-time rate is positive. -/
  left_pos : 0 < β
  /-- Phase regularity is needed only along the orbit at parameter zero. -/
  phase : ∀ s (i : Fin 2), ContDiff ℝ m (fun u => g u (γ s) 0 i)
  /-- Measurability for the orbit-time integrals of every derivative under consideration. -/
  measurable : ∀ j ≤ m, ∀ t,
    AEStronglyMeasurable (fun s => iteratedDeriv j (melnikovKernel f g γ s) t) volume
  /-- Uniform majorant on the negative half-line. -/
  left : ∀ j ≤ m, ∀ t, ∀ s ≤ 0,
    |iteratedDeriv j (melnikovKernel f g γ s) t| ≤ C * Real.exp (β * s)
  /-- Uniform majorant on the positive half-line. -/
  right : ∀ j ≤ m, ∀ t, ∀ s ≥ 0,
    |iteratedDeriv j (melnikovKernel f g γ s) t| ≤ C * Real.exp (-α * s)

namespace MelnikovBounds

variable {m j : ℕ} {C α β : ℝ}

variable (h : MelnikovBounds f g γ m C α β)

include h

private theorem exists_majorant :
    ∃ B : ℝ → ℝ, Integrable B ∧ ∀ j ≤ m, ∀ t s,
      ‖iteratedDeriv j (melnikovKernel f g γ s) t‖ ≤ B s := by
  refine ⟨fun s => if s ≤ 0 then C * Real.exp (β * s) else C * Real.exp (-α * s), ?_, ?_⟩
  · rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    constructor
    · have hi : IntegrableOn (fun s => C * Real.exp (β * s)) (Iic 0) :=
        Integrable.const_mul (integrableOn_exp_mul_Iic h.left_pos 0) C
      exact hi.congr_fun (fun s hs => (ite_eq_left (mem_Iic.mp hs)).symm) measurableSet_Iic
    · have hi : IntegrableOn (fun s => C * Real.exp (-α * s)) (Ioi 0) :=
        Integrable.const_mul (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr h.right_pos) 0) C
      exact hi.congr_fun (fun s hs => (ite_eq_right (not_le.mpr (mem_Ioi.mp hs))).symm)
        measurableSet_Ioi
  · intro j hj t s
    simp only [Real.norm_eq_abs]
    split
    · exact h.left j hj t s ‹_›
    · exact h.right j hj t s (le_of_not_ge ‹_›)

private theorem offset (s : ℝ) : ContDiff ℝ m (melnikovKernel f g γ s) := by
  have hphase (i : Fin 2) : ContDiff ℝ m (fun t => g (s - t) (γ s) 0 i) :=
    (h.phase s i).comp (contDiff_const.sub contDiff_id)
  exact contDiff_const.mul ((contDiff_const.mul (hphase 1)).sub (contDiff_const.mul (hphase 0)))

/-- Under `MelnikovBounds`, for each `j ≤ m` and every real offset, the `j`th
offset derivative is absolutely integrable over orbit time. -/
public theorem integrable (hj : j ≤ m) (t : ℝ) :
    Integrable fun s => iteratedDeriv j (melnikovKernel f g γ s) t := by
  obtain ⟨_, hi, hb⟩ := h.exists_majorant
  exact hi.mono' (h.measurable j hj t) (ae_of_all _ (hb j hj t))

/-- Under `MelnikovBounds` (even at order zero), every offset admits a unique
improper integral, with independent lower and upper cutoffs. -/
public theorem existsUnique (t : ℝ) : ∃! M, HasMelnikovIntegral f g γ t M := by
  have hi : Integrable (fun s => melnikovKernel f g γ s t) := by
    simpa only [iteratedDeriv_zero] using h.integrable (Nat.zero_le m) t
  exact ⟨_, (hasMelnikovIntegral_iff_of_integrable hi).2 rfl,
    fun _ hM => (hasMelnikovIntegral_iff_of_integrable hi).1 hM⟩

/-- Under `MelnikovBounds`, for all orders through `m`, offsets `t` and independent
cutoffs `R,S ≥ 0`, the absolute tail integrals have bounds `(C/β) exp(-βR)` on
the left and `(C/α) exp(-αS)` on the right. The constants do not depend on `t`. -/
public theorem tails (hj : j ≤ m) (t : ℝ) {R S : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S) :
    (∫ s in Iic (-R), |iteratedDeriv j (melnikovKernel f g γ s) t|) ≤
        C / β * Real.exp (-β * R) ∧
      (∫ s in Ioi S, |iteratedDeriv j (melnikovKernel f g γ s) t|) ≤
        C / α * Real.exp (-α * S) := by
  have hi := (h.integrable hj t).abs
  constructor
  · have hl : IntegrableOn (fun s => C * Real.exp (β * s)) (Iic (-R)) :=
      Integrable.const_mul (integrableOn_exp_mul_Iic h.left_pos (-R)) C
    refine (setIntegral_mono_on hi.integrableOn hl measurableSet_Iic
      (fun s hs => h.left j hj t s ((mem_Iic.mp hs).trans (neg_nonpos.mpr hR)))).trans ?_
    rw [integral_const_mul, integral_exp_mul_Iic h.left_pos, mul_neg, neg_mul]
    exact le_of_eq (by ring)
  · have hr : IntegrableOn (fun s => C * Real.exp (-α * s)) (Ioi S) :=
      Integrable.const_mul (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr h.right_pos) S) C
    refine (setIntegral_mono_on hi.integrableOn hr measurableSet_Ioi
      (fun s hs => h.right j hj t s (hS.trans (mem_Ioi.mp hs).le))).trans ?_
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr h.right_pos), neg_div_neg_eq]
    exact le_of_eq (by ring)

-- Use one integrable majorant for all offsets, also after restricting orbit
-- time to a tail. The interval of differentiation can therefore be the whole line.
private theorem integral_step (A : Set ℝ) (hj : j < m) (t : ℝ) :
    HasDerivAt (fun u => ∫ s in A, iteratedDeriv j (melnikovKernel f g γ s) u)
      (∫ s in A, iteratedDeriv (j + 1) (melnikovKernel f g γ s) t) t := by
  have hdiff (s u : ℝ) : HasDerivAt (iteratedDeriv j (melnikovKernel f g γ s))
      (iteratedDeriv (j + 1) (melnikovKernel f g γ s) u) u := by
    rw [iteratedDeriv_succ]
    exact ((contDiff_nat_iff_iteratedDeriv.mp (h.offset s)).2 j hj u).hasDerivAt
  obtain ⟨B, hi, hb⟩ := h.exists_majorant
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict A) (x₀ := t) (s := univ)
    (F := fun u s => iteratedDeriv j (melnikovKernel f g γ s) u)
    (F' := fun u s => iteratedDeriv (j + 1) (melnikovKernel f g γ s) u)
    (bound := B) univ_mem
    (Eventually.of_forall fun u => (h.measurable j hj.le u).mono_measure Measure.restrict_le_self)
    (h.integrable hj.le t).integrableOn
    ((h.measurable _ hj t).mono_measure Measure.restrict_le_self)
    (ae_of_all _ fun s u _ => hb _ hj u s) hi.integrableOn
    (ae_of_all _ fun s u _ => hdiff s u)).2

/-- Under `MelnikovBounds`, integration over any fixed orbit-time set commutes
with each offset derivative through order `m`. This includes the whole line and
either tail, with no dependence of the domain on the offset. -/
public theorem iteratedDeriv_integral (A : Set ℝ) (hj : j ≤ m) :
    iteratedDeriv j (fun t => ∫ s in A, melnikovKernel f g γ s t) =
      fun t => ∫ s in A, iteratedDeriv j (melnikovKernel f g γ s) t := by
  induction j with
  | zero => simp only [iteratedDeriv_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ, ih (by omega)]
    exact funext fun t => (h.integral_step A hj t).deriv

/-- Under `MelnikovBounds`, the integral over every fixed orbit-time set is
`C^m` in the offset, including continuity at the highest derivative. -/
public theorem contDiff_integral (A : Set ℝ) :
    ContDiff ℝ m (fun t => ∫ s in A, melnikovKernel f g γ s t) := by
  refine contDiff_nat_iff_iteratedDeriv.mpr ⟨?_, ?_⟩
  · intro j hj
    rw [h.iteratedDeriv_integral A hj]
    obtain ⟨B, hi, hb⟩ := h.exists_majorant
    exact continuous_of_dominated (bound := B)
      (fun t => (h.measurable j hj t).mono_measure Measure.restrict_le_self)
      (fun t => ae_of_all _ fun s => hb j hj t s) hi.integrableOn
      (ae_of_all _ fun s => (contDiff_nat_iff_iteratedDeriv.mp (h.offset s)).1 j hj)
  · intro j hj
    rw [h.iteratedDeriv_integral A hj.le]
    exact fun t => (h.integral_step A hj t).differentiableAt

/-- Under `MelnikovBounds` and `2π`-periodicity of the forcing along the orbit
at parameter zero, the unique improper integral at each real offset is represented
by a `2π`-periodic `C^m` function. -/
public theorem exists_periodic
    (hg : ∀ s, Function.Periodic (fun u => g u (γ s) 0) (2 * Real.pi)) :
    ∃ F : ℝ → ℝ, Function.Periodic F (2 * Real.pi) ∧ ContDiff ℝ m F ∧
      ∀ t M, HasMelnikovIntegral f g γ t M ↔ M = F t := by
  refine ⟨fun t => ∫ s, melnikovKernel f g γ s t, ?_, ?_, ?_⟩
  · intro t
    simp only [melnikovKernel_periodic (f := f) hg _ t]
  · simpa only [Measure.restrict_univ] using h.contDiff_integral univ
  · intro t M
    apply hasMelnikovIntegral_iff_of_integrable
    simpa only [iteratedDeriv_zero] using h.integrable (Nat.zero_le m) t

/-- With the explicit bounds of `MelnikovBounds`, the derivatives of the two tail
integrals through order `m` satisfy separate uniform bounds for every offset `t` and
every pair of cutoffs `R,S ≥ 0`. The left and right rates may differ. -/
public theorem tail_derivatives (hj : j ≤ m) (t : ℝ) {R S : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S) :
    |iteratedDeriv j (fun u => ∫ s in Iic (-R), melnikovKernel f g γ s u) t| ≤
        C / β * Real.exp (-β * R) ∧
      |iteratedDeriv j (fun u => ∫ s in Ioi S, melnikovKernel f g γ s u) t| ≤
        C / α * Real.exp (-α * S) := by
  have ht := h.tails hj t hR hS
  rw [h.iteratedDeriv_integral _ hj, h.iteratedDeriv_integral _ hj]
  simp only [← Real.norm_eq_abs] at ht ⊢
  exact ⟨(norm_integral_le_integral_norm _).trans ht.1,
    (norm_integral_le_integral_norm _).trans ht.2⟩

end MelnikovBounds

end MathlibExt

end
