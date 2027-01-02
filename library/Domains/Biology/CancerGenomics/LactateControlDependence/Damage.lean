/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.LactateControlDependence.HeatStates
import MathlibExt.Analysis.PDE.RobinTrace
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.Tactic.Linarith

/-!
# A uniform bound on the divided difference of the damage potential

Test on the two outer ranges where the singular term dominates the remaining forcing.
Only the Lipschitz constant on the resulting compact interval is needed in the estimates.
-/

namespace Domains.Biology.CancerGenomics.LactateDamageControl

open MeasureTheory Set Filter Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.InwardPatches
open MathlibExt.Analysis.PDE.RobinTrace
open MathlibExt.Analysis.PDE.TimePrimitive

variable {d : ℕ}

namespace C2Domain

variable {D : C2Domain d} {T : ℝ} {u₀ : E d → ℝ} {u v F : ℝ → E d → ℝ}
  {G : Fin d → ℝ → E d → ℝ}

local notation "μ" => volume.restrict D.carrier
local notation "ν" => volume.restrict (Ioc 0 T)

private theorem neg_heat (h : D.HeatBalance T u₀ u v G F) :
    D.HeatBalance T (-u₀) (-u) (-v) (-G) (-F) := by
  refine ⟨⟨h.time.1.neg, ?_⟩, ?_, h.source.neg, ?_⟩
  · intro t ht
    filter_upwards [h.time.2 t ht] with x hx
    simp only [Pi.neg_apply, integral_neg, hx, neg_add]
  · intro i
    obtain ⟨hu, hg, hw⟩ := h.grad i
    refine ⟨hu.neg, hg.neg, ?_⟩
    filter_upwards [hw] with t ht φ hφ
    simp only [Pi.neg_apply, neg_mul, integral_neg, ht φ hφ]
  · filter_upwards [h.balance] with t ht φ hφ
    have he (x : E d) : -v t x - -F t x = -(v t x - F t x) := by abel
    simp only [Pi.neg_apply, he, neg_mul, integral_neg, Finset.sum_neg_distrib, ← neg_add,
      ht φ hφ, neg_zero]

private theorem upper_test (hd : 0 < d) (h : D.HeatBalance T u₀ u v G F) {k : ℝ}
    (hs : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, k < u t x → F t x ≤ 0) :
    ∀ᵐ t ∂ν, (∫ x, v t x * max (u t x - k) 0 ∂μ) ≤ 0 := by
  have hv := h.time.1
  rw [cylinder_measure] at hv
  filter_upwards [hs, h.balance, slices (h.grad ⟨0, hd⟩).data.1, slices (f := v) hv,
    slices h.source, ae_all_iff.mpr fun i => slices (h.grad i).data.2.1,
    ae_all_iff.mpr fun i => (h.grad i).data.2.2] with t ht he hu ha hb hc hw
  let w (x : E d) := max (u t x - k) 0
  let g (i : Fin d) := {x | k < u t x}.indicator (G i t)
  obtain ⟨hm, hg, φ, hφ, h₁, h₂⟩ := positive_part D.isOpen D.isBounded D.inward
    (D := fun i => G i t) hu (fun i => ⟨hc i, hw i⟩) k
  have hl := test_limit (ha.sub hb) hc he hm hg hφ h₁ h₂
  have hn : 0 ≤ ∑ i, ∫ x, G i t x * g i x ∂μ := by
    apply Finset.sum_nonneg
    intro i _
    apply integral_nonneg
    intro x
    by_cases hx : k < u t x <;> simp [g, hx, mul_self_nonneg]
  have hf : (∫ x, F t x * w x ∂μ) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ht] with x hx
    by_cases h' : k < u t x
    · exact mul_nonpos_of_nonpos_of_nonneg (hx h') (le_max_right _ _)
    · simp [w, max_eq_right (sub_nonpos.mpr (not_lt.mp h'))]
  change (∫ x, (v t x - F t x) * w x ∂μ) + (∑ i, ∫ x, G i t x * g i x ∂μ) = 0 at hl
  simp only [sub_mul] at hl
  rw [integral_sub (f := fun x => v t x * w x) (g := fun x => F t x * w x)
    (ha.integrable_mul hm) (hb.integrable_mul hm)] at hl
  change (∫ x, v t x * w x ∂μ) ≤ 0
  linarith only [hl, hn, hf]

private theorem upper_barrier (hd : 0 < d) (h : D.HeatBalance T u₀ u v G F) {k : ℝ}
    (hT : 0 ≤ T) (h₀ : MemLp u₀ 2 μ) (hinit : ∀ᵐ x ∂μ, u₀ x ≤ k)
    (hs : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, k < u t x → F t x ≤ 0) :
    ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, u t x ≤ k := by
  let : IsFiniteMeasure μ := D.finite_volume
  have hu := (h.grad ⟨0, hd⟩).data.1
  have hv : OnCylinder μ T v := by
    have hi := h.time.1
    rwa [cylinder_measure] at hi
  have hrep : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, u t x = u₀ x + ∫ s in Ioc 0 t, v s x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact h.time.2 t (Ioc_subset_Icc_self ht)
  have he := (clipped_increment hT h₀ hv hu hrep k).2
  have hstart : (∫ x, max (u₀ x - k) 0 ^ 2 ∂μ) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hinit] with x hx using by simp [max_eq_right (sub_nonpos.mpr hx)]
  have hneg := upper_test hd h hs
  filter_upwards [ae_restrict_mem measurableSet_Ioc, slices hu, hrep] with t ht hm hrep'
  have hi := he 0 t le_rfl ht.1.le ht.2
  have hn := integral_nonpos_of_ae (ae_mono
    (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right ht.2)) hneg)
  have heq : (∫ x, max (u t x - k) 0 ^ 2 ∂μ) =
      ∫ x, max (u₀ x + (∫ s in Ioc 0 t, v s x) - k) 0 ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [hrep'] with x hx using by rw [hx]
  simp only [Ioc_self, setIntegral_empty, add_zero, hstart, sub_zero, ← heq] at hi
  have hz : (∫ x, max (u t x - k) 0 ^ 2 ∂μ) = 0 :=
    le_antisymm (by linarith only [hi, hn]) (integral_nonneg fun _ => sq_nonneg _)
  have hclip : MemLp (fun x => max (u t x - k) 0) 2 μ :=
    (hm.sub (memLp_const k)).sup (memLp_const 0)
  have hzero := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ => sq_nonneg _) hclip.integrable_sq).mp hz
  filter_upwards [hzero] with x hx
  have hx' : max (u t x - k) 0 = 0 := sq_eq_zero_iff.mp hx
  exact sub_nonpos.mp ((le_max_left _ _).trans hx'.le)

end C2Domain

namespace Model

open C2Domain

variable {P : Model d}

private theorem beta_interval (hP : P.Hypotheses) : ∃ a b : ℝ, 0 < a ∧ b < 1 ∧
    ∀ {χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)} {s : State d}, P.IsWeakSolution χ s →
      ∀ᵐ t ∂volume.restrict (Ioc 0 P.T), ∀ᵐ x ∂volume.restrict P.dom.carrier,
        s.z t x ∈ Icc a b := by
  obtain ⟨C, hC⟩ := regular_bound hP
  obtain ⟨a, b, ha, hb, h₀⟩ := hP.z₀_bounds
  obtain ⟨l, hl, hleft⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hP.beta_tendsto_zero (Iio_mem_atBot (-C)))
  obtain ⟨r, hr, hright⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (hP.beta_tendsto_one (Ioi_mem_atTop C))
  refine ⟨min a l, max b r, lt_min ha hl, max_lt hb hr, ?_⟩
  intro χ s hs
  have hd : 0 < d := by rcases hP.dim with h|h <;> omega
  have h := hs.damage_heat hP
  have hz := hs.z_bounds
  rw [P.dom.cylinder_measure] at hz
  have hw := Measure.ae_ae_of_ae_prod (hC hs).2
  have hi := Measure.ae_ae_of_ae_prod hz
  have hup := upper_barrier (k := max b r) hd h hP.T_pos.le hP.z₀_mem.1
    (h₀.mono fun _ hx => hx.2.trans (le_max_left _ _)) ?up
  case up =>
    filter_upwards [hw, hi] with t ht hi'
    filter_upwards [ht, hi'] with x hx hx' hx''
    have hh : C < P.beta (s.z t x) := hright
      ⟨(le_max_right _ _).trans_lt hx'', hx'.2⟩
    exact sub_nonpos.mpr ((le_abs_self _).trans (hx.trans hh.le))
  have hlo := upper_barrier (k := -min a l) hd (neg_heat h) hP.T_pos.le hP.z₀_mem.1.neg
    (h₀.mono fun _ hx => neg_le_neg ((min_le_left _ _).trans hx.1)) ?lo
  case lo =>
    filter_upwards [hw, hi] with t ht hi'
    filter_upwards [ht, hi'] with x hx hx' hx''
    have hh : P.beta (s.z t x) < -C := hleft
      ⟨hx'.1, (neg_lt_neg_iff.mp hx'').trans_le (min_le_right _ _)⟩
    change -(P.regularForce s t x - P.beta (s.z t x)) ≤ 0
    exact neg_nonpos.mpr (sub_nonneg.mpr (hh.le.trans (abs_le.mp hx).1))
  filter_upwards [hlo, hup] with t ht ht'
  filter_upwards [ht, ht'] with x hx hx' using ⟨neg_le_neg_iff.mp hx, hx'⟩

/-- For a model satisfying (H1)–(H9), one nonnegative constant bounds the absolute
change of `beta` by that constant times the absolute damage difference between any two
weak solutions, for almost every time and almost every spatial point. -/
public theorem beta_difference (hP : P.Hypotheses) : ∃ K ≥ (0 : ℝ),
    ∀ {χ χ' : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)} {s s' : State d},
      P.IsWeakSolution χ s → P.IsWeakSolution χ' s' →
      ∀ᵐ t ∂volume.restrict (Ioc 0 P.T), ∀ᵐ x ∂volume.restrict P.dom.carrier,
        |P.beta (s.z t x) - P.beta (s'.z t x)| ≤ K * |s.z t x - s'.z t x| := by
  obtain ⟨a, b, ha, hb, hi⟩ := beta_interval hP
  have h : ContDiffOn ℝ 1 P.beta (Ioo 0 1) :=
    hP.βhat_contDiffOn.deriv_of_isOpen isOpen_Ioo (by norm_num)
  obtain ⟨K, hK⟩ := (h.mono (Icc_subset_Ioo ha hb)).exists_lipschitzOnWith one_ne_zero
    (convex_Icc _ _) isCompact_Icc
  refine ⟨K, K.coe_nonneg, ?_⟩
  intro χ χ' s s' hs hs'
  filter_upwards [hi hs, hi hs'] with t ht ht'
  filter_upwards [ht, ht'] with x hx hx'
  simpa only [Real.dist_eq] using hK.dist_le_mul _ hx _ hx'

end Model
end Domains.Biology.CancerGenomics.LactateDamageControl
