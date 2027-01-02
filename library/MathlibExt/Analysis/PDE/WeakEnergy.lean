/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.TimePrimitive
public import MathlibExt.Analysis.PDE.InwardPatches
import MathlibExt.Analysis.PDE.RobinTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Energy estimates by testing backwards in time

The primitive identity is extended to limits in the spatial graph norm separately at
each fixed time, before inserting the current slice as a test. For a weak Laplacian
a second application uses the backward increment as a test instead.
-/

namespace MathlibExt.Analysis.PDE.WeakEnergy

open MeasureTheory Set Filter Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.InwardPatches
open MathlibExt.Analysis.PDE.TimePrimitive

variable {d : ℕ} {Ω : Set (E d)} {T S t h : ℝ} {u v f q : ℝ → E d → ℝ}
  {D g : Fin d → ℝ → E d → ℝ}

local notation "μ" => volume.restrict Ω
local notation "ν" => volume.restrict (Ioc 0 T)

private theorem lag_eq (hf : OnCylinder μ T f) (ht : t ∈ Ioc 0 T) (hh : 0 < h)
    {w : ℝ → E d → ℝ} (hw : MemLp (w t) 2 μ) :
    lag μ h f w t = (∫ s in Ioc 0 t, ∫ x in Ω, f s x * w t x) -
      ∫ s in Ioc 0 (t-h), ∫ x in Ω, f s x * w t x := by
  let F (s : ℝ) := ∫ x in Ω, f s x * w t x
  have hi : IntegrableOn F (Ioc 0 t) :=
    ((on_prefix hf ht.2).integrable_mul (hw.comp_snd _)).integral_prod_left
  unfold lag
  rcases le_total (t - h) 0 with h' | h'
  · rw [max_eq_left h', Ioc_eq_empty_of_le h', setIntegral_empty, sub_zero]
  have h₁ := sub_le_self t hh.le
  have hpre := (intervalIntegrable_iff_integrableOn_Ioc_of_le h').mpr
    (hi.mono_set (Ioc_subset_Ioc_right h₁))
  have hpost := (intervalIntegrable_iff_integrableOn_Ioc_of_le h₁).mpr
    (hi.mono_set (Ioc_subset_Ioc h' le_rfl))
  have ha := intervalIntegral.integral_add_adjacent_intervals hpre hpost
  rw [intervalIntegral.integral_of_le h', intervalIntegral.integral_of_le h₁,
    intervalIntegral.integral_of_le ht.1.le] at ha
  rw [max_eq_right h']
  exact eq_sub_of_add_eq' ha

/-- Weak primitive equation on `(0,T] × Ω` with zero initial value, tested at every
positive time against compact smooth whole-space functions. `f` is paired with the value
and `g` with the partials of the test. -/
@[expose] public def WeakPrimitive (Ω : Set (E d)) (T : ℝ) (u f : ℝ → E d → ℝ)
    (g : Fin d → ℝ → E d → ℝ) : Prop :=
  ∀ t ∈ Ioc 0 T, ∀ φ, IsTestFunctionOn univ φ →
    (∫ x in Ω, u t x * φ x) = (∫ s in Ioc 0 t, ∫ x in Ω, f s x * φ x) +
      ∑ i, ∫ s in Ioc 0 t, ∫ x in Ω, g i s x * partialDeriv i φ x

private theorem pair_at (hf : OnCylinder μ T f) (hg : ∀ i, OnCylinder μ T (g i))
    (hs : ∀ s ∈ Ioc 0 T, MemLp (u s) 2 μ) (he : WeakPrimitive Ω T u f g)
    {w : E d → ℝ} {W : Fin d → E d → ℝ} (hw : MemLp w 2 μ) (hW : ∀ i, MemLp (W i) 2 μ)
    (ha : Approximable Ω w W) (ht : t ≤ T) :
    (∫ x in Ω, cut T u t x * w x) = (∫ s in Ioc 0 t, ∫ x in Ω, f s x * w x) +
      ∑ i, ∫ s in Ioc 0 t, ∫ x in Ω, g i s x * W i x := by
  rcases le_or_gt t 0 with ht₀ | ht₀
  · simp [cut, Ioc_eq_empty_of_le ht₀, show t ∉ Ioc 0 T from fun h => ht₀.not_gt h.1]
  have ht' : t ∈ Ioc 0 T := ⟨ht₀, ht⟩
  rw [cut, indicator_of_mem ht']
  let F (x : E d) := ∫ s in Ioc 0 t, f s x
  let G (i : Fin d) (x : E d) := ∫ s in Ioc 0 t, g i s x
  have hF : MemLp F 2 μ := (primitive_bound hf ⟨ht₀.le, ht⟩).1
  have hG (i) : MemLp (G i) 2 μ := (primitive_bound (hg i) ⟨ht₀.le, ht⟩).1
  have hi {z : E d → ℝ} {Z : Fin d → E d → ℝ}
      (hz : MemLp z 2 μ) (hZ : ∀ i, MemLp (Z i) 2 μ) :
      (∫ x in Ω, (F - u t) x * z x) + (∑ i, ∫ x in Ω, G i x * Z i x) = 0 ↔
      (∫ x in Ω, u t x * z x) = (∫ s in Ioc 0 t, ∫ x in Ω, f s x * z x) +
        ∑ i, ∫ s in Ioc 0 t, ∫ x in Ω, g i s x * Z i x := by
    simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub (f := fun x => F x * z x) (g := fun x => u t x * z x)
      (hF.integrable_mul hz) ((hs _ ht').integrable_mul hz)]
    have hj (i) : (∫ x in Ω, G i x * Z i x) =
        ∫ s in Ioc 0 t, ∫ x in Ω, g i s x * Z i x := primitive_pair (hg i) ht (hZ i)
    have h₁ : (∫ x in Ω, F x * z x) = ∫ s in Ioc 0 t, ∫ x in Ω, f s x * z x :=
      primitive_pair hf ht hz
    simp only [h₁, hj]
    constructor <;> intro h <;> linarith
  obtain ⟨φ, hφ, hva, hda⟩ := ha
  refine (hi hw hW).mp (RobinTrace.test_limit (hF.sub (hs _ ht')) hG ?_ hw hW hφ hva hda)
  intro ψ hψ
  refine (hi (hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1)
    (Z := fun i => partialDeriv i ψ) (fun i => ?_)).mpr (he _ ht' _ hψ)
  exact ((hψ.1.continuous_fderiv (by simp)).clm_apply
    continuous_const).memLp_of_hasCompactSupport (hψ.2.1.fderiv_apply ℝ _)

private theorem test_current (ho : IsOpen Ω) (hΩ : Bornology.IsBounded Ω)
    (hc : HasInwardCover Ω) (hf : OnCylinder μ T f) (hg : ∀ i, OnCylinder μ T (g i))
    (hs : ∀ s ∈ Ioc 0 T, MemLp (u s) 2 μ) (he : WeakPrimitive Ω T u f g)
    (hd : ∀ i, OnCylinder μ T (D i))
    (hw : ∀ i, ∀ᵐ t ∂ν, IsWeakPartialDerivOn Ω i (u t) (D i t)) (hh : 0 < h) :
    ∀ᵐ t ∂ν, (∫ x in Ω, (u t x - cut T u (t-h) x) * u t x) =
      lag μ h f u t + ∑ i, lag μ h (g i) (D i) t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_all_iff.mpr hw,
    ae_all_iff.mpr (fun i => slices (hd i))] with t ht hw' hd'
  have hu := hs t ht
  have ha := smooth_approx ho hΩ hc hu (D := fun i => D i t) fun i => ⟨hd' i, hw' i⟩
  have h₁ := pair_at hf hg hs he hu hd' ha ht.2
  have h₂ := pair_at hf hg hs he hu hd' ha ((sub_le_self t hh.le).trans ht.2)
  have hm : MemLp (cut T u (t-h)) 2 μ := by
    by_cases hx : t-h ∈ Ioc 0 T
    · rw [cut, indicator_of_mem hx]; exact hs _ hx
    rw [cut, indicator_of_notMem hx]; exact MemLp.zero
  rw [cut, indicator_of_mem ht] at h₁
  have hh' (i) := lag_eq (hg i) ht hh (w := D i) (hd' i)
  simp only [sub_mul, hh', Finset.sum_sub_distrib]
  rw [integral_sub (f := fun x => u t x * u t x) (g := fun x => cut T u (t-h) x * u t x)
    (hu.integrable_mul hu) (hm.integrable_mul hu), h₁, h₂, lag_eq hf ht hh hu]
  ring

/-- On a bounded open set with an inward cover, a weak primitive with `L²` slices and
square-integrable fields `u, D, f, g`, with `D` the spatial weak gradient of `u` almost
everywhere in time, satisfies the energy inequality at almost every terminal time. -/
public theorem primitive_energy (ho : IsOpen Ω) (hΩ : Bornology.IsBounded Ω)
    (hc : HasInwardCover Ω) (hu : OnCylinder μ T u) (hf : OnCylinder μ T f)
    (hg : ∀ i, OnCylinder μ T (g i)) (hs : ∀ s ∈ Ioc 0 T, MemLp (u s) 2 μ)
    (he : WeakPrimitive Ω T u f g) (hd : ∀ i, OnCylinder μ T (D i))
    (hw : ∀ i, ∀ᵐ t ∂ν, IsWeakPartialDerivOn Ω i (u t) (D i t)) :
    ∀ᵐ S ∂ν, (∫ x in Ω, u S x ^ 2) ≤ 2 * ((∫ t in Ioc 0 S, ∫ x in Ω, f t x * u t x) +
      ∑ i, ∫ t in Ioc 0 S, ∫ x in Ω, g i t x * D i t x) := by
  filter_upwards [terminal_limit hu, ae_restrict_mem measurableSet_Ioc] with S hl hS
  have hr := ((lag_limit hf hu hS.2).add
    (tendsto_finsetSum Finset.univ fun i _ => lag_limit (hg i) (hd i) hS.2)).const_mul 2
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hS.1)]
    with h (hh : 0 < h) (hh' : h < S)
  have htest := ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right hS.2))
    (test_current ho hΩ hc hf hg hs he hd hw hh)
  have hslab := slab hu hS.2 hh hh'.le
  have hi (i) := lag_integrable (hg i) (hd i) hS.2 hh
  rw [integral_congr_ae htest, integral_add (lag_integrable hf hu hS.2 hh)
    (integrable_finsetSum _ (fun i _ => hi i)), integral_finsetSum _ (fun i _ => hi i)] at hslab
  rw [← Finset.sum_div, ← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hslab hh.le

private theorem past_mem (hf : OnCylinder μ T f) (h : ℝ) :
    OnCylinder μ T (fun t => cut T f (t-h)) := by
  have hz : MemLp (Function.uncurry (cut T f)) 2 (volume.prod μ) := by
    have he : Function.uncurry (cut T f) =
        (Ioc 0 T ×ˢ (univ : Set (E d))).indicator (Function.uncurry f) := by
      ext ⟨s, x⟩
      by_cases hs : s ∈ Ioc 0 T <;> simp [cut, Function.uncurry, hs]
    rw [he, memLp_indicator_iff_restrict (measurableSet_Ioc.prod
      MeasurableSet.univ).nullMeasurableSet, ← Measure.prod_restrict, Measure.restrict_univ]
    exact hf
  exact (hz.comp_measurePreserving ((measurePreserving_sub_right volume h).prod
    (MeasurePreserving.id μ))).mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)

private theorem test_increment (ho : IsOpen Ω) (hΩ : Bornology.IsBounded Ω)
    (hc : HasInwardCover Ω) (hu : OnCylinder μ T u) (hv : OnCylinder μ T v)
    (hq : OnCylinder μ T q) (hd : ∀ i, OnCylinder μ T (D i))
    (hw : ∀ i, ∀ᵐ t ∂ν, IsWeakPartialDerivOn Ω i (u t) (D i t))
    (ht : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, u t x = ∫ s in Ioc 0 t, v s x)
    (he : ∀ᵐ t ∂ν, ∀ φ, IsTestFunctionOn univ φ →
      (∫ x in Ω, q t x * φ x) + (∑ i, ∫ x in Ω, D i t x * partialDeriv i φ x) = 0)
    (hh : 0 < h) :
    ∀ᵐ t ∂ν, lag μ h v q t +
      (∑ i, ∫ x in Ω, (D i t x - cut T (D i) (t-h) x) * D i t x) = 0 := by
  let Good (s : ℝ) := MemLp (u s) 2 μ ∧
    (∀ i, MemLp (D i s) 2 μ ∧ IsWeakPartialDerivOn Ω i (u s) (D i s)) ∧
     ∀ᵐ x ∂μ, u s x = ∫ r in Ioc 0 s, v r x
  have hgood : ∀ᵐ s ∂ν, Good s := by
    filter_upwards [slices hu, ht, ae_all_iff.mpr hw, ae_all_iff.mpr (fun i => slices (hd i))]
      with s h₁ h₂ h₃ h₄ using ⟨h₁, fun i => ⟨h₄ i, h₃ i⟩, h₂⟩
  have hpast := (measurePreserving_sub_right volume h).quasiMeasurePreserving.ae
    ((ae_restrict_iff' measurableSet_Ioc).mp hgood)
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hgood, ae_restrict_of_ae hpast, he,
    slices hq, ae_all_iff.mpr (fun i => slices (past_mem (hd i) h))]
    with t ht' hnow hprior he' hq' hp
  have pair (s : ℝ) (hs : s ≤ T) (hgs : s ∈ Ioc 0 T → Good s) :
      (∫ r in Ioc 0 s, ∫ x in Ω, v r x * q t x) +
      (∑ i, ∫ x in Ω, cut T (D i) s x * D i t x) = 0 := by
    by_cases h : s ∈ Ioc 0 T
    · obtain ⟨hus, hds, hts⟩ := hgs h
      obtain ⟨φ, hφ, ha, hb⟩ := smooth_approx ho hΩ hc hus (D := fun i => D i s) hds
      have h₁ := RobinTrace.test_limit hq' (g := fun i => D i t) (fun i => (hnow.2.1 i).1)
        he' hus (fun i => (hds i).1) hφ ha hb
      rw [← primitive_pair hv hs hq']
      refine Eq.trans ?_ h₁
      congr 1
      · apply integral_congr_ae
        filter_upwards [hts] with x hx
        rw [hx, mul_comm]
      · refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [cut, indicator_of_mem h, mul_comm]
    · have hs₀ : s ≤ 0 := not_lt.mp fun h' => h ⟨h', hs⟩
      simp [cut, h, Ioc_eq_empty_of_le hs₀]
  have h₁ := pair t ht'.2 (fun _ => hnow)
  have h₂ := pair (t-h) ((sub_le_self _ hh.le).trans ht'.2) hprior
  simp only [cut, indicator_of_mem ht'] at h₁
  have hdiff (i) : (∫ x in Ω, (D i t x - cut T (D i) (t-h) x) * D i t x) =
      (∫ x in Ω, D i t x * D i t x) - ∫ x in Ω, cut T (D i) (t-h) x * D i t x := by
    simp only [sub_mul]
    exact integral_sub ((hnow.2.1 i).1.integrable_mul (hnow.2.1 i).1)
      ((hp i).integrable_mul (hnow.2.1 i).1)
  simp only [hdiff, Finset.sum_sub_distrib]
  rw [lag_eq hv ht' hh hq']
  linarith

/-- Let `Ω` be bounded and open with an inward cover. Let `u, v, D, q` be square integrable
on `(0,T] × Ω`. At almost every time, suppose `u` agrees almost everywhere in space with
the primitive of `v` from zero, has weak spatial gradient `D`, and has Neumann Laplacian
`q` tested against all compact smooth whole-space functions. Then the integral of `v q`
over `(0,S] × Ω` is nonpositive for every `0 ≤ S ≤ T`. -/
public theorem laplacian_pair_nonpos (ho : IsOpen Ω) (hΩ : Bornology.IsBounded Ω)
    (hc : HasInwardCover Ω) (hu : OnCylinder μ T u) (hv : OnCylinder μ T v)
    (hq : OnCylinder μ T q) (hd : ∀ i, OnCylinder μ T (D i))
    (hw : ∀ i, ∀ᵐ t ∂ν, IsWeakPartialDerivOn Ω i (u t) (D i t))
    (ht : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, u t x = ∫ s in Ioc 0 t, v s x)
    (he : ∀ᵐ t ∂ν, ∀ φ, IsTestFunctionOn univ φ →
      (∫ x in Ω, q t x * φ x) + (∑ i, ∫ x in Ω, D i t x * partialDeriv i φ x) = 0)
    (hS : S ∈ Icc 0 T) : (∫ t in Ioc 0 S, ∫ x in Ω, v t x * q t x) ≤ 0 := by
  rcases hS.1.eq_or_lt with hh | hh
  · simp [← hh]
  refine le_of_tendsto (lag_limit hv hq hS.2) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hh)]
    with h (hh : 0 < h) (hh' : h < S)
  apply div_nonpos_of_nonpos_of_nonneg _ hh.le
  let p (i : Fin d) (t : ℝ) := ∫ x in Ω, (D i t x - cut T (D i) (t-h) x) * D i t x
  have hi (i) : IntegrableOn (p i) (Ioc 0 S) :=
    (((on_prefix (hd i) hS.2).sub (on_prefix (past_mem (hd i) h) hS.2)).integrable_mul
      (on_prefix (hd i) hS.2)).integral_prod_left
  have hn (i) : 0 ≤ ∫ t in Ioc 0 S, p i t := by
    have hl := slab (hd i) hS.2 hh hh'.le
    have h0 : 0 ≤ ∫ t in S-h..S, ∫ x in Ω, D i t x ^ 2 :=
      intervalIntegral.integral_nonneg (sub_le_self S hh.le)
        (fun _ _ => integral_nonneg fun _ => sq_nonneg _)
    exact nonneg_of_mul_nonneg_right (h0.trans hl) (by norm_num : (0 : ℝ) < 2)
  have htest := ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right hS.2))
    (test_increment ho hΩ hc hu hv hq hd hw ht he hh)
  have heq : (∫ t in Ioc 0 S, lag μ h v q t + ∑ i, p i t) = 0 := integral_eq_zero_of_ae htest
  rw [integral_add (lag_integrable hv hq hS.2 hh) (integrable_finsetSum _ (fun i _ => hi i)),
    integral_finsetSum _ (fun i _ => hi i)] at heq
  linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => hn i)]

end MathlibExt.Analysis.PDE.WeakEnergy
