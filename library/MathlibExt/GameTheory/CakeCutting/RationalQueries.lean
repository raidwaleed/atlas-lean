/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.RobertsonWebb
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Exact rational queries for piecewise constant densities

Evaluation adds the contributions of all intervals, including any that overlap. For a
positive target the first breakpoint reaching the target and its predecessor bracket the
leftmost cut, even if the density is zero immediately after that cut.
-/

open MeasureTheory Set

namespace MathlibExt

open GameTheory.FairDivision.RobertsonWebb

variable {m : ℕ}

/-- The density with rational data `a`, `b`, `h` adds the nonnegative height `h i` on
`(a i, b i]` for each of the `m` pieces. An interval with `b i ≤ a i` is empty. -/
@[expose] public noncomputable def rationalDensity (a b h : Fin m → ℚ) (hh : ∀ i, 0 ≤ h i) :
    PiecewiseConstantDensity m :=
  ⟨fun i ↦ a i, fun i ↦ b i, fun i ↦ ⟨h i, Rat.cast_nonneg.mpr (hh i)⟩⟩

/-- Compute the sum of the rational heights times the lengths of the overlaps with `[x,y]`.
Each length is `max 0 (min (b i) y - max (a i) x)`. -/
@[expose] public def rationalDensityEval (a b h : Fin m → ℚ) (x y : ℚ) : ℚ :=
  ∑ i, h i * max 0 (min (b i) y - max (a i) x)

private theorem density_integrable (D : PiecewiseConstantDensity m) : Integrable D.density := by
  apply integrable_finsetSum
  intro i _
  exact (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

private theorem density_nonneg (D : PiecewiseConstantDensity m) (t : ℝ) : 0 ≤ D.density t :=
  Finset.sum_nonneg fun i _ ↦ indicator_nonneg (fun _ _ ↦ (D.height i).coe_nonneg) t

private theorem density_integral (D : PiecewiseConstantDensity m) (x y : ℝ) :
    (∫ t in Icc x y, D.density t) =
      ∑ i, (D.height i : ℝ) * max 0 (min (D.hi i) y - max (D.lo i) x) := by
  rw [integral_Icc_eq_integral_Ioc]
  unfold PiecewiseConstantDensity.density
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [setIntegral_indicator measurableSet_Ioc, inter_comm, Ioc_inter_Ioc, setIntegral_const,
      Real.volume_real_Ioc, smul_eq_mul, mul_comm, max_comm]
  intro i _
  exact (integrableOn_const measure_Ioc_lt_top.ne).indicator measurableSet_Ioc

/-- For any finite family of rational intervals with nonnegative rational heights, the
integral over any rational `[x,y]` is the rational sum of the heights times the clipped
overlap lengths. It is zero if `y < x`. Neither normalization nor disjointness is needed. -/
public theorem rational_densities_eval (m : ℕ) (a b h : Fin m → ℚ) (hh : ∀ i, 0 ≤ h i)
    (x y : ℚ) :
    let D := rationalDensity a b h hh
    (∫ t in Icc (x : ℝ) y, D.density t) = (rationalDensityEval a b h x y : ℝ) ∧
      (y < x → (∫ t in Icc (x : ℝ) y, D.density t) = 0) := by
  intro D
  constructor
  · rw [density_integral]
    simp only [D, rationalDensity, rationalDensityEval, Rat.cast_sum, Rat.cast_mul,
      Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_min]
    rfl
  intro hyx
  simp [Icc_eq_empty_of_lt (Rat.cast_lt.mpr hyx : (y : ℝ) < x)]

private theorem normalized_eval (D : PiecewiseConstantDensity m)
    (hmass : (∫ t in Icc (0 : ℝ) 1, D.density t) = 1) :
    ∃ hD : (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (D.density t)) = 1,
      ∀ x y : ℝ, 0 ≤ x → y ≤ 1 → (D.toRWValuation hD).eval x y =
        ∫ t in Icc x y, D.density t := by
  have hi := density_integrable D
  have hn (μ : Measure ℝ) : 0 ≤ᵐ[μ] D.density := Filter.Eventually.of_forall (density_nonneg D)
  refine ⟨?_, ?_⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (hn _), hmass, ENNReal.ofReal_one]
  intro x y hx hy
  have hs : Ioc x y ⊆ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self.trans (Icc_subset_Icc hx hy)
  change D.measure.real (Ioc x y) = _
  rw [measureReal_def, PiecewiseConstantDensity.measure, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict_of_subset hs, integral_Icc_eq_integral_Ioc,
    integral_eq_lintegral_of_nonneg_ae (hn _) hi.aestronglyMeasurable.restrict]

/-- For a positive number of rational pieces with nonnegative heights and unit mass on
`[0,1]`, the Robertson–Webb evaluation at rational `x,y ∈ [0,1]` is the sum of the heights
times `max 0 (min (b i) y - max (a i) x)` if `x ≤ y`, and zero otherwise. The positive
piece count is part of the model, though the integral calculation works also for no pieces. -/
public theorem rational_densities_eval_unit (m : ℕ) (_hm : 0 < m) (a b h : Fin m → ℚ)
    (hh : ∀ i, 0 ≤ h i) :
    let D := rationalDensity a b h hh
    (∫ t in Icc (0 : ℝ) 1, D.density t) = 1 →
      ∃ hD : (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (D.density t)) = 1,
        ∀ x ∈ Icc (0 : ℚ) 1, ∀ y ∈ Icc (0 : ℚ) 1,
          let V := D.toRWValuation hD
          (x ≤ y → V.eval x y = ((∑ i, h i * max 0 (min (b i) y - max (a i) x) : ℚ) : ℝ)) ∧
          (y < x → V.eval x y = 0) := by
  intro D hmass
  obtain ⟨hD, hV⟩ := normalized_eval D hmass
  refine ⟨hD, fun x hx y hy ↦ ?_⟩
  dsimp only
  rw [hV _ _ (Rat.cast_nonneg.mpr hx.1) (by exact_mod_cast hy.2)]
  have H := rational_densities_eval m a b h hh x y
  exact ⟨fun _ ↦ H.1, H.2⟩

/-- The distinct breakpoints for a query starting at `x`: `x`, `1`, and all endpoints of
the given rational pieces strictly between them. -/
@[expose] public def rationalBreakpoints (a b : Fin m → ℚ) (x : ℚ) : Finset ℚ :=
  insert x (insert 1 (((Finset.univ.image a) ∪ (Finset.univ.image b)).filter
    (fun t ↦ x < t ∧ t < 1)))

/-- Compute a rational cut from the last breakpoint below the target in value and the
first one reaching it. The slope is the sum of the heights on the intervening segment.
At target zero or if no such pair exists, return the starting point `x`. -/
@[expose] public def rationalDensityCut (a b h : Fin m → ℚ) (x α : ℚ) : ℚ :=
  let P := rationalBreakpoints a b x
  let V := rationalDensityEval a b h x
  let B := P.filter (fun t ↦ V t < α)
  let A := P.filter (fun t ↦ α ≤ V t)
  if α = 0 then x else if H : B.Nonempty ∧ A.Nonempty then
    let l := B.max' H.1
    let r := A.min' H.2
    let σ := ∑ i, if a i ≤ l ∧ r ≤ b i then h i else 0
    l + (α - V l) / σ
  else x

private theorem breakpoint_bounds {a b : Fin m → ℚ} {x z : ℚ} (hx : x ≤ 1)
    (hz : z ∈ rationalBreakpoints a b x) : x ≤ z ∧ z ≤ 1 := by
  simp only [rationalBreakpoints, Finset.mem_insert, Finset.mem_filter] at hz
  rcases hz with rfl | rfl | ⟨_, hl, hr⟩
  · exact ⟨le_rfl, hx⟩
  · exact ⟨hx, le_rfl⟩
  exact ⟨hl.le, hr.le⟩

/-- Between consecutive breakpoints each indicator is constant on the interval open on
the left and closed on the right, including when a piece ends at the right breakpoint. -/
private theorem value_on_segment (a b h : Fin m → ℚ) (hh : ∀ i, 0 ≤ h i) {x l r : ℚ}
    (hxl : x ≤ l) (hr1 : r ≤ 1)
    (hgap : ∀ z ∈ rationalBreakpoints a b x, z ≤ l ∨ r ≤ z) :
    let D := rationalDensity a b h hh
    let V := fun y : ℝ ↦ ∫ t in Icc (x : ℝ) y, D.density t
    let σ := ∑ i, if a i ≤ l ∧ r ≤ b i then h i else 0
    ∀ y ∈ Icc (l : ℝ) r, V y = V l + σ * (y - l) := by
  intro D V σ y hy
  have outside (z : ℚ) (hz : z ∈ Finset.univ.image a ∪ Finset.univ.image b) :
      z ≤ l ∨ r ≤ z := by
    by_cases hz₁ : z ≤ l
    · exact Or.inl hz₁
    by_cases hz₂ : r ≤ z
    · exact Or.inr hz₂
    apply hgap z
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨hz, hxl.trans_lt (not_le.mp hz₁), (not_le.mp hz₂).trans_le hr1⟩))
  have hconst : EqOn D.density (fun _ ↦ (σ : ℝ)) (Ioc (l : ℝ) y) := by
    intro t ht
    have ht' := ht.2.trans hy.2
    dsimp only [D, rationalDensity, PiecewiseConstantDensity.density, σ]
    rw [Rat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have ha : (a i : ℝ) < t ↔ a i ≤ l := by
      refine ⟨fun hat ↦ ?_, fun hal ↦ (Rat.cast_le.mpr hal).trans_lt ht.1⟩
      exact (outside _ (Finset.mem_union_left _ (Finset.mem_image_of_mem a
        (Finset.mem_univ i)))).resolve_right fun hra ↦ hat.not_ge (ht'.trans (Rat.cast_le.mpr hra))
    have hb : t ≤ (b i : ℝ) ↔ r ≤ b i := by
      refine ⟨fun htb ↦ ?_, fun hrb ↦ ht'.trans (Rat.cast_le.mpr hrb)⟩
      exact (outside _ (Finset.mem_union_right _ (Finset.mem_image_of_mem b
        (Finset.mem_univ i)))).resolve_left fun hbl ↦ ht.1.not_ge (htb.trans (Rat.cast_le.mpr hbl))
    simp only [indicator_apply, mem_Ioc, ha, hb, apply_ite Rat.cast, Rat.cast_zero]
    rfl
  have hi := density_integrable D
  unfold V
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← Ioc_union_Ioc_eq_Ioc (Rat.cast_le.mpr hxl) hy.1,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi.integrableOn
      hi.integrableOn, setIntegral_congr_fun measurableSet_Ioc hconst, setIntegral_const,
    Real.volume_real_Ioc_of_le hy.1, smul_eq_mul, mul_comm]

/-- For rational intervals of nonnegative rational heights, take a rational `x ∈ [0,1]`
and a rational target `α` between zero and the integral from `x` to `1`. Without any mass
normalization, `rationalDensityCut` gives the least real endpoint attaining the target.
It returns `x` at zero. For a positive target the first consecutive breakpoints `l,r`
with `V(l) < α ≤ V(r)` give the answer `l + (α - V(l)) / σ`, where `V` is the integral
from `x` and `σ > 0` is the sum of the heights with `a i ≤ l` and `r ≤ b i`. -/
public theorem rational_densities_cut (m : ℕ) (a b h : Fin m → ℚ) (hh : ∀ i, 0 ≤ h i)
    (x α : ℚ) (hx : x ∈ Icc 0 1) :
    let D := rationalDensity a b h hh
    let V := fun y : ℝ ↦ ∫ t in Icc (x : ℝ) y, D.density t
    let P := rationalBreakpoints a b x
    let c := rationalDensityCut a b h x α
    0 ≤ α → (α : ℝ) ≤ V 1 →
      IsLeast {t ∈ Icc (x : ℝ) 1 | V t = α} (c : ℝ) ∧ (α = 0 → c = x) ∧
      (0 < α → ∃ l ∈ P, ∃ r ∈ P, l < r ∧ (∀ z ∈ P, z ≤ l ∨ r ≤ z) ∧
        V l < α ∧ (α : ℝ) ≤ V r ∧
        let σ := ∑ i, if a i ≤ l ∧ r ≤ b i then h i else 0
        0 < σ ∧ (c : ℝ) = l + ((α : ℝ) - V l) / σ) := by
  intro D V P c hα hrem
  have hx1 : (x : ℝ) ≤ 1 := by exact_mod_cast hx.2
  have hzero : V x = 0 := by
    rw [show V x = _ from integral_Icc_eq_integral_Ioc, Ioc_self, setIntegral_empty]
  rcases hα.eq_or_lt with hα | hα
  · have hc : c = x := by simp [c, rationalDensityCut, hα.symm]
    rw [hc]
    exact ⟨⟨⟨⟨le_rfl, hx1⟩, by rw [← hα, Rat.cast_zero, hzero]⟩, fun t ht ↦ ht.1.1⟩,
      fun _ ↦ rfl, fun hpos ↦ (hpos.ne hα).elim⟩
  have mono : Monotone V := by
    intro s t hst
    exact setIntegral_mono_set (density_integrable D).integrableOn
      (ae_of_all _ (density_nonneg D)) (ae_of_all _ fun _ hz ↦ Icc_subset_Icc_right hst hz)
  let E := rationalDensityEval a b h x
  have he (t : ℚ) : V t = (E t : ℝ) := (rational_densities_eval m a b h hh x t).1
  let B := P.filter (fun t ↦ E t < α)
  let A := P.filter (fun t ↦ α ≤ E t)
  have hB : B.Nonempty := by
    refine ⟨x, Finset.mem_filter.mpr ⟨by simp [P, rationalBreakpoints], ?_⟩⟩
    apply (Rat.cast_lt (K := ℝ)).mp
    rw [← he, hzero]
    exact Rat.cast_pos.mpr hα
  have hA : A.Nonempty := by
    refine ⟨1, Finset.mem_filter.mpr ⟨by simp [P, rationalBreakpoints], ?_⟩⟩
    apply (Rat.cast_le (K := ℝ)).mp
    rwa [← he, Rat.cast_one]
  let l := B.max' hB
  let r := A.min' hA
  obtain ⟨hlP, hl⟩ := Finset.mem_filter.mp (B.max'_mem hB)
  obtain ⟨hrP, hr⟩ := Finset.mem_filter.mp (A.min'_mem hA)
  have hlv : V l < α := by rw [he]; exact Rat.cast_lt.mpr hl
  have hrv : (α : ℝ) ≤ V r := by rw [he]; exact Rat.cast_le.mpr hr
  have hlr : l < r := lt_of_not_ge fun hrl ↦
    hlv.not_ge (hrv.trans (mono (Rat.cast_le.mpr hrl)))
  have hgap (z : ℚ) (hz : z ∈ P) : z ≤ l ∨ r ≤ z := by
    rcases lt_or_ge (E z) α with hz' | hz'
    · exact Or.inl (B.le_max' z (Finset.mem_filter.mpr ⟨hz, hz'⟩))
    · exact Or.inr (A.min'_le z (Finset.mem_filter.mpr ⟨hz, hz'⟩))
  have hxl : x ≤ l := (breakpoint_bounds hx.2 hlP).1
  have hr1 : r ≤ 1 := (breakpoint_bounds hx.2 hrP).2
  let σ := ∑ i, if a i ≤ l ∧ r ≤ b i then h i else 0
  have line : ∀ t ∈ Icc (l : ℝ) r, V t = V l + σ * (t - l) :=
    value_on_segment a b h hh hxl hr1 hgap
  have hlr' : (l : ℝ) < r := Rat.cast_lt.mpr hlr
  have hright := line r ⟨hlr'.le, le_rfl⟩
  have hs : 0 < (σ : ℝ) :=
    pos_of_mul_pos_left (by linarith only [hright, hrv, hlv]) (sub_nonneg.mpr hlr'.le)
  have hc : (c : ℝ) = l + ((α : ℝ) - V l) / σ := by
    have hc' : c = l + (α - E l) / σ := by
      simp only [c, rationalDensityCut, ite_eq_right hα.ne']
      rw [dite_eq_left (And.intro hB hA)]
    rw [hc', Rat.cast_add, Rat.cast_div, Rat.cast_sub, he]
  refine ⟨?_, fun hz ↦ (hα.ne' hz).elim,
    fun _ ↦ ⟨l, hlP, r, hrP, hlr, hgap, hlv, hrv, Rat.cast_pos.mp hs, hc⟩⟩
  have hlc : (l : ℝ) < c := hc.symm ▸ lt_add_of_pos_right _ (div_pos (sub_pos.mpr hlv) hs)
  have hcr : (c : ℝ) ≤ r := by
    rw [hc, add_comm, ← le_sub_iff_add_le, div_le_iff₀ hs]
    linarith only [hright, hrv]
  have hval : V c = α := by
    rw [line c ⟨hlc.le, hcr⟩, hc, add_sub_cancel_left, mul_div_cancel₀ _ hs.ne', add_sub_cancel]
  have hr1' : (r : ℝ) ≤ 1 := by exact_mod_cast hr1
  refine ⟨⟨⟨(Rat.cast_le.mpr hxl).trans hlc.le, hcr.trans hr1'⟩, hval⟩, ?_⟩
  rintro t ⟨_, ht⟩
  by_contra! htc
  rcases le_or_gt t (l : ℝ) with htl | hlt
  · exact hlv.not_ge (ht ▸ mono htl)
  have hlt' := mul_lt_mul_of_pos_left (sub_lt_sub_right htc (l : ℝ)) hs
  linarith only [hlt', line t ⟨hlt.le, htc.le.trans hcr⟩, line c ⟨hlc.le, hcr⟩, ht, hval]

/-- For a positive number of rational pieces with nonnegative heights and unit mass on
`[0,1]`, take a rational `x ∈ [0,1]` and a rational target between zero and the remaining
value. The leftmost Robertson–Webb cut equals the rational answer. This is `x` at zero.
For `α > 0`, let `l,r` be the first consecutive breakpoints with `V([x,l]) < α ≤ V([x,r])`.
The answer is `l + (α - V([x,l])) / σ`, where `σ` is the positive sum of the heights with
`a i ≤ l` and `r ≤ b i`. The positive piece count is part of the model and is not needed
for the general cut calculation. -/
public theorem rational_densities_cut_unit (m : ℕ) (_hm : 0 < m) (a b h : Fin m → ℚ)
    (hh : ∀ i, 0 ≤ h i) :
    let D := rationalDensity a b h hh
    (∫ t in Icc (0 : ℝ) 1, D.density t) = 1 →
      ∃ hD : (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (D.density t)) = 1,
        ∀ (x α : ℚ) (hx : (x : ℝ) ∈ Icc 0 1)
          (hα : (α : ℝ) ∈ Icc 0 ((D.toRWValuation hD).eval x 1)),
          let P := rationalBreakpoints a b x
          let c := rationalDensityCut a b h x α
          (D.toRWValuation hD).cut x α hx hα = c ∧ (α = 0 → c = x) ∧
          (0 < α → ∃ l ∈ P, ∃ r ∈ P, l < r ∧ (∀ z ∈ P, z ≤ l ∨ r ≤ z) ∧
            (D.toRWValuation hD).eval x l < α ∧ (α : ℝ) ≤ (D.toRWValuation hD).eval x r ∧
            let σ := ∑ i, if a i ≤ l ∧ r ≤ b i then h i else 0
            0 < σ ∧ (c : ℝ) = l + ((α : ℝ) - (D.toRWValuation hD).eval x l) / σ) := by
  intro D hmass
  obtain ⟨hD, hV⟩ := normalized_eval D hmass
  refine ⟨hD, ?_⟩
  intro x α hx hα P c
  have hx' : x ∈ Icc (0 : ℚ) 1 := ⟨Rat.cast_nonneg.mp hx.1, by exact_mod_cast hx.2⟩
  have hrem := hα.2
  rw [hV x 1 hx.1 le_rfl] at hrem
  obtain ⟨hl, hz, hp⟩ := rational_densities_cut m a b h hh x α hx' (Rat.cast_nonneg.mp hα.1) hrem
  refine ⟨?_, hz, fun hpos ↦ ?_⟩
  · have hset : {t ∈ Icc (x : ℝ) 1 | (D.toRWValuation hD).eval x t = α} =
        {t ∈ Icc (x : ℝ) 1 | (∫ s in Icc (x : ℝ) t, D.density s) = α} := by
      ext t
      exact and_congr_right fun ht ↦ by rw [hV x t hx.1 ht.2]
    have hs := (D.toRWValuation hD).cut_spec x α hx hα
    rw [hset] at hs
    exact hs.unique hl
  obtain ⟨l, hlP, r, hrP, hlr, hgap, hlow, hhigh, hs, heq⟩ := hp hpos
  refine ⟨l, hlP, r, hrP, hlr, hgap, ?_⟩
  have hle (z : ℚ) (hz : z ∈ P) : (z : ℝ) ≤ 1 := by
    exact_mod_cast (breakpoint_bounds hx'.2 hz).2
  rw [hV x l hx.1 (hle l hlP), hV x r hx.1 (hle r hrP)]
  exact ⟨hlow, hhigh, hs, heq⟩

end MathlibExt
