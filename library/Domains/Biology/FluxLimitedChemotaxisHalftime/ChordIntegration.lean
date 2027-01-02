/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Interpolation of test densities in time

On a compact set of times retain a continuous scalar function, and on the complementary
intervals interpolate its endpoint values. Right derivatives at points accumulated from
the right are preserved. In a gap, including its left endpoint, use the chord slope.
For separately continuous test densities with integrable spatial slices, suppose
the resulting right derivatives are continuous and integrable in space, have
nonnegative spatial integrals, and their negative parts have uniformly bounded
spatial integrals. Then the endpoint integrals are ordered for a finite measure
on a second countable metrizable space with measurable opens.
-/

namespace FluxLimitedChemotaxis

open MeasureTheory Filter Topology Set
open scoped ENNReal

noncomputable section

variable {K : Set ℝ} {a b t u v : ℝ}

private def chord (K : Set ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  let l := sSup (K ∩ Iic t)
  let r := sInf (K ∩ Ici t)
  f l + (t - l) * ((f r - f l) / (r - l))

private lemma chord_mem (f : ℝ → ℝ) (ht : t ∈ K) : chord K f t = f t := by
  have hm : IsGreatest (K ∩ Iic t) t := ⟨⟨ht, le_rfl⟩, fun _ h ↦ h.2⟩
  simp [chord, hm.csSup_eq]

private lemma chord_gap (f : ℝ → ℝ) (hu : u ∈ K) (hv : v ∈ K)
    (hg : ∀ z ∈ K, z ≤ u ∨ v ≤ z) (ht : t ∈ Icc u v) :
    chord K f t = f u + (t - u) * ((f v - f u) / (v - u)) := by
  rcases ht.1.eq_or_lt with rfl | h
  · simp [chord_mem f hu]
  rcases ht.2.eq_or_lt with rfl | k
  · rw [chord_mem f hv, mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne'), add_sub_cancel]
  have hl : IsGreatest (K ∩ Iic t) u := ⟨⟨hu, h.le⟩, fun z hz ↦
    (hg z hz.1).resolve_right (not_le.mpr (lt_of_le_of_lt hz.2 k))⟩
  have hr : IsLeast (K ∩ Ici t) v := ⟨⟨hv, k.le⟩, fun z hz ↦
    (hg z hz.1).resolve_left (not_le.mpr (lt_of_lt_of_le h hz.2))⟩
  simp only [chord, hl.csSup_eq, hr.csInf_eq]

private lemma chord_lineMap (f : ℝ → ℝ) (hu : u ∈ K) (hv : v ∈ K) (huv : u ≤ v)
    (hg : ∀ z ∈ K, z ≤ u ∨ v ≤ z) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    chord K f (AffineMap.lineMap u v w) = AffineMap.lineMap (f u) (f v) w := by
  have hw' := lineMap_mem_segment ℝ u v hw
  rw [segment_eq_Icc huv] at hw'
  rw [chord_gap f hu hv hg hw']
  simp only [AffineMap.lineMap_apply_module, smul_eq_mul]
  rcases huv.eq_or_lt with rfl | h
  · ring
  have := sub_ne_zero.mpr h.ne'
  field_simp
  ring

private lemma brackets (hK : IsCompact K) (ha : a ∈ K) (hb : b ∈ K)
    (ht : t ∈ Icc a b) :
    ∃ u ∈ K, ∃ v ∈ K, u ≤ v ∧ (∀ z ∈ K, z ≤ u ∨ v ≤ z) ∧
      ∃ w ∈ Icc (0 : ℝ) 1, t = AffineMap.lineMap u v w := by
  obtain ⟨u, hu⟩ := (hK.inter_right isClosed_Iic).exists_isGreatest ⟨a, ha, ht.1⟩
  obtain ⟨v, hv⟩ := (hK.inter_right isClosed_Ici).exists_isLeast ⟨b, hb, ht.2⟩
  have h : u ≤ t := hu.1.2
  have k : t ≤ v := hv.1.2
  refine ⟨u, hu.1.1, v, hv.1.1, h.trans k, fun z hz ↦ ?_, ?_⟩
  · exact (le_total z t).imp (fun e ↦ hu.2 ⟨hz, e⟩) (fun e ↦ hv.2 ⟨hz, e⟩)
  have hs : t ∈ segment ℝ u v := (segment_eq_Icc (h.trans k)).symm ▸
    (show t ∈ Icc u v from ⟨h, k⟩)
  rw [segment_eq_image_lineMap] at hs
  obtain ⟨w, hw, e⟩ := hs
  exact ⟨w, hw, e.symm⟩

private lemma continuousOn_chord (hK : IsCompact K) (ha : a ∈ K) (hb : b ∈ K)
    {f : ℝ → ℝ} (hf : ContinuousOn f K) : ContinuousOn (chord K f) (Icc a b) := by
  -- The admissible endpoint pairs and barycentric coefficients form a compact set.
  let S : Set (ℝ × ℝ × ℝ) := (K ×ˢ K ×ˢ Icc (0 : ℝ) 1) ∩
    ({p | p.1 ≤ p.2.1} ∩ ⋂ z ∈ K, {p | z ≤ p.1} ∪ {p | p.2.1 ≤ z})
  have hs : IsCompact S := by
    refine (hK.prod (hK.prod isCompact_Icc)).inter_right
      ((isClosed_le continuous_fst continuous_snd.fst).inter ?_)
    exact isClosed_iInter fun z ↦ isClosed_iInter fun _ ↦
      (isClosed_le continuous_const continuous_fst).union
        (isClosed_le continuous_snd.fst continuous_const)
  let r (p : ℝ × ℝ × ℝ) := AffineMap.lineMap p.1 p.2.1 p.2.2
  let g (p : ℝ × ℝ × ℝ) := AffineMap.lineMap (f p.1) (f p.2.1) p.2.2
  have hr : Continuous r := by
    simp only [r, AffineMap.lineMap_apply_module, smul_eq_mul]
    fun_prop
  have hgf : ContinuousOn g S := by
    simp only [g, AffineMap.lineMap_apply_module, smul_eq_mul]
    exact ((continuousOn_const.sub continuousOn_snd.snd).mul
      (hf.comp continuousOn_fst fun _ (h : _ ∈ S) ↦ h.1.1)).add
      (continuousOn_snd.snd.mul (hf.comp continuousOn_snd.fst fun _ (h : _ ∈ S) ↦ h.1.2.1))
  refine continuousOn_iff_isClosed.mpr fun U hU ↦ ⟨r '' (S ∩ g ⁻¹' U),
    (IsCompact.image (hs.of_isClosed_subset
      (hgf.preimage_isClosed_of_isClosed hs.isClosed hU) inter_subset_left) hr).isClosed, ?_⟩
  ext t
  constructor
  · rintro ⟨ht, hab⟩
    obtain ⟨u, hu, v, hv, huv, hg, w, hw, rfl⟩ := brackets hK ha hb hab
    refine ⟨⟨(u, v, w), ⟨⟨⟨hu, hv, hw⟩, huv, mem_iInter₂.mpr hg⟩, ?_⟩, rfl⟩, hab⟩
    change AffineMap.lineMap (f u) (f v) w ∈ U
    rwa [← chord_lineMap f hu hv huv hg hw]
  · rintro ⟨⟨p, ⟨hp, hg⟩, rfl⟩, ht⟩
    refine ⟨?_, ht⟩
    change chord K f (AffineMap.lineMap p.1 p.2.1 p.2.2) ∈ U
    rw [chord_lineMap f hp.1.1 hp.1.2.1 hp.2.1 (mem_iInter₂.mp hp.2.2) hp.1.2.2]
    exact hg

private lemma right_cases (hK : IsCompact K) (ha : a ∈ K) (hb : b ∈ K)
    (ht : t ∈ Ioo a b) :
    (t ∈ K ∧ ∀ z > t, ∃ y ∈ K, y ∈ Ioo t z) ∨
      ∃ u ∈ K, ∃ v ∈ K, t ∈ Ico u v ∧ ∀ z ∈ K, z ≤ u ∨ v ≤ z := by
  by_cases h : ∀ z > t, ∃ y ∈ K, y ∈ Ioo t z
  · refine Or.inl ⟨hK.isClosed.closure_subset ?_, h⟩
    apply mem_closure_iff.mpr
    intro U hU htU
    obtain ⟨z, hz, hzU⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds htU))
    obtain ⟨y, hy, hyz⟩ := h z hz
    exact ⟨y, hzU hyz, hy⟩
  push Not at h
  obtain ⟨z, hz, h⟩ := h
  obtain ⟨u, hu⟩ := (hK.inter_right isClosed_Iic).exists_isGreatest ⟨a, ha, ht.1.le⟩
  obtain ⟨v, hv⟩ := (hK.inter_right (isClosed_Ici (a := min z b))).exists_isLeast
    ⟨b, hb, min_le_right _ _⟩
  refine Or.inr ⟨u, hu.1.1, v, hv.1.1, ⟨hu.1.2, (lt_min hz ht.2).trans_le hv.1.2⟩, ?_⟩
  intro y hy
  rcases le_or_gt y t with hyt | hyt
  · exact Or.inl (hu.2 ⟨hy, hyt⟩)
  exact Or.inr (hv.2 ⟨hy, (min_le_left _ _).trans (le_of_not_gt fun e ↦ h y hy ⟨hyt, e⟩)⟩)

private lemma deriv_chord_accum (hK : IsCompact K) (ht : t ∈ K)
    (hr : ∀ z > t, ∃ y ∈ K, y ∈ Ioo t z) {f : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivWithinAt f d (Ioi t) t) :
    HasDerivWithinAt (chord K f) d (Ioi t) t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hd ⊢
  intro c hc
  obtain ⟨z, hz, he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hd hc)
  obtain ⟨y, hy, hty, hyz⟩ := hr z hz
  refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨y, hty, ?_⟩
  intro s hs
  obtain ⟨u, hu, v, hv, huv, hg, w, hw, e⟩ := brackets hK ht hy
    (show s ∈ Icc t y from ⟨hs.1.le, hs.2.le⟩)
  have hx := lineMap_mem_segment ℝ u v hw
  rw [segment_eq_Icc huv, ← e] at hx
  have htu : t < u := by
    obtain ⟨m, hm, htm, hms⟩ := hr s hs.1
    exact htm.trans_le ((hg m hm).resolve_right (not_le.mpr (hms.trans_le hx.2)))
  have hvz : v < z := by
    exact ((hg y hy).resolve_left (not_le.mpr (hx.1.trans_lt hs.2))).trans_lt hyz
  have err (p : ℝ) (hp : p ∈ Ioo t z) :
      |f p - f t - (p - t) * d| ≤ c * (p - t) := by
    simpa [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hp.1)] using he hp
  change ‖chord K f s - chord K f t - (s - t) • d‖ ≤ c * ‖s - t‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hs.1), smul_eq_mul,
    chord_mem f ht, e, chord_lineMap f hu hv huv hg hw]
  simp only [AffineMap.lineMap_apply_module, smul_eq_mul]
  rw [show (1 - w) * f u + w * f v - f t - ((1 - w) * u + w * v - t) * d =
    (1 - w) * (f u - f t - (u - t) * d) + w * (f v - f t - (v - t) * d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hw.1, abs_of_nonneg (sub_nonneg.mpr hw.2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left (err u ⟨htu, huv.trans_lt hvz⟩)
    (sub_nonneg.mpr hw.2)) (mul_le_mul_of_nonneg_left
      (err v ⟨htu.trans_le huv, hvz⟩) hw.1)).trans_eq (by ring)

private lemma deriv_chord_gap (f : ℝ → ℝ) (hu : u ∈ K) (hv : v ∈ K)
    (ht : t ∈ Ico u v) (hg : ∀ z ∈ K, z ≤ u ∨ v ≤ z) :
    HasDerivWithinAt (chord K f) ((f v - f u) / (v - u)) (Ioi t) t := by
  have d := (((hasDerivAt_id' t).sub_const u).mul_const
    ((f v - f u) / (v - u))).const_add (f u)
  rw [one_mul] at d
  refine d.hasDerivWithinAt.congr_of_eventuallyEq ?_ (chord_gap f hu hv hg ⟨ht.1, ht.2.le⟩)
  exact mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨v, ht.2, fun s hs ↦
    chord_gap f hu hv hg ⟨ht.1.trans hs.1.le, hs.2.le⟩⟩

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- Retain just enough positive variation to balance the negative part in each slice.
The resulting minorant is integrable on the product, so the scalar right derivative
inequality can be integrated in space. -/
private theorem compare_rates (hab : a ≤ b) {C : ℝ} {g d : ℝ → X → ℝ}
    (hg : ∀ x, ContinuousOn (fun t ↦ g t x) (Icc a b))
    (hd : ∀ x, ∀ t ∈ Ioo a b, HasDerivWithinAt (fun s ↦ g s x) (d t x) (Ioi t) t)
    (hm : Measurable (Function.uncurry d)) (hi : ∀ t, Integrable (d t) μ)
    (hp : ∀ t, 0 ≤ ∫ x, d t x ∂μ)
    (hn : ∀ t, (∫ x, max (-d t x) 0 ∂μ) ≤ C)
    (ha : Integrable (g a) μ) (hb : Integrable (g b) μ) :
    (∫ x, g a x ∂μ) ≤ ∫ x, g b x ∂μ := by
  let P (t : ℝ) (x : X) := max (d t x) 0
  let N (t : ℝ) (x : X) := max (-d t x) 0
  have p (t) : Integrable (P t) μ := (hi t).pos_part
  have n (t) : Integrable (N t) μ := (hi t).neg_part
  have diff t x : P t x - N t x = d t x := by unfold P N; grind
  have bal t : (∫ x, N t x ∂μ) ≤ ∫ x, P t x ∂μ := by
    rw [← sub_nonneg, ← integral_sub (p t) (n t)]
    simpa only [diff] using hp t
  let r t := (∫ x, N t x ∂μ) / (∫ x, P t x ∂μ)
  have scale t : r t ∈ Icc (0 : ℝ) 1 ∧ r t * (∫ x, P t x ∂μ) = ∫ x, N t x ∂μ := by
    have nn : 0 ≤ ∫ x, N t x ∂μ := integral_nonneg fun _ ↦ le_max_right _ _
    rcases (nn.trans (bal t)).eq_or_lt with h | h
    · simp [r, ← h, (nn.antisymm ((bal t).trans h.ge)).symm]
    exact ⟨⟨div_nonneg nn h.le, (div_le_one h).2 (bal t)⟩, div_mul_cancel₀ _ h.ne'⟩
  have pm : Measurable (Function.uncurry P) := hm.sup measurable_const
  have nm : Measurable (Function.uncurry N) := hm.neg.sup measurable_const
  have rm : Measurable r :=
    (nm.stronglyMeasurable.integral_prod_right (ν := μ)).measurable.div
      (pm.stronglyMeasurable.integral_prod_right (ν := μ)).measurable
  let F t x := r t * P t x - N t x
  have fm : Measurable (Function.uncurry F) := ((rm.comp measurable_fst).mul pm).sub nm
  have fi t : Integrable (F t) μ := ((p t).const_mul _).sub (n t)
  have zero t : (∫ x, F t x ∂μ) = 0 := by
    unfold F
    rw [integral_sub ((p t).const_mul _) (n t), integral_const_mul, (scale t).2, sub_self]
  have bound t : (∫ x, ‖F t x‖ ∂μ) ≤ 2 * C := by
    calc
      _ ≤ ∫ x, r t * P t x + N t x ∂μ := by
        refine integral_mono (fi t).norm (((p t).const_mul _).add (n t)) fun x ↦ ?_
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans_eq (by
          rw [abs_of_nonneg (mul_nonneg (scale t).1.1 (show 0 ≤ P t x from le_max_right _ _)),
            abs_of_nonneg (show 0 ≤ N t x from le_max_right _ _)])
      _ ≤ 2 * C := by
        rw [integral_add ((p t).const_mul _) (n t), integral_const_mul, (scale t).2, two_mul]
        exact add_le_add (hn t) (hn t)
  let ν := volume.restrict (Icc a b)
  have hF : Integrable (Function.uncurry F) (ν.prod μ) := by
    refine (integrable_prod_iff fm.aestronglyMeasurable).2 ⟨Eventually.of_forall fi, ?_⟩
    refine (integrableOn_const (μ := volume) (s := Icc a b) (C := 2 * C)
      isCompact_Icc.measure_lt_top.ne).mono'
      (fm.norm.stronglyMeasurable.integral_prod_right' (ν := μ)).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact bound t
  have hx : (fun x ↦ ∫ t, F t x ∂ν) ≤ᵐ[μ] fun x ↦ g b x - g a x := by
    filter_upwards [hF.prod_left_ae] with x hxi
    have le t (_ : t ∈ Ioo a b) : F t x ≤ d t x :=
      (sub_le_sub_right (mul_le_of_le_one_left (show 0 ≤ P t x from le_max_right _ _)
        (scale t).1.2) (N t x)).trans_eq (diff t x)
    have h := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab (hg x) (hd x)
      (φ := fun t ↦ F t x) hxi le
    rwa [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc] at h
  have h := integral_mono_ae hF.integral_prod_right (hb.sub ha) hx
  change (∫ x, ∫ t, F t x ∂ν ∂μ) ≤ ∫ x, g b x - g a x ∂μ at h
  rw [← integral_integral_swap hF, integral_sub hb ha] at h
  simpa [zero] using h

variable [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
  [SecondCountableTopology X] [OpensMeasurableSpace X]

/-- Compare the endpoint integrals of a test density on a finite measure space with
second countable metrizable topology and measurable opens. On the compact set of times
`K ⊆ [a,b]` containing both endpoints, the density is continuous in each variable
separately with integrable spatial slices. At interior times in `K` it has a pointwise
right derivative continuous and integrable in space. Its spatial integral is
nonnegative, and the spatial integral of its negative part is at most `C ≥ 0`.
Across each gap the endpoint integrals are ordered, and the integral of the positive
part of the drop is at most `C` times the gap length.
No time integrability of the full derivative is required. -/
public theorem integral_le_of_chords {f : ℝ → X → ℝ} {C : ℝ}
    (hK : IsCompact K) (hsub : K ⊆ Icc a b) (ha : a ∈ K) (hb : b ∈ K) (hC : 0 ≤ C)
    (htime : ∀ x, ContinuousOn (fun t ↦ f t x) K)
    (hspace : ∀ t ∈ K, Continuous (f t)) (hi : ∀ t ∈ K, Integrable (f t) μ)
    (hder : ∀ t ∈ K, t ∈ Ioo a b → ∃ d : X → ℝ,
      (∀ x, HasDerivWithinAt (fun s ↦ f s x) (d x) (Ioi t) t) ∧
      Continuous d ∧ Integrable d μ ∧ (0 ≤ ∫ x, d x ∂μ) ∧ (∫ x, max (-d x) 0 ∂μ) ≤ C)
    (hgap : ∀ u ∈ K, ∀ v ∈ K, u < v → (∀ z ∈ K, z ≤ u ∨ v ≤ z) →
      (∫ x, f u x ∂μ) ≤ (∫ x, f v x ∂μ) ∧
      (∫ x, max (f u x - f v x) 0 ∂μ) ≤ C * (v - u)) :
    (∫ x, f a x ∂μ) ≤ ∫ x, f b x ∂μ := by
  let g t x := chord K (fun s ↦ f s x) t
  have mem t (ht : t ∈ K) : g t = f t := funext fun _ ↦ chord_mem _ ht
  let D t x := (Ioo a b).indicator (fun s ↦ derivWithin (fun r ↦ g r x) (Ioi s) s) t
  have rate t (ht : t ∈ Ioo a b) : ∃ d : X → ℝ,
      (∀ x, HasDerivWithinAt (fun s ↦ g s x) (d x) (Ioi t) t) ∧
      Continuous d ∧ Integrable d μ ∧ (0 ≤ ∫ x, d x ∂μ) ∧ (∫ x, max (-d x) 0 ∂μ) ≤ C := by
    rcases right_cases hK ha hb ht with ⟨h, hr⟩ | ⟨u, hu, v, hv, huv, h⟩
    · obtain ⟨d, hd, hs⟩ := hder t h ht
      exact ⟨d, fun x ↦ deriv_chord_accum hK h hr (hd x), hs⟩
    have hpos := sub_pos.mpr (huv.1.trans_lt huv.2)
    obtain ⟨hinc, hdrop⟩ := hgap u hu v hv (sub_pos.mp hpos) h
    refine ⟨fun x ↦ (f v x - f u x) / (v - u), fun x ↦ deriv_chord_gap _ hu hv huv h,
      ((hspace v hv).sub (hspace u hu)).div_const _,
      ((hi v hv).sub (hi u hu)).div_const _, ?_, ?_⟩
    · rw [integral_div, integral_sub (hi v hv) (hi u hu)]
      exact div_nonneg (sub_nonneg.mpr hinc) hpos.le
    · have he x : max (-((f v x - f u x) / (v - u))) 0 =
          max (f u x - f v x) 0 / (v - u) := by
        rw [← neg_div, neg_sub]
        rcases le_total (f u x) (f v x) with hx | hx
        · rw [max_eq_right (sub_nonpos.mpr hx),
            max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hpos.le), zero_div]
        · rw [max_eq_left (sub_nonneg.mpr hx),
            max_eq_left (div_nonneg (sub_nonneg.mpr hx) hpos.le)]
      simp_rw [he, integral_div]
      exact (div_le_iff₀ hpos).mpr hdrop
  have eq t (ht : t ∈ Ioo a b) (d : X → ℝ)
      (hd : ∀ x, HasDerivWithinAt (fun s ↦ g s x) (d x) (Ioi t) t) : D t = d := by
    funext x
    exact (indicator_of_mem ht _).trans ((hd x).derivWithin (uniqueDiffWithinAt_Ioi _))
  have bounds t : Continuous (D t) ∧ Integrable (D t) μ ∧
      (0 ≤ ∫ x, D t x ∂μ) ∧ (∫ x, max (-D t x) 0 ∂μ) ≤ C := by
    by_cases ht : t ∈ Ioo a b
    · obtain ⟨d, hd, h⟩ := rate t ht
      rwa [eq t ht d hd]
    have hz : D t = fun _ ↦ 0 := funext fun _ ↦ indicator_of_notMem ht _
    rw [hz]
    exact ⟨continuous_const, integrable_zero _ _ _, by simp, by simpa using hC⟩
  have hm : Measurable (Function.uncurry D) :=
    (measurable_uncurry_of_continuous_of_measurable (u := fun x t ↦ D t x)
      (fun t ↦ (bounds t).1) (fun x ↦
        (measurable_derivWithin_Ioi (fun t ↦ g t x)).indicator measurableSet_Ioo)).comp
          measurable_swap
  rw [← mem a ha, ← mem b hb]
  refine compare_rates (hsub ha).2 (fun x ↦ continuousOn_chord hK ha hb (htime x)) ?_ hm
    (fun t ↦ (bounds t).2.1) (fun t ↦ (bounds t).2.2.1) (fun t ↦ (bounds t).2.2.2)
    (by rw [mem a ha]; exact hi a ha) (by rw [mem b hb]; exact hi b hb)
  intro x t ht
  obtain ⟨d, hd, -⟩ := rate t ht
  rw [eq t ht d hd]
  exact hd x

end

end FluxLimitedChemotaxis
