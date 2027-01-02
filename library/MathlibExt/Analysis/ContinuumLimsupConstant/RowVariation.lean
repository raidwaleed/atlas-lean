/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ContinuumLimsupConstant.Transfer
public import MathlibExt.Analysis.ContinuumLimsupConstant.HalfPlane
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Variation estimates for Cauchy averages

Translating or increasing the scale changes the kernel by at most a multiple of the kernel
itself. Integrating that estimate against the difference of two densities bounds the extra
variation caused by a reset. The mass, duality and composition formulas then allow the finite
transfer theorem to be applied to Cauchy averages.
-/

open MeasureTheory Set Function Real
noncomputable section
namespace MathlibExt.Analysis.ContinuumLimsupConstantWanted.Band

variable {T s t h : ℝ} {f g : ℝ → ℝ}

private lemma kernel_mass (hs : 0 < s) : ∫ u, kernel s u = 1 := by
  exact ProbabilityTheory.integral_cauchyPDFReal_eq_one 0 (Real.toNNReal_pos.mpr hs).ne'

private lemma kernel_pos (hs : 0 < s) (u : ℝ) : 0 < kernel s u := by
  rw [kernel_eq hs]
  positivity

private lemma kernel_int (s : ℝ) : Integrable (kernel s) :=
  ProbabilityTheory.integrable_cauchyPDFReal _

private lemma kernel_meas (s : ℝ) : Measurable (kernel s) :=
  ProbabilityTheory.measurable_cauchyPDFReal _ _

private lemma avg_shift (s h x : ℝ) (f : ℝ → ℝ) :
    avg s f (x + h) = ∫ u, kernel s (u - h) * f (x + u) := by
  rw [← integral_add_right_eq_self (fun u => kernel s (u - h) * f (x + u)) h]
  simp only [avg, add_sub_cancel_right, ← add_assoc, add_right_comm x h]

private lemma Density.weighted (hf : Density T f) {k : ℝ → ℝ} (hk : Integrable k)
    (x : ℝ) : Integrable (fun u => k u * f (x + u)) := by
  refine hk.norm.mono' (hk.aestronglyMeasurable.mul
    (hf.measurable.comp (measurable_const.add measurable_id)).aestronglyMeasurable) ?_
  filter_upwards with u
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf.bounds _).1]; exact (hf.bounds _).2)

private lemma Density.dist (hf : Density T f) (hg : Density T g) :
    Density T (fun x => |f x - g x|) := by
  refine ⟨continuous_abs.measurable.comp (hf.measurable.sub hg.measurable), fun x => ?_,
    fun x => ⟨abs_nonneg _, ?_⟩⟩
  · rw [hf.periodic, hg.periodic]
  · rw [abs_le]
    constructor <;> linarith [(hf.bounds x).1, (hf.bounds x).2, (hg.bounds x).1, (hg.bounds x).2]

private lemma avg_density (hs : 0 < s) (hf : Density T f) : Density T (avg s f) := by
  constructor
  · have hm : Measurable (fun z : ℝ × ℝ => kernel s z.2 * f (z.1 + z.2)) :=
      ((kernel_meas s).comp measurable_snd).mul
        (hf.measurable.comp (measurable_fst.add measurable_snd))
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  · intro x
    simp only [avg, add_right_comm x T, hf.periodic _]
  · intro x
    refine ⟨integral_nonneg fun u => mul_nonneg (kernel_pos hs u).le (hf.bounds _).1, ?_⟩
    refine le_trans ?_ (kernel_mass hs).le
    exact integral_mono (hf.weighted (kernel_int s) x) (kernel_int s) fun u =>
      mul_le_of_le_one_right (kernel_pos hs u).le (hf.bounds _).2

private lemma swap_pair (hT : 0 < T) (hs : 0 < s) (hf : Density T f) (hg : Density T g) :
    (∫ x in (0 : ℝ)..T, avg s f x * g x) =
      ∫ u, kernel s u * ∫ x in (0 : ℝ)..T, f (x + u) * g x := by
  let μ := volume.restrict (Ioc (0 : ℝ) T)
  have : IsFiniteMeasure μ := by unfold μ; infer_instance
  have H : Integrable (fun z : ℝ × ℝ => kernel s z.2 * f (z.1 + z.2) * g z.1)
      (μ.prod volume) := by
    have hm := (((kernel_meas s).comp (measurable_snd (α := ℝ))).mul
      (hf.measurable.comp (measurable_fst.add measurable_snd))).mul
        (hg.measurable.comp measurable_fst)
    refine ((kernel_int s).comp_snd μ).mono' hm.aestronglyMeasurable ?_
    filter_upwards with z
    have hp := (kernel_pos hs z.2).le
    have h := mul_nonneg hp (hf.bounds (z.1 + z.2)).1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h (hg.bounds _).1)]
    exact (mul_le_of_le_one_right h (hg.bounds _).2).trans
      (mul_le_of_le_one_right hp (hf.bounds _).2)
  simp_rw [intervalIntegral.integral_of_le hT.le, avg, ← integral_mul_const]
  rw [integral_integral_swap (f := fun x u => kernel s u * f (x + u) * g x) H]
  simp_rw [mul_assoc, integral_const_mul, μ]

private lemma dual (hT : 0 < T) (hs : 0 < s) (hf : Density T f) (hg : Density T g) :
    (∫ x in (0 : ℝ)..T, avg s f x * g x) = ∫ x in (0 : ℝ)..T, f x * avg s g x := by
  simp_rw [mul_comm (f _) (avg s g _)]
  rw [swap_pair hT hs hf hg, swap_pair hT hs hg hf,
    ← integral_neg_eq_self (fun u => kernel s u * ∫ x in (0 : ℝ)..T, g (x + u) * f x) volume]
  apply integral_congr_ae
  filter_upwards with u
  have hp : Periodic (fun x => g (x + -u) * f x) T := by
    intro x
    simp only [add_right_comm x T, hg.periodic _, hf.periodic _]
  have h := hp.intervalIntegral_add_eq 0 u
  have h' := intervalIntegral.integral_comp_add_right (a := 0) (b := T)
    (fun x => g (x + -u) * f x) u
  rw [zero_add] at h'
  rw [zero_add, add_comm u T, ← h'] at h
  rw [h]
  simp only [kernel_eq hs, neg_sq, add_neg_cancel_right, mul_comm (g _)]

private lemma mass (hT : 0 < T) (hs : 0 < s) (hf : Density T f) :
    (∫ x in (0 : ℝ)..T, avg s f x) = ∫ x in (0 : ℝ)..T, f x := by
  have h : Density T (fun _ => 1) :=
    ⟨measurable_const, fun _ => rfl, fun _ => ⟨zero_le_one, le_rfl⟩⟩
  simpa only [avg, mul_one, kernel_mass hs] using dual hT hs hf h

private lemma semigroup (hs : 0 < s) (ht : 0 < t) (hf : Density T f) :
    avg s (avg t f) = avg (s + t) f := by
  funext x
  have hK : Integrable (fun z : ℝ × ℝ => kernel s z.1 * kernel t (z.2 - z.1))
      (volume.prod volume) := by
    have h : Measurable (fun z : ℝ × ℝ => kernel s z.1 * kernel t (z.2 - z.1)) :=
      ((kernel_meas s).comp measurable_fst).mul
        ((kernel_meas t).comp (measurable_snd.sub measurable_fst))
    apply (integrable_prod_iff h.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall fun u =>
      ((kernel_int t).comp_sub_right u).const_mul (kernel s u), ?_⟩
    have he (u : ℝ) : (∫ v, ‖kernel s u * kernel t (v - u)‖) = kernel s u := by
      simp_rw [Real.norm_eq_abs, abs_of_pos (mul_pos (kernel_pos hs u) (kernel_pos ht _))]
      rw [integral_const_mul, integral_sub_right_eq_self, kernel_mass ht, mul_one]
    simp only [he]
    exact kernel_int _
  have hF : Integrable (fun z : ℝ × ℝ => kernel s z.1 * kernel t (z.2 - z.1) * f (x + z.2))
      (volume.prod volume) := by
    refine hK.mono' (hK.aestronglyMeasurable.mul
      (hf.measurable.comp (measurable_const.add measurable_snd)).aestronglyMeasurable) ?_
    filter_upwards with z
    have hp := mul_nonneg (kernel_pos hs z.1).le (kernel_pos ht (z.2 - z.1)).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp (hf.bounds _).1)]
    exact mul_le_of_le_one_right hp (hf.bounds _).2
  calc
    _ = ∫ u, ∫ v, kernel s u * kernel t (v - u) * f (x + v) := by
      apply integral_congr_ae
      filter_upwards with u
      rw [avg_shift t u x, ← integral_const_mul]
      simp only [mul_assoc]
    _ = ∫ v, ∫ u, kernel s u * kernel t (v - u) * f (x + v) := integral_integral_swap hF
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with v
      rw [integral_mul_const, ← avg_kernel hs ht v, avg,
        ← integral_neg_eq_self (fun u => kernel s u * kernel t (v + u)) volume]
      simp only [kernel_eq hs, neg_sq, sub_eq_add_neg]

private lemma contraction (hT : 0 < T) (hs : 0 < s) (hf : Density T f) (hg : Density T g) :
    gap T (avg s f) (avg s g) ≤ gap T f g := by
  have hd := hf.dist hg
  refine le_trans ?_ (mass hT hs hd).le
  refine intervalIntegral.integral_mono_on hT.le
    (((avg_density hs hf).dist (avg_density hs hg)).integrable 0 T)
    ((avg_density hs hd).integrable 0 T) fun x _ => ?_
  unfold avg
  rw [← integral_sub (hf.weighted (kernel_int s) x) (hg.weighted (kernel_int s) x)]
  refine abs_integral_le_integral_abs.trans ?_
  simp only [← mul_sub, abs_mul, abs_of_pos (kernel_pos hs _), le_refl]

private lemma increment (hT : 0 < T) (hs : 0 < s) (ht : 0 < t) (hf : Density T f)
    (hg : Density T g) {b : ℝ} (hb : ∀ u, |kernel t (u - h) - kernel s u| ≤ b * kernel s u) :
    gap T (fun x => avg t f (x + h)) (avg s f) ≤
      gap T (fun x => avg t g (x + h)) (avg s g) + b * gap T f g := by
  have tr {p : ℝ → ℝ} (hp : Density T p) := (avg_density ht hp).shift h
  have hd := hf.dist hg
  have hi := ((tr hg).dist (avg_density hs hg)).integrable 0 T
  have hj := ((avg_density hs hd).integrable 0 T).const_mul b
  unfold gap
  rw [← mass hT hs hd, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hi hj]
  refine intervalIntegral.integral_mono_on hT.le (((tr hf).dist (avg_density hs hf)).integrable 0 T)
    (hi.add hj) fun x _ => ?_
  have htri := abs_sub_le (avg t f (x + h) - avg s f x) (avg t g (x + h) - avg s g x) 0
  rw [sub_zero, sub_zero, add_comm |(_ : ℝ) - _| _] at htri
  refine htri.trans (add_le_add le_rfl ?_)
  let k := fun u => kernel t (u - h) - kernel s u
  have hk : Integrable k := ((kernel_int t).comp_sub_right h).sub (kernel_int s)
  have heq {p : ℝ → ℝ} (hp : Density T p) :
      avg t p (x + h) - avg s p x = ∫ u, k u * p (x + u) := by
    rw [avg_shift, avg, ← integral_sub (hp.weighted ((kernel_int t).comp_sub_right h) x)
      (hp.weighted (kernel_int s) x)]
    simp only [k, sub_mul]
  rw [heq hf, heq hg, ← integral_sub (hf.weighted hk x) (hg.weighted hk x),
    avg, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    ((hd.weighted (kernel_int s) x).const_mul b) ?_)
  filter_upwards with u
  rw [← mul_sub, abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb u) (abs_nonneg _)

private lemma space_change (hs : 0 < s) (hh : 0 < h) (hle : h ≤ s) (u : ℝ) :
    |kernel s (u - h) - kernel s u| ≤ 4 * h / s * kernel s u := by
  have hb : |s * (2 * (u - h) + h)| ≤ 4 * (s ^ 2 + (u - h) ^ 2) := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (s - (u - h)), sq_nonneg (s + (u - h)),
      sq_nonneg (u - h), mul_le_mul_of_nonneg_left hle hs.le]
  have he : kernel s (u - h) - kernel s u =
      π⁻¹ * h * (s * (2 * (u - h) + h)) / ((s ^ 2 + (u - h) ^ 2) * (s ^ 2 + u ^ 2)) := by
    rw [kernel_eq hs, kernel_eq hs]
    field_simp
    ring
  rw [he, abs_div, abs_mul, abs_of_pos (by positivity : 0 < π⁻¹ * h),
    abs_of_pos (by positivity : 0 < (s ^ 2 + (u - h) ^ 2) * (s ^ 2 + u ^ 2)), kernel_eq hs]
  field_simp
  nlinarith only [hb]

private lemma time_change (hs : 0 < s) (ht : 0 < t) (u : ℝ) :
    |kernel (s + t) u - kernel s u| ≤ 4 * t / s * kernel s u := by
  have hb : |u ^ 2 - s * (s + t)| ≤ 4 * ((s + t) ^ 2 + u ^ 2) := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg u]
  have he : kernel (s + t) u - kernel s u =
      π⁻¹ * t * (u ^ 2 - s * (s + t)) / (((s + t) ^ 2 + u ^ 2) * (s ^ 2 + u ^ 2)) := by
    rw [kernel_eq (add_pos hs ht), kernel_eq hs]
    field_simp
    ring
  rw [he, abs_div, abs_mul, abs_of_pos (by positivity : 0 < π⁻¹ * t),
    abs_of_pos (by positivity : 0 < ((s + t) ^ 2 + u ^ 2) * (s ^ 2 + u ^ 2)), kernel_eq hs]
  field_simp
  nlinarith only [hb]

/-- If a periodic density agrees with a constant `a ∈ [0,1]` at distances at most `R > 0`
from `x`, its average there at positive scale `s` differs from `a` by at most `2s/R`. -/
public theorem avg_local (hs : 0 < s) (hf : Density T f) {R x a : ℝ} (hR : 0 < R)
    (ha : a ∈ Icc (0 : ℝ) 1) (h : ∀ y, |y - x| ≤ R → f y = a) :
    |avg s f x - a| ≤ 2 * s / R := by
  calc
    _ = |∫ u, kernel s u * f (x + u) - kernel s u * a| := by
      rw [integral_sub (hf.weighted (kernel_int s) x) ((kernel_int s).mul_const a),
        integral_mul_const, kernel_mass hs, one_mul, avg]
    _ ≤ ∫ u, 2 * s / R * kernel R u := by
      refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ => abs_nonneg _) ((kernel_int R).const_mul _) ?_)
      filter_upwards with u
      rw [← mul_sub, abs_mul, abs_of_pos (kernel_pos hs u)]
      rcases le_or_gt |u| R with hu | hu
      · rw [h _ (by simpa using hu : |x + u - x| ≤ R), sub_self, abs_zero, mul_zero]
        exact mul_nonneg (by positivity) (kernel_pos hR u).le
      · have ha' : |f (x + u) - a| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith [ha.1, ha.2, (hf.bounds (x + u)).1, (hf.bounds (x + u)).2]
        refine (mul_le_of_le_one_right (kernel_pos hs u).le ha').trans ?_
        rw [kernel_eq hs, kernel_eq hR]
        field_simp
        nlinarith [sq_abs u, sq_nonneg s]
    _ = _ := by rw [integral_const_mul, kernel_mass hR, mul_one]

/-- Averaging at positive scale preserves pointwise order on periodic densities. -/
public theorem avg_mono (hs : 0 < s) (hf : Density T f) (hg : Density T g) (hle : f ≤ g) :
    avg s f ≤ avg s g := by
  intro x
  exact integral_mono (hf.weighted (kernel_int s) x) (hg.weighted (kernel_int s) x) fun u =>
    mul_le_mul_of_nonneg_left (hle _) (kernel_pos hs u).le

/-- For a periodic density, increasing a positive scale `s` to at most `2s` and moving the
center by at most `10s` increases its Cauchy average by at most a factor of 402. -/
public theorem avg_compare (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ 2 * s) {x y : ℝ}
    (hxy : |y - x| ≤ 10 * s) (hf : Density T f) : avg t f y ≤ 402 * avg s f x := by
  rw [show y = x + (y - x) by ring, avg_shift]
  rw [avg, ← integral_const_mul]
  refine integral_mono (hf.weighted ((kernel_int t).comp_sub_right (y - x)) x)
    ((hf.weighted (kernel_int s) x).const_mul 402) fun u => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hf.bounds _).1
  have hpos := hs.trans_le hst
  have hsq : (y - x) ^ 2 ≤ (10 * s) ^ 2 := by
    nlinarith [sq_abs (y - x), abs_nonneg (y - x)]
  have hh : s ^ 2 + u ^ 2 ≤ 201 * (t ^ 2 + (u - (y - x)) ^ 2) := by
    nlinarith [sq_nonneg (u - 2 * (y - x)), sq_nonneg (u - (y - x))]
  rw [kernel_eq hpos, kernel_eq hs]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ s ^ 2 + u ^ 2),
    mul_le_mul_of_nonneg_left hh hs.le]

/-- At any positive period, Cauchy averages satisfy all the finite transfer hypotheses. -/
public theorem averaging (hT : 0 < T) : Averaging T avg := by
  refine ⟨fun {_} _ => by ext; simp [avg], fun hs hf => avg_density hs hf,
    fun hs hf => mass hT hs hf, fun hs hf hg => dual hT hs hf hg,
    fun hs ht hf => semigroup hs ht hf, ?_, fun hs hf hg => contraction hT hs hf hg, ?_, ?_, ?_⟩
  · intro s f _ _ h
    funext x
    simp only [avg, add_right_comm x h]
  · intro s h f g hs hh hle hf hg
    convert increment hT hs hs hf hg (space_change hs hh hle) using 1
    ring
  · intro s t f g hs ht hf hg
    have h := increment (h := 0) (b := 4 * t / s) hT hs (add_pos hs ht) hf hg
      (fun u => by simpa only [sub_zero] using time_change hs ht u)
    simp only [add_zero] at h
    convert h using 1
    ring
  · intro s f hs hf x a ha h
    refine (avg_local hs hf (by positivity) ha h).trans ?_
    field_simp
    norm_num

end MathlibExt.Analysis.ContinuumLimsupConstantWanted.Band
