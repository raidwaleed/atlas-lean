/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MoserWormCover
public import MathlibExt.Geometry.MoserWormCover.HalfDisk
public import MathlibExt.Geometry.MoserWormCover.HalfSemidisk
public import MathlibExt.Geometry.MoserWormCover.MinimalConvexCover
public import MathlibExt.Geometry.MoserWormCover.UpperBoundPiOverFour
public import MathlibExt.Geometry.MoserConvexWormCoverConstantUpperBoundWetzel1973Holds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import MathlibExt.MeasureTheory.Measure.Lebesgue.TriangleArea

/-!
# The Norwood–Poole–Laidacker upper bound

A disk sector of radius one half and angle `π / 3`, together with two tangent triangles,
forms a convex cover of area at most `0.27524`. The placement uses support lines and the
length bounds of the two halves of the arc.

Source: R. Norwood, G. Poole, and M. Laidacker, *The Worm Problem of Leo Moser*,
Discrete & Computational Geometry 7 (1992), 153–162 (Theorem 3.1 and Lemmas 3.2–3.3).
-/

@[expose] public section

open MeasureTheory Set Filter Topology ComplexConjugate
open scoped ENNReal

namespace MoserConvexWormCoverConstant

/-- **Statement of the Norwood–Poole–Laidacker upper bound $0.27524$ for convex worm covers.** The
proposition that Moser's convex worm cover constant, the infimum of the areas of convex planar
sets containing a rotated and translated copy of every planar curve of length $1$, is at most
$0.27524$.

Source: Optimization Problems, constant 13a (frozen 2c1968cd); source-specific interval-arc
adaptation.
-/
def upperBoundNorwoodPooleLaidacker1992 : Prop :=
  convexWormCoverConstant ≤ (27524 : ℝ) / 100000

/-- The compact trace of a half-arc based at the origin, with its two-chord length bound. -/
private structure HalfTrace (S : Set ℂ) : Prop where
  compact : IsCompact S
  zero_mem : 0 ∈ S
  chords : ∀ x ∈ S, ∀ y ∈ S, min ‖x‖ ‖y‖ + dist x y ≤ 1 / 2

private theorem HalfTrace.radius {S : Set ℂ} (hS : HalfTrace S) {z : ℂ} (hz : z ∈ S) :
    ‖z‖ ≤ 1 / 2 := by
  simpa using hS.chords 0 hS.zero_mem z hz

private theorem HalfTrace.farthest {S : Set ℂ} (hS : HalfTrace S) :
    ∃ b ∈ S, ∀ z ∈ S, ‖z‖ ≤ ‖b‖ :=
  hS.compact.exists_isMaxOn ⟨0, hS.zero_mem⟩ continuous_norm.continuousOn

private theorem halfVariation (arc : UnitArc) :
    ∃ m : ArcParameter, eVariationOn arc.path (Iic m) = (1 : ℝ≥0∞) / 2 ∧
      eVariationOn arc.path (Ici m) = (1 : ℝ≥0∞) / 2 := by
  let L (t : ArcParameter) := eVariationOn arc.path (Iic t)
  have hvar (s t : ArcParameter) (hst : s ≤ t) :
      L s + eVariationOn arc.path (Icc s t) = L t := by
    have h (x : ArcParameter) : Icc (0 : ArcParameter) x = Iic x :=
      ext fun y => ⟨fun hy => hy.2, fun hy => ⟨y.2.1, hy⟩⟩
    simpa only [univ_inter, h s, h t] using
      eVariationOn.Icc_add_Icc (f := arc.path) (s := univ) (a := 0) (b := s) (c := t)
        s.2.1 hst (mem_univ s)
  have hfinite (t : ArcParameter) : L t ≠ ⊤ := by
    apply ne_top_of_le_ne_top (b := 1) (by simp)
    rw [← arc.length_eq_one]
    exact eVariationOn.mono _ (subset_univ _)
  have hb : BoundedVariationOn arc.path univ := by
    simp [BoundedVariationOn, arc.length_eq_one]
  have hcont : Continuous L := by
    rw [continuous_iff_continuousAt]
    intro t
    rw [ContinuousAt, ← nhdsWithin_univ,
      show (univ : Set ArcParameter) = Iic t ∪ Ici t from
        (eq_univ_of_forall fun s => show s ∈ Iic t ∪ Ici t from le_total s t).symm,
      nhdsWithin_union, tendsto_sup]
    have hl := hb.tendsto_eVariationOn_Icc_zero_left (x := t)
      arc.path.continuous.continuousAt.continuousWithinAt
    have hr := hb.tendsto_eVariationOn_Icc_zero_right (x := t)
      arc.path.continuous.continuousAt.continuousWithinAt
    rw [nhdsWithin_univ] at hl hr
    simp only [univ_inter] at hl hr
    constructor
    · have he : Tendsto (fun s => L t - eVariationOn arc.path (Icc s t))
          (𝓝[Iic t] t) (𝓝 (L t - 0)) :=
        ENNReal.Tendsto.sub tendsto_const_nhds (hl.mono_left nhdsWithin_le_nhds)
          (Or.inl (hfinite t))
      rw [tsub_zero] at he
      apply he.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [← hvar s t hs, ENNReal.add_sub_cancel_right]
      exact ne_top_of_le_ne_top (hfinite t) (by rw [← hvar s t hs]; exact le_add_self)
    · have he := tendsto_const_nhds (x := L t) |>.add (hr.mono_left
        (nhdsWithin_le_nhds : 𝓝[Ici t] t ≤ 𝓝 t))
      rw [add_zero] at he
      apply he.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hvar t s hs
  have hzero : L 0 = 0 := by
    apply eVariationOn.subsingleton
    intro x hx y hy
    exact le_antisymm (hx.trans y.2.1) (hy.trans x.2.1)
  have hone : L 1 = 1 := by
    dsimp only [L]
    rw [show Iic (1 : ArcParameter) = univ from eq_univ_of_forall fun x => x.2.2]
    exact arc.length_eq_one
  obtain ⟨m, hm⟩ := intermediate_value_univ (0 : ArcParameter) 1 hcont
    (show (1 : ℝ≥0∞) / 2 ∈ Icc (L 0) (L 1) by rw [hzero, hone]; norm_num)
  refine ⟨m, hm, ?_⟩
  have he := hvar m 1 m.2.2
  rw [hm, hone, show Icc m (1 : ArcParameter) = Ici m from
    ext fun x => ⟨fun hx => hx.1, fun hx => ⟨hx, x.2.2⟩⟩] at he
  calc
    eVariationOn arc.path (Ici m) = 1 - (1 : ℝ≥0∞) / 2 := by
      conv_rhs => lhs; rw [← he]
      rw [ENNReal.add_sub_cancel_left (by norm_num : (1 : ℝ≥0∞) / 2 ≠ ⊤)]
    _ = 1 / 2 := ENNReal.sub_half (by simp)

private theorem two_chords {f : ArcParameter → ℂ} {S : Set ArcParameter}
    {a b c : ArcParameter} (hab : a ≤ b) (hbc : b ≤ c)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hS : eVariationOn f S ≤ (1 : ℝ≥0∞) / 2) :
    dist (f a) (f b) + dist (f b) (f c) ≤ 1 / 2 := by
  have h₁ : edist (f a) (f b) ≤ eVariationOn f (S ∩ Icc a b) := by
    rw [← eVariationOn.pair]
    apply eVariationOn.mono
    intro z hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ⟨ha, le_rfl, hab⟩
    · exact ⟨hb, hab, le_rfl⟩
  have h₂ : edist (f b) (f c) ≤ eVariationOn f (S ∩ Icc b c) := by
    rw [← eVariationOn.pair]
    apply eVariationOn.mono
    intro z hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ⟨hb, le_rfl, hbc⟩
    · exact ⟨hc, hbc, le_rfl⟩
  have h := (add_le_add h₁ h₂).trans
    ((eVariationOn.Icc_add_Icc f hab hbc hb).le.trans
      ((eVariationOn.mono f inter_subset_left).trans hS))
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
    show (1 : ℝ≥0∞) / 2 = ENNReal.ofReal (1 / 2) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one]
      norm_num,
    ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h
  exact h

private theorem halfTraces (arc : UnitArc) : ∃ m : ArcParameter,
    HalfTrace ((fun t => arc.path t - arc.path m) '' Iic m) ∧
    HalfTrace ((fun t => arc.path t - arc.path m) '' Ici m) := by
  obtain ⟨m, hleft, hright⟩ := halfVariation arc
  have hcont : Continuous (fun t => arc.path t - arc.path m) :=
    arc.path.continuous.sub continuous_const
  have hdist (s t : ArcParameter) :
      dist (arc.path s - arc.path m) (arc.path t - arc.path m) = dist (arc.path s) (arc.path t) :=
    dist_sub_right _ _ _
  refine ⟨m, ⟨(isClosed_Iic.isCompact).image hcont, ⟨m, le_rfl, sub_self _⟩, ?_⟩,
    ⟨(isClosed_Ici.isCompact).image hcont, ⟨m, le_rfl, sub_self _⟩, ?_⟩⟩
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [hdist, ← dist_eq_norm, ← dist_eq_norm]
    rcases le_total s t with h | h
    · have he := two_chords h ht hs ht (show m ∈ Iic m from le_rfl) hleft.le
      linarith [min_le_right (dist (arc.path s) (arc.path m)) (dist (arc.path t) (arc.path m))]
    · have he := two_chords h hs ht hs (show m ∈ Iic m from le_rfl) hleft.le
      rw [dist_comm (arc.path t) (arc.path s)] at he
      linarith [min_le_left (dist (arc.path s) (arc.path m)) (dist (arc.path t) (arc.path m))]
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [hdist, ← dist_eq_norm, ← dist_eq_norm]
    rcases le_total s t with h | h
    · have he := two_chords hs h (show m ∈ Ici m from le_rfl) hs ht hright.le
      rw [dist_comm (arc.path m) (arc.path s)] at he
      linarith [min_le_left (dist (arc.path s) (arc.path m)) (dist (arc.path t) (arc.path m))]
    · have he := two_chords ht h (show m ∈ Ici m from le_rfl) ht hs hright.le
      rw [dist_comm (arc.path m) (arc.path t), dist_comm (arc.path t) (arc.path s)] at he
      linarith [min_le_right (dist (arc.path s) (arc.path m)) (dist (arc.path t) (arc.path m))]

private noncomputable def a : ℝ := Real.sqrt 3 / 2

private theorem a_sq : a ^ 2 = 3 / 4 := by
  unfold a
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem a_bounds : (866 / 1000 : ℝ) < a ∧ a < 867 / 1000 := by
  have ha : 0 ≤ a := by unfold a; positivity
  constructor <;> nlinarith [a_sq]

private theorem a_pos : 0 < a := by linarith [a_bounds.1]

private def dot (u z : ℂ) : ℝ := u.re * z.re + u.im * z.im

private theorem dot_le (u z : ℂ) : dot u z ≤ ‖u‖ * ‖z‖ := by
  simpa [dot, Complex.mul_re] using Complex.re_le_norm (conj u * z)

private theorem norm_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private noncomputable def side (s : ℝ) : ℂ := ⟨-a, s / 2⟩

private theorem side_norm {s : ℝ} (hs : s ^ 2 = 1) : ‖side s‖ = 1 := by
  have h := norm_sq (side s)
  change _ = (-a) ^ 2 + (s / 2) ^ 2 at h
  rw [even_two.neg_pow, a_sq, div_pow, hs] at h
  nlinarith [norm_nonneg (side s)]

private noncomputable def support (S : Set ℂ) : ℝ :=
  sSup ((fun z => max (dot (side 1) z) (dot (side (-1)) z)) '' S)

private theorem support_spec {S : Set ℂ} (hS : HalfTrace S) :
    (∀ z ∈ S, dot (side 1) z ≤ support S ∧ dot (side (-1)) z ≤ support S) ∧
    ∃ x ∈ S, ∃ s : ℝ, s ^ 2 = 1 ∧ dot (side s) x = support S := by
  have hc (s : ℝ) : Continuous (dot (side s)) :=
    (continuous_const.mul Complex.continuous_re).add
      (continuous_const.mul Complex.continuous_im)
  let g (z : ℂ) := max (dot (side 1) z) (dot (side (-1)) z)
  have hg : Continuous g := (hc 1).max (hc (-1))
  have hb := (hS.compact.image hg).bddAbove
  refine ⟨fun z hz => ?_, ?_⟩
  · have h := le_csSup hb (mem_image_of_mem g hz)
    exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩
  · obtain ⟨x, hx, he⟩ := hS.compact.exists_sSup_image_eq
      ⟨0, hS.zero_mem⟩ hg.continuousOn
    dsimp only [g] at he
    rcases le_total (dot (side 1) x) (dot (side (-1)) x) with h | h
    · exact ⟨x, hx, -1, by norm_num, (max_eq_right h).symm.trans he.symm⟩
    · exact ⟨x, hx, 1, by norm_num, (max_eq_left h).symm.trans he.symm⟩

private theorem support_nonneg {S : Set ℂ} (hS : HalfTrace S) : 0 ≤ support S := by
  simpa [dot] using ((support_spec hS).1 0 hS.zero_mem).1

private def forward (v : ℂ) : Prop := ‖v‖ = 1 ∧ a ≤ v.re

private noncomputable def trap : Set ℂ :=
  {z | dot (side 1) z ≤ 0 ∧ dot (side (-1)) z ≤ 0 ∧
    ∀ v, forward v → dot v z ≤ 1 / 2}

private theorem trap_convex : Convex ℝ trap := by
  intro z hz w hw l r hl hr hlr
  rcases hz with ⟨hz₁, hz₂, hz₃⟩
  rcases hw with ⟨hw₁, hw₂, hw₃⟩
  have h (u : ℂ) : dot u (l • z + r • w) = l * dot u z + r * dot u w := by
    simp only [dot, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im]
    ring
  change dot (side 1) _ ≤ 0 ∧ dot (side (-1)) _ ≤ 0 ∧ ∀ v, forward v → dot v _ ≤ 1 / 2
  refine ⟨?_, ?_, fun v hv => ?_⟩
  · rw [h]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hl hz₁)
      (mul_nonpos_of_nonneg_of_nonpos hr hw₁)
  · rw [h]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hl hz₂)
      (mul_nonpos_of_nonneg_of_nonpos hr hw₂)
  · rw [h]
    nlinarith [mul_le_mul_of_nonneg_left (hz₃ v hv) hl,
      mul_le_mul_of_nonneg_left (hw₃ v hv) hr]

private theorem dot_add_left (u v z : ℂ) : dot (u + v) z = dot u z + dot v z := by
  simp [dot, add_mul]
  ring

private theorem dot_add_right (u v z : ℂ) : dot u (v + z) = dot u v + dot u z := by
  simp [dot, mul_add]
  ring

private theorem dot_sub_right (u v z : ℂ) : dot u (v - z) = dot u v - dot u z := by
  simp [dot, mul_sub]
  ring

private theorem dot_scale (k : ℝ) (u z : ℂ) : dot ((k : ℂ) * u) z = k * dot u z := by
  simp [dot, Complex.mul_re, Complex.mul_im]
  ring

private theorem norm_scaled_add_sq (n z : ℂ) (k : ℝ) (hn : ‖n‖ = 1) :
    ‖z + (k : ℂ) * n‖ ^ 2 = ‖z‖ ^ 2 + 2 * k * dot n z + k ^ 2 := by
  have h := norm_sq n
  rw [hn] at h
  rw [norm_sq (z + _), norm_sq z]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, dot]
  linear_combination -k ^ 2 * h

private theorem forward_im {v : ℂ} (hv : forward v) : |v.im| ≤ 1 / 2 := by
  have hn := norm_sq v
  rw [hv.1] at hn
  have h := pow_le_pow_left₀ a_pos.le hv.2 2
  rw [a_sq] at h
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (v.im + 1 / 2), sq_nonneg (v.im - 1 / 2)]

private theorem contact_chords {S : Set ℂ} (hS : HalfTrace S)
    {b x : ℂ} (hb : b ∈ S) (hx : x ∈ S) (hbre : 0 ≤ b.re)
    {s : ℝ} (hs : s ^ 2 = 1) (hxs : dot (side s) x = support S) :
    support S ≤ a / 3 ∨ ‖b‖ + dist x b ≤ 1 / 2 := by
  have h₀ := support_nonneg hS
  have hbside : dot (side s) b ≤ ‖b‖ / 2 := by
    have habs : |s| = 1 := by
      have h := sq_abs s
      rw [hs] at h
      nlinarith [abs_nonneg s]
    have hi := Complex.abs_im_le_norm b
    have hm : s * b.im ≤ ‖b‖ := by
      calc s * b.im ≤ |s * b.im| := le_abs_self _
        _ = |b.im| := by rw [abs_mul, habs, one_mul]
        _ ≤ ‖b‖ := hi
    simp only [dot, side]
    nlinarith [mul_nonneg a_pos.le hbre]
  have hch := hS.chords x hx b hb
  rcases le_total ‖x‖ ‖b‖ with h | h
  · left
    rw [min_eq_left h] at hch
    let k := 2 * (support S - dot (side s) b)
    let y := b + (k : ℂ) * side s
    have he : ‖y - x‖ = ‖b - x‖ := by
      have hsq := norm_scaled_add_sq (side s) (b - x) k (side_norm hs)
      rw [dot_sub_right, hxs] at hsq
      have hxy : y - x = (b - x) + (k : ℂ) * side s := by dsimp [y]; abel
      rw [hxy]
      have heq : ‖b - x + (k : ℂ) * side s‖ ^ 2 = ‖b - x‖ ^ 2 := by
        rw [hsq]
        dsimp [k]
        ring
      nlinarith [norm_nonneg (b - x), norm_nonneg (b - x + (k : ℂ) * side s)]
    have hy : ‖y‖ ≤ 1 / 2 := by
      have h := norm_add_le (y - x) x
      rw [sub_add_cancel, he, ← dist_eq_norm, dist_comm] at h
      linarith
    have hy' := norm_scaled_add_sq (side s) b k (side_norm hs)
    change ‖y‖ ^ 2 = _ at hy'
    have hysq := pow_le_pow_left₀ (norm_nonneg y) hy 2
    have hmul := mul_nonneg h₀ (sub_nonneg.mpr hbside)
    have hhs : 3 * support S ^ 2 ≤ 1 / 4 := by
      dsimp [k] at hy'
      nlinarith [sq_nonneg (‖b‖ - support S)]
    have hp : (a / 3) ^ 2 = 1 / 12 := by linear_combination a_sq / 9
    exact (sq_le_sq₀ h₀ (div_nonneg a_pos.le (by norm_num))).mp (by linarith)
  · exact Or.inr (by simpa only [min_eq_right h] using hch)

/-- A contact and a farthest point in the forward half-plane bound the shift. -/
private theorem support_le_of_forward_farthest {S : Set ℂ} (hS : HalfTrace S)
    {b : ℂ} (hb : b ∈ S) (hr : ∀ z ∈ S, ‖z‖ ≤ ‖b‖) (hbre : 0 ≤ b.re) :
    support S ≤ 1 / 3 := by
  obtain ⟨x, hx, s, hs, hxs⟩ := (support_spec hS).2
  rcases contact_chords hS hb hx hbre hs hxs with h | h
  · linarith [a_bounds.2]
  · have hxlow : support S ≤ ‖x‖ := by
      simpa [side_norm hs, hxs] using dot_le (side s) x
    have hbside : dot (side s) b ≤ ‖b‖ / 2 := by
      have hi := Complex.abs_im_le_norm b
      have hs' : |s| = 1 := by nlinarith [sq_abs s, abs_nonneg s]
      have hm := (le_abs_self (s * b.im)).trans (by simpa only [abs_mul, hs', one_mul] using hi)
      change -a * b.re + s / 2 * b.im ≤ _
      nlinarith [mul_nonneg a_pos.le hbre]
    have hd := dot_le (side s) (x - b)
    rw [dot_sub_right, hxs, side_norm hs, one_mul, ← dist_eq_norm] at hd
    linarith [hxlow.trans (hr x hx)]

private theorem forward_bound_of_contact {S : Set ℂ} (hS : HalfTrace S)
    (hsmall : support S ≤ 1 / 3) {z : ℂ} (hz : z ∈ S) {v : ℂ} (hv : forward v) :
    dot v z + v.re * (support S / a) ≤ 1 / 2 := by
  obtain ⟨x, hx, s, hs, hxs⟩ := (support_spec hS).2
  let n := side s
  let l := v.re / a
  let k := 3 - 2 * l
  have hl : 1 ≤ l := (le_div_iff₀ a_pos).2 (by simpa using hv.2)
  have hlu : l ≤ 7 / 6 := by
    apply (div_le_iff₀ a_pos).2
    have hc := Complex.re_le_norm v
    rw [hv.1] at hc
    linarith [a_bounds.1]
  have hla : l * a = v.re := div_mul_cancel₀ _ a_pos.ne'
  have hk : 0 ≤ k := by dsimp [k]; linarith
  have hk' : k ≤ 1 := by dsimp [k]; linarith
  have hmul : a * v.re = 3 * l / 4 := by
    rw [← hla]
    linear_combination l * a_sq
  have hnormal (u : ℝ) (hu : u ^ 2 = 1) : ‖(⟨a, u / 2⟩ : ℂ)‖ = 1 := by
    have h := norm_sq (⟨a, u / 2⟩ : ℂ)
    change _ = a ^ 2 + (u / 2) ^ 2 at h
    rw [a_sq, div_pow, hu] at h
    nlinarith [norm_nonneg (⟨a, u / 2⟩ : ℂ)]
  have hd (u : ℝ) (hu : u ^ 2 = 1) : a * v.re + u / 2 * v.im ≤ 1 := by
    simpa [dot, hnormal u hu, hv.1] using dot_le (⟨a, u / 2⟩ : ℂ) v
  have hcs : dot n v ≤ -(3 * l - 2) / 2 := by
    change -a * v.re + s / 2 * v.im ≤ _
    linarith [hd s hs]
  have hprod : 1 ≤ k * (3 * l - 2) := by
    dsimp [k]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hlu)]
  have hvk : ‖v + (k : ℂ) * n‖ ≤ k := by
    have he := norm_scaled_add_sq n v k (side_norm hs)
    rw [hv.1] at he
    have hle := mul_le_mul_of_nonneg_left hcs hk
    nlinarith [norm_nonneg (v + (k : ℂ) * n),
      sq_nonneg (‖v + (k : ℂ) * n‖ - k)]
  have hvl : ‖v + (l : ℂ) * n‖ ≤ 1 := by
    have hre : (v + (l : ℂ) * n).re = 0 := by
      simp only [n, side, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      linarith
    have him : (v + (l : ℂ) * n).im = v.im + l * (s / 2) := by
      simp [n, side, Complex.mul_im]
    have habs : |v.im + l * (s / 2)| ≤ 1 := by
      have ht := hd s hs
      have ht' := hd (-s) (by simpa using hs)
      have hs' : s = 1 ∨ s = -1 := by
        have he : (s - 1) * (s + 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp he with h | h
        · left; linarith
        · right; linarith
      rw [abs_le]
      rcases hs' with rfl | rfl <;> constructor <;> linarith
    have he := norm_sq (v + (l : ℂ) * n)
    rw [hre, him, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] at he
    have h := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at h
    nlinarith [norm_nonneg (v + (l : ℂ) * n)]
  have hch := hS.chords x hx z hz
  have htarget : dot v z + l * support S ≤ 1 / 2 := by
    rcases le_total ‖x‖ ‖z‖ with h | h
    · rw [min_eq_left h] at hch
      have hp := (dot_le (v + (l : ℂ) * n) x).trans
        (mul_le_mul_of_nonneg_right hvl (norm_nonneg x))
      have hq := dot_le v (z - x)
      rw [dot_add_left, dot_scale, hxs, one_mul] at hp
      rw [dot_sub_right, hv.1, one_mul, ← dist_eq_norm, dist_comm] at hq
      linarith
    · rw [min_eq_right h] at hch
      have hd := dot_le n (x - z)
      rw [dot_sub_right, hxs, side_norm hs, one_mul, ← dist_eq_norm] at hd
      have hp := (dot_le (v + (k : ℂ) * n) z).trans
        (mul_le_mul_of_nonneg_right hvk (norm_nonneg z))
      rw [dot_add_left, dot_scale] at hp
      have ht := mul_le_mul_of_nonneg_left (show ‖z‖ + support S - dot n z ≤ 1 / 2
        by linarith) hk
      have hb := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ l - k by linarith)
      have he : k / 2 + (l - k) * (1 / 3) = 1 / 2 := by dsimp [k]; ring
      linarith
  calc dot v z + v.re * (support S / a) = dot v z + l * support S := by
        dsimp [l]; ring
    _ ≤ 1 / 2 := htarget

private theorem placed_mem {S T : Set ℂ} (hS : HalfTrace S) (hT : HalfTrace T)
    {z : ℂ} (hz : z ∈ S ∪ T)
    (h : ∀ v, forward v → dot v z + v.re * (max (support S) (support T) / a) ≤ 1 / 2) :
    z + ((max (support S) (support T) / a : ℝ) : ℂ) ∈ trap := by
  let d := max (support S) (support T) / a
  have hd : a * d = max (support S) (support T) := by
    dsimp [d]
    rw [mul_div_cancel₀ _ a_pos.ne']
  have hside (s : ℝ) : dot (side s) ((d : ℝ) : ℂ) = -a * d := by simp [dot, side]
  have hz' : dot (side 1) z ≤ a * d ∧ dot (side (-1)) z ≤ a * d := by
    rw [hd]
    rcases hz with hz | hz
    · exact ⟨((support_spec hS).1 z hz).1.trans (le_max_left _ _),
        ((support_spec hS).1 z hz).2.trans (le_max_left _ _)⟩
    · exact ⟨((support_spec hT).1 z hz).1.trans (le_max_right _ _),
        ((support_spec hT).1 z hz).2.trans (le_max_right _ _)⟩
  refine ⟨?_, ?_, fun v hv => ?_⟩
  · rw [dot_add_right, hside]; linarith [hz'.1]
  · rw [dot_add_right, hside]; linarith [hz'.2]
  · change dot v (z + (d : ℂ)) ≤ _
    rw [dot_add_right]
    have hd' : dot v (d : ℂ) = v.re * d := by simp [dot]
    rw [hd']
    exact h v hv

private noncomputable def turn (θ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I) * z

private theorem turn_continuous : Continuous (fun p : ℝ × ℂ => turn p.1 p.2) :=
  ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).cexp.mul continuous_snd

private theorem turn_coords (θ : ℝ) (z : ℂ) :
    (turn θ z).re = Real.cos θ * z.re - Real.sin θ * z.im ∧
    (turn θ z).im = Real.sin θ * z.re + Real.cos θ * z.im := by
  constructor <;> simp [turn, Complex.exp_ofReal_mul_I, Complex.mul_re, Complex.mul_im,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re, add_comm]

private theorem turn_add (θ ψ : ℝ) (z : ℂ) : turn θ (turn ψ z) = turn (θ + ψ) z := by
  simp [turn, add_mul, Complex.exp_add, mul_assoc]

private theorem turn_zero (z : ℂ) : turn 0 z = z := by simp [turn]

private theorem turn_norm (θ : ℝ) (z : ℂ) : ‖turn θ z‖ = ‖z‖ := by
  simp [turn]

private theorem turn_dist (θ : ℝ) (z w : ℂ) : dist (turn θ z) (turn θ w) = dist z w := by
  simpa [move, turn] using (move_isometry θ 0).dist_eq z w

private theorem turn_conj (θ : ℝ) (z : ℂ) : turn θ (conj z) = conj (turn (-θ) z) := by
  apply Complex.ext <;>
    simp [(turn_coords _ _).1, (turn_coords _ _).2, Real.cos_neg, Real.sin_neg]; ring

private theorem HalfTrace.turn {S : Set ℂ} (hS : HalfTrace S) (θ : ℝ) :
    HalfTrace (turn θ '' S) := by
  refine ⟨hS.compact.image (turn_continuous.comp (continuous_const.prodMk continuous_id)),
    ⟨0, hS.zero_mem, mul_zero _⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  simpa only [turn_norm, turn_dist] using hS.chords x hx y hy

private theorem HalfTrace.conj {S : Set ℂ} (hS : HalfTrace S) : HalfTrace (conj '' S) := by
  refine ⟨hS.compact.image Complex.continuous_conj, ⟨0, hS.zero_mem, map_zero _⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  simpa only [Complex.norm_conj, Complex.dist_conj_conj] using hS.chords x hx y hy

private theorem support_continuous {S : Set ℂ} (hS : HalfTrace S) :
    Continuous fun θ => support (turn θ '' S) := by
  have h (s : ℝ) : Continuous (dot (side s)) :=
    (continuous_const.mul Complex.continuous_re).add
      (continuous_const.mul Complex.continuous_im)
  simpa only [support, image_image] using hS.compact.continuous_sSup
    (((h 1).comp turn_continuous).max ((h (-1)).comp turn_continuous))

private theorem trap_conj {z : ℂ} (hz : z ∈ trap) : conj z ∈ trap := by
  refine ⟨?_, ?_, fun v hv => ?_⟩
  · change -a * z.re + 1 / 2 * (-z.im) ≤ 0
    have h : -a * z.re + (-1) / 2 * z.im ≤ 0 := hz.2.1
    linarith
  · change -a * z.re + (-1) / 2 * (-z.im) ≤ 0
    have h : -a * z.re + 1 / 2 * z.im ≤ 0 := hz.1
    linarith
  · have h : forward (conj v) := ⟨by simpa using hv.1, hv.2⟩
    simpa [dot] using hz.2.2 (conj v) h

private theorem support_conj {S : Set ℂ} : support (conj '' S) = support S := by
  simp only [support, image_image]
  congr 1
  ext r
  simp only [mem_image]
  apply exists_congr
  intro z
  have h₁ : dot (side 1) (conj z) = dot (side (-1)) z := by simp [dot, side]; ring
  have h₂ : dot (side (-1)) (conj z) = dot (side 1) z := by simp [dot, side]; ring
  rw [h₁, h₂, max_comm]

private def HasPlacement (S : Set ℂ) : Prop :=
  ∃ θ d : ℝ, ∀ z ∈ S, turn θ z + (d : ℂ) ∈ trap

private theorem HasPlacement.of_turn {S : Set ℂ} {θ : ℝ} (h : HasPlacement (turn θ '' S)) :
    HasPlacement S := by
  obtain ⟨ψ, d, hd⟩ := h
  exact ⟨ψ + θ, d, fun z hz => by rw [← turn_add]; exact hd _ (mem_image_of_mem _ hz)⟩

private theorem HasPlacement.of_conj {S : Set ℂ} (h : HasPlacement (conj '' S)) :
    HasPlacement S := by
  obtain ⟨ψ, d, hd⟩ := h
  refine ⟨-ψ, d, fun z hz => ?_⟩
  have he := trap_conj (hd _ (mem_image_of_mem conj hz))
  simpa only [turn_conj, map_add, Complex.conj_conj, Complex.conj_ofReal] using he

private theorem placement_of_shared_contact {S T : Set ℂ} (hS : HalfTrace S)
    (hT : HalfTrace T) {b : ℂ} (hb : b ∈ S) (hr : ∀ z ∈ S, ‖z‖ ≤ ‖b‖)
    {θ ψ : ℝ} (hdom : support (turn θ '' S) ≤ support (turn θ '' T))
    (hdom' : support (turn ψ '' T) ≤ support (turn ψ '' S))
    (hfront : ∀ t ∈ uIcc θ ψ, 0 ≤ (turn t b).re) : HasPlacement (S ∪ T) := by
  let f (t : ℝ) := support (turn t '' S)
  let g (t : ℝ) := support (turn t '' T)
  have hcf : Continuous f := support_continuous hS
  have hcg : Continuous g := support_continuous hT
  obtain ⟨t, ht, he⟩ := isPreconnected_uIcc.intermediate_value₂
    left_mem_uIcc right_mem_uIcc hcf.continuousOn hcg.continuousOn hdom hdom'
  have hb' : turn t b ∈ turn t '' S := mem_image_of_mem _ hb
  have hr' : ∀ z ∈ turn t '' S, ‖z‖ ≤ ‖turn t b‖ := by
    rintro _ ⟨z, hz, rfl⟩
    simpa only [turn_norm] using hr z hz
  have hsmall := support_le_of_forward_farthest (hS.turn t) hb' hr' (hfront t ht)
  have he' : support (turn t '' S) = support (turn t '' T) := he
  refine ⟨t, max (f t) (g t) / a, fun z hz => ?_⟩
  have hz' : turn t z ∈ turn t '' S ∪ turn t '' T :=
    hz.elim (fun hz => Or.inl (mem_image_of_mem _ hz)) (fun hz => Or.inr (mem_image_of_mem _ hz))
  refine placed_mem (hS.turn t) (hT.turn t) hz' (fun v hv => ?_)
  rcases hz' with hz' | hz'
  · rw [max_eq_left he'.ge]
    exact forward_bound_of_contact (hS.turn t) hsmall hz' hv
  · rw [max_eq_right he'.le]
    exact forward_bound_of_contact (hT.turn t) (he' ▸ hsmall) hz' hv

private theorem shift_le_of_crossbar {S : Set ℂ} (hS : HalfTrace S)
    {b : ℂ} (hb : b ∈ S) (hr : ∀ z ∈ S, ‖z‖ ≤ ‖b‖) (hbre : b.re = 0) :
    support S / a ≤ 1 / 4 + ‖b‖ ^ 2 := by
  obtain ⟨x, hx, s, hs, hxs⟩ := (support_spec hS).2
  let r := ‖b‖
  have hr₀ : 0 ≤ r := norm_nonneg _
  have hr₁ : r ≤ 1 / 2 := hS.radius hb
  have hh : support S ≤ r := by
    simpa [side_norm hs, hxs] using (dot_le (side s) x).trans
      (by rw [side_norm hs, one_mul]; exact hr x hx)
  rcases le_or_gt r (a / 3) with hl | hl
  · have he : (1 / 4 + r ^ 2) - r / a = (a / 3 - r) * (a - r) := by
      have h₁ : r / a * a = r := div_mul_cancel₀ _ a_pos.ne'
      have h₂ : r / a = 4 * a * r / 3 := by
        apply (div_eq_iff a_pos.ne').2
        linear_combination - (4 * r / 3) * a_sq
      rw [h₂]
      linear_combination -a_sq / 3
    have h := mul_nonneg (sub_nonneg.mpr hl) (by linarith [a_pos] : 0 ≤ a - r)
    exact (div_le_div_of_nonneg_right hh a_pos.le).trans (by linarith)
  · have hquarter : 1 / 4 ≤ r := by linarith [a_bounds.1]
    rcases contact_chords hS hb hx (by rw [hbre]) hs hxs with h | h
    · have he : r ^ 2 ≥ 1 / 12 := by
        have hpow := pow_le_pow_left₀ (div_nonneg a_pos.le (by norm_num)) hl.le 2
        nlinarith [a_sq]
      calc support S / a ≤ (a / 3) / a := div_le_div_of_nonneg_right h a_pos.le
        _ = 1 / 3 := by field_simp [a_pos.ne']
        _ ≤ _ := by linarith
    · let n : ℂ := ⟨-1 / 2, s / 2⟩
      have hn : ‖n‖ ≤ 71 / 100 := by
        have he := norm_sq n
        change _ = (-1 / 2 : ℝ) ^ 2 + (s / 2) ^ 2 at he
        rw [div_pow s, hs] at he
        exact (sq_le_sq₀ (norm_nonneg n) (by norm_num)).mp (by linarith)
      have hx' := (dot_le n x).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg x))
      have hd : -x.re ≤ dist x b := by
        have he := Complex.re_le_norm (-(x - b))
        rw [dist_comm x b]
        simpa [hbre, dist_eq_norm] using he
      have ha' : 0 ≤ a - 1 / 2 := by linarith [a_bounds.1]
      have hcontact : support S = dot n x + (a - 1 / 2) * (-x.re) := by
        rw [← hxs]
        simp only [n, dot, side]
        ring
      have hlin : support S ≤ (71 / 100) * r + (367 / 1000) * (1 / 2 - r) := by
        rw [hcontact]
        have h₁ := mul_le_mul_of_nonneg_left (hr x hx) (by norm_num : (0 : ℝ) ≤ 71 / 100)
        have h₂ := mul_le_mul_of_nonneg_left (show -x.re ≤ 1 / 2 - r by linarith) ha'
        have h₃ := mul_le_mul_of_nonneg_right (show a - 1 / 2 ≤ 367 / 1000 by
          linarith [a_bounds.2]) (by linarith : 0 ≤ 1 / 2 - r)
        linarith
      apply (div_le_iff₀ a_pos).2
      have he := mul_le_mul_of_nonneg_left a_bounds.1.le
        (by positivity : 0 ≤ 1 / 4 + r ^ 2)
      nlinarith [sq_nonneg (r - 1 / 4)]

private theorem radius_le_of_opposite_crossbar {S : Set ℂ} (hS : HalfTrace S)
    {b p : ℂ} (hb : b ∈ S) (hp : p ∈ S) (hr : ‖p‖ ≤ ‖b‖)
    (hbre : b.re = 0) (hbim : 0 ≤ b.im) (hpim : p.im ≤ 0) :
    ‖p‖ ≤ 1 / 4 - ‖b‖ ^ 2 := by
  have h := hS.chords p hp b hb
  rw [min_eq_left hr, dist_eq_norm] at h
  have hd := norm_sq (p - b)
  simp only [Complex.sub_re, Complex.sub_im, hbre, sub_zero] at hd
  have hi := mul_nonpos_of_nonpos_of_nonneg hpim hbim
  have hsq := pow_le_pow_left₀ (norm_nonneg (p - b))
    (show ‖p - b‖ ≤ 1 / 2 - ‖p‖ by linarith) 2
  nlinarith [norm_sq p, norm_sq b]

private theorem dot_turn (θ : ℝ) (u v : ℂ) : dot (turn θ u) (turn θ v) = dot u v := by
  simp only [dot, (turn_coords _ _).1, (turn_coords _ _).2]
  linear_combination (u.re * v.re + u.im * v.im) * (Real.cos_sq_add_sin_sq θ)

private theorem turn_one (θ : ℝ) : turn θ 1 = ⟨Real.cos θ, Real.sin θ⟩ := by
  apply Complex.ext <;> simp [(turn_coords _ _).1, (turn_coords _ _).2]

private theorem forward_arg {v : ℂ} (hv : forward v) : |v.arg| ≤ Real.pi / 6 := by
  have hv₀ : 0 ≤ v.re := a_pos.le.trans hv.2
  rw [Complex.arg_of_re_nonneg hv₀, hv.1, div_one, abs_le]
  have hi := abs_le.mp (forward_im hv)
  have hx : Real.arcsin (1 / 2) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith [Real.pi_pos]
  constructor
  · rw [← hx, ← Real.arcsin_neg]
    exact Real.arcsin_le_arcsin hi.1
  · rw [← hx]
    exact Real.arcsin_le_arcsin hi.2

private theorem forward_turn_arg {v : ℂ} (hv : forward v) : turn v.arg 1 = v := by
  simpa [turn, hv.1] using Complex.norm_mul_exp_arg_mul_I v

private theorem turn_side (s : ℝ) (hs : s = 1 ∨ s = -1) :
    turn (s * (Real.pi / 6) - Real.pi) 1 = side (-s) := by
  rcases hs with rfl | rfl
  · rw [one_mul, turn_one, Real.cos_sub_pi, Real.sin_sub_pi]
    norm_num [side, a, Real.cos_pi_div_six, Real.sin_pi_div_six]
  · rw [neg_one_mul, turn_one, Real.cos_sub_pi, Real.sin_sub_pi]
    simp [side, a, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_six, Real.sin_pi_div_six]

/-- When the farthest point is on the crossbar, an escaping point gives a second orientation
at which the other half has the larger support. -/
private theorem placement_of_crossbar_nonneg {S T : Set ℂ} (hS : HalfTrace S)
    (hT : HalfTrace T) {b : ℂ} (hb : b ∈ S) (hr : ∀ z ∈ S, ‖z‖ ≤ ‖b‖)
    (hbre : b.re = 0) (hbim : 0 ≤ b.im) (hdom : support T ≤ support S) :
    HasPlacement (S ∪ T) := by
  have hsmall := support_le_of_forward_farthest hS hb hr (by rw [hbre])
  let d := support S / a
  have hd : 0 ≤ d := div_nonneg (support_nonneg hS) a_pos.le
  have hc (z : ℂ) (hz : z ∈ S) (v : ℂ) (hv : forward v) :
      dot v z + v.re * d ≤ 1 / 2 := forward_bound_of_contact hS hsmall hz hv
  by_cases hfit : ∀ z ∈ T, ∀ v, forward v → dot v z + v.re * d ≤ 1 / 2
  · refine ⟨0, d, fun z hz => ?_⟩
    rw [turn_zero, show d = max (support S) (support T) / a from by rw [max_eq_left hdom]]
    exact placed_mem hS hT hz (fun v hv => by
      rw [max_eq_left hdom]
      exact hz.elim (fun hz => hc z hz v hv) (fun hz => hfit z hz v hv))
  push Not at hfit
  obtain ⟨z, hz, v, hv, hvz⟩ := hfit
  let φ := v.arg
  let ψ := Real.pi / 6 - Real.pi - φ
  let w := turn (-Real.pi / 3) v
  have hφ := abs_le.mp (forward_arg hv)
  have hv₁ := forward_turn_arg hv
  have hψ : -Real.pi ≤ ψ := by dsimp [ψ, φ]; linarith [hφ.2]
  have hψ₀ : ψ ≤ 0 := by dsimp [ψ, φ]; linarith [hφ.1, Real.pi_pos]
  have hθ : -Real.pi / 2 ≤ -Real.pi / 3 + φ ∧ -Real.pi / 3 + φ ≤ -Real.pi / 6 := by
    dsimp [φ]
    constructor <;> linarith [hφ.1, hφ.2]
  have hw := turn_coords (-Real.pi / 3 + φ) 1
  have hw' : w = turn (-Real.pi / 3 + φ) 1 := by
    dsimp [w, φ]
    rw [← turn_add, hv₁]
  have hwre : 0 ≤ w.re := by
    rw [hw', hw.1]
    simpa using Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩
  have hwim : w.im ≤ v.im := by
    rw [hw', ← hv₁, hw.2, (turn_coords _ _).2]
    have h := Real.strictMonoOn_sin.monotoneOn
      (show -Real.pi / 3 + φ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from
        ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩)
      (show φ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from
        ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩)
      (show -Real.pi / 3 + φ ≤ φ by linarith [Real.pi_pos])
    simpa using h
  have hwim₀ : w.im ≤ 0 := by
    rw [hw', hw.2]
    simpa using Real.sin_nonpos_of_nonpos_of_neg_pi_le
      (show -Real.pi / 3 + φ ≤ 0 by linarith [hθ.2, Real.pi_pos])
      (show -Real.pi ≤ -Real.pi / 3 + φ by linarith [hθ.1, Real.pi_pos])
  have hwre' : w.re ≤ v.re := by
    rw [hw', hw.1]
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ Real.pi / 6 by positivity)
      (show -(-Real.pi / 3 + φ) ≤ Real.pi by linarith [hθ.1, Real.pi_pos])
      (show Real.pi / 6 ≤ -(-Real.pi / 3 + φ) by linarith [hθ.2])
    rw [Real.cos_neg, Real.cos_pi_div_six] at h
    simpa [a] using h.trans hv.2
  have hborder (p : ℂ) (hp : p ∈ S) : dot w p ≤ 1 / 2 - v.re * d := by
    rcases le_or_gt p.im 0 with him | him
    · have h₁ := radius_le_of_opposite_crossbar hS hb hp (hr p hp) hbre hbim him
      have h₂ : dot w p ≤ ‖p‖ := by simpa [w, turn_norm, hv.1] using dot_le w p
      have h₃ := shift_le_of_crossbar hS hb hr hbre
      have h₄ : v.re * d ≤ d := by
        have he := Complex.re_le_norm v
        rw [hv.1] at he
        simpa using mul_le_mul_of_nonneg_right he hd
      linarith
    · rcases le_or_gt 0 p.re with hre | hre
      · have h₁ := mul_le_mul_of_nonneg_right hwre' hre
        have h₂ := mul_le_mul_of_nonneg_right hwim him.le
        have h₃ := hc p hp v hv
        dsimp only [dot] at *
        linarith
      · have h₁ : dot w p ≤ 0 := add_nonpos
          (mul_nonpos_of_nonneg_of_nonpos hwre hre.le)
          (mul_nonpos_of_nonpos_of_nonneg hwim₀ him.le)
        have h₂ := hc 0 hS.zero_mem v hv
        simp only [dot, Complex.zero_re, Complex.zero_im, mul_zero, add_zero, zero_add] at h₂
        linarith
  have hn₁ : turn ψ v = side (-1) := by
    conv_lhs => rw [← hv₁, turn_add]
    rw [show ψ + v.arg = 1 * (Real.pi / 6) - Real.pi by dsimp [ψ, φ]; ring]
    exact turn_side 1 (Or.inl rfl)
  have hn₂ : turn ψ w = side 1 := by
    rw [hw', turn_add, show ψ + (-Real.pi / 3 + φ) = (-1) * (Real.pi / 6) - Real.pi by
      dsimp [ψ]; ring]
    simpa using turn_side (-1) (Or.inr rfl)
  have hsψ : support (turn ψ '' S) ≤ support (turn ψ '' T) := by
    have h₁ := ((support_spec (hT.turn ψ)).1 _ (mem_image_of_mem (turn ψ) hz)).2
    rw [← hn₁, dot_turn] at h₁
    obtain ⟨x, ⟨p, hp, rfl⟩, s, hs, he⟩ := (support_spec (hS.turn ψ)).2
    have hsign : s = 1 ∨ s = -1 := by
      have hh : (s - 1) * (s + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hh with hh | hh
      · left; linarith
      · right; linarith
    rcases hsign with rfl | rfl
    · rw [← hn₂, dot_turn] at he
      linarith [hborder p hp]
    · rw [← hn₁, dot_turn] at he
      linarith [hc p hp v hv]
  refine placement_of_shared_contact hS hT hb hr (θ := ψ) (ψ := 0) hsψ ?_ ?_
  · simpa only [turn_zero, image_id'] using hdom
  · intro t ht
    rw [uIcc_of_le hψ₀] at ht
    rw [(turn_coords t b).1, hbre, mul_zero, zero_sub, neg_nonneg]
    exact mul_nonpos_of_nonpos_of_nonneg
      (Real.sin_nonpos_of_nonpos_of_neg_pi_le ht.2 (hψ.trans ht.1)) hbim

private theorem placement_of_crossbar {S T : Set ℂ} (hS : HalfTrace S)
    (hT : HalfTrace T) {b : ℂ} (hb : b ∈ S) (hr : ∀ z ∈ S, ‖z‖ ≤ ‖b‖)
    (hbre : b.re = 0) (hdom : support T ≤ support S) : HasPlacement (S ∪ T) := by
  rcases le_or_gt 0 b.im with him | him
  · exact placement_of_crossbar_nonneg hS hT hb hr hbre him hdom
  · apply HasPlacement.of_conj
    rw [image_union]
    apply placement_of_crossbar_nonneg hS.conj hT.conj (mem_image_of_mem conj hb)
    · rintro _ ⟨x, hx, rfl⟩
      simpa only [Complex.norm_conj] using hr x hx
    · exact hbre
    · simpa using him.le
    · rwa [support_conj, support_conj]

private theorem turn_align (z : ℂ) : turn (-z.arg) z = (‖z‖ : ℂ) := by
  rw [turn, Complex.ofReal_neg, neg_mul, Complex.exp_neg]
  apply (inv_mul_eq_iff_eq_mul₀ (Complex.exp_ne_zero _)).2
  rw [mul_comm, Complex.norm_mul_exp_arg_mul_I]

private theorem exists_crossbar (q : ℂ) :
    ∃ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), (turn θ q).re = 0 := by
  have hp := Real.pi_pos
  have hneg := Complex.neg_pi_lt_arg q
  have hpos := Complex.arg_le_pi q
  have h (t : ℝ) :
      (turn (t - q.arg) q).re = Real.cos t * ‖q‖ := by
    rw [sub_eq_add_neg, ← turn_add, turn_align, (turn_coords _ _).1]
    simp
  rcases le_or_gt 0 q.arg with ha | ha
  · refine ⟨Real.pi / 2 - q.arg, ⟨by linarith, by linarith⟩, ?_⟩
    rw [h, Real.cos_pi_div_two, zero_mul]
  · refine ⟨-(Real.pi / 2) - q.arg, ⟨by linarith, by linarith⟩, ?_⟩
    rw [h, Real.cos_neg, Real.cos_pi_div_two, zero_mul]

private theorem placement_of_aligned {S T : Set ℂ} (hS : HalfTrace S) (hT : HalfTrace T)
    {b : ℂ} (hb : b ∈ S) (hglobal : ∀ z ∈ S ∪ T, ‖z‖ ≤ ‖b‖)
    (hbaxis : b = (‖b‖ : ℂ)) : HasPlacement (S ∪ T) := by
  have hbr : b.re = ‖b‖ := congrArg Complex.re hbaxis
  have hbi : b.im = 0 := congrArg Complex.im hbaxis
  have hr : ∀ z ∈ S, ‖z‖ ≤ ‖b‖ := fun z hz => hglobal z (Or.inl hz)
  by_cases hdom : support T ≤ support S
  · have hbfront : 0 ≤ b.re := hbr ▸ norm_nonneg b
    have hs := support_le_of_forward_farthest hS hb hr hbfront
    have h₁ : forward 1 := ⟨norm_one, by simpa using a_bounds.2.le.trans (by norm_num)⟩
    have hbound := forward_bound_of_contact hS hs hb h₁
    simp only [dot, Complex.one_re, Complex.one_im, one_mul, zero_mul, add_zero, hbr] at hbound
    let d := support S / a
    have hd : 0 ≤ d := div_nonneg (support_nonneg hS) a_pos.le
    refine ⟨0, d, fun z hz => ?_⟩
    rw [turn_zero, show d = max (support S) (support T) / a from by rw [max_eq_left hdom]]
    refine placed_mem hS hT hz (fun v hv => ?_)
    rw [max_eq_left hdom]
    have h₁ := dot_le v z
    rw [hv.1, one_mul] at h₁
    have hvre := Complex.re_le_norm v
    rw [hv.1] at hvre
    have h₂ := mul_le_mul_of_nonneg_right hvre hd
    change dot v z + v.re * d ≤ 1 / 2
    linarith [hglobal z hz]
  · obtain ⟨q, hq, hqr⟩ := hT.farthest
    obtain ⟨θ, hθ, hcross⟩ := exists_crossbar q
    rcases le_total (support (turn θ '' S)) (support (turn θ '' T)) with h | h
    · have hfar : ∀ z ∈ turn θ '' T, ‖z‖ ≤ ‖turn θ q‖ := by
        rintro _ ⟨z, hz, rfl⟩
        simpa only [turn_norm] using hqr z hz
      have hc := placement_of_crossbar (hT.turn θ) (hS.turn θ) (mem_image_of_mem _ hq)
        hfar hcross h
      rw [union_comm, ← image_union] at hc
      exact hc.of_turn
    · refine placement_of_shared_contact hS hT hb hr (θ := 0) (ψ := θ) ?_ h ?_
      · simpa only [turn_zero, image_id'] using (le_of_not_ge hdom)
      · intro t ht
        have ht' : t ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          (uIcc_subset_Icc (by constructor <;> linarith [Real.pi_pos]) hθ) ht
        have hc := Real.cos_nonneg_of_mem_Icc ht'
        rw [(turn_coords _ _).1, hbr, hbi, mul_zero, sub_zero]
        exact mul_nonneg hc (norm_nonneg b)

private theorem placement_of_halves {S T : Set ℂ} (hS : HalfTrace S) (hT : HalfTrace T) :
    HasPlacement (S ∪ T) := by
  have h (S T : Set ℂ) (hS : HalfTrace S) (hT : HalfTrace T) {b : ℂ} (hb : b ∈ S)
      (hr : ∀ z ∈ S ∪ T, ‖z‖ ≤ ‖b‖) : HasPlacement (S ∪ T) := by
    let θ := -b.arg
    have hglobal : ∀ z ∈ (turn θ '' S) ∪ (turn θ '' T), ‖z‖ ≤ ‖turn θ b‖ := by
      rw [← image_union]
      rintro _ ⟨z, hz, rfl⟩
      simpa only [turn_norm] using hr z hz
    have haxis : turn θ b = (‖turn θ b‖ : ℂ) := by rw [turn_norm]; exact turn_align b
    have hp := placement_of_aligned (hS.turn θ) (hT.turn θ) (mem_image_of_mem _ hb) hglobal haxis
    rw [← image_union] at hp
    exact hp.of_turn
  obtain ⟨b, hb, hbr⟩ := hS.farthest
  obtain ⟨q, hq, hqr⟩ := hT.farthest
  rcases le_total ‖q‖ ‖b‖ with hq' | hb'
  · exact h S T hS hT hb fun z hz => hz.elim (hbr z) (fun hz => (hqr z hz).trans hq')
  · rw [union_comm]
    exact h T S hT hS hq fun z hz => hz.elim (hqr z) (fun hz => (hbr z hz).trans hb')

private theorem trap_covers : CoversEveryUnitArc trap := by
  intro arc
  obtain ⟨m, hS, hT⟩ := halfTraces arc
  obtain ⟨θ, d, h⟩ := placement_of_halves hS hT
  refine ⟨θ, (d : ℂ) - turn θ (arc.path m), fun t => ?_⟩
  have ht : arc.path t - arc.path m ∈
      (fun s => arc.path s - arc.path m) '' Iic m ∪
      (fun s => arc.path s - arc.path m) '' Ici m :=
    (le_total t m).elim (fun ht => Or.inl ⟨t, ht, rfl⟩) (fun ht => Or.inr ⟨t, ht, rfl⟩)
  have he := h _ ht
  convert he using 1
  simp only [move, turn, mul_sub]
  abel

private theorem normalized_forward {z : ℂ} (hz : z ≠ 0) (h : a * ‖z‖ ≤ z.re) :
    forward (((‖z‖⁻¹ : ℝ) : ℂ) * z) := by
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  refine ⟨by simp [hnorm.ne'], ?_⟩
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    mul_comm, ← div_eq_mul_inv, le_div_iff₀ hnorm]
  exact h

private noncomputable def capSector : Set ℂ := {z | ‖z‖ ≤ 1 / 2 ∧ a * ‖z‖ ≤ z.re}

private theorem capSector_area : volume capSector ≤ ENNReal.ofReal (Real.pi / 24) := by
  let B := Icc (0 : ℝ) (1 / 2) ×ˢ Icc (-(Real.pi / 6)) (Real.pi / 6)
  let g (p : ℝ × ℝ) := ENNReal.ofReal p.1
  have hm : MeasurableSet capSector :=
    ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_le (continuous_const.mul continuous_norm) Complex.continuous_re)).measurableSet
  have hB : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have hbox (p : ℝ × ℝ) (hp : p ∈ polarCoord.target)
      (hz : Complex.polarCoord.symm p ∈ capSector) : p ∈ B := by
    let z := Complex.polarCoord.symm p
    have hp' : Complex.polarCoord z = p := Complex.polarCoord.right_inv hp
    rw [Complex.polarCoord_apply] at hp'
    rw [← hp']
    refine ⟨⟨norm_nonneg z, hz.1⟩, ?_⟩
    by_cases h0 : z = 0
    · rw [h0, Complex.arg_zero]
      constructor <;> linarith [Real.pi_pos]
    · let v := ((‖z‖⁻¹ : ℝ) : ℂ) * z
      have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr h0
      have hv : forward v := normalized_forward h0 hz.2
      have hvarg : v.arg = z.arg := by
        dsimp [v]
        exact Complex.arg_real_mul z (inv_pos.mpr hnorm)
      exact abs_le.mp (hvarg ▸ forward_arg hv)
  have hpoint (p : ℝ × ℝ) (hp : p ∈ polarCoord.target) :
      ENNReal.ofReal p.1 • capSector.indicator 1 (Complex.polarCoord.symm p) ≤
        B.indicator g p := by
    by_cases hz : Complex.polarCoord.symm p ∈ capSector
    · rw [indicator_of_mem hz, indicator_of_mem (hbox p hp hz)]
      simp [g]
    · rw [indicator_of_notMem hz]
      simp
  have hrad : (∫⁻ r in Icc (0 : ℝ) (1 / 2), ENNReal.ofReal r) = ENNReal.ofReal (1 / 8) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (Continuous.integrableOn_Icc (f := fun x : ℝ => x) continuous_id)
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx; exact hx.1),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num), integral_id]
    norm_num
  have hprod : (∫⁻ p in B, g p) = ENNReal.ofReal (1 / 8) *
      ENNReal.ofReal (Real.pi / 6 - -(Real.pi / 6)) := by
    rw [Measure.volume_eq_prod, show B = _ from rfl, ← Measure.prod_restrict]
    have h := lintegral_prod_mul (μ := volume.restrict (Icc (0 : ℝ) (1 / 2)))
      (ν := volume.restrict (Icc (-(Real.pi / 6)) (Real.pi / 6)))
      (f := fun r => ENNReal.ofReal r) (g := fun _ => 1)
      ENNReal.measurable_ofReal.aemeasurable aemeasurable_const
    rw [lintegral_one, Measure.restrict_apply_univ, Real.volume_Icc, hrad] at h
    simpa only [g, mul_one] using h
  calc
    volume capSector = ∫⁻ z, capSector.indicator 1 z := by
      rw [lintegral_indicator hm]
      change _ = ∫⁻ z in capSector, (1 : ℝ≥0∞)
      simp
    _ = ∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 • capSector.indicator 1 (Complex.polarCoord.symm p) :=
      (Complex.lintegral_comp_polarCoord_symm _).symm
    _ ≤ ∫⁻ p in polarCoord.target, B.indicator g p :=
      setLIntegral_mono' polarCoord.open_target.measurableSet hpoint
    _ ≤ ∫⁻ p, B.indicator g p := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (Real.pi / 24) := by
      rw [lintegral_indicator hB, hprod, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring

private noncomputable def planeCoords (z : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (Complex.measurableEquivPi z)

private noncomputable def corner (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a / 3, s / 2]

private noncomputable def tangentPoint (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a / 2, s / 4]

private noncomputable def sideTriangle (s : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ {0, corner s, tangentPoint s}

private theorem sideTriangle_area {s : ℝ} (hs : s ^ 2 = 1) :
    volume (planeCoords ⁻¹' sideTriangle s) = ENNReal.ofReal (a / 12) := by
  have h := (PiLp.volume_preserving_toLp (Fin 2)).comp Complex.volume_preserving_equiv_pi
  have hc : IsCompact (sideTriangle s) :=
    (((finite_singleton (tangentPoint s)).insert (corner s)).insert 0).isCompact_convexHull ℝ
  rw [show volume (planeCoords ⁻¹' sideTriangle s) = volume (sideTriangle s) from
    h.measure_preimage hc.measurableSet.nullMeasurableSet, ←
    ENNReal.ofReal_toReal hc.measure_lt_top.ne]
  have habs : |s| = 1 := by nlinarith [sq_abs s, abs_nonneg s]
  have harea := toReal_volume_convexHull_triangle 0 (corner s) (tangentPoint s)
  simp only [sub_zero] at harea
  change (volume (sideTriangle s)).toReal = |a / 3 * (s / 4) - s / 2 * (a / 2)| / 2 at harea
  rw [harea, show a / 3 * (s / 4) - s / 2 * (a / 2) = -(a / 6) * s by ring,
    abs_mul, abs_neg, habs, mul_one, abs_of_nonneg (div_nonneg a_pos.le (by norm_num))]
  congr 1
  ring

private theorem mem_sideTriangle {z : ℂ} {s : ℝ} (hs : s ^ 2 = 1)
    (hlo : z.re ≤ 2 * a * (s * z.im))
    (hhi : s * z.im ≤ 2 * a * z.re) (htop : a * z.re + s * z.im / 2 ≤ 1 / 2) :
    planeCoords z ∈ sideTriangle s := by
  let l := 3 * (s * z.im) - 2 * a * z.re
  let m := 4 * a * z.re - 2 * (s * z.im)
  have hl : 0 ≤ l := by
    have h := mul_le_mul_of_nonneg_left hlo (show 0 ≤ 2 * a by linarith [a_pos])
    have he : 2 * a * (2 * a * (s * z.im)) = 3 * (s * z.im) := by
      linear_combination (4 * (s * z.im)) * a_sq
    rw [he] at h
    dsimp [l]
    linarith
  have hm : 0 ≤ m := by dsimp [m]; linarith
  have hsum : l + m ≤ 1 := by dsimp [l, m]; linarith
  refine mem_convexHull_of_exists_fintype ![1 - l - m, l, m]
    ![0, corner s, tangentPoint s] ?_ ?_ ?_ ?_
  · intro i
    fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_three]; ring
  · intro i
    fin_cases i <;> simp
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, smul_zero, zero_add]
    apply PiLp.ext
    intro i
    fin_cases i
    · change l * (a / 3) + m * (a / 2) = z.re
      dsimp [l, m]
      linear_combination (4 * z.re / 3) * a_sq
    · change l * (s / 2) + m * (s / 4) = z.im
      dsimp [l, m]
      linear_combination z.im * hs

private theorem trap_subset : trap ⊆ capSector ∪
    ((planeCoords ⁻¹' sideTriangle 1) ∪ (planeCoords ⁻¹' sideTriangle (-1))) := by
  intro z hz
  have hside₁ : -a * z.re + z.im / 2 ≤ 0 := by
    have h := hz.1
    change -a * z.re + 1 / 2 * z.im ≤ 0 at h
    linarith
  have hside₂ : -a * z.re - z.im / 2 ≤ 0 := by
    have h := hz.2.1
    change -a * z.re + (-1) / 2 * z.im ≤ 0 at h
    linarith
  have hre : 0 ≤ z.re := nonneg_of_mul_nonneg_right (by linarith) a_pos
  by_cases hcentral : a * ‖z‖ ≤ z.re
  · left
    refine ⟨?_, hcentral⟩
    by_cases h0 : z = 0
    · simp [h0]
    · let v := ((‖z‖⁻¹ : ℝ) : ℂ) * z
      have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr h0
      have hv : forward v := normalized_forward h0 hcentral
      have he : dot v z = ‖z‖ := by
        have hh : dot z z = ‖z‖ ^ 2 := by rw [norm_sq]; unfold dot; ring
        rw [show v = _ from rfl, dot_scale, hh, pow_two, ← mul_assoc,
          inv_mul_cancel₀ hnorm.ne', one_mul]
      simpa only [he] using hz.2.2 v hv
  · right
    have hsep : z.re ≤ 2 * a * |z.im| := by
      have hpow := pow_le_pow_left₀ hre (lt_of_not_ge hcentral).le 2
      rw [mul_pow, a_sq, norm_sq] at hpow
      apply (sq_le_sq₀ hre (mul_nonneg (by linarith [a_pos]) (abs_nonneg _))).mp
      rw [mul_pow, mul_pow, a_sq, sq_abs]
      linarith
    have hnormal (s : ℝ) (hs : s ^ 2 = 1) : forward (⟨a, s / 2⟩ : ℂ) := by
      refine ⟨?_, le_rfl⟩
      have he := norm_sq (⟨a, s / 2⟩ : ℂ)
      change _ = a ^ 2 + (s / 2) ^ 2 at he
      rw [a_sq, div_pow, hs] at he
      nlinarith [norm_nonneg (⟨a, s / 2⟩ : ℂ)]
    rcases le_or_gt 0 z.im with him | him
    · left
      have h := hz.2.2 _ (hnormal 1 (by norm_num))
      change a * z.re + 1 / 2 * z.im ≤ _ at h
      apply mem_sideTriangle (by norm_num : (1 : ℝ) ^ 2 = 1)
      · simpa only [abs_of_nonneg him, one_mul] using hsep
      · linarith
      · linarith
    · right
      have h := hz.2.2 _ (hnormal (-1) (by norm_num))
      change a * z.re + (-1) / 2 * z.im ≤ _ at h
      apply mem_sideTriangle (by norm_num : (-1 : ℝ) ^ 2 = 1)
      · simpa only [abs_of_neg him, neg_one_mul] using hsep
      · linarith
      · linarith

private theorem trap_area : volume trap ≤ ENNReal.ofReal (27524 / 100000) := by
  have h := (measure_mono trap_subset : volume trap ≤ _).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _)))
  refine h.trans ?_
  rw [sideTriangle_area (by norm_num : (1 : ℝ) ^ 2 = 1),
    sideTriangle_area (by norm_num : (-1 : ℝ) ^ 2 = 1)]
  refine (add_le_add capSector_area le_rfl).trans ?_
  have ha : 0 ≤ a / 12 := div_nonneg a_pos.le (by norm_num)
  rw [← ENNReal.ofReal_add ha ha, ← ENNReal.ofReal_add (by positivity) (add_nonneg ha ha)]
  apply ENNReal.ofReal_le_ofReal
  have hsqrt : Real.sqrt 3 < 1.73206 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  unfold a
  linarith [Real.pi_lt_d4]

/-- **Norwood–Poole–Laidacker upper bound for the convex worm cover constant.** Moser's convex
worm cover constant, the infimum of the areas of convex planar sets containing a rotated and
translated copy of every planar curve of length $1$, is at most $0.27524$.

Source: Optimization Problems, constant 13a, closed claim
`upperBoundNorwoodPooleLaidacker1992`.
-/
public theorem upperBoundNorwoodPooleLaidacker1992_holds : upperBoundNorwoodPooleLaidacker1992
    := by
  apply convexUpperBound_of_cover (by norm_num)
  exact ⟨trap, ⟨trap_covers.nonempty, trap_convex, trap_covers⟩, trap_area⟩

end MoserConvexWormCoverConstant
