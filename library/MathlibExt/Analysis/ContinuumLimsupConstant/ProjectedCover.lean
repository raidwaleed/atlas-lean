/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Projecting the image of a rectangular cut

For a nonconstant entire map, maximize the imaginary part at fixed real part on a finite union
of closed rectangles. The open mapping theorem forces the maximizer onto a separating edge,
an exterior edge, or one of finitely many vertices. The derivative bound is needed only on
retained rectangles. Averaging the cut level pays for each internal edge by its label jump.
-/

open Set MeasureTheory Complex Filter Topology Metric
open scoped ENNReal
noncomputable section
namespace MathlibExt.Analysis.ContinuumLimsupConstantWanted.Band

variable {n m : ℕ} {X Y : ℕ → ℝ} {l : ℕ → ℕ → ℝ} {t D : ℝ} {H : ℂ → ℂ}

private def seam (n i : ℕ) (a : ℕ → ℝ) :=
  if i = 0 ∨ i = n then Icc (0 : ℝ) 1 else uIcc (a (i - 1)) (a i)

private def cost (n m : ℕ) (Y : ℕ → ℝ) (l : ℕ → ℕ → ℝ) (t : ℝ) :=
  ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range (n + 1),
    (seam n i (fun k => l k j)).indicator (fun _ => Y (j + 1) - Y j) t

private def budget (n m : ℕ) (Y : ℕ → ℝ) (l : ℕ → ℕ → ℝ) :=
  ∑ j ∈ Finset.range m, (Y (j + 1) - Y j) *
    (2 + ∑ i ∈ Finset.range (n - 1), |l (i + 1) j - l i j|)

private lemma cost_nonneg (hY : StrictMono Y) (n m : ℕ) (l : ℕ → ℕ → ℝ) (t : ℝ) :
    0 ≤ cost n m Y l t := by
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => ?_
  exact indicator_nonneg (fun _ _ => sub_nonneg.mpr (hY (Nat.lt_succ_self _)).le) _

private lemma seam_mass (n : ℕ) (a : ℕ → ℝ) :
    ∑ i ∈ Finset.range (n + 1), volume.real (seam n i a) ≤
      2 + ∑ i ∈ Finset.range (n - 1), |a (i + 1) - a i| := by
  cases n with
  | zero => norm_num [seam, Real.volume_real_Icc]
  | succ n =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have h : ∑ i ∈ Finset.range n, volume.real (seam (n + 1) (i + 1) a) =
        ∑ i ∈ Finset.range n, |a (i + 1) - a i| := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [seam, ite_eq_right (by omega), Nat.add_sub_cancel]
      rcases le_total (a i) (a (i + 1)) with h | h
      · rw [uIcc_of_le h, Real.volume_real_Icc_of_le h, abs_of_nonneg (sub_nonneg.mpr h)]
      · rw [uIcc_of_ge h, Real.volume_real_Icc_of_le h, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr h)]
    rw [h]
    norm_num [seam, Real.volume_real_Icc]
    linarith

private lemma cost_integral (hY : StrictMono Y) (n m : ℕ) (l : ℕ → ℕ → ℝ) :
    Integrable (cost n m Y l) ∧ (∫ t, cost n m Y l t) ≤ budget n m Y l := by
  have hc (i j) : IsCompact (seam n i (fun k => l k j)) := by
    unfold seam
    split
    · exact isCompact_Icc
    · exact isCompact_uIcc
  let F := fun j i => (seam n i (fun k => l k j)).indicator (fun _ => Y (j + 1) - Y j)
  have hi (j i) : Integrable (F j i) :=
    (integrable_indicator_iff (hc i j).measurableSet).mpr
      (integrableOn_const (hc i j).measure_lt_top.ne)
  have hj (j) : Integrable (fun t => ∑ i ∈ Finset.range (n + 1), F j i t) :=
    integrable_finsetSum _ fun i _ => hi j i
  refine ⟨integrable_finsetSum _ fun j _ => hj j, ?_⟩
  unfold cost budget
  rw [integral_finsetSum _ fun j _ => hj j]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [integral_finsetSum _ fun i _ => hi j i]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (seam_mass n (fun k => l k j))
    (sub_nonneg.mpr (hY (Nat.lt_succ_self _)).le))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_indicator (hc i j).measurableSet, setIntegral_const, smul_eq_mul, mul_comm]

private lemma choose_level (hX : StrictMono X) (hY : StrictMono Y) (n m : ℕ) (l : ℕ → ℕ → ℝ) :
    ∃ t ∈ Icc (1 / 3 : ℝ) (2 / 3), cost n m Y l t + cost m n X (flip l) t ≤
      3 * (budget n m Y l + budget m n X (flip l)) + 1 := by
  by_contra! h
  let B := 3 * (budget n m Y l + budget m n X (flip l)) + 1
  let J := Icc (1 / 3 : ℝ) (2 / 3)
  obtain ⟨h₁, h₁'⟩ := cost_integral hY n m l
  obtain ⟨h₂, h₂'⟩ := cost_integral hX m n (flip l)
  have hi : Integrable (J.indicator (fun _ => B)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have hle : J.indicator (fun _ => B) ≤ cost n m Y l + cost m n X (flip l) := by
    intro t
    rw [Pi.add_apply]
    by_cases ht : t ∈ J
    · rw [indicator_of_mem ht]
      exact (h t ht).le
    · rw [indicator_of_notMem ht]
      exact add_nonneg (cost_nonneg hY _ _ _ t) (cost_nonneg hX _ _ _ t)
  have hh := integral_mono hi (h₁.add h₂) hle
  simp only [Pi.add_apply] at hh
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc_of_le (by norm_num), integral_add h₁ h₂] at hh
  unfold B at hh
  linarith

private def face (a b : ℂ →L[ℝ] ℝ) (X Y : ℕ → ℝ) (i j : ℕ) :=
  {z | a z = X i ∧ b z ∈ Icc (Y j) (Y (j + 1))}

private def edge (a b : ℂ →L[ℝ] ℝ) (X Y : ℕ → ℝ) (n : ℕ) (l : ℕ → ℕ → ℝ)
    (H : ℂ → ℂ) (D t : ℝ) (i j : ℕ) :=
  {z | z ∈ face a b X Y i j ∧ t ∈ seam n i (fun k => l k j) ∧
    ∀ w ∈ face a b X Y i j, ‖deriv H w‖ ≤ D}

private def sides (a b : ℂ →L[ℝ] ℝ) (X Y : ℕ → ℝ) (n m : ℕ) (l : ℕ → ℕ → ℝ)
    (H : ℂ → ℂ) (D t : ℝ) :=
  ⋃ j ∈ Finset.range m, ⋃ i ∈ Finset.range (n + 1),
    (fun z => (H z).re) '' edge a b X Y n l H D t i j

variable {a b : ℂ →L[ℝ] ℝ}

private lemma edge_size (hab : ∀ z, ‖z‖ ≤ |a z| + |b z|)
    (hH : Differentiable ℂ H) (hD : 0 ≤ D) (X : ℕ → ℝ) (n i j : ℕ) (l : ℕ → ℕ → ℝ) (t : ℝ) :
    volume ((fun z => (H z).re) '' edge a b X Y n l H D t i j) ≤
      ENNReal.ofReal (2 * D * (seam n i (fun k => l k j)).indicator
        (fun _ => Y (j + 1) - Y j) t) := by
  rcases (edge a b X Y n l H D t i j).eq_empty_or_nonempty with he | ⟨w, hw, ht, hd⟩
  · simp [he]
  rw [indicator_of_mem ht]
  have hc : Convex ℝ (face a b X Y i j) :=
    ((convex_singleton (X i)).linear_preimage a.toLinearMap).inter
      ((convex_Icc _ _).linear_preimage b.toLinearMap)
  let R := D * (Y (j + 1) - Y j)
  have hsub : (fun z => (H z).re) '' edge a b X Y n l H D t i j ⊆
      Icc ((H w).re - R) ((H w).re + R) := by
    rintro _ ⟨z, ⟨hz, _, _⟩, rfl⟩
    have hdiff : ‖z - w‖ ≤ Y (j + 1) - Y j := by
      refine (hab _).trans ?_
      rw [map_sub, hz.1, hw.1, sub_self, abs_zero, zero_add, map_sub, abs_le]
      constructor <;> linarith [hz.2.1, hz.2.2, hw.2.1, hw.2.2]
    have h : |(H z).re - (H w).re| ≤ R := by
      rw [← Complex.sub_re]
      exact (abs_re_le_norm _).trans ((hc.norm_image_sub_le_of_norm_deriv_le
        (fun z _ => hH z) hd hw hz).trans (mul_le_mul_of_nonneg_left hdiff hD))
    constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]
  refine (measure_mono hsub).trans ?_
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_le_ofReal (by unfold R; linarith)

private lemma sides_size (hab : ∀ z, ‖z‖ ≤ |a z| + |b z|) (hY : StrictMono Y)
    (hH : Differentiable ℂ H) (hD : 0 ≤ D) (X : ℕ → ℝ) (n m : ℕ) (l : ℕ → ℕ → ℝ) (t : ℝ) :
    volume (sides a b X Y n m l H D t) ≤ ENNReal.ofReal (2 * D * cost n m Y l t) := by
  have hn (i j : ℕ) : 0 ≤ 2 * D * (seam n i (fun k => l k j)).indicator
      (fun _ => Y (j + 1) - Y j) t := by
    refine mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => ?_) _)
    exact sub_nonneg.mpr (hY (Nat.lt_succ_self _)).le
  unfold sides cost
  simp_rw [Finset.mul_sum]
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => Finset.sum_nonneg fun i _ => hn i j)]
  refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i j)]
  exact (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i _ =>
    edge_size hab hH hD X n i j l t)

private lemma side_of_not_mem_nhds (hX : StrictMono X) (ht : t ∈ Icc (1 / 3 : ℝ) (2 / 3))
    {U : Set ℂ} {z : ℂ} (hz : U ∉ 𝓝 z) {i j : ℕ} (hi : i < n) (hj : j < m)
    (hl : t ≤ l i j) (ha : a z ∈ Icc (X i) (X (i + 1))) (hb : b z ∈ Ioo (Y j) (Y (j + 1)))
    (hu : ∀ k < n, t ≤ l k j → ∀ w, a w ∈ Icc (X k) (X (k + 1)) →
      b w ∈ Icc (Y j) (Y (j + 1)) → w ∈ U)
    (hd : ∀ w, a w ∈ Icc (X i) (X (i + 1)) → b w ∈ Icc (Y j) (Y (j + 1)) →
      ‖deriv H w‖ ≤ D) : (H z).re ∈ sides a b X Y n m l H D t := by
  have hn (u v : ℝ) (hu' : u < a z) (hv' : a z < v)
      (h : ∀ w, a w ∈ Icc u v → b w ∈ Icc (Y j) (Y (j + 1)) → w ∈ U) : False := by
    apply hz
    filter_upwards [a.continuous.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hu' hv'),
      b.continuous.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hb.1 hb.2)] with w hw hw'
    exact h w (Ioo_subset_Icc_self hw) (Ioo_subset_Icc_self hw')
  have hface (k : ℕ) (hk : k ≤ n) (he : a z = X k) (hs : t ∈ seam n k (fun r => l r j)) :
      (H z).re ∈ sides a b X Y n m l H D t := by
    refine mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, mem_iUnion₂.mpr
      ⟨k, Finset.mem_range.mpr (by omega), z, ⟨⟨he, Ioo_subset_Icc_self hb⟩, hs, ?_⟩, rfl⟩⟩
    rintro w ⟨hw, hy⟩
    exact hd w (by rwa [hw, ← he]) hy
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rcases eq_or_lt_of_le ha.1 with hx | hx
  · apply hface i hi.le hx.symm
    rw [seam]
    split
    · exact ht'
    next h =>
      have hprev : l (i - 1) j < t := by
        by_contra! hprev
        apply hn (X (i - 1)) (X (i + 1)) (by rw [← hx]; exact hX (by omega))
          (by rw [← hx]; exact hX (by omega))
        intro w hw hy
        rcases le_total (a w) (X i) with hw' | hw'
        · apply hu (i - 1) (by omega) hprev w _ hy
          rw [show i - 1 + 1 = i by omega]
          exact ⟨hw.1, hw'⟩
        exact hu i hi hl w ⟨hw', hw.2⟩ hy
      exact mem_uIcc.mpr (.inl ⟨hprev.le, hl⟩)
  rcases eq_or_lt_of_le ha.2 with hx' | hx'
  · apply hface (i + 1) hi hx'
    rw [seam]
    split
    · exact ht'
    next h =>
      have hnext : l (i + 1) j < t := by
        by_contra! hnext
        apply hn (X i) (X (i + 1 + 1)) hx (by rw [hx']; exact hX (by omega))
        intro w hw hy
        rcases le_total (a w) (X (i + 1)) with hw' | hw'
        · exact hu i hi hl w ⟨hw.1, hw'⟩ hy
        exact hu (i + 1) (by omega) hnext w ⟨hw', hw.2⟩ hy
      exact mem_uIcc.mpr (.inr ⟨hnext.le, by simpa using hl⟩)
  exact (hn _ _ hx hx' (hu i hi hl)).elim

private def boxes (X Y : ℕ → ℝ) (n m : ℕ) (l : ℕ → ℕ → ℝ) (t : ℝ) :=
  {z : ℂ | ∃ i < n, ∃ j < m, t ≤ l i j ∧ z.re ∈ Icc (X i) (X (i + 1)) ∧
    z.im ∈ Icc (Y j) (Y (j + 1))}

private lemma compact_boxes (X Y : ℕ → ℝ) (n m : ℕ) (l : ℕ → ℕ → ℝ) (t : ℝ) :
    IsCompact (boxes X Y n m l t) := by
  let A := ((Finset.range n) ×ˢ (Finset.range m)).filter fun p => t ≤ l p.1 p.2
  let tile := fun p : ℕ × ℕ => Icc (X p.1) (X (p.1 + 1)) ×ℂ Icc (Y p.2) (Y (p.2 + 1))
  have he : boxes X Y n m l t = ⋃ p ∈ (A : Set (ℕ × ℕ)), tile p := by
    ext z
    simp only [boxes, mem_ofPred_eq, mem_iUnion₂, Finset.mem_coe, A, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range, tile, mem_reProdIm, Prod.exists]
    grind
  rw [he]
  exact A.finite_toSet.isCompact_biUnion fun p _ => isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_Icc.reProdIm isClosed_Icc,
      Bornology.IsBounded.reProdIm isCompact_Icc.isBounded isCompact_Icc.isBounded⟩

private lemma boundary_point (ho : IsOpenMap H) (hc : Continuous H) {U : Set ℂ}
    (hu : IsCompact U) {x : ℝ} (hx : x ∈ (fun z => (H z).re) '' U) :
    ∃ z ∈ U, (H z).re = x ∧ U ∉ 𝓝 z := by
  let K := U ∩ {z : ℂ | (H z).re = x}
  have hK : IsCompact K := hu.inter_right (isClosed_eq (continuous_re.comp hc) continuous_const)
  obtain ⟨z, ⟨hz, he⟩, hm⟩ := hK.exists_isMaxOn hx (continuous_im.comp hc).continuousOn
  refine ⟨z, hz, he, fun h => ?_⟩
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (ho.image_mem_nhds h)
  have hp : H z + ((ε / 2 : ℝ) : ℂ) * I ∈ ball (H z) ε := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  obtain ⟨w, hw, hw'⟩ := hb hp
  have hwK : w ∈ K := ⟨hw, by simpa [hw'] using he⟩
  have hle : (H w).im ≤ (H z).im := hm hwK
  simp [hw'] at hle
  linarith

private lemma projection_bound (hX : StrictMono X) (hY : StrictMono Y)
    (hH : Differentiable ℂ H) (hD : 0 ≤ D) (ht : t ∈ Icc (1 / 3 : ℝ) (2 / 3))
    (hb : ∀ z ∈ boxes X Y n m l t, ‖deriv H z‖ ≤ D) :
    volume ((fun z => (H z).re) '' boxes X Y n m l t) ≤
      ENNReal.ofReal (2 * D * (cost n m Y l t + cost m n X (flip l) t)) := by
  have ha : AnalyticOnNhd ℂ H univ := fun z _ => hH.analyticAt z
  rcases ha.is_constant_or_isOpenMap with ⟨c, hc⟩ | ho
  · have hsub : (fun z => (H z).re) '' boxes X Y n m l t ⊆ {c.re} := by
      rintro _ ⟨z, _, rfl⟩
      simp [hc]
    exact (measure_mono hsub).trans (by simp)
  let A := (Finset.range (n + 1)) ×ˢ (Finset.range (m + 1))
  let P := fun p : ℕ × ℕ => (H (X p.1 + Y p.2 * I)).re
  let E := sides reCLM imCLM X Y n m l H D t
  let F := sides imCLM reCLM Y X m n (flip l) H D t
  have hsub : (fun z => (H z).re) '' boxes X Y n m l t ⊆ (P '' (A : Set (ℕ × ℕ))) ∪ (E ∪ F) := by
    intro x hx
    obtain ⟨z, hz, rfl, hnot⟩ := boundary_point ho hH.continuous (compact_boxes _ _ _ _ _ _) hx
    obtain ⟨i, hi, j, hj, hl, hx', hy'⟩ := hz
    by_cases h₁ : z.im ∈ Ioo (Y j) (Y (j + 1))
    · exact Or.inr (Or.inl (side_of_not_mem_nhds (a := reCLM) (b := imCLM) hX ht hnot hi hj hl
        hx' h₁ (fun k hk ht' w hw hw' => ⟨k, hk, j, hj, ht', hw, hw'⟩)
        (fun w hw hw' => hb w ⟨i, hi, j, hj, hl, hw, hw'⟩)))
    by_cases h₂ : z.re ∈ Ioo (X i) (X (i + 1))
    · exact Or.inr (Or.inr (side_of_not_mem_nhds (a := imCLM) (b := reCLM) (l := flip l) hY ht
        hnot hj hi hl hy' h₂ (fun k hk ht' w hw hw' => ⟨i, hi, k, hk, ht', hw', hw⟩)
        (fun w hw hw' => hb w ⟨i, hi, j, hj, hl, hw', hw⟩)))
    have endpt {x : ℝ} {Z : ℕ → ℝ} {k N : ℕ} (hk : k < N)
        (hx : x ∈ Icc (Z k) (Z (k + 1))) (hx' : x ∉ Ioo (Z k) (Z (k + 1))) :
        ∃ r < N + 1, Z r = x := by
      rcases hx.1.eq_or_lt with h | h
      · exact ⟨k, by omega, h⟩
      exact ⟨k + 1, by omega, (hx.2.eq_or_lt.resolve_right fun h' => hx' ⟨h, h'⟩).symm⟩
    obtain ⟨r, hr, hr'⟩ := endpt hi hx' h₂
    obtain ⟨s, hs, hs'⟩ := endpt hj hy' h₁
    exact Or.inl ⟨(r, s), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hr, Finset.mem_range.mpr hs⟩,
      by simp [P, hr', hs']⟩
  have hE := sides_size (a := reCLM) (b := imCLM) norm_le_abs_re_add_abs_im hY hH hD X n m l t
  have hF := sides_size (a := imCLM) (b := reCLM)
    (fun z => (norm_le_abs_re_add_abs_im z).trans_eq (add_comm _ _)) hX hH hD Y m n (flip l) t
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [(A.finite_toSet.image P).measure_zero, zero_add, mul_add,
    ENNReal.ofReal_add (mul_nonneg (by positivity) (cost_nonneg hY _ _ _ _))
      (mul_nonneg (by positivity) (cost_nonneg hX _ _ _ _))]
  exact (measure_union_le E F).trans (add_le_add hE hF)

/-- On a grid of `n` by `m` rectangles with strictly increasing coordinates `X` and `Y`, let
`S` be covered by the closed cells labeled at least `3/4`. If `H` is entire with derivative
bounded in norm by `D ≥ 0` throughout cells labeled at least `1/3`, the measure of the real
projection of `H '' S` is at most `2D` times one plus three times the sum of both weighted
label variations including both outside lengths in each direction. -/
public theorem projected_cover (hX : StrictMono X) (hY : StrictMono Y)
    (hH : Differentiable ℂ H) (hD : 0 ≤ D) {S : Set ℂ}
    (hs : ∀ z ∈ S, ∃ i < n, ∃ j < m, 3 / 4 ≤ l i j ∧ z.re ∈ Icc (X i) (X (i + 1)) ∧
      z.im ∈ Icc (Y j) (Y (j + 1)))
    (hd : ∀ i < n, ∀ j < m, 1 / 3 ≤ l i j → ∀ z : ℂ, z.re ∈ Icc (X i) (X (i + 1)) →
      z.im ∈ Icc (Y j) (Y (j + 1)) → ‖deriv H z‖ ≤ D) :
    volume ((fun z => (H z).re) '' S) ≤ ENNReal.ofReal (2 * D * (3 *
      ((∑ j ∈ Finset.range m, (Y (j + 1) - Y j) *
        (2 + ∑ i ∈ Finset.range (n - 1), |l (i + 1) j - l i j|)) +
      ∑ i ∈ Finset.range n, (X (i + 1) - X i) *
        (2 + ∑ j ∈ Finset.range (m - 1), |l i (j + 1) - l i j|)) + 1)) := by
  obtain ⟨t, ht, hcost⟩ := choose_level hX hY n m l
  have hu : S ⊆ boxes X Y n m l t := by
    intro z hz
    obtain ⟨i, hi, j, hj, hl, hx, hy⟩ := hs z hz
    exact ⟨i, hi, j, hj, by linarith [ht.2], hx, hy⟩
  have he : ∀ z ∈ boxes X Y n m l t, ‖deriv H z‖ ≤ D := by
    rintro z ⟨i, hi, j, hj, hl, hx, hy⟩
    exact hd i hi j hj (ht.1.trans hl) z hx hy
  exact (measure_mono (image_mono hu)).trans ((projection_bound hX hY hH hD ht he).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hcost (by positivity))))

end MathlibExt.Analysis.ContinuumLimsupConstantWanted.Band
