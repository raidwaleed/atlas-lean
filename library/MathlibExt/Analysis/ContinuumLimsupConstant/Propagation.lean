/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ContinuumLimsupConstant.MaximumBands
import Mathlib.Analysis.Convex.Continuous
import MathlibExt.Analysis.ContinuumLimsupConstant.Angular
import MathlibExt.Analysis.ContinuumLimsupConstant.LocalDisks
import MathlibExt.Analysis.ContinuumLimsupConstant.LogTest
import MathlibExt.Analysis.ContinuumLimsupConstant.Paths

/-!
# A connected set cannot stay below the logarithmic barrier

Sum projected lengths over all bands visited between successive marks. This counts a band only
once, even if the path returns to it. The angular widths have divergent sum, so a long enough
finite sequence of marks forces smallness at a full turn.
-/

open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace MathlibExt.Analysis.ContinuumLimsupConstantWanted.Band

variable {X B : ℕ → ℝ} {δ l c K η Q : ℝ} {i N : ℕ} {g : ℂ → ℂ}

private def width (X : ℕ → ℝ) (η : ℝ) (i : ℕ) := η * min 1 (X (i + 1) - X i)

private lemma width_bounds (hX : StrictMono X) (hη : 0 < η) (hη' : 4 * η ≤ 1) (i : ℕ) :
    width X η i ∈ Ioc (0 : ℝ) 1 ∧ width X η i ≤ X (i + 1) - X i := by
  have h := sub_pos.mpr (hX (Nat.lt_succ_self i))
  have hp := lt_min zero_lt_one h
  have hm : width X η i ≤ min 1 (X (i + 1) - X i) :=
    mul_le_of_le_one_left hp.le (by linarith)
  exact ⟨⟨mul_pos hη hp, hm.trans (min_le_left _ _)⟩, hm.trans (min_le_right _ _)⟩

private lemma enough_width (hX : StrictMono X) (ht : Tendsto X atTop atTop)
    (hη : 0 < η) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ N : ℕ, 2 * π ≤ ρ * (∑ i ∈ Finset.Ico 1 (N + 1), width X η i) := by
  let d := fun i => X (i + 1) - X i
  have hd (i) : 0 ≤ d i := sub_nonneg.mpr (hX (Nat.lt_succ_self _)).le
  have hn : ¬Summable d := by
    rw [not_summable_iff_tendsto_nat_atTop_of_nonneg hd]
    simp only [d, Finset.sum_range_sub]
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-X 0) ht
  have hm : ¬Summable (fun i => min 1 (d i)) := by
    intro h
    apply hn
    refine h.congr_atTop ?_
    filter_upwards [h.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)] with i hi
    exact min_eq_right ((min_lt_iff.mp hi).resolve_left (lt_irrefl _)).le
  have h := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun i => le_min zero_le_one (hd i))).mp hm
  have hsum := ((h.const_mul_atTop hη).comp (tendsto_add_atTop_nat 1))
  have hh := (tendsto_atTop_add_const_right _ (-(width X η 0)) hsum).const_mul_atTop hρ
  obtain ⟨N, hN⟩ := (hh.eventually_ge_atTop (2 * π)).exists
  refine ⟨N, ?_⟩
  rw [Finset.sum_Ico_eq_sub _ (by omega), Finset.sum_range_one]
  simpa only [Function.comp_apply, d, Finset.mul_sum, width, sub_eq_add_neg] using hN

private lemma cover_index (hi : i < N) {x : ℝ} (hx : x ∈ Icc (X i) (X N)) :
    ∃ j ∈ Finset.Ico i N, x ∈ Icc (X j) (X (j + 1)) := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases le_or_gt (X k) x with h | h
    · exact ⟨k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, h, hx.2⟩
    have hik : i < k := by
      have : i ≠ k := by rintro rfl; exact h.not_ge hx.1
      omega
    obtain ⟨j, hj, hj'⟩ := ih hik ⟨hx.1, h.le⟩
    exact ⟨j, Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1,
      (Finset.mem_Ico.mp hj).2.trans (Nat.lt_succ_self _)⟩, hj'⟩

private lemma projected_tail (hi : i < N) (hdec : ∀ j, log 2 ≤ δ * (B (j + 1) - B j))
    {P : Set ℂ} (hp : IsPreconnected P) (hr : ∀ z ∈ P, z.re ∈ Icc (X i) (X N))
    {x y : ℂ} (hx : x ∈ P) (hy : y ∈ P) {f : ℂ → ℝ} (hf : Continuous f)
    (hproj : ∀ j, volume (f '' {z ∈ P | z.re ∈ Icc (X j) (X (j + 1))}) ≤
      ENNReal.ofReal (exp (-δ * B j) / 4)) :
    |f x - f y| ≤ exp (-δ * B i) / 2 := by
  let U := fun j => f '' {z ∈ P | z.re ∈ Icc (X j) (X (j + 1))}
  have hsub : uIcc (f y) (f x) ⊆ ⋃ j ∈ Finset.Ico i N, U j := by
    refine ((hp.image f hf.continuousOn).ordConnected.uIcc_subset (mem_image_of_mem _ hy)
      (mem_image_of_mem _ hx)).trans ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨j, hj, hj'⟩ := cover_index hi (hr z hz)
    exact mem_iUnion₂.mpr ⟨j, hj, z, ⟨hz, hj'⟩, rfl⟩
  let E := fun j => exp (-δ * B j) / 2
  have h (j) : exp (-δ * B j) / 4 ≤ -E (j + 1) - -E j := by
    have hle : exp (log 2 + -δ * B (j + 1)) ≤ exp (-δ * B j) := by
      rw [exp_le_exp]
      linarith [hdec j]
    rw [exp_add, exp_log (by norm_num : (0 : ℝ) < 2)] at hle
    unfold E
    linarith
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← Real.volume_interval]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum (fun j _ => hproj j)).trans ?_))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  refine ENNReal.ofReal_le_ofReal ((Finset.sum_le_sum (fun j _ => h j)).trans ?_)
  rw [Finset.sum_Ico_sub (fun j => -E j) hi.le]
  unfold E
  linarith [exp_pos (-δ * B N)]

private lemma variation (hi : i < N) (hdec : ∀ j, log 2 ≤ δ * (B (j + 1) - B j))
    {P : Set ℂ} (hp : IsPreconnected P) (hr : ∀ z ∈ P, z.re ∈ Icc (X i) (X N))
    {x y : ℂ} (hx : x ∈ P) (hy : y ∈ P) {H : ℂ → ℂ} (hH : Continuous H)
    (hproj : ∀ j, ∀ a : ℂ, ‖a‖ = 1 →
      volume ((fun z => (a * H z).re) '' {z ∈ P | z.re ∈ Icc (X j) (X (j + 1))}) ≤
        ENNReal.ofReal (exp (-δ * B j) / 4)) : ‖H x - H y‖ ≤ exp (-δ * B i) := by
  have h (a : ℂ) (ha : ‖a‖ = 1) := projected_tail hi hdec hp hr hx hy
    (f := fun z => (a * H z).re) (by fun_prop) (fun j => hproj j a ha)
  have h₁ := h 1 norm_one
  have h₂ := h (-Complex.I) (by simp)
  simp only [one_mul] at h₁
  simp only [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg] at h₂
  rw [← neg_mul] at h₂
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im]
  exact (add_le_add h₁ h₂).trans_eq (add_halves _)

private lemma tube_bound (hX : StrictMono X) (hη : 0 < η) (hη' : 4 * η ≤ 1)
    (hb : log 10 ≤ B i) {w : ℂ} (hw : w.re = X i)
    (hmax : ∀ z : ℂ, z.re ≤ X (i + 1) → ‖g z‖ ≤ exp (B i * l))
    (z : ℂ) (hz : ‖z‖ ≤ 10) (him : |z.im| ≤ width X η i) :
    ‖rotation g w z‖ ≤ exp ((2 * l + 1) * B i) := by
  have hh (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) : ‖g (w + u * z * Complex.I)‖ ≤ exp (B i * l) := by
    apply hmax
    rw [Complex.add_re, hw, Complex.mul_I_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    have h : |u * z.im| ≤ width X η i := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hu)).trans him
    linarith [(abs_le.mp h).1, (width_bounds hX hη hη' i).2]
  refine (rotation_bound hh).trans ((mul_le_mul_of_nonneg_right hz (sq_nonneg _)).trans ?_)
  rw [sq, ← exp_add, ← exp_log (by norm_num : (0 : ℝ) < 10), ← exp_add, exp_le_exp]
  linarith

private lemma local_bound (hX : StrictMono X) (hη : 0 < η) (hη' : 4 * η ≤ 1)
    (hc : 0 < c) (hc' : c ≤ K) (hb : 0 < B i) {w : ℂ} (hw : w.re = X i)
    (hd : ∀ z : ℂ, ‖z - w‖ ≤ η * (X (i + 2) - w.re) → ‖g z‖ ≤ exp (-K * B i))
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (width X η i)) :
    ‖rotation g w t‖ ≤ exp (-c * B i) := by
  have hh (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) :
      ‖g (w + u * (t : ℂ) * Complex.I)‖ ≤ exp (-K * B i) := by
    apply hd
    rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1, hw]
    refine (mul_le_of_le_one_left ht.1 (abs_le.mpr hu)).trans (ht.2.trans ?_)
    exact mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (sub_le_sub (hX (Nat.lt_succ_self _)).le le_rfl)) hη.le
  refine (rotation_bound hh).trans ((mul_le_of_le_one_left (sq_nonneg _) ?_).trans ?_)
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2.trans (width_bounds hX hη hη' i).1.2
  · rw [sq, ← exp_add, exp_le_exp]
    nlinarith

/-- If `F` is transcendental and entire with `F 0 ≠ 0`, `K > 1`, and a preconnected unbounded
set `Γ` meets the open disk of radius `exp Q`, the strict bound
`‖F z‖ < exp (-K * height F (log ‖z‖))` cannot hold at every point of `Γ` of norm at least
`exp Q`. -/
public theorem no_low {F : ℂ → ℂ} (hF : Differentiable ℂ F) (ht : Complex.IsTranscendental F)
    (h0 : F 0 ≠ 0) (hK : 1 < K) {Γ : Set ℂ} (hΓ : IsPreconnected Γ) (hu : ¬Bornology.IsBounded Γ)
    (hp : ∃ z ∈ Γ, ‖z‖ < exp Q)
    (hlow : ∀ z ∈ Γ, exp Q ≤ ‖z‖ → ‖F z‖ < exp (-K * height F (log ‖z‖))) : False := by
  have hroot : 1 < √K := by simpa using Real.sqrt_lt_sqrt zero_le_one hK
  obtain ⟨l, hl, hl'⟩ := exists_between hroot
  have hlp : 0 < l := by linarith
  have hJ : l ^ 2 < K := by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ K)]
  obtain ⟨k, hk, hk'⟩ := exists_between hJ
  obtain ⟨r, hr, hr'⟩ := exists_between hk'
  have hrp : 0 < r := by nlinarith
  let δ := (k - l ^ 2) / 2
  have hδ : 0 < δ := by unfold δ; linarith
  obtain ⟨ν, hν, hν'⟩ := exists_between (show 1 / l < 1 by rw [div_lt_iff₀ hlp]; linarith)
  have hνl := (div_lt_iff₀ hlp).mp hν
  have hνp : 0 < ν * l := by linarith
  obtain ⟨c, hc, hc'⟩ := exists_between (show 0 < min r (δ / (ν * l)) by positivity)
  obtain ⟨hcr, hcl⟩ := lt_min_iff.mp hc'
  have hd := (lt_div_iff₀ hνp).mp hcl
  obtain ⟨ρ, hρ, hprop⟩ := propagate hc (show 0 < 2 * l + 1 by positivity) hν'
  let g := F ∘ Complex.exp
  have hg : Differentiable ℂ g := hF.comp Complex.differentiable_exp
  have hper : Function.Periodic g (2 * π * Complex.I) :=
    fun z => congrArg F (Complex.exp_periodic z)
  obtain ⟨hcv, hm, ht', hmax⟩ := growth hF ht h0
  have hcont := continuousOn_univ.mp (hcv.continuousOn isOpen_univ)
  obtain ⟨η, hη, hη', hdisk⟩ := local_disks hrp hr' (sq_pos_of_pos hlp) hcv hm Q hg hmax
  obtain ⟨C, _, hlev⟩ := levels hcv hm ht' Q hl
  have hproj := small_projection hg hper (sq_pos_of_pos hlp) hk hr hη C
  have hp₁ : 0 < c * (ν * l - 1) := mul_pos hc (by linarith)
  have hp₂ : 0 < δ * (l - 1) := mul_pos hδ (by linarith)
  let M := ‖2 * (π : ℂ) * F 0 ^ 2‖
  have hM : 0 < M := norm_pos_iff.mpr
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero))
      (pow_ne_zero _ h0))
  have hlim : Tendsto (fun x : ℝ => exp (-c * x)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul, id_eq] using
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hdisk.and hproj)
  have hlarge := (eventually_ge_atTop (log 2 / (c * (ν * l - 1)))).and
    ((eventually_ge_atTop (log 2 / (δ * (l - 1)))).and (hlim.eventually (gt_mem_nhds hM)))
  obtain ⟨b, ⟨X, hX, htop, hQ, hval, hwidth⟩, hb, hbT, hten, hb₁, hb₂, hlt⟩ :=
    (hlev.and ((eventually_gt_atTop 0).and ((eventually_ge_atTop T).and
      ((eventually_ge_atTop (log 10)).and hlarge)))).exists
  let B := fun i : ℕ => b * l ^ i
  have hB (i) : b ≤ B i := le_mul_of_one_le_right hb.le (one_le_pow₀ hl.le)
  have hpos (i) := hb.trans_le (hB i)
  have hnext (i) : B (i + 1) = B i * l := by unfold B; rw [pow_succ, mul_assoc]
  have htwo (i) : height F (X (i + 2)) = l ^ 2 * B i := by rw [hval, pow_add]; unfold B; ring
  have hdec (i) : log 2 ≤ δ * (B (i + 1) - B i) := by
    rw [hnext]
    linarith [(div_le_iff₀ hp₂).mp (hb₂.trans (hB i))]
  obtain ⟨N, hN⟩ := enough_width hX htop hη hρ
  obtain ⟨S, w, hs, hstart, hpath, hw, hpair⟩ := level_paths hΓ hu hp hF.continuous hcont hlow hX
    (hQ 0) N
  have hflat (i) (z : ℂ) (hz : z ∈ S) (hx : z.re ∈ Icc (X i) (X (i + 1))) :=
    (hT (B i) (hbT.trans (hB i))).1 _ (htwo i) S hs hstart hpath z hz
      (hx.2.trans_lt (hX (Nat.lt_succ_self _))) ((hval i).ge.trans (hm hx.1))
  have hrot := hprop N (width X η) B l δ (fun i => rotation g (w i))
    (fun i => (width_bounds hX hη hη' i).1) hpos hnext hd.le
    (fun i => by linarith [(div_le_iff₀ hp₁).mp (hb₁.trans (hB i))])
    (fun _ _ => rotation_entire hg _)
  have hh : ‖rotation g (w 0) (2 * π)‖ ≤ exp (-c * B 0) := by
    refine hrot ?_ ?_ ?_ hN
    · intro i hi
      apply tube_bound hX hη hη' (hten.trans (hB i)) (hw i hi).2
      intro z hz
      apply (hmax z).trans
      rw [← hnext]
      exact exp_le_exp.mpr ((hm hz).trans (hval _).le)
    · intro i hi
      have hx : (w i).re ∈ Icc (X i) (X (i + 1)) := by
        rw [(hw i hi).2]
        exact ⟨le_rfl, (hX (Nat.lt_succ_self _)).le⟩
      exact local_bound hX hη hη' hc hcr.le (hpos i) (hw i hi).2 (hflat i _ (hw i hi).1 hx)
    · intro i hi t _
      obtain ⟨P, hP, hpc, h₁, h₂, h₃⟩ := hpair i hi
      refine variation hi hdec hpc h₃ h₁ h₂ (rotation_base hg (t : ℂ)).continuous ?_
      intro j a ha
      refine (hT (B j) (hbT.trans (hB j))).2 (X j) (X (j + 1)) (X (j + 2))
        (hX (Nat.lt_succ_self _)).le (hX (Nat.lt_succ_self _)) (hwidth j) ?_
        {z ∈ P | z.re ∈ Icc (X j) (X (j + 1))} (fun _ hz => hz.2)
        (fun z hz => hflat j z (hP hz.1) hz.2) t a ha
      intro z hz
      exact (hmax z).trans (exp_le_exp.mpr ((hm hz).trans (htwo j).le))
  rw [show B 0 = b by simp [B], rotation_turn hF] at hh
  exact hlt.not_ge hh

end MathlibExt.Analysis.ContinuumLimsupConstantWanted.Band
