/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.MetricSpace.Geodesic
public import MathlibExt.Topology.MetricSpace.LengthSpace
import MathlibExt.Topology.MetricSpace.CohnVossen

/-!
# Extension of local geodesics in complete length spaces

A local geodesic of speed `c` (`Metric.IsGeodesicOnWithSpeed`) is a curve that realizes distances,
up to the factor `c`, between times close to any given time. This file extends the local geodesics
of a complete, locally compact length space to all times, under two local hypotheses: near every
point, local geodesics are shortest paths, and shortest paths can be continued.

## Main results

* `Metric.isGeodesicOnWithSpeed_iff_dist`: the definition in terms of the real-valued distance.
* `Metric.IsGeodesicOnWithSpeed.continuousOn`, `Metric.IsGeodesicOnWithSpeed.dist_le`: local
  geodesics are continuous, and `c`-Lipschitz on intervals.
* `Metric.IsGeodesicOnWithSpeed.exists_extension_univ`: under the two local hypotheses, every local
  geodesic on a bounded open interval extends to a local geodesic defined for all times.
-/

public section

open Set Filter Topology
open scoped NNReal ENNReal

namespace Metric

variable {X : Type*}

section Pseudo

variable [PseudoMetricSpace X] {γ : ℝ → X} {s : Set ℝ} {c : ℝ≥0}

theorem isGeodesicOnWithSpeed_iff_dist :
    IsGeodesicOnWithSpeed γ s c ↔ ∀ t ∈ s, ∃ ε > (0 : ℝ), ∀ t₁ ∈ s, ∀ t₂ ∈ s,
      |t₁ - t| < ε → |t₂ - t| < ε → dist (γ t₁) (γ t₂) = c * |t₁ - t₂| := by
  unfold IsGeodesicOnWithSpeed
  refine forall₂_congr fun t _ ↦ exists_congr fun ε ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun t₁ _ ↦ forall₂_congr fun t₂ _ ↦ forall₂_congr fun _ _ ↦ ?_
  have e : (c : ℝ≥0∞) * edist t₁ t₂ = ENNReal.ofReal (c * |t₁ - t₂|) := by
    rw [edist_dist, Real.dist_eq, ENNReal.ofReal_mul (NNReal.coe_nonneg c),
      ENNReal.ofReal_coe_nnreal]
  rw [e, edist_dist, ENNReal.ofReal_eq_ofReal_iff dist_nonneg (by positivity)]

theorem IsGeodesicOnWithSpeed.continuousOn (h : IsGeodesicOnWithSpeed γ s c) :
    ContinuousOn γ s := by
  intro t ht
  obtain ⟨ε, hε, H⟩ := isGeodesicOnWithSpeed_iff_dist.1 h t ht
  have h0 : Tendsto (fun u : ℝ ↦ (c : ℝ) * |u - t|) (𝓝[s] t) (𝓝 0) := by
    have : Tendsto (fun u : ℝ ↦ (c : ℝ) * |u - t|) (𝓝 t) (𝓝 (c * |t - t|)) :=
      Continuous.tendsto (by fun_prop) t
    rw [sub_self, abs_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_iff_dist_tendsto_zero.2 (Tendsto.congr' ?_ h0)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds t hε)] with u hu hu'
  exact (H u hu t ht (by simpa [Real.dist_eq] using hu') (by simpa using hε)).symm

theorem IsGeodesicOnWithSpeed.dist_le (h : IsGeodesicOnWithSpeed γ s c) (hs : s.OrdConnected)
    {u v : ℝ} (hu : u ∈ s) (hv : v ∈ s) : dist (γ u) (γ v) ≤ c * |u - v| := by
  wlog huv : u ≤ v generalizing u v
  · rw [dist_comm, abs_sub_comm]; exact this hv hu (le_of_not_ge huv)
  have hsub : Icc u v ⊆ s := hs.out hu hv
  have key : Icc u v ⊆ {t | dist (γ u) (γ t) ≤ c * (t - u)} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset ?_ (by simp) ?_
    · have hcont : ContinuousOn (fun t ↦ dist (γ u) (γ t) - c * (t - u)) (Icc u v) :=
        (continuous_dist.comp_continuousOn
          (continuousOn_const.prodMk (h.continuousOn.mono hsub))).sub (by fun_prop)
      have := hcont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (0 : ℝ)))
      convert this using 1
      ext t
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Iic, sub_nonpos]
      tauto
    · intro t ht hsubt
      obtain ⟨ε, hε, H⟩ := isGeodesicOnWithSpeed_iff_dist.1 h t (hsub ⟨ht.1, ht.2.le⟩)
      have ht' : dist (γ u) (γ t) ≤ c * (t - u) := hsubt ⟨ht.1, le_rfl⟩
      filter_upwards [Ioo_mem_nhdsGT (show t < min v (t + ε) from lt_min ht.2 (by linarith))]
        with w hw
      have hwv : w < v := hw.2.trans_le (min_le_left _ _)
      have hwε : w < t + ε := hw.2.trans_le (min_le_right _ _)
      have := H t (hsub ⟨ht.1, ht.2.le⟩) w (hsub ⟨ht.1.trans hw.1.le, hwv.le⟩) (by simpa using hε)
        (by rw [abs_of_pos (by linarith [hw.1])]; linarith)
      rw [abs_of_neg (by linarith [hw.1])] at this
      have tri := dist_triangle (γ u) (γ t) (γ w)
      change dist (γ u) (γ w) ≤ c * (w - u)
      linarith
  have := key ⟨huv, le_rfl⟩
  rw [abs_of_nonpos (by linarith)]
  have h' : dist (γ u) (γ v) ≤ c * (v - u) := this
  linarith

theorem IsGeodesicOnWithSpeed.comp_neg (h : IsGeodesicOnWithSpeed γ s c) :
    IsGeodesicOnWithSpeed (fun t ↦ γ (-t)) (Neg.neg ⁻¹' s) c := by
  rw [isGeodesicOnWithSpeed_iff_dist] at h ⊢
  intro t ht
  obtain ⟨ε, hε, H⟩ := h (-t) ht
  refine ⟨ε, hε, fun u hu v hv hu' hv' ↦ ?_⟩
  have e : ∀ x y : ℝ, |-x - -y| = |x - y| := fun x y ↦ by
    rw [show -x - -y = -(x - y) by ring, abs_neg]
  have := H (-u) hu (-v) hv (by rwa [e]) (by rwa [e])
  rwa [e] at this

end Pseudo

variable [MetricSpace X] [CompleteSpace X] [WeaklyLocallyCompactSpace X] {γ : ℝ → X} {c : ℝ≥0}

section Extension

variable (hX : IsLengthSpace X)
  (hmin : ∀ z : X, ∃ r > 0, ∀ (γ : ℝ → X) (s : Set ℝ) (c : ℝ≥0), s.OrdConnected →
    IsGeodesicOnWithSpeed γ s c → (∀ t ∈ s, γ t ∈ ball z r) →
      ∀ t₁ ∈ s, ∀ t₂ ∈ s, dist (γ t₁) (γ t₂) = c * |t₁ - t₂|)
  (hcont : ∀ z : X, ∃ r > 0, ∀ (x : X) (h : ℝ), 0 < h → h < dist x z → dist x z < r →
    ∃ y, dist z y = h ∧ dist x y = dist x z + h)

include hX hmin hcont

/-- A local geodesic defined up to the finite time `b` extends beyond `b`. -/
private theorem IsGeodesicOnWithSpeed.exists_extension_step {A : Set ℝ} {b ε : ℝ} (hε : 0 < ε)
    (hA : Ioi (b - ε) ⊆ A) (h : IsGeodesicOnWithSpeed γ (A ∩ Iio b) c) :
    ∃ b' > b, ∃ γ' : ℝ → X, EqOn γ' γ (A ∩ Iio b) ∧ IsGeodesicOnWithSpeed γ' (A ∩ Iio b') c := by
  have hI : Ioo (b - ε) b ⊆ A ∩ Iio b := fun t ht ↦ ⟨hA ht.1, ht.2⟩
  have hgI : IsGeodesicOnWithSpeed γ (Ioo (b - ε) b) c := h.mono hI
  have hlip : LipschitzOnWith c γ (Ioo (b - ε) b) :=
    LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
      rw [Real.dist_eq]
      exact hgI.dist_le ordConnected_Ioo hu hv
  have hleft : Ioo (b - ε) b ∈ 𝓝[<] b := Ioo_mem_nhdsLT (sub_lt_self b hε)
  obtain ⟨z, hz⟩ : ∃ z, Tendsto γ (𝓝[<] b) (𝓝 z) :=
    CompleteSpace.complete ((cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le
      hlip.uniformContinuousOn (le_principal_iff.2 hleft))
  -- Choose a final interval where both local hypotheses at the limit point apply.
  obtain ⟨r₁, hr₁, G⟩ := hmin z
  obtain ⟨r₂, hr₂, X₂⟩ := hcont z
  obtain ⟨s₀, hs₀b, hnear⟩ := (nhdsLT_basis_Ico b).mem_iff.1
    (inter_mem hleft (hz (ball_mem_nhds z (lt_min hr₁ hr₂))))
  have hdist := G γ (Ico s₀ b) c ordConnected_Ico (hgI.mono fun _ ht ↦ (hnear ht).1)
    fun _ ht ↦ (mem_ball.1 (hnear ht).2).trans_le (min_le_left _ _)
  have hdistz (u : ℝ) (hu : u ∈ Ico s₀ b) : dist (γ u) z = c * (b - u) := by
    have hlim : Tendsto (fun v : ℝ ↦ (c : ℝ) * (v - u)) (𝓝[<] b) (𝓝 (c * (b - u))) :=
      (Continuous.tendsto (by fun_prop) b).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds.dist hz) hlim ?_
    filter_upwards [Ico_mem_nhdsLT hu.2] with v hv
    rw [hdist u hu v ⟨hu.1.trans hv.1, hv.2⟩, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hv.1)]
  -- Glue the original curve to a shortest path on an interval overlapping it.
  suffices ∃ B > b, ∃ f : ℝ → X, EqOn f γ (Iio b) ∧
      ∀ u ∈ Ico s₀ B, ∀ v ∈ Ico s₀ B, dist (f u) (f v) = c * |u - v| by
    obtain ⟨B, hB, f, heq, hf⟩ := this
    refine ⟨B, hB, f, fun _ ht ↦ heq ht.2, isGeodesicOnWithSpeed_iff_dist.2 ?_⟩
    intro t ht
    rcases lt_or_ge t b with htb | htb
    · obtain ⟨κ, hκ, H⟩ := isGeodesicOnWithSpeed_iff_dist.1 h t ⟨ht.1, htb⟩
      refine ⟨min κ (b - t), lt_min hκ (sub_pos.2 htb), fun u hu v hv hu' hv' ↦ ?_⟩
      have hub : u < b := by linarith [(abs_lt.1 (hu'.trans_le (min_le_right _ _))).2]
      have hvb : v < b := by linarith [(abs_lt.1 (hv'.trans_le (min_le_right _ _))).2]
      rw [heq hub, heq hvb]
      exact H u ⟨hu.1, hub⟩ v ⟨hv.1, hvb⟩ (hu'.trans_le (min_le_left _ _))
        (hv'.trans_le (min_le_left _ _))
    · refine ⟨b - s₀, sub_pos.2 hs₀b, fun u hu v hv hu' hv' ↦ ?_⟩
      exact hf u ⟨by linarith [(abs_lt.1 hu').1], hu.2⟩ v ⟨by linarith [(abs_lt.1 hv').1], hv.2⟩
  rcases eq_or_ne c 0 with rfl | hc0
  · refine ⟨b + 1, lt_add_one b, fun t ↦ if t < b then γ t else z, fun _ ht ↦ ite_eq_left ht, ?_⟩
    have hval (t : ℝ) (ht : s₀ ≤ t) : (if t < b then γ t else z) = z := by
      split_ifs with htb
      · simpa using hdistz t ⟨ht, htb⟩
      · rfl
    intro u hu v hv
    simp [hval u hu.1, hval v hv.1]
  · have hc : (0 : ℝ) < c := lt_of_le_of_ne c.2 (by exact_mod_cast hc0.symm)
    obtain ⟨R, hR, hRc⟩ := exists_isCompact_closedBall z
    have hs₀mem : s₀ ∈ Ico s₀ b := ⟨le_rfl, hs₀b⟩
    have hD : 0 < dist (γ s₀) z := by rw [hdistz s₀ hs₀mem]; exact mul_pos hc (sub_pos.2 hs₀b)
    obtain ⟨y, hzy, hxy⟩ := X₂ (γ s₀) (min (dist (γ s₀) z / 2) (R / 2))
      (lt_min (by positivity) (by positivity)) ((min_le_left _ _).trans_lt (by linarith))
      ((mem_ball.1 (hnear hs₀mem).2).trans_le (min_le_right _ _))
    have hy0 : 0 < dist z y := by rw [hzy]; exact lt_min (by positivity) (by positivity)
    obtain ⟨σ, hσ⟩ := hX.exists_isGeodesicSegment (x := z) (y := y) (R := R)
      (by rw [hzy]; exact (min_le_right _ _).trans_lt (by linarith)) hRc
    rw [← hzy] at hxy
    refine ⟨b + dist z y / c, lt_add_of_pos_right b (div_pos hy0 hc),
      fun t ↦ if t < b then γ t else σ (c * (t - b)), fun _ ht ↦ ite_eq_left ht, ?_⟩
    have hmem (t : ℝ) (h₁ : b ≤ t) (h₂ : t < b + dist z y / c) :
        c * (t - b) ∈ Icc 0 (dist z y) :=
      ⟨mul_nonneg hc.le (sub_nonneg.2 h₁), ((lt_div_iff₀' hc).1 (sub_lt_iff_lt_add'.2 h₂)).le⟩
    intro u hu v hv
    wlog huv : u ≤ v generalizing u v
    · rw [dist_comm, abs_sub_comm]; exact this v hv u hu (le_of_not_ge huv)
    by_cases hvb : v < b
    · simp only [ite_eq_left (huv.trans_lt hvb), ite_eq_left hvb]
      exact hdist u ⟨hu.1, huv.trans_lt hvb⟩ v ⟨hv.1, hvb⟩
    simp only [ite_eq_right hvb]
    have hvm := hmem v (not_lt.1 hvb) hv.2
    by_cases hub : u < b
    · rw [ite_eq_left hub, abs_of_nonpos (sub_nonpos.2 huv), neg_sub]
      have d₁ := hdist s₀ hs₀mem u ⟨hu.1, hub⟩
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hu.1)] at d₁
      apply le_antisymm
      · linarith only [dist_triangle (γ u) z (σ (c * (v - b))), hdistz u ⟨hu.1, hub⟩,
          hσ.dist_left hvm.1 hvm.2]
      · linarith only [dist_triangle4 (γ s₀) (γ u) (σ (c * (v - b))) y, d₁, hxy,
          hdistz s₀ hs₀mem, hσ.dist_right hvm.1 hvm.2]
    · rw [ite_eq_right hub, hσ.2.2 _ (hmem u (not_lt.1 hub) hu.2) _ hvm, ← mul_sub,
        sub_sub_sub_cancel_right, abs_mul, abs_of_pos hc]

/-- A local geodesic defined up to the finite time `b` extends to all later times. -/
private theorem IsGeodesicOnWithSpeed.exists_extension {A : Set ℝ} {b ε : ℝ} (hε : 0 < ε)
    (hA : Ioi (b - ε) ⊆ A) (h : IsGeodesicOnWithSpeed γ (A ∩ Iio b) c) :
    ∃ γ' : ℝ → X, EqOn γ' γ (A ∩ Iio b) ∧ IsGeodesicOnWithSpeed γ' A c := by
  classical
  let I : EReal → Set ℝ := fun T ↦ {t | (t : EReal) < T}
  have hIb : ∀ x : ℝ, I x = Iio x := fun x ↦ by ext t; simp [I]
  let P := {p : EReal × (ℝ → X) // (b : EReal) ≤ p.1 ∧ EqOn p.2 γ (A ∩ Iio b) ∧
    IsGeodesicOnWithSpeed p.2 (A ∩ I p.1) c}
  let : Preorder P :=
    { le := fun p q ↦ p.1.1 ≤ q.1.1 ∧ EqOn q.1.2 p.1.2 (A ∩ I p.1.1)
      le_refl := fun p ↦ ⟨le_rfl, fun _ _ ↦ rfl⟩
      le_trans := fun p q r hpq hqr ↦ ⟨hpq.1.trans hqr.1, fun t ht ↦
        (hqr.2 ⟨ht.1, lt_of_lt_of_le ht.2 hpq.1⟩).trans (hpq.2 ht)⟩ }
  have hbase : IsGeodesicOnWithSpeed γ (A ∩ I b) c := by rw [hIb]; exact h
  have : Nonempty P := ⟨⟨(b, γ), le_rfl, fun _ _ ↦ rfl, hbase⟩⟩
  obtain ⟨M, hM⟩ := zorn_le_nonempty (α := P) (by
    intro C hC hCne
    let T : EReal := sSup ((fun p : P ↦ p.1.1) '' C)
    let f : ℝ → X := fun t ↦ if ht : ∃ p ∈ C, (t : EReal) < p.1.1 then ht.choose.1.2 t else γ t
    -- `f` agrees with every member of the chain on its interval
    have hf : ∀ p ∈ C, EqOn f p.1.2 (A ∩ I p.1.1) := by
      intro p hp t ht
      have hex : ∃ p ∈ C, (t : EReal) < p.1.1 := ⟨p, hp, ht.2⟩
      have hq := hex.choose_spec
      change (if ht : ∃ p ∈ C, (t : EReal) < p.1.1 then ht.choose.1.2 t else γ t) = p.1.2 t
      rw [dite_eq_left hex]
      rcases hC.total hp hq.1 with hle | hle
      · exact hle.2 ht
      · exact (hle.2 ⟨ht.1, hq.2⟩).symm
    have hle : ∀ p ∈ C, p.1.1 ≤ T := fun p hp ↦ le_sSup (mem_image_of_mem _ hp)
    obtain ⟨p₀, hp₀⟩ := hCne
    refine ⟨⟨(T, f), p₀.2.1.trans (hle p₀ hp₀), ?_, ?_⟩, fun p hp ↦ ⟨hle p hp, hf p hp⟩⟩
    · intro t ht
      have htp : t ∈ A ∩ I p₀.1.1 := ⟨ht.1, lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 ht.2) p₀.2.1⟩
      exact (hf p₀ hp₀ htp).trans (p₀.2.2.1 ht)
    · intro t ht
      obtain ⟨_, ⟨p, hp, rfl⟩, htp⟩ := lt_sSup_iff.1 (show (t : EReal) < T from ht.2)
      obtain ⟨κ, hκ, H⟩ := p.2.2.2 t ⟨ht.1, htp⟩
      obtain ⟨t', ht', ht'p⟩ := EReal.lt_iff_exists_real_btwn.1 htp
      have htt' : t < t' := EReal.coe_lt_coe_iff.1 ht'
      refine ⟨min κ (t' - t), lt_min hκ (by linarith), fun u hu v hv hu' hv' ↦ ?_⟩
      have hmem : ∀ u ∈ A, |u - t| < min κ (t' - t) → u ∈ A ∩ I p.1.1 := fun u hu hu' ↦
        ⟨hu, lt_trans (EReal.coe_lt_coe_iff.2
          (by linarith [(abs_lt.1 (hu'.trans_le (min_le_right _ _))).2])) ht'p⟩
      change edist (f u) (f v) = _
      rw [hf p hp (hmem u hu.1 hu'), hf p hp (hmem v hv.1 hv')]
      exact H u (hmem u hu.1 hu') v (hmem v hv.1 hv') (hu'.trans_le (min_le_left _ _))
        (hv'.trans_le (min_le_left _ _)))
  -- a maximal extension is defined on all of `A`
  have hMtop : M.1.1 = ⊤ := by
    by_contra htop
    have hbot : M.1.1 ≠ ⊥ := fun hbot ↦ by
      have := M.2.1
      rw [hbot] at this
      exact absurd (le_bot_iff.1 this) (EReal.coe_ne_bot b)
    obtain ⟨b₁, hb₁⟩ : ∃ b₁ : ℝ, M.1.1 = b₁ := ⟨M.1.1.toReal, (EReal.coe_toReal htop hbot).symm⟩
    have hbb₁ : b ≤ b₁ := by have := M.2.1; rw [hb₁] at this; exact EReal.coe_le_coe_iff.1 this
    have hgeo : IsGeodesicOnWithSpeed M.1.2 (A ∩ Iio b₁) c := by
      have := M.2.2.2; rwa [hb₁, hIb] at this
    obtain ⟨b₂, hb₂, γ₂, heq, hgeo₂⟩ := hgeo.exists_extension_step hX hmin hcont hε
      (fun t (ht : b₁ - ε < t) ↦ hA (show b - ε < t by linarith))
    let N : P := ⟨(b₂, γ₂), EReal.coe_le_coe_iff.2 (hbb₁.trans hb₂.le), fun t ht ↦
      (heq ⟨ht.1, lt_of_lt_of_le ht.2 hbb₁⟩).trans (M.2.2.1 ht), by rw [hIb]; exact hgeo₂⟩
    have hMN : M ≤ N := ⟨by rw [hb₁]; exact EReal.coe_le_coe_iff.2 hb₂.le, by
      rw [hb₁, hIb]; exact heq⟩
    have := (hM hMN).1
    rw [hb₁] at this
    exact absurd (EReal.coe_le_coe_iff.1 this) (not_le.2 hb₂)
  refine ⟨M.1.2, M.2.2.1, ?_⟩
  have := M.2.2.2
  rw [hMtop] at this
  refine this.mono fun t ht ↦ ⟨ht, EReal.coe_lt_top t⟩

end Extension

/-- **Extension of local geodesics in a complete length space.** Let $X$ be a complete, locally
compact metric space which is a length space. A curve $\gamma : \mathbb{R} \to X$ is a local
geodesic of speed $c \ge 0$ on a set of times $s \subseteq \mathbb{R}$ if every $t \in s$ has some
$\varepsilon > 0$ with $d(\gamma(t_1), \gamma(t_2)) = c\,|t_1 - t_2|$ for all $t_1, t_2 \in s$
with $|t_1 - t| < \varepsilon$ and $|t_2 - t| < \varepsilon$. Suppose that every point $z \in X$ has
radii $r_1, r_2 > 0$ such that

* for every $c \ge 0$, every local geodesic $\gamma$ of speed $c$ on an interval $s$, with values in
  the open ball of radius $r_1$ around $z$, satisfies
  $d(\gamma(t_1), \gamma(t_2)) = c\,|t_1 - t_2|$ for all $t_1, t_2 \in s$;
* for all $x \in X$ and $h \in \mathbb{R}$ with $0 < h < d(x, z) < r_2$ there is $y \in X$ with
  $d(z, y) = h$ and $d(x, y) = d(x, z) + h$.

Let $a < b$ be real numbers and let $\gamma$ be a local geodesic of speed $c$ on $(a, b)$. Then
there is a local geodesic $\gamma' : \mathbb{R} \to X$ of speed $c$ on $\mathbb{R}$ with
$\gamma'(t) = \gamma(t)$ for all $t \in (a, b)$. -/
theorem IsGeodesicOnWithSpeed.exists_extension_univ {a b : ℝ}
    (h : IsGeodesicOnWithSpeed γ (Ioo a b) c) (hab : a < b) (hX : IsLengthSpace X)
    (hmin : ∀ z : X, ∃ r > 0, ∀ (γ : ℝ → X) (s : Set ℝ) (c : ℝ≥0), s.OrdConnected →
      IsGeodesicOnWithSpeed γ s c → (∀ t ∈ s, γ t ∈ ball z r) →
        ∀ t₁ ∈ s, ∀ t₂ ∈ s, dist (γ t₁) (γ t₂) = c * |t₁ - t₂|)
    (hcont : ∀ z : X, ∃ r > 0, ∀ (x : X) (h : ℝ), 0 < h → h < dist x z → dist x z < r →
      ∃ y, dist z y = h ∧ dist x y = dist x z + h) :
    ∃ γ' : ℝ → X, EqOn γ' γ (Ioo a b) ∧ IsGeodesicOnWithSpeed γ' univ c := by
  obtain ⟨γ₁, h₁, g₁⟩ := h.exists_extension (A := Ioi a) hX hmin hcont (sub_pos.2 hab)
    (by rw [sub_sub_cancel])
  have g₁' : IsGeodesicOnWithSpeed (fun t ↦ γ₁ (-t)) (univ ∩ Iio (-a)) c :=
    g₁.comp_neg.mono fun t ht ↦ show a < -t by linarith [show t < -a from ht.2]
  obtain ⟨γ₂, h₂, g₂⟩ := g₁'.exists_extension hX hmin hcont one_pos (subset_univ _)
  refine ⟨fun t ↦ γ₂ (-t), fun t ht ↦ ?_, g₂.comp_neg⟩
  refine (h₂ ⟨mem_univ _, show -t < -a by linarith [ht.1]⟩).trans ?_
  change γ₁ (- -t) = γ t
  rw [neg_neg]
  exact h₁ ht

end Metric
