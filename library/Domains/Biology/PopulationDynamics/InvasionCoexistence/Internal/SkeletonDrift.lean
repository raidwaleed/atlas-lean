/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Faces
public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Invariant
import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.SkeletonDrift.Escape
import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.SkeletonDrift.Tuning

/-!
# A geometric drift from repelling boundary laws
-/

@[expose] public section

namespace PopulationDynamics.Invasion.EcologicalCoefficients.Internal

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

variable {n m : ℕ} {d : EcologicalCoefficients n m} {K : ℝ≥0 → Kernel (State n m) (State n m)}
  {U : (Fin n → ℝ) → ℝ}

/- For some long time `T` and small exponent `θ` the drift function contracts in mean, up to a
constant. Otherwise the time averages from suitable starts would have a limit that is invariant,
is carried by the boundary, and has too large a mean rate. -/
private theorem exists_step (hd : Regular d) (hK : Solves d K) (hU : IsLyapunov d U)
    (hF : Feller K) {p : Fin n → ℝ} {β c C : ℝ} (h : Tuned d U p β c C)
    (hb : ∀ μ, IsBoundaryLaw K μ →
      (∫ z, -(∑ i, p i * logGrowth d.f d.g (d.Γ.transpose * d.Γ) i z) ∂μ) ≤ -1) :
    ∃ (T : ℝ≥0) (θ L : ℝ), 0 < T ∧ 0 < θ ∧ θ * C ≤ 1 ∧ θ * β ≤ 1 ∧ θ * c * T < 1 ∧ θ * T ≤ 1 ∧
      0 ≤ L ∧ ∀ z ∈ inner n m, (∫ y, weight U p β θ y ∂K T z) ≤
        (1 - θ * T / 4) * weight U p β θ z + L := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max (max (2 * C) (2 * β)) (max (4 * c) 1))
  have hN₁ : 2 * C ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN₂ : 2 * β ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN₃ : 4 * c ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN₄ : (1 : ℝ) ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  let T (j : ℕ) : ℝ≥0 := N + j
  have hTN (j : ℕ) : (N : ℝ) ≤ T j := by simp [T]
  have hT₀ (j : ℕ) : (0 : ℝ) < T j := by linarith [hTN j]
  have hTl : Tendsto (fun j => (T j : ℝ)) atTop atTop := by
    simpa [T] using tendsto_atTop_add_const_left atTop (N : ℝ) tendsto_natCast_atTop_atTop
  let q (j : ℕ) : ℝ := (T j : ℝ)⁻¹
  have hq (j : ℕ) : 0 < q j := inv_pos.mpr (hT₀ j)
  have hql : Tendsto q atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hTl
  have hqT (j : ℕ) : q j * T j = 1 := inv_mul_cancel₀ (hT₀ j).ne'
  have hq₁ (j : ℕ) : q j ≤ 1 := inv_le_one_of_one_le₀ (hN₄.trans (hTN j))
  let θ (j : ℕ) : ℝ := q j ^ 2
  have hθ (j : ℕ) : 0 < θ j := pow_pos (hq j) 2
  have hθT (j : ℕ) : θ j * T j = q j := by
    simp only [θ]
    rw [pow_two, mul_assoc, hqT, mul_one]
  have hsmall (j : ℕ) {a : ℝ} (ha : 0 ≤ a) (haN : 2 * a ≤ N) : 2 * θ j * a ≤ 1 := by
    have h₁ : q j * (2 * a) ≤ 1 := by
      calc q j * (2 * a) ≤ q j * T j := mul_le_mul_of_nonneg_left (haN.trans (hTN j)) (hq j).le
        _ = 1 := hqT j
    have h₂ := mul_le_mul_of_nonneg_left h₁ (hq j).le
    simp only [θ]
    nlinarith [hq₁ j]
  have hcq (j : ℕ) : c * q j ≤ 1 / 4 := by
    have h₁ : q j * (4 * c) ≤ q j * T j :=
      mul_le_mul_of_nonneg_left (hN₃.trans (hTN j)) (hq j).le
    rw [hqT] at h₁
    linarith
  have hθc (j : ℕ) : θ j * c * T j = c * q j := by rw [mul_right_comm, hθT, mul_comm]
  have hθc₂ (j : ℕ) : 2 * θ j * c * T j = 2 * (c * q j) := by
    rw [mul_assoc, mul_assoc, ← mul_assoc (θ j), hθc]
  have hθC (j : ℕ) := hsmall j h.carre_pos.le hN₁
  have hθβ (j : ℕ) := hsmall j h.beta_pos.le hN₂
  have half {a : ℝ} (ha : 0 ≤ a) (j : ℕ) (h₁ : 2 * θ j * a ≤ 1) : θ j * a ≤ 1 := by
    linarith [mul_nonneg (hθ j).le ha]
  by_contra! hcon
  choose z hz hzL using fun j : ℕ => hcon (T j) (θ j) j (hT₀ j) (hθ j)
    (half h.carre_pos.le j (hθC j)) (half h.beta_pos.le j (hθβ j))
    (by rw [hθc]; linarith [hcq j]) (by rw [hθT]; exact hq₁ j) j.cast_nonneg
  let V (j : ℕ) : ℝ := weight U p β (θ j) (z j)
  have hV (j : ℕ) : 0 < V j := weight_pos (hz j) _
  have hT₁ (j : ℕ) : θ j * c * T j < 1 := by rw [hθc]; linarith [hcq j]
  have hT₂ (j : ℕ) : 2 * θ j * c * T j < 1 := by rw [hθc₂]; linarith [hcq j]
  have hm (j : ℕ) {s : ℝ≥0} (hs : s ≤ T j) := weight_moment hd hK hU h (hθ j)
    (half h.carre_pos.le j (hθC j)) (half h.beta_pos.le j (hθβ j)) (hT₁ j) hs (hz j)
  have hVl : Tendsto V atTop atTop := by
    refine tendsto_atTop_mono (f := fun j : ℕ => (j : ℝ) / 2) (fun j => ?_)
      (tendsto_natCast_atTop_atTop.atTop_div_const two_pos)
    have h₁ : (∫ y, weight U p β (θ j) y ∂K (T j) (z j)) ≤ 2 * V j := by
      refine (hm j le_rfl).2.trans ?_
      rw [hθc, div_le_iff₀ (by linarith [hcq j])]
      nlinarith [hV j, hcq j]
    have h₂ : 0 ≤ (1 - θ j * T j / 4) * V j := by
      rw [hθT]
      exact mul_nonneg (by linarith [hq₁ j]) (hV j).le
    linarith [hzL j]
  let δ (j : ℕ) : ℝ := √(1 / (1 - 2 * θ j * c * T j) -
    2 * ((1 - θ j * T j / 4) * (1 - θ j * c * T j)) + 1)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have h₁ : Tendsto (fun j => √(1 / (1 - 2 * (c * q j)) -
        2 * ((1 - q j / 4) * (1 - c * q j)) + 1)) atTop
          (𝓝 √(1 / (1 - 2 * (c * 0)) - 2 * ((1 - 0 / 4) * (1 - c * 0)) + 1)) := by
      refine (Real.continuous_sqrt.tendsto _).comp (.add_const 1 (.sub ?_ (.const_mul 2
        (.mul (.const_sub 1 (hql.div_const 4)) (.const_sub 1 (hql.const_mul c))))))
      exact tendsto_const_nhds.div (.const_sub 1 (.const_mul 2 (hql.const_mul c))) (by simp)
    have h₂ : √(1 / (1 - 2 * (c * 0)) - 2 * ((1 - 0 / 4) * (1 - c * 0)) + 1) = 0 := by norm_num
    rw [h₂] at h₁
    simpa only [δ, hθc, hθc₂, hθT] using h₁
  have hs (j : ℕ) (s : ℝ≥0) (hs : s ≤ T j) :
      (∫ y, |weight U p β (θ j) y / V j - 1| ∂K s (z j)) ≤ δ j :=
    weight_spread hd hK hU h (hθ j) (hθC j) (hθβ j) (hT₂ j) (hz j)
      (by linarith [hzL j, j.cast_nonneg (α := ℝ)]) hs
  obtain ⟨ν, hνr, hν₁, hν⟩ := exists_limit_measure hd hK z T (hyperfilter ℕ)
  have hνf : IsFiniteMeasure ν := ⟨hν₁.trans_lt ENNReal.one_lt_top⟩
  have hl := Nat.hyperfilter_le_atTop
  have hinv := invariant_limit hd hK hF hT₀ hTl hl hν
  have hin := limit_inner hK hU hθ (fun j => pow_le_one₀ (hq j).le (hq₁ j)) hz hVl hδ
    (fun j s hsT => ⟨(hm j hsT).1, hs j s hsT⟩) hl hν
  obtain ⟨i₁, i₂, i₃⟩ := boundary_rate (β := β) hd hK hU hb hinv hin
  obtain ⟨ε, M, χ, hε, hε₁, hM, hχ, hχc, hmaj, hint⟩ := exists_majorant hd hU h i₁ i₂ i₃
  let F : State n m → ℝ := cutRate d U p β ε M fun _ => 1
  have hFc : Continuous F := continuous_cutRate hd hU p β ε M continuous_const
  have hFb (y : State n m) : |F y| ≤ max c M :=
    abs_cutRate_le h hU hε₁ hM (fun _ => ⟨zero_le_one, le_rfl⟩) y
  have hGc : Continuous fun y => χ y * (F y + 1) := hχ.mul (hFc.add continuous_const)
  have hGs : HasCompactSupport fun y => χ y * (F y + 1) := hχc.mul_right
  obtain ⟨B, hB⟩ := hGc.bounded_above_of_compact_support hGs
  have hev : ∀ᶠ j in atTop, -(1 / 4) ≤
      average K (z j) (T j) (fun y => χ y * (F y + 1)) + 1 / 4 - 1 + max c M * δ j := by
    have h₁ : Tendsto (fun j => θ j * C) atTop (𝓝 0) := by
      simpa [θ] using (hql.pow 2).mul_const C
    filter_upwards [h₁.eventually (Iic_mem_nhds hε)] with j hj
    have h₂ := average_rate_ge hd hK hU h (hθ j) hj hε₁ (half h.beta_pos.le j (hθβ j)) hM (hT₀ j)
      (hT₁ j) (hz j) (by linarith [hzL j, j.cast_nonneg (α := ℝ)]) (hs j)
    have h₃ : average K (z j) (T j) F + 1 ≤
        average K (z j) (T j) (fun y => χ y * (F y + 1)) + 1 / 4 := by
      have e₁ := average_add hd hK hFc.measurable (measurable_const (a := (1 : ℝ))) hFb
        (D := 1) (fun _ => by simp) (z j) (T j)
      have e₂ := average_add hd hK hGc.measurable (measurable_const (a := (1 / 4 : ℝ))) hB
        (D := 1 / 4) (fun _ => by norm_num) (z j) (T j)
      rw [average_const hK _ _ (hT₀ j)] at e₁ e₂
      rw [← e₁, ← e₂]
      refine average_mono hd hK (hFc.measurable.add_const 1) (hGc.measurable.add_const _)
        (C := max c M + 1) (D := B + 1 / 4) (fun y => ?_) (fun y => ?_) hmaj _ _
      · exact (abs_add_le _ _).trans (by simpa using hFb y)
      · refine (abs_add_le _ _).trans (add_le_add (hB y) ?_)
        norm_num
    linarith
  have hlim := ((((hν _ hGc hGs).add_const (1 / 4)).sub_const 1).add
    ((hδ.const_mul (max c M)).mono_left hl))
  have hfin := ge_of_tendsto hlim (hev.filter_mono hl)
  rw [mul_zero, add_zero] at hfin
  linarith

/- One function with a geometric drift, uniformly over all interior starts. -/
theorem exists_drift (hd : Regular d) (hK : Solves d K) (hU : IsLyapunov d U)
    (hF : Feller K) {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (hb : ∀ μ, IsBoundaryLaw K μ →
      (∫ z, -(∑ i, p i * logGrowth d.f d.g (d.Γ.transpose * d.Γ) i z) ∂μ) ≤ -1) :
    ∃ (W : State n m → ℝ) (T : ℝ≥0) (κ L D : ℝ), Drift K W T κ L D := by
  obtain ⟨β, c, C, h⟩ := exists_tuned hd hU hp
  obtain ⟨T, θ, L, hT, hθ, hθC, hθβ, hT₁, hT₂, hL, hstep⟩ := exists_step hd hK hU hF h hb
  have hT₀ : 0 < 1 - θ * c * T := sub_pos.mpr hT₁
  have hm {t : ℝ≥0} (ht : t ≤ T) {z : State n m} (hz : z ∈ inner n m) :=
    weight_moment hd hK hU h hθ hθC hθβ hT₁ ht hz
  refine ⟨weight U p β θ, T, 1 - θ * T / 4, L, 1 / (1 - θ * c * T), measurable_weight hU p β θ,
    ?_, weight_nonneg θ, weight_compact hU h hθ, hT, by linarith,
    by linarith [mul_pos hθ (NNReal.coe_pos.mpr hT)], hL,
    fun z hz => ⟨(hm le_rfl hz).1, hstep z hz⟩, fun t ht z hz => ⟨(hm ht hz).1, ?_⟩⟩
  · exact (Real.continuous_exp.comp_continuousOn ((continuousOn_const (c := θ)).mul
      (continuousOn_potential hU p β))).congr fun z hz => weight_of_mem hz θ
  · refine (hm ht hz).2.trans ?_
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (by linarith) hT₀.le

end PopulationDynamics.Invasion.EcologicalCoefficients.Internal
