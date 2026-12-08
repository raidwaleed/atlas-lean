/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Founder's family-or-professional management model and monitoring choice

Proves the payoff, welfare, participation, concavity, and optimal monitoring results of
M. Burkart, F. Panunzi, and A. Shleifer, "Family Firms", *Journal of Finance* 58(5):2167–2201
(2003), Sections I and II.A–B.
-/

@[expose] public section

namespace MathlibExt.Economics.FamilyFirmsWanted

/-- The family's retained dividends and diverted benefits at date 3. -/
def familyPayoff (α vF φ : ℝ) : ℝ :=
  α * (1 - φ) * vF + φ * vF

/-- Family welfare, including the fair-value share sale and the amenity `B`. -/
def familyWelfare (α vF B φ : ℝ) : ℝ :=
  familyPayoff α vF φ + (1 - α) * (1 - φ) * vF + B

/-- The professional manager's wage and private benefits, net of monitoring. -/
def managerPayoff (vM w φ m : ℝ) : ℝ :=
  w * vM + (φ - m) * vM

/-- Date-1 acceptance at the legal diversion cap, for outside utility `c`. -/
def managerParticipates (vM c w φbar m : ℝ) : Prop :=
  c ≤ managerPayoff vM w φbar m

/-- The founder's welfare under professional management at diversion cap `φbar`: shareholders'
revenue `(1 - w - φbar + m) * vM` (retained dividends plus fair sale proceeds) less the
monitoring cost `k * m ^ 2 / 2`. -/
noncomputable def professionalWelfare (vM k w φbar m : ℝ) : ℝ :=
  (1 - w - φbar + m) * vM - k * m ^ 2 / 2

/-- The founder's date-2 objective: his share `α` of the dividends `(1 - w - φbar + m) * vM`,
less the monitoring cost `k * m ^ 2 / 2` (defined for every real `m`; the model uses
`m ∈ [0, φbar]`). -/
noncomputable def monitoringPayoff (α vM k w φbar m : ℝ) : ℝ :=
  α * (1 - w - φbar + m) * vM - k * m ^ 2 / 2

/-- The date-2 objective with monitoring's effect capped at `φbar`:
`α * (1 - w - φbar + min m φbar) * vM - k * m ^ 2 / 2` (the cost is not capped). -/
noncomputable def cappedMonitoringPayoff (α vM k w φbar m : ℝ) : ℝ :=
  α * (1 - w - φbar + min m φbar) * vM - k * m ^ 2 / 2

/-- **The founder's family-or-professional management model and monitoring choice.**
At date 0 the founder chooses the management regime, retains `α ∈ [0, 1]`, and sells
`1 - α` to dispersed risk-neutral shareholders at fair value. Family management has
revenue `vF`, amenity `B`, and outside option zero. Professional management has revenue
`vM`; its manager holds no shares, receives wage `w * vM`, and has outside utility `c`
net of any management amenity. Net professional revenue exceeds family revenue.

The controller diverts `φ * v`, leaving `(1 - φ) * v` for shareholders, with
`φ ∈ [0, φbar]` and `φbar ∈ [0, 1]`. A lower cap protects a larger revenue fraction.
Under professional management the founder chooses monitoring at date 2, at cost
`k * m ^ 2 / 2` with `k > 0`, reducing the manager's private benefits by `m * vM`; the founder
receives none of those private benefits. The manager accepts at date 1 exactly when
his date-3 payoff at the cap reaches `c`.

Family welfare includes retained dividends, diversion, sale proceeds, and `B`.
Professional welfare includes retained dividends and sale proceeds, less monitoring
cost, subject to participation. The date-2 objective counts only the retained block.
Monitoring beyond `φbar` cannot increase protected revenue. The uncapped quadratic
is concave; when `vM ≥ 0`, its maximizer is `α * vM / k ≥ 0`, and the feasible choice
is `min φbar (α * vM / k)`. Feasibility is stated separately from `IsMaxOn`.
The restriction `vM / k + c / vM < 1` is retained verbatim; division has Lean's usual
totalized meaning, and no additional assumption that `vM` is positive is imposed.

Source: M. Burkart, F. Panunzi and A. Shleifer, "Family Firms", Journal of Finance
58(5):2167–2201 (2003), doi:10.1111/1540-6261.00601. Locators refer to the authors'
accepted manuscript, LSE Research Online eprint 69549, http://eprints.lse.ac.uk/69549/:
Section I, pp. 6–10 (timing, Assumption 1, diversion and monitoring), and Section
II.A–B, pp. 12–16 (welfare, participation, monitoring choice and Assumption 2). -/
theorem founderManagement_payoffs_and_monitoring
    (α vF vM B c k w φbar : ℝ)
    (hα : α ∈ Set.Icc 0 1) (hφbar : φbar ∈ Set.Icc 0 1)
    (hk : 0 < k) (hproductive : vF < vM - c)
    (hparameters : vM / k + c / vM < 1) :
    (∀ v φ : ℝ, φ * v + (1 - φ) * v = v) ∧
    (∀ φ₁ φ₂ : ℝ, φ₁ ∈ Set.Icc 0 1 → φ₂ ∈ Set.Icc 0 1 → φ₁ ≤ φ₂ →
      1 - φ₂ ≤ 1 - φ₁) ∧
    (∀ φ ∈ Set.Icc 0 φbar,
      familyPayoff α vF φ = α * vF + (1 - α) * φ * vF ∧
      familyWelfare α vF B φ =
        α * (1 - φ) * vF + φ * vF + (1 - α) * (1 - φ) * vF + B ∧
      familyWelfare α vF B φ = vF + B) ∧
    (∀ φ ∈ Set.Icc 0 φbar, ∀ m ∈ Set.Icc 0 1,
      managerPayoff vM w φ m = w * vM + φ * vM - m * vM) ∧
    (∀ m ∈ Set.Icc 0 φbar,
      (managerParticipates vM c w φbar m ↔ c ≤ (w + φbar - m) * vM) ∧
      (managerParticipates vM c w φbar m →
        professionalWelfare vM k w φbar m =
          α * (1 - w - φbar + m) * vM +
            (1 - α) * (1 - w - φbar + m) * vM - k * m ^ 2 / 2) ∧
      cappedMonitoringPayoff α vM k w φbar m = monitoringPayoff α vM k w φbar m) ∧
    (∀ m ∈ Set.Icc φbar 1,
      cappedMonitoringPayoff α vM k w φbar m = α * (1 - w) * vM - k * m ^ 2 / 2) ∧
    ConcaveOn ℝ Set.univ (monitoringPayoff α vM k w φbar) ∧
    (0 ≤ vM →
      0 ≤ α * vM / k ∧
      IsMaxOn (monitoringPayoff α vM k w φbar) Set.univ (α * vM / k) ∧
      min φbar (α * vM / k) ∈ Set.Icc 0 φbar ∧
      min φbar (α * vM / k) ∈ Set.Icc 0 1 ∧
      IsMaxOn (monitoringPayoff α vM k w φbar) (Set.Icc 0 φbar)
        (min φbar (α * vM / k)) ∧
      IsMaxOn (cappedMonitoringPayoff α vM k w φbar) (Set.Icc 0 1)
        (min φbar (α * vM / k))) := by
  have _ := hproductive
  have _ := hparameters
  have hk_ne : k ≠ 0 := ne_of_gt hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v φ; ring
  · intro φ₁ φ₂ _ _ hle; linarith
  · intro φ _
    refine ⟨?_, ?_, ?_⟩
    · unfold familyPayoff; ring
    · unfold familyWelfare familyPayoff; ring
    · unfold familyWelfare familyPayoff; ring
  · intro φ _ m _
    unfold managerPayoff; ring
  · intro m hm
    refine ⟨?_, ?_, ?_⟩
    · unfold managerParticipates managerPayoff
      have h : w * vM + (φbar - m) * vM = (w + φbar - m) * vM := by ring
      rw [h]
    · intro _
      unfold professionalWelfare; ring
    · unfold cappedMonitoringPayoff monitoringPayoff
      rw [min_eq_left hm.2]
  · intro m hm
    unfold cappedMonitoringPayoff
    rw [min_eq_right hm.1]
    ring
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul, monitoringPayoff]
    have hdiff :
        (α * (1 - w - φbar + (a * x + b * y)) * vM - k * (a * x + b * y) ^ 2 / 2) -
        (a * (α * (1 - w - φbar + x) * vM - k * x ^ 2 / 2) +
          b * (α * (1 - w - φbar + y) * vM - k * y ^ 2 / 2)) =
        k / 2 * a * b * (x - y) ^ 2 := by
      have ha1 : a = 1 - b := by linarith
      rw [ha1]
      ring
    have hnonneg : 0 ≤ k / 2 * a * b * (x - y) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) ha) hb) (sq_nonneg (x - y))
    linarith
  · intro hvM
    have hmstar_nonneg : 0 ≤ α * vM / k := div_nonneg (mul_nonneg hα.1 hvM) (le_of_lt hk)
    have hmax_univ : IsMaxOn (monitoringPayoff α vM k w φbar) Set.univ (α * vM / k) := by
      intro m _
      simp only [Set.mem_ofPred_eq, monitoringPayoff]
      have hsq :
          (α * (1 - w - φbar + α * vM / k) * vM - k * (α * vM / k) ^ 2 / 2) -
          (α * (1 - w - φbar + m) * vM - k * m ^ 2 / 2) =
          k / 2 * (m - α * vM / k) ^ 2 := by
        field_simp [hk_ne]
        ring
      have hnonneg : 0 ≤ k / 2 * (m - α * vM / k) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      linarith
    have hmem_Icc_φbar : min φbar (α * vM / k) ∈ Set.Icc 0 φbar :=
      ⟨le_min hφbar.1 hmstar_nonneg, min_le_left _ _⟩
    have hmem_Icc_one : min φbar (α * vM / k) ∈ Set.Icc 0 1 :=
      ⟨hmem_Icc_φbar.1, le_trans hmem_Icc_φbar.2 hφbar.2⟩
    have hmax_Icc_φbar :
        IsMaxOn (monitoringPayoff α vM k w φbar) (Set.Icc 0 φbar) (min φbar (α * vM / k)) := by
      intro m hm
      rcases le_total (α * vM / k) φbar with hle | hge
      · rw [min_eq_right hle]
        exact hmax_univ (Set.mem_univ m)
      · rw [min_eq_left hge]
        simp only [Set.mem_ofPred_eq, monitoringPayoff]
        have hfactor :
            (α * (1 - w - φbar + φbar) * vM - k * φbar ^ 2 / 2) -
            (α * (1 - w - φbar + m) * vM - k * m ^ 2 / 2) =
            (φbar - m) * (α * vM - k * (φbar + m) / 2) := by ring
        have hkφ : k * φbar ≤ α * vM := by
          have := (le_div_iff₀ hk).mp hge
          linarith
        have hterm2 : 0 ≤ α * vM - k * (φbar + m) / 2 := by
          have h1 : k * (φbar + m) / 2 ≤ k * φbar := by nlinarith [hm.2]
          linarith
        have hnonneg : 0 ≤ (φbar - m) * (α * vM - k * (φbar + m) / 2) :=
          mul_nonneg (sub_nonneg.mpr hm.2) hterm2
        linarith
    have hmax_capped :
        IsMaxOn (cappedMonitoringPayoff α vM k w φbar) (Set.Icc 0 1)
          (min φbar (α * vM / k)) := by
      intro m hm
      simp only [Set.mem_ofPred_eq]
      have hcap_opt :
          cappedMonitoringPayoff α vM k w φbar (min φbar (α * vM / k)) =
            monitoringPayoff α vM k w φbar (min φbar (α * vM / k)) := by
        unfold cappedMonitoringPayoff monitoringPayoff
        rw [min_eq_left hmem_Icc_φbar.2]
      rw [hcap_opt]
      rcases le_total m φbar with hle | hge
      · have hcap_m :
            cappedMonitoringPayoff α vM k w φbar m = monitoringPayoff α vM k w φbar m := by
          unfold cappedMonitoringPayoff monitoringPayoff
          rw [min_eq_left hle]
        rw [hcap_m]
        exact hmax_Icc_φbar ⟨hm.1, hle⟩
      · have hcap_m :
            cappedMonitoringPayoff α vM k w φbar m ≤ monitoringPayoff α vM k w φbar φbar := by
          unfold cappedMonitoringPayoff monitoringPayoff
          rw [min_eq_right hge]
          have hsq_le : φbar ^ 2 ≤ m ^ 2 := by nlinarith [hφbar.1, hge]
          nlinarith
        exact le_trans hcap_m (hmax_Icc_φbar ⟨hφbar.1, le_refl φbar⟩)
    exact ⟨hmstar_nonneg, hmax_univ, hmem_Icc_φbar, hmem_Icc_one, hmax_Icc_φbar, hmax_capped⟩

end MathlibExt.Economics.FamilyFirmsWanted
