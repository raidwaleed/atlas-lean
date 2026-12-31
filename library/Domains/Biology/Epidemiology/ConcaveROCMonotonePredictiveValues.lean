/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.CDF
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import MathlibExt.Probability.Density.DistributionFunction

/-!
# Concave ROC curves and monotone predictive values

Let `D` be an event with `0 < P(D) < 1` and `X` a real random variable whose law has no atoms, and
let `R` be a strictly increasing version of the risk function `x ↦ P(D | X = x)`. A test with the
cut-off `c` is positive when `X > c`. Its sensitivity and specificity are `Se c = P(X > c | D)`
and `Sp c = P(X ≤ c | Dᶜ)`, and its predictive values are `PPV c = P(D | X > c)` and
`NPV c = P(Dᶜ | X ≤ c)`.

## Main result

* `concaveROC_monotonePredictiveValues`: the points `(1 - Sp c, Se c)` lie on the graph of a concave
  function on `[0, 1]` with the values `0` at `0` and `1` at `1`; `1 - Sp c ≤ Se c`; and for the
  cut-offs with `0 < P(X > c) < 1`, `PPV c ≥ P(D)` and `NPV c ≥ P(Dᶜ)`, a larger sensitivity goes
  with a smaller specificity, a smaller `PPV` and a larger `NPV`, and a larger specificity with a
  larger `PPV` and a smaller `NPV`.

## Proof

Put `t c = P(X > c)` and `a c = P(D ∩ {X > c})`. Since `R` is strictly increasing and `X = d` has
probability `0` for every `d`, the following hold:

* `R c * (t c - t d) < a c - a d` and `a c - a d < R d * (t c - t d)` if `t d < t c`;
* `R c * t c < a c` if `0 < t c`;
* `P(D) - a c < R c * (1 - t c)` if `t c < 1`.

For the concavity, the first item gives a supporting line at the point of each `c` with `0 < t c`,
and the function is the infimum of the affine functions above the curve (`exists_concaveOn`). The
continuity of `t` gives points of the curve with `Sp c < 1` and arbitrarily small `Se c`, so the
infimum is `0` at `0`. The other claims follow from the three items.
-/

public section

namespace WantedExt.Biology.Epidemiology.ConcaveROCMonotonePredictiveValuesWanted

open MeasureTheory ProbabilityTheory Set Filter
open scoped ProbabilityTheory Topology

/-- A curve `c ↦ (x c, y c)` with nonnegative nonincreasing coordinates, `y ≤ 1`, from `(1, 1)` to
`(0, 0)`, lies on the graph of a concave function on `[0, 1]` if through each of its points other
than `(0, 0)` there is a line that is nowhere below the curve, and if it has points with `x c > 0`
and arbitrarily small `y c`. -/
private theorem exists_concaveOn {x y : ℝ → ℝ} (hx : Antitone x) (hy : Antitone y)
    (hx0 : ∀ c, 0 ≤ x c) (hy1 : ∀ c, y c ≤ 1) (hxt : Tendsto x atTop (𝓝 0))
    (hyt : Tendsto y atTop (𝓝 0)) (hxb : Tendsto x atBot (𝓝 1)) (hyb : Tendsto y atBot (𝓝 1))
    (hs : ∀ c, (x c = 0 ∧ y c = 0) ∨ ∃ s, ∀ d, y d ≤ y c + s * (x d - x c))
    (hsmall : ∀ ε > 0, ∃ c, 0 < x c ∧ y c ≤ ε) :
    ∃ h : ℝ → ℝ, ConcaveOn ℝ (Icc 0 1) h ∧ h 0 = 0 ∧ h 1 = 1 ∧ ∀ c, h (x c) = y c := by
  let L : Set (ℝ × ℝ) := {l | ∀ d, y d ≤ l.1 * x d + l.2}
  let h : ℝ → ℝ := fun u => sInf ((fun l : ℝ × ℝ => l.1 * u + l.2) '' L)
  have hL1 : ((0, 1) : ℝ × ℝ) ∈ L := fun d => by simpa using hy1 d
  have hne : ∀ u, ((fun l : ℝ × ℝ => l.1 * u + l.2) '' L).Nonempty := fun u => ⟨_, _, hL1, rfl⟩
  have hl0 : ∀ l ∈ L, 0 ≤ l.2 := fun l hl => by
    have := le_of_tendsto_of_tendsto' hyt ((hxt.const_mul l.1).add_const l.2) hl
    simpa using this
  have hl1 : ∀ l ∈ L, 1 ≤ l.1 + l.2 := fun l hl => by
    have := le_of_tendsto_of_tendsto' hyb ((hxb.const_mul l.1).add_const l.2) hl
    simpa using this
  have hlow : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l ∈ L, u ≤ l.1 * u + l.2 := fun u hu l hl => by
    nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (hl0 l hl),
      mul_nonneg hu.1 (sub_nonneg.2 (hl1 l hl))]
  have hbdd : ∀ u ∈ Icc (0 : ℝ) 1, BddBelow ((fun l : ℝ × ℝ => l.1 * u + l.2) '' L) :=
    fun u hu => ⟨u, by rintro _ ⟨l, hl, rfl⟩; exact hlow u hu l hl⟩
  have hle : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l ∈ L, h u ≤ l.1 * u + l.2 := fun u hu l hl =>
    csInf_le (hbdd u hu) ⟨l, hl, rfl⟩
  have hge : ∀ u ∈ Icc (0 : ℝ) 1, u ≤ h u := fun u hu =>
    le_csInf (hne u) (by rintro _ ⟨l, hl, rfl⟩; exact hlow u hu l hl)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hh0 : h 0 = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (hge 0 h0)
    obtain ⟨c, hc, hcε⟩ := hsmall ε hε
    have hl : ((1 / x c, ε) : ℝ × ℝ) ∈ L := fun d => by
      change y d ≤ 1 / x c * x d + ε
      rcases le_total c d with hcd | hcd
      · have := mul_nonneg (one_div_pos.2 hc).le (hx0 d)
        linarith [hy hcd]
      · have h2 : 1 ≤ 1 / x c * x d := by
          rw [one_div_mul_eq_div, le_div_iff₀ hc, one_mul]
          exact hx hcd
        linarith [hy1 d]
    simpa using hle 0 h0 _ hl
  refine ⟨h, ⟨convex_Icc 0 1, ?_⟩, hh0, le_antisymm (by simpa using hle 1 h1 _ hL1) (hge 1 h1),
    fun c => ?_⟩
  · intro u hu v hv α β hα hβ hαβ
    refine le_csInf (hne _) ?_
    rintro _ ⟨l, hl, rfl⟩
    have h2 := mul_le_mul_of_nonneg_left (hle u hu l hl) hα
    have h3 := mul_le_mul_of_nonneg_left (hle v hv l hl) hβ
    simp only [smul_eq_mul]
    have h4 : l.1 * (α * u + β * v) + l.2 = α * (l.1 * u + l.2) + β * (l.1 * v + l.2) := by
      linear_combination -l.2 * hαβ
    linarith
  · have hx1 : x c ∈ Icc (0 : ℝ) 1 := ⟨hx0 c, hx.ge_of_tendsto hxb c⟩
    rcases hs c with ⟨hxc, hyc⟩ | ⟨s, hs⟩
    · rw [hxc, hyc, hh0]
    · refine le_antisymm ?_ (le_csInf (hne _) (by rintro _ ⟨l, hl, rfl⟩; exact hl c))
      have hl : ((s, y c - s * x c) : ℝ × ℝ) ∈ L := fun d => by
        change y d ≤ s * x d + (y c - s * x c)
        linarith [hs d]
      have := hle (x c) hx1 _ hl
      simpa using this

section Setting

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {D : Set Ω}
  {X : Ω → ℝ} {R : ℝ → ℝ}

omit [IsProbabilityMeasure P] in
private theorem integrable_risk (hp₀ : 0 < P.real D) (hR : ∀ B : Set ℝ, MeasurableSet B →
    P.real (D ∩ X ⁻¹' B) = ∫ ω in X ⁻¹' B, R (X ω) ∂P) : Integrable (fun ω => R (X ω)) P := by
  by_contra h
  have h1 := hR univ MeasurableSet.univ
  rw [preimage_univ, inter_univ, setIntegral_univ, integral_undef h] at h1
  exact hp₀.ne' h1

/-- If the risk function is larger than `r` on a set `B` that `X` meets with positive probability,
then the probability of `D ∩ {X ∈ B}` is larger than `r` times that of `{X ∈ B}`. -/
private theorem lt_of_risk_gt (hX : Measurable X) (hp₀ : 0 < P.real D)
    (hR : ∀ B : Set ℝ, MeasurableSet B → P.real (D ∩ X ⁻¹' B) = ∫ ω in X ⁻¹' B, R (X ω) ∂P)
    {B : Set ℝ} (hB : MeasurableSet B) {r : ℝ} (hr : ∀ x ∈ B, r < R x)
    (hm : 0 < P.real (X ⁻¹' B)) : r * P.real (X ⁻¹' B) < P.real (D ∩ X ⁻¹' B) := by
  have hi := (integrable_risk hp₀ hR).integrableOn (s := X ⁻¹' B)
  have hc : IntegrableOn (fun _ => r) (X ⁻¹' B) P := integrableOn_const
  have hpos : 0 < ∫ ω in X ⁻¹' B, (R (X ω) - r) ∂P := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hi.sub hc)).2 ?_
    rotate_left
    · refine (ENNReal.toReal_pos_iff.1 hm).1.trans_le (measure_mono fun ω hω => ⟨?_, hω⟩)
      exact (sub_pos.2 (hr _ hω)).ne'
    · filter_upwards [ae_restrict_mem (hX hB)] with ω hω
      exact (sub_pos.2 (hr _ hω)).le
  rw [integral_sub hi hc, setIntegral_const, smul_eq_mul, ← hR B hB] at hpos
  linarith

/-- If the risk function is smaller than `r` on a set `B` that `X` meets with positive probability,
then the probability of `D ∩ {X ∈ B}` is smaller than `r` times that of `{X ∈ B}`. -/
private theorem lt_of_risk_lt (hX : Measurable X) (hp₀ : 0 < P.real D)
    (hR : ∀ B : Set ℝ, MeasurableSet B → P.real (D ∩ X ⁻¹' B) = ∫ ω in X ⁻¹' B, R (X ω) ∂P)
    {B : Set ℝ} (hB : MeasurableSet B) {r : ℝ} (hr : ∀ x ∈ B, R x < r)
    (hm : 0 < P.real (X ⁻¹' B)) : P.real (D ∩ X ⁻¹' B) < r * P.real (X ⁻¹' B) := by
  have hi := (integrable_risk hp₀ hR).integrableOn (s := X ⁻¹' B)
  have hc : IntegrableOn (fun _ => r) (X ⁻¹' B) P := integrableOn_const
  have hpos : 0 < ∫ ω in X ⁻¹' B, (r - R (X ω)) ∂P := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hc.sub hi)).2 ?_
    rotate_left
    · refine (ENNReal.toReal_pos_iff.1 hm).1.trans_le (measure_mono fun ω hω => ⟨?_, hω⟩)
      exact (sub_pos.2 (hr _ hω)).ne'
    · filter_upwards [ae_restrict_mem (hX hB)] with ω hω
      exact (sub_pos.2 (hr _ hω)).le
  rw [integral_sub hc hi, setIntegral_const, smul_eq_mul, ← hR B hB] at hpos
  linarith

omit [IsProbabilityMeasure P] in
private theorem cond_real {s : Set Ω} (hs : MeasurableSet s) (u : Set Ω) :
    (P[|s]).real u = (P.real s)⁻¹ * P.real (s ∩ u) := by
  rw [measureReal_def, cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv, measureReal_def,
    measureReal_def]

end Setting

/-- **Concave ROC curves and monotone predictive values, as a statement.** Let `D` be the
disease event, of prevalence `p = P(D) ∈ (0, 1)`, and let `X` be a real biomarker with a
continuous distribution (no atoms). Let `R` be a version of the risk function
`R(x) = P(D | X = x)`: it integrates over `X ∈ B` to `P(D ∩ {X ∈ B})` for every measurable
`B`, and it is strictly increasing. A test with cut-off `c` is positive when `X > c`, with
sensitivity `Se c = P(X > c | D)`, specificity `Sp c = P(X ≤ c | Dᶜ)`, `PPV c = P(D | X > c)` and
`NPV c = P(Dᶜ | X ≤ c)`.

First, the ROC curve `c ↦ (1 - Sp c, Se c)`, from `(0, 0)` to `(1, 1)`, is concave: it is the
graph of a concave function `h` on `[0, 1]` with `h 0 = 0` and `h 1 = 1`. Hence `1 - Sp c ≤ Se c`
at every cut-off, and at every cut-off with `0 < P(X > c) < 1` (where both `PPV` and `NPV` are
defined) `PPV c ≥ p` and `NPV c ≥ 1 - p`, each equality holding exactly when the test result
`{X > c}` is independent of `D`; the same holds for `Se c = 1 - Sp c`.

Second, over the cut-offs with `0 < P(X > c) < 1`, sensitivity and specificity move in opposite
directions, `PPV` decreases as `Se` increases and `NPV` decreases as `Sp` increases. Consequently
`PPV` and `Sp` move together, as do `NPV` and `Se`. Here "moves" is read strictly: for two such
cut-offs, `Se` is smaller at one than at the other exactly when `Sp` is larger there, and a
strictly smaller `Se` goes with a strictly larger `PPV`, and a strictly smaller `Sp` with a
strictly larger `NPV`.

Where nobody tests positive or everybody does, `PPV` or `NPV` is a conditional probability given
a null event and is undefined, so the predictive-value claims are restricted to cut-offs with
`0 < P(X > c) < 1`.

The source's continuity assumption on `X` is read as `NoAtoms`, and its risk function as the
version `R` of the conditional probability that the hypothesis `hR` defines. The source assumes
`Se > 0` and `Sp > 0` throughout; the statement does not assume them. For a general test, the
source states that the result is independent of disease if and only if `Se - (1 - Sp) = 0`, and
that `PPV = p` and `NPV = 1 - p` in that case; the converse directions for `PPV` and `NPV`, and
the strict forms of the monotonicity claims, are the page's reading, and the source does not
state them.

Source: H. Wang, B. Wang, X. Zhang and C. Feng, "Relations among sensitivity, specificity and
predictive values of medical tests based on biomarkers", General Psychiatry 34 (2021), e100453,
Assumptions 1–2, Theorems 1–2 and Table 1, https://doi.org/10.1136/gpsych-2020-100453
(PMC7949469). -/
theorem concaveROC_monotonePredictiveValues {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : Set Ω) (hD : MeasurableSet D)
    (hp₀ : 0 < P.real D) (hp₁ : P.real D < 1)
    (X : Ω → ℝ) (hX : Measurable X) (hXc : NoAtoms (P.map X))
    (R : ℝ → ℝ) (hR : ∀ B : Set ℝ, MeasurableSet B →
      P.real (D ∩ X ⁻¹' B) = ∫ ω in X ⁻¹' B, R (X ω) ∂P)
    (hRmono : StrictMono R) :
    let p : ℝ := P.real D
    let T : ℝ → Set Ω := fun c => {ω | c < X ω}
    let Se : ℝ → ℝ := fun c => (P[|D]).real (T c)
    let Sp : ℝ → ℝ := fun c => (P[|Dᶜ]).real (T c)ᶜ
    let PPV : ℝ → ℝ := fun c => (P[|T c]).real D
    let NPV : ℝ → ℝ := fun c => (P[|(T c)ᶜ]).real Dᶜ
    (∃ h : ℝ → ℝ, ConcaveOn ℝ (Icc 0 1) h ∧ h 0 = 0 ∧ h 1 = 1 ∧
      ∀ c : ℝ, h (1 - Sp c) = Se c) ∧
    (∀ c : ℝ, 1 - Sp c ≤ Se c) ∧
    (∀ c : ℝ, 0 < P.real (T c) → P.real (T c) < 1 →
      p ≤ PPV c ∧ 1 - p ≤ NPV c ∧
      (Se c = 1 - Sp c ↔ IndepSet D (T c) P) ∧
      (PPV c = p ↔ IndepSet D (T c) P) ∧
      (NPV c = 1 - p ↔ IndepSet D (T c) P)) ∧
    (∀ c₁ c₂ : ℝ, 0 < P.real (T c₁) → P.real (T c₁) < 1 →
      0 < P.real (T c₂) → P.real (T c₂) < 1 →
      (Se c₁ < Se c₂ ↔ Sp c₂ < Sp c₁) ∧
      (Se c₁ < Se c₂ → PPV c₂ < PPV c₁) ∧
      (Sp c₁ < Sp c₂ → NPV c₂ < NPV c₁) ∧
      (Sp c₁ < Sp c₂ → PPV c₁ < PPV c₂) ∧
      (Se c₁ < Se c₂ → NPV c₁ < NPV c₂)) := by
  intro p T Se Sp PPV NPV
  have hTm : ∀ c, MeasurableSet (T c) := fun c => measurableSet_lt measurable_const hX
  let t : ℝ → ℝ := fun c => P.real (T c)
  let a : ℝ → ℝ := fun c => P.real (D ∩ T c)
  have hq : 0 < 1 - p := sub_pos.2 hp₁
  have hsing : ∀ d, P.map X {d} = 0 := by
    intro d
    by_contra h0
    obtain ⟨u, hu, -, h1, h2⟩ :=
      noAtoms_iff_forall_exists.1 hXc _ (measurableSet_singleton d) (pos_iff_ne_zero.2 h0)
    rcases subset_singleton_iff_eq.1 hu with rfl | rfl
    · simp at h1
    · exact lt_irrefl _ h2
  have hne : ∀ d, ∀ᵐ ω ∂P, X ω ≠ d := by
    intro d
    have h : P.map X {d} = 0 := hsing d
    rw [Measure.map_apply hX (measurableSet_singleton d)] at h
    exact measure_eq_zero_iff_ae_notMem.1 h
  -- the two probabilities and the four conditional ones
  have hat : ∀ c, a c ≤ t c := fun c => measureReal_mono inter_subset_right
  have hap : ∀ c, a c ≤ p := fun c => measureReal_mono inter_subset_left
  have ha0 : ∀ c, 0 ≤ a c := fun c => measureReal_nonneg
  have ht1 : ∀ c, t c ≤ 1 := fun c => measureReal_le_one
  have hTc : ∀ c, P.real (T c)ᶜ = 1 - t c := fun c => probReal_compl_eq_one_sub (hTm c)
  have hDc : P.real Dᶜ = 1 - p := probReal_compl_eq_one_sub hD
  have hDT : ∀ c, P.real (D ∩ (T c)ᶜ) = p - a c := by
    intro c
    have := measureReal_inter_add_sdiff (μ := P) (s := D) (hTm c)
    rw [sdiff_eq] at this
    linarith
  have hDcTc : ∀ c, P.real (Dᶜ ∩ (T c)ᶜ) = 1 - t c - (p - a c) := by
    intro c
    have := measureReal_inter_add_sdiff (μ := P) (s := (T c)ᶜ) hD
    rw [sdiff_eq, inter_comm _ D, inter_comm _ Dᶜ, hDT, hTc] at this
    linarith
  have hSe : ∀ c, Se c = a c / p := fun c => by
    simp only [Se, a, p]
    rw [cond_real hD, inv_mul_eq_div]
  have hSp : ∀ c, 1 - Sp c = (t c - a c) / (1 - p) := fun c => by
    simp only [Sp]
    rw [cond_real hD.compl, hDcTc, hDc]
    field_simp
    ring
  have hPPV : ∀ c, PPV c = a c / t c := fun c => by
    simp only [PPV, a, t]
    rw [cond_real (hTm c), inv_mul_eq_div, inter_comm]
  have hNPV : ∀ c, 0 < 1 - t c → NPV c = 1 - (p - a c) / (1 - t c) := fun c hc => by
    simp only [NPV]
    rw [cond_real (hTm c).compl, inter_comm, hDcTc, hTc]
    field_simp
  have hpa : ∀ c, p - a c ≤ 1 - t c := fun c => by
    have := measureReal_nonneg (μ := P) (s := Dᶜ ∩ (T c)ᶜ)
    rw [hDcTc] at this
    linarith
  -- the inequalities from the monotone risk function
  have hdiff : ∀ {c d}, c ≤ d → P.real (X ⁻¹' Ioo c d) = t c - t d ∧
      P.real (D ∩ X ⁻¹' Ioo c d) = a c - a d := by
    intro c d hcd
    have hsub : T d ⊆ T c := fun ω hω => hcd.trans_lt hω
    have h1 : X ⁻¹' Ioo c d =ᵐ[P] (T c \ T d : Set Ω) := by
      filter_upwards [hne d] with ω hω
      refine ⟨fun h => ⟨h.1, not_lt.2 h.2.le⟩, fun h => ⟨h.1, ?_⟩⟩
      exact lt_of_le_of_ne (not_lt.1 h.2) hω
    have h2 : (D ∩ X ⁻¹' Ioo c d : Set Ω) =ᵐ[P] ((D ∩ T c) \ (D ∩ T d) : Set Ω) := by
      filter_upwards [hne d] with ω hω
      refine ⟨fun h => ⟨⟨h.1, h.2.1⟩, fun h' => not_lt.2 h.2.2.le h'.2⟩,
        fun h => ⟨h.1.1, h.1.2, ?_⟩⟩
      exact lt_of_le_of_ne (not_lt.1 fun h' => h.2 ⟨h.1.1, h'⟩) hω
    exact ⟨by rw [measureReal_congr h1, measureReal_sdiff hsub (hTm d)],
      by rw [measureReal_congr h2, measureReal_sdiff (inter_subset_inter_right D hsub)
        (hD.inter (hTm d))]⟩
  have hanti : Antitone t := fun c d hcd => measureReal_mono fun ω hω => hcd.trans_lt hω
  have haanti : Antitone a := fun c d hcd =>
    measureReal_mono (inter_subset_inter_right D fun ω hω => hcd.trans_lt hω)
  have hA : ∀ {c d}, t d < t c → R c * (t c - t d) < a c - a d ∧ a c - a d < R d * (t c - t d) := by
    intro c d h
    have hcd : c ≤ d := (hanti.reflect_lt h).le
    obtain ⟨h1, h2⟩ := hdiff hcd
    have hm : 0 < P.real (X ⁻¹' Ioo c d) := by rw [h1]; linarith
    rw [← h1, ← h2]
    exact ⟨lt_of_risk_gt hX hp₀ hR measurableSet_Ioo (fun x hx => hRmono hx.1) hm,
      lt_of_risk_lt hX hp₀ hR measurableSet_Ioo (fun x hx => hRmono hx.2) hm⟩
  have hAeq : ∀ {c d}, t c = t d → a c = a d := by
    have key : ∀ {c d}, c ≤ d → t c = t d → a c = a d := by
      intro c d hcd h
      obtain ⟨h1, h2⟩ := hdiff hcd
      have h3 : P.real (D ∩ X ⁻¹' Ioo c d) ≤ P.real (X ⁻¹' Ioo c d) :=
        measureReal_mono inter_subset_right
      linarith [haanti hcd]
    intro c d h
    rcases le_total c d with hcd | hcd
    · exact key hcd h
    · exact (key hcd h.symm).symm
  have hB : ∀ {c}, 0 < t c → R c * t c < a c := fun {c} h =>
    lt_of_risk_gt hX hp₀ hR measurableSet_Ioi (fun x hx => hRmono hx) h
  have hC : ∀ {c}, t c < 1 → p - a c < R c * (1 - t c) := by
    intro c h
    have h1 : X ⁻¹' Iio c =ᵐ[P] ((T c)ᶜ : Set Ω) := by
      filter_upwards [hne c] with ω hω
      exact ⟨fun h => not_lt.2 (le_of_lt h), fun h => lt_of_le_of_ne (not_lt.1 h) hω⟩
    have h2 : (D ∩ X ⁻¹' Iio c : Set Ω) =ᵐ[P] (D ∩ (T c)ᶜ : Set Ω) := by
      filter_upwards [h1] with ω hω
      exact and_congr_right fun _ => hω
    have h3 := measureReal_congr h1
    have h4 := measureReal_congr h2
    rw [hTc] at h3
    rw [hDT] at h4
    rw [← h3, ← h4]
    exact lt_of_risk_lt hX hp₀ hR measurableSet_Iio (fun x hx => hRmono hx) (by rw [h3]; linarith)
  have hR1 : ∀ {c}, 0 < t c → R c < 1 := fun {c} h => by
    by_contra h'
    nlinarith [hB h, hat c]
  have hR0 : ∀ {c}, t c < 1 → 0 < R c := fun {c} h => by
    by_contra h'
    nlinarith [hC h, hap c]
  have hgt : ∀ {c}, 0 < t c → t c < 1 → p * t c < a c := fun {c} h h' => by
    nlinarith [mul_lt_mul_of_pos_right (hB h) (sub_pos.2 h'), mul_lt_mul_of_pos_right (hC h') h]
  have hge : ∀ c, p * t c ≤ a c := by
    intro c
    rcases (measureReal_nonneg (μ := P) (s := T c)).eq_or_lt with h | h
    · have h' : t c = 0 := h.symm
      rw [h', mul_zero]
      exact ha0 c
    · rcases (ht1 c).eq_or_lt with h' | h'
      · rw [h', mul_one]
        linarith [hpa c]
      · exact (hgt h h').le
  have hstrict : ∀ {c d}, 0 < t d → t c < 1 → t d < t c →
      a d < a c ∧ t d - a d < t c - a c ∧ a c * t d < a d * t c ∧
        (p - a c) * (1 - t d) < (p - a d) * (1 - t c) := by
    intro c d hd hc h
    obtain ⟨h1, h2⟩ := hA h
    have h3 := hR0 hc
    have h4 := hR1 hd
    have h5 := hB hd
    have h6 := hC hc
    have h7 : 0 < t c - t d := by linarith
    have h8 : 0 < 1 - t c := by linarith
    have h9 := mul_pos h3 h7
    refine ⟨by linarith, by nlinarith, ?_, ?_⟩
    · nlinarith [mul_lt_mul_of_pos_right h2 hd, mul_lt_mul_of_pos_right h5 h7]
    · nlinarith [mul_lt_mul_of_pos_right h1 h8, mul_lt_mul_of_pos_right h6 h7]
  have hSe' : ∀ {c d}, Se c < Se d ↔ a c < a d := fun {c d} => by
    rw [hSe, hSe, div_lt_div_iff_of_pos_right hp₀]
  have hSp' : ∀ {c d}, Sp c < Sp d ↔ t d - a d < t c - a c := fun {c d} => by
    rw [← div_lt_div_iff_of_pos_right hq (a := t d - a d), ← hSp, ← hSp]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  refine ⟨?_, fun c => ?_, fun c h h' => ?_, fun c₁ c₂ h1 h1' h2 h2' => ?_⟩
  · have hPm : IsProbabilityMeasure (P.map X) :=
      (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
    have hcdf : ∀ c, t c = 1 - cdf (P.map X) c := by
      intro c
      have h : X ⁻¹' Iic c = (T c)ᶜ := by ext; simp [T]
      rw [cdf_eq_real, map_measureReal_apply hX measurableSet_Iic, h, hTc]
      ring
    have htt : Tendsto t atTop (𝓝 0) := by
      rw [funext hcdf]
      simpa using (tendsto_cdf_atTop (P.map X)).const_sub 1
    have htb : Tendsto t atBot (𝓝 1) := by
      rw [funext hcdf]
      simpa using (tendsto_cdf_atBot (P.map X)).const_sub 1
    have hcont : Continuous t := by
      rw [funext hcdf]
      exact continuous_const.sub (CDIS.continuous_cdf_of_measure_singleton hsing)
    have hat0 : Tendsto a atTop (𝓝 0) := squeeze_zero ha0 hat htt
    have hab : Tendsto a atBot (𝓝 p) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun c => p - (1 - t c)) ?_
        tendsto_const_nhds (fun c => ?_) hap
      · simpa using (htb.const_sub 1).const_sub p
      · linarith [hpa c]
    have hval : ∀ η, 0 < η → η < 1 → ∃ c, t c = η := fun η h h' =>
      mem_range_of_exists_le_of_exists_ge hcont
        ((htt.eventually (gt_mem_nhds h)).exists.imp fun _ h => h.le)
        ((htb.eventually (lt_mem_nhds h')).exists.imp fun _ h => h.le)
    have hsupp : ∀ c d, a d - a c ≤ R c * (t d - t c) := by
      intro c d
      rcases lt_trichotomy (t c) (t d) with h | h | h
      · exact (hA h).2.le
      · rw [h, hAeq h, sub_self, sub_self, mul_zero]
      · linarith [(hA h).1]
    have hcurve := exists_concaveOn (x := fun c => (t c - a c) / (1 - p)) (y := fun c => a c / p)
      (fun c d hcd => ?_) (fun c d hcd => div_le_div_of_nonneg_right (haanti hcd) hp₀.le)
      (fun c => div_nonneg (sub_nonneg.2 (hat c)) hq.le) (fun c => (div_le_one hp₀).2 (hap c))
      (by simpa using (htt.sub hat0).div_const (1 - p)) (by simpa using hat0.div_const p)
      (by simpa [div_self hq.ne'] using (htb.sub hab).div_const (1 - p))
      (div_self hp₀.ne' ▸ hab.div_const p) (fun c => ?_) fun ε hε => ?_
    · obtain ⟨h, h1, h2, h3, h4⟩ := hcurve
      exact ⟨h, h1, h2, h3, fun c => by rw [hSp, hSe]; exact h4 c⟩
    · refine div_le_div_of_nonneg_right ?_ hq.le
      have hb : ∀ e, t e - a e = P.real (T e \ D) := fun e => by
        have := measureReal_inter_add_sdiff (μ := P) (s := T e) hD
        rw [inter_comm] at this
        linarith
      rw [hb, hb]
      exact measureReal_mono (sdiff_subset_sdiff_left fun ω hω => hcd.trans_lt hω)
    · rcases (measureReal_nonneg (μ := P) (s := T c)).eq_or_lt with h | h
      · have h' : t c = 0 := h.symm
        have h'' : a c = 0 := le_antisymm (h' ▸ hat c) (ha0 c)
        exact Or.inl (by simp [h', h''])
      · have h1 : 0 < 1 - R c := sub_pos.2 (hR1 h)
        refine Or.inr ⟨R c * (1 - p) / ((1 - R c) * p), fun d => ?_⟩
        have h2 : R c * (1 - p) / ((1 - R c) * p) *
            ((t d - a d) / (1 - p) - (t c - a c) / (1 - p)) =
            R c * ((t d - a d) - (t c - a c)) / (1 - R c) / p := by
          field_simp
        rw [h2, ← add_div, div_le_div_iff_of_pos_right hp₀, ← sub_le_iff_le_add', le_div_iff₀ h1]
        linarith [hsupp c d]
    · have hη : 0 < min (ε * p) (1 / 2) := lt_min (mul_pos hε hp₀) (by norm_num)
      have hη1 : min (ε * p) (1 / 2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
      obtain ⟨c, hc⟩ := hval _ hη hη1
      obtain ⟨d, hd⟩ := hval _ (half_pos hη) (by linarith)
      have h1 := (hstrict (c := c) (d := d) (by linarith) (by linarith) (by linarith)).2.1
      refine ⟨c, div_pos (by linarith [hat d]) hq, ?_⟩
      rw [div_le_iff₀ hp₀]
      linarith [hat c, min_le_left (ε * p) (1 / 2)]
  · rw [hSp, hSe, div_le_div_iff₀ hq hp₀]
    linarith [hge c]
  · have hg := hgt h h'
    have hI : ¬ IndepSet D (T c) P := by
      rw [indepSet_iff_measure_inter_eq_mul hD (hTm c) P]
      intro h0
      have := congrArg ENNReal.toReal h0
      rw [ENNReal.toReal_mul] at this
      exact hg.ne' this
    have h1 : p < PPV c := by
      rw [hPPV, lt_div_iff₀ h]
      exact hg
    have h2 : 1 - p < NPV c := by
      rw [hNPV c (sub_pos.2 h')]
      have : (p - a c) / (1 - t c) < p := by
        rw [div_lt_iff₀ (sub_pos.2 h')]
        linarith
      linarith
    have h3 : 1 - Sp c < Se c := by
      rw [hSp, hSe, div_lt_div_iff₀ hq hp₀]
      linarith
    exact ⟨h1.le, h2.le, iff_of_false h3.ne' hI, iff_of_false h1.ne' hI, iff_of_false h2.ne' hI⟩
  · have hq1 : 0 < 1 - t c₁ := sub_pos.2 h1'
    have hq2 : 0 < 1 - t c₂ := sub_pos.2 h2'
    rw [hSe', hSp', hSp', hPPV, hPPV, hNPV _ hq1, hNPV _ hq2]
    simp only [sub_lt_sub_iff_left]
    rw [div_lt_div_iff₀ h2 h1, div_lt_div_iff₀ h1 h2, div_lt_div_iff₀ hq1 hq2,
      div_lt_div_iff₀ hq2 hq1]
    rcases lt_trichotomy (t c₁) (t c₂) with h | h | h
    · obtain ⟨e1, e2, e3, e4⟩ := hstrict h1 h2' h
      exact ⟨iff_of_true e1 e2, fun _ => e3, fun h0 => absurd h0 e2.not_gt,
        fun h0 => absurd h0 e2.not_gt, fun _ => e4⟩
    · have ha := hAeq h
      rw [h, ha]
      exact ⟨iff_of_false (lt_irrefl _) (lt_irrefl _), fun h0 => absurd h0 (lt_irrefl _),
        fun h0 => absurd h0 (lt_irrefl _), fun h0 => absurd h0 (lt_irrefl _),
        fun h0 => absurd h0 (lt_irrefl _)⟩
    · obtain ⟨e1, e2, e3, e4⟩ := hstrict h2 h1' h
      exact ⟨iff_of_false e1.not_gt e2.not_gt, fun h0 => absurd h0 e1.not_gt, fun _ => e4,
        fun _ => e3, fun h0 => absurd h0 e1.not_gt⟩

end WantedExt.Biology.Epidemiology.ConcaveROCMonotonePredictiveValuesWanted
