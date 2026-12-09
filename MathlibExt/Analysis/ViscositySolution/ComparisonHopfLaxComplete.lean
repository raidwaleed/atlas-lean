/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ViscositySolution.Comparison
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Hopf–Lax formula for Hamilton–Jacobi equations

The first-order semicontinuous comparison principle is re-exported from
`MathlibExt.Analysis.ViscositySolution.Comparison`. This module proves:

* `hopfLax_isViscositySolution`: the Hopf–Lax formula gives a viscosity solution of
  `u_t + H(D_x u) = 0`, `u(·, 0) = g`, for convex superlinear `H` and bounded Lipschitz `g`.

## References

* J. Calder, *Lecture notes on viscosity solutions*, version of 30 July 2024, §6.2.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, §§3.3, 10.3.2.
-/

@[expose] public section

namespace MathlibExt.Analysis.ViscositySolutionWanted

open Filter Topology Set MathlibExt.Analysis.ViscositySolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Helpers

omit [FiniteDimensional ℝ E] in
/-- Coercivity extracted from superlinearity: for every `R : ℝ`, there exists `M ≥ 0` such that
`H p ≥ R * ‖p‖` whenever `‖p‖ ≥ M`. -/
private lemma exists_norm_ge_mul_le (H : (E →L[ℝ] ℝ) → ℝ)
    (hsuper : Tendsto (fun p => H p / ‖p‖) (cocompact (E →L[ℝ] ℝ)) atTop) (R : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ p : E →L[ℝ] ℝ, M ≤ ‖p‖ → R * ‖p‖ ≤ H p := by
  have hev : ∀ᶠ p in cocompact (E →L[ℝ] ℝ), R ≤ H p / ‖p‖ :=
    hsuper.eventually (eventually_ge_atTop R)
  rw [Filter.Eventually, Filter.mem_cocompact'] at hev
  obtain ⟨K, hK_comp, hK⟩ := hev
  obtain ⟨r, hr⟩ := hK_comp.isBounded.subset_closedBall (0 : E →L[ℝ] ℝ)
  refine ⟨max r 0 + 1, by positivity, fun p hp => ?_⟩
  have hp_not_K : p ∉ K := fun hmem => by
    have hball : ‖p‖ ≤ r := by
      have := hr hmem
      simpa [Metric.mem_closedBall, dist_zero_right] using this
    linarith [le_max_left r 0]
  have hdiv : R ≤ H p / ‖p‖ := by
    by_contra hlt
    exact hp_not_K (hK hlt)
  have hpos : 0 < ‖p‖ := lt_of_lt_of_le (by positivity) hp
  exact (le_div_iff₀ hpos).mp hdiv

/-- For every `v : E`, `p ↦ p v - H p` is bounded above. -/
private lemma bddAbove_sub_H (H : (E →L[ℝ] ℝ) → ℝ) (hconv : ConvexOn ℝ univ H)
    (hsuper : Tendsto (fun p => H p / ‖p‖) (cocompact (E →L[ℝ] ℝ)) atTop) (v : E) :
    BddAbove (range fun p : E →L[ℝ] ℝ => p v - H p) := by
  have hH_cont : Continuous H :=
    continuousOn_univ.mp (hconv.continuousOn isOpen_univ)
  obtain ⟨M, hM_pos, hM⟩ := exists_norm_ge_mul_le H hsuper (‖v‖ + 1)
  have hcomp : IsCompact (Metric.closedBall (0 : E →L[ℝ] ℝ) M) := isCompact_closedBall 0 M
  have hcont_f : Continuous (fun p : E →L[ℝ] ℝ => p v - H p) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous).sub hH_cont
  obtain ⟨B, hB⟩ := (hcomp.image hcont_f).bddAbove
  refine ⟨max B 0, ?_⟩
  rintro _ ⟨p, rfl⟩
  by_cases hp : ‖p‖ ≤ M
  · have hmem : p ∈ Metric.closedBall (0 : E →L[ℝ] ℝ) M := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hp
    exact (hB ⟨p, hmem, rfl⟩).trans (le_max_left B 0)
  · push Not at hp
    have hH := hM p hp.le
    have hpv : p v ≤ ‖p‖ * ‖v‖ :=
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using p.le_opNorm v)
    have hle : p v - H p ≤ 0 := by nlinarith [norm_nonneg p]
    exact hle.trans (le_max_right B 0)

/-- Fenchel–Young inequality: `p v - H p ≤ L v`. -/
private lemma fenchel_young (H : (E →L[ℝ] ℝ) → ℝ) (hconv : ConvexOn ℝ univ H)
    (hsuper : Tendsto (fun p => H p / ‖p‖) (cocompact (E →L[ℝ] ℝ)) atTop)
    (p : E →L[ℝ] ℝ) (v : E) :
    p v - H p ≤ ⨆ q : E →L[ℝ] ℝ, (q v - H q) :=
  le_ciSup (bddAbove_sub_H H hconv hsuper v) p

/-- Convexity of the Legendre transform `L`. -/
private lemma convexOn_legendre (H : (E →L[ℝ] ℝ) → ℝ) (hconv : ConvexOn ℝ univ H)
    (hsuper : Tendsto (fun p => H p / ‖p‖) (cocompact (E →L[ℝ] ℝ)) atTop) :
    ConvexOn ℝ univ (fun v : E => ⨆ p : E →L[ℝ] ℝ, (p v - H p)) := by
  refine ⟨convex_univ, fun v₁ _ v₂ _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  refine ciSup_le fun p => ?_
  have h1 := fenchel_young H hconv hsuper p v₁
  have h2 := fenchel_young H hconv hsuper p v₂
  calc p (a • v₁ + b • v₂) - H p
      = a * (p v₁ - H p) + b * (p v₂ - H p) := by
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          linear_combination (H p) * hab
    _ ≤ a * (⨆ q : E →L[ℝ] ℝ, (q v₁ - H q)) + b * (⨆ q : E →L[ℝ] ℝ, (q v₂ - H q)) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- Superlinearity of the Legendre transform `L`: for every `R ≥ 0`, there is `B` with
`R * ‖v‖ - B ≤ L v` for all `v : E`. -/
private lemma legendre_superlinear (H : (E →L[ℝ] ℝ) → ℝ) (hconv : ConvexOn ℝ univ H)
    (hsuper : Tendsto (fun p => H p / ‖p‖) (cocompact (E →L[ℝ] ℝ)) atTop)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ B : ℝ, ∀ v : E, R * ‖v‖ - B ≤ ⨆ p : E →L[ℝ] ℝ, (p v - H p) := by
  have hH_cont : Continuous H :=
    continuousOn_univ.mp (hconv.continuousOn isOpen_univ)
  have hcomp : IsCompact (Metric.closedBall (0 : E →L[ℝ] ℝ) R) := isCompact_closedBall 0 R
  obtain ⟨B, hB⟩ := (hcomp.image hH_cont).bddAbove
  refine ⟨B, fun v => ?_⟩
  by_cases hv : v = 0
  · subst hv
    have h0_mem : (0 : E →L[ℝ] ℝ) ∈ Metric.closedBall (0 : E →L[ℝ] ℝ) R := by
      simp [Metric.mem_closedBall, hR]
    have hH0 : H 0 ≤ B := hB ⟨0, h0_mem, rfl⟩
    have hfy := fenchel_young H hconv hsuper 0 0
    simp only [zero_apply, norm_zero, mul_zero, zero_sub] at hfy ⊢
    linarith
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let w : E := (R / ‖v‖) • v
    let p : E →L[ℝ] ℝ := innerSL ℝ w
    have hp_norm : ‖p‖ ≤ R := by
      rw [innerSL_apply_norm]
      simp only [w, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR hv_pos.le)]
      rw [div_mul_cancel₀ R hv_pos.ne']
    have hp_mem : p ∈ Metric.closedBall (0 : E →L[ℝ] ℝ) R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hp_norm
    have hHp : H p ≤ B := hB ⟨p, hp_mem, rfl⟩
    have hpv : p v = R * ‖v‖ := by
      simp only [p, w, innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq]
      field_simp [hv_pos.ne']
    have hfy := fenchel_young H hconv hsuper p v
    linarith

/-- Fenchel–Moreau biconjugate lower bound: for every `p₀` and `δ > 0`, there exists `v : E`
such that `H p₀ - δ ≤ p₀ v - L v`. -/
private lemma exists_fenchel_moreau_approx (H : (E →L[ℝ] ℝ) → ℝ) (hconv : ConvexOn ℝ univ H)
    (_hsuper : Tendsto (fun p => H p / ‖p‖) (cocompact (E →L[ℝ] ℝ)) atTop)
    (p₀ : E →L[ℝ] ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : E, H p₀ - δ ≤ p₀ v - ⨆ p : E →L[ℝ] ℝ, (p v - H p) := by
  have hH_cont : Continuous H :=
    continuousOn_univ.mp (hconv.continuousOn isOpen_univ)
  let epi : Set ((E →L[ℝ] ℝ) × ℝ) := {z | H z.1 ≤ z.2}
  have hepi_conv : Convex ℝ epi := by
    rintro ⟨p₁, r₁⟩ h₁ ⟨p₂, r₂⟩ h₂ a b ha hb hab
    change H (a • p₁ + b • p₂) ≤ a * r₁ + b * r₂
    calc H (a • p₁ + b • p₂)
        ≤ a * H p₁ + b * H p₂ := hconv.2 (mem_univ _) (mem_univ _) ha hb hab
      _ ≤ a * r₁ + b * r₂ :=
          add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)
  have hepi_closed : IsClosed epi := isClosed_le (hH_cont.comp continuous_fst) continuous_snd
  have hnot_mem : (p₀, H p₀ - δ) ∉ epi := by
    simp only [epi, mem_ofPred_eq, not_le]
    linarith
  obtain ⟨f, u_sep, hf_lt, hf_gt⟩ :=
    geometric_hahn_banach_point_closed hepi_conv hepi_closed hnot_mem
  -- Extract f (p, r) = f_p p + α * r with α > 0
  let fp : (E →L[ℝ] ℝ) →L[ℝ] ℝ := f.comp (ContinuousLinearMap.inl ℝ (E →L[ℝ] ℝ) ℝ)
  let α : ℝ := f (0, 1)
  have hf_split : ∀ p r, f (p, r) = fp p + α * r := fun p r => by
    have hpair : (p, r) = (p, (0 : ℝ)) + r • (0, (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hpair]
    rw [map_add, map_smul, smul_eq_mul, mul_comm]
    rfl
  have hα_nonneg : 0 ≤ α := by
    by_contra hneg
    push Not at hneg
    let t : ℝ := (u_sep - fp p₀ - α * H p₀) / α + 1
    have ht : 0 ≤ max t 0 := le_max_right t 0
    have hmem : (p₀, H p₀ + max t 0) ∈ epi := by
      change H p₀ ≤ H p₀ + max t 0
      linarith
    have hgt := hf_gt (p₀, H p₀ + max t 0) hmem
    rw [hf_split] at hgt
    have h1 : α * max t 0 ≤ α * t := mul_le_mul_of_nonpos_left (le_max_left t 0) hneg.le
    have h2 : α * t = u_sep - fp p₀ - α * H p₀ + α := by
      dsimp only [t]
      field_simp [hneg.ne]
    linarith
  have hα_pos : 0 < α := by
    rcases hα_nonneg.eq_or_lt with h0 | hpos
    · have hgt := hf_gt (p₀, H p₀) (le_refl (H p₀))
      rw [hf_split] at hf_lt hgt
      rw [← h0] at hf_lt hgt
      linarith
    · exact hpos
  -- Represent -α⁻¹ • fp : (E →L[ℝ] ℝ) →L[ℝ] ℝ as evaluation at a vector v : E via Riesz dual
  let e : E ≃ₗᵢ[ℝ] (E →L[ℝ] ℝ) := InnerProductSpace.toDual ℝ E
  let φ : E →L[ℝ] ℝ := ((-α⁻¹) • fp).comp e.toContinuousLinearEquiv.toContinuousLinearMap
  let v : E := e.symm φ
  have hv_eval : ∀ p : E →L[ℝ] ℝ, p v = -(α⁻¹ * fp p) := fun p => by
    have hp_eq : p = e (e.symm p) := (e.apply_symm_apply p).symm
    conv_lhs => rw [hp_eq]
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm,
      ← InnerProductSpace.toDual_apply_apply, e.apply_symm_apply]
    simp only [φ, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, neg_mul]
    change -(α⁻¹ * fp (e (e.symm p))) = -(α⁻¹ * fp p)
    rw [e.apply_symm_apply p]
  refine ⟨v, ?_⟩
  suffices hsup : (⨆ p : E →L[ℝ] ℝ, (p v - H p)) ≤ p₀ v - (H p₀ - δ) by linarith
  refine ciSup_le fun p => ?_
  have hgt := hf_gt (p, H p) (le_refl (H p))
  rw [hf_split] at hf_lt hgt
  rw [hv_eval p, hv_eval p₀]
  have hdiff : fp p₀ + α * (H p₀ - δ) < fp p + α * H p := hf_lt.trans hgt
  have hdiv : α⁻¹ * (fp p₀ + α * (H p₀ - δ)) ≤ α⁻¹ * (fp p + α * H p) :=
    mul_le_mul_of_nonneg_left hdiff.le (inv_pos.mpr hα_pos).le
  have hne : α ≠ 0 := hα_pos.ne'
  have hl : α⁻¹ * (fp p₀ + α * (H p₀ - δ)) = α⁻¹ * fp p₀ + (H p₀ - δ) := by
    field_simp [hne]
  have hr : α⁻¹ * (fp p + α * H p) = α⁻¹ * fp p + H p := by
    field_simp [hne]
  linarith

/-- For `t > 0`, the Hopf–Lax objective `y ↦ t * L (t⁻¹ • (x - y)) + g y` is bounded below. -/
private lemma bddBelow_hopfLax (H : (E →L[ℝ] ℝ) → ℝ) (hconv : ConvexOn ℝ univ H)
    (hsuper : Tendsto (fun p => H p / ‖p‖) (cocompact (E →L[ℝ] ℝ)) atTop)
    (g : E → ℝ) (hgb : ∃ C, ∀ x, |g x| ≤ C) (x : E) {t : ℝ} (ht : 0 < t) :
    BddBelow (range fun y : E =>
      t * (⨆ p : E →L[ℝ] ℝ, (p (t⁻¹ • (x - y)) - H p)) + g y) := by
  obtain ⟨C, hC⟩ := hgb
  refine ⟨t * (-H 0) - C, ?_⟩
  rintro _ ⟨y, rfl⟩
  have hL : -H 0 ≤ ⨆ p : E →L[ℝ] ℝ, (p (t⁻¹ • (x - y)) - H p) := by
    have := fenchel_young H hconv hsuper 0 (t⁻¹ • (x - y))
    simpa using this
  have hg : -C ≤ g y := (abs_le.mp (hC y)).1
  nlinarith

/-- Spatial Lipschitz property of the Hopf–Lax function: `|u(x₁, t) - u(x₂, t)| ≤ K * ‖x₁ - x₂‖`. -/
private lemma hopfLax_lipschitz_space (H : (E →L[ℝ] ℝ) → ℝ) (hconv : ConvexOn ℝ univ H)
    (hsuper : Tendsto (fun p => H p / ‖p‖) (cocompact (E →L[ℝ] ℝ)) atTop)
    (g : E → ℝ) {K : NNReal} (hgLip : LipschitzWith K g) (hgb : ∃ C, ∀ x, |g x| ≤ C)
    (x₁ x₂ : E) {t : ℝ} (ht : 0 < t) :
    |(⨅ y : E, (t * (⨆ p : E →L[ℝ] ℝ, (p (t⁻¹ • (x₁ - y)) - H p)) + g y)) -
      (⨅ y : E, (t * (⨆ p : E →L[ℝ] ℝ, (p (t⁻¹ • (x₂ - y)) - H p)) + g y))| ≤
      (K : ℝ) * ‖x₁ - x₂‖ := by
  let L : E → ℝ := fun v => ⨆ p : E →L[ℝ] ℝ, (p v - H p)
  have hone : ∀ a b : E,
      (⨅ y : E, (t * L (t⁻¹ • (a - y)) + g y)) ≤
        (⨅ y : E, (t * L (t⁻¹ • (b - y)) + g y)) + (K : ℝ) * ‖a - b‖ := by
    intro a b
    have hbdd_a := bddBelow_hopfLax H hconv hsuper g hgb a ht
    have hbdd_b := bddBelow_hopfLax H hconv hsuper g hgb b ht
    suffices h : (⨅ y : E, (t * L (t⁻¹ • (a - y)) + g y)) - (K : ℝ) * ‖a - b‖ ≤
        ⨅ y : E, (t * L (t⁻¹ • (b - y)) + g y) by linarith
    refine le_ciInf fun y => ?_
    have hle := ciInf_le hbdd_a (y + (a - b))
    have hsub : a - (y + (a - b)) = b - y := by abel
    rw [hsub] at hle
    have hgl : g (y + (a - b)) - g y ≤ (K : ℝ) * ‖a - b‖ := by
      have hdist := hgLip.dist_le_mul (y + (a - b)) y
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at hdist
      exact (le_abs_self _).trans hdist
    linarith
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have := hone x₂ x₁
    rw [norm_sub_rev] at this
    linarith
  · linarith [hone x₁ x₂]

/-- Dynamic programming / semigroup property of the Hopf–Lax formula (Evans §3.3, Lemma 1):
for `0 < s < t`, `u(x, t) = ⨅ z, ((t - s) * L((x - z) / (t - s)) + u(z, s))`. -/
private lemma hopfLax_semigroup (H : (E →L[ℝ] ℝ) → ℝ) (hconv : ConvexOn ℝ univ H)
    (hsuper : Tendsto (fun p => H p / ‖p‖) (cocompact (E →L[ℝ] ℝ)) atTop)
    (g : E → ℝ) (hgb : ∃ C, ∀ x, |g x| ≤ C) (x : E) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    let L : E → ℝ := fun v => ⨆ p : E →L[ℝ] ℝ, (p v - H p)
    let u : E × ℝ → ℝ := fun q => ⨅ y : E, (q.2 * L (q.2⁻¹ • (q.1 - y)) + g y)
    u (x, t) = ⨅ z : E, ((t - s) * L ((t - s)⁻¹ • (x - z)) + u (z, s)) := by
  intro L u
  have ht : 0 < t := hs.trans hst
  have hts : 0 < t - s := sub_pos.mpr hst
  have hL_conv : ConvexOn ℝ univ L := convexOn_legendre H hconv hsuper
  have hbdd_t := bddBelow_hopfLax H hconv hsuper g hgb x ht
  have hbdd_rhs : BddBelow (range fun z : E =>
      (t - s) * L ((t - s)⁻¹ • (x - z)) + u (z, s)) := by
    obtain ⟨C, hC⟩ := hgb
    refine ⟨(t - s) * (-H 0) + (s * (-H 0) - C), ?_⟩
    rintro _ ⟨z, rfl⟩
    have hL1 : -H 0 ≤ L ((t - s)⁻¹ • (x - z)) := by
      have := fenchel_young H hconv hsuper 0 ((t - s)⁻¹ • (x - z))
      simpa [L] using this
    have hu_lb : s * (-H 0) - C ≤ u (z, s) := by
      refine le_ciInf fun y => ?_
      have hL2 : -H 0 ≤ L (s⁻¹ • (z - y)) := by
        have := fenchel_young H hconv hsuper 0 (s⁻¹ • (z - y))
        simpa [L] using this
      have hg : -C ≤ g y := (abs_le.mp (hC y)).1
      nlinarith
    nlinarith
  apply le_antisymm
  · -- `≤` via convexity of `L`
    refine le_ciInf fun z => ?_
    have hbdd_z := bddBelow_hopfLax H hconv hsuper g hgb z hs
    suffices h : u (x, t) - (t - s) * L ((t - s)⁻¹ • (x - z)) ≤ u (z, s) by linarith
    refine le_ciInf fun y => ?_
    have hcomb : t⁻¹ • (x - y) =
        ((t - s) / t) • ((t - s)⁻¹ • (x - z)) + (s / t) • (s⁻¹ • (z - y)) := by
      rw [smul_smul, smul_smul]
      have h1 : (t - s) / t * (t - s)⁻¹ = t⁻¹ := by field_simp [hts.ne', ht.ne']
      have h2 : s / t * s⁻¹ = t⁻¹ := by field_simp [hs.ne', ht.ne']
      rw [h1, h2, ← smul_add]
      congr 1
      abel
    have hsum_ab : (t - s) / t + s / t = 1 := by field_simp [ht.ne']; ring
    have hL_le : L (t⁻¹ • (x - y)) ≤
        ((t - s) / t) * L ((t - s)⁻¹ • (x - z)) + (s / t) * L (s⁻¹ • (z - y)) := by
      rw [hcomb]
      exact hL_conv.2 (mem_univ _) (mem_univ _) (div_nonneg hts.le ht.le)
        (div_nonneg hs.le ht.le) hsum_ab
    have htL : t * L (t⁻¹ • (x - y)) ≤
        (t - s) * L ((t - s)⁻¹ • (x - z)) + s * L (s⁻¹ • (z - y)) := by
      have hmul := mul_le_mul_of_nonneg_left hL_le ht.le
      have h1 : t * ((t - s) / t * L ((t - s)⁻¹ • (x - z)) + s / t * L (s⁻¹ • (z - y))) =
          (t - s) * L ((t - s)⁻¹ • (x - z)) + s * L (s⁻¹ • (z - y)) := by
        field_simp [ht.ne']
      linarith
    have hu_le := ciInf_le hbdd_t y
    linarith
  · -- `≥` by choosing `z = (s / t) • x + ((t - s) / t) • y`
    refine le_ciInf fun y => ?_
    let z : E := (s / t) • x + ((t - s) / t) • y
    have hxz : (t - s)⁻¹ • (x - z) = t⁻¹ • (x - y) := by
      have hx_sub : x - z = ((t - s) / t) • (x - y) := by
        dsimp only [z]
        rw [smul_sub]
        have h1 : (1 : ℝ) - s / t = (t - s) / t := by field_simp [ht.ne']
        calc x - ((s / t) • x + ((t - s) / t) • y)
            = (1 : ℝ) • x - (s / t) • x - ((t - s) / t) • y := by rw [one_smul]; abel
          _ = ((1 : ℝ) - s / t) • x - ((t - s) / t) • y := by rw [sub_smul]
          _ = ((t - s) / t) • x - ((t - s) / t) • y := by rw [h1]
      rw [hx_sub, smul_smul]
      congr 1
      field_simp [hts.ne', ht.ne']
    have hzy : s⁻¹ • (z - y) = t⁻¹ • (x - y) := by
      have hz_sub : z - y = (s / t) • (x - y) := by
        dsimp only [z]
        rw [smul_sub]
        have h1 : (t - s) / t - (1 : ℝ) = -(s / t) := by field_simp [ht.ne']; ring
        calc (s / t) • x + ((t - s) / t) • y - y
            = (s / t) • x + ((t - s) / t) • y - (1 : ℝ) • y := by rw [one_smul]
          _ = (s / t) • x + (((t - s) / t) - (1 : ℝ)) • y := by rw [sub_smul]; abel
          _ = (s / t) • x - (s / t) • y := by rw [h1, neg_smul]; abel
      rw [hz_sub, smul_smul]
      congr 1
      field_simp [hs.ne', ht.ne']
    have hstep1 := ciInf_le hbdd_rhs z
    have hstep2 := ciInf_le (bddBelow_hopfLax H hconv hsuper g hgb z hs) y
    rw [hxz] at hstep1
    rw [hzy] at hstep2
    linarith

/-- Continuity of the Hopf–Lax function on `E × (0, ∞)` (globally Lipschitz on `E × (0, ∞)`). -/
private lemma hopfLax_continuousOn (H : (E →L[ℝ] ℝ) → ℝ) (hconv : ConvexOn ℝ univ H)
    (hsuper : Tendsto (fun p => H p / ‖p‖) (cocompact (E →L[ℝ] ℝ)) atTop)
    (g : E → ℝ) {K : NNReal} (hgLip : LipschitzWith K g) (hgb : ∃ C, ∀ x, |g x| ≤ C) :
    let L : E → ℝ := fun v => ⨆ p : E →L[ℝ] ℝ, (p v - H p)
    let u : E × ℝ → ℝ := fun q => ⨅ y : E, (q.2 * L (q.2⁻¹ • (q.1 - y)) + g y)
    ContinuousOn u (univ ×ˢ Ioi (0 : ℝ)) := by
  intro L u
  obtain ⟨B, hB⟩ := legendre_superlinear H hconv hsuper (K.coe_nonneg)
  let M : ℝ := max (max |L 0| |B|) 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hL0_le : L 0 ≤ M := (le_abs_self _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hB_le : B ≤ M := (le_abs_self _).trans ((le_max_right _ _).trans (le_max_left _ _))
  -- Temporal Lipschitz bound: for 0 < s < t, |u(x, t) - u(x, s)| ≤ M * (t - s)
  have htime : ∀ (x : E) {s t : ℝ}, 0 < s → s < t → |u (x, t) - u (x, s)| ≤ M * (t - s) := by
    intro x s t hs hst
    have hts : 0 < t - s := sub_pos.mpr hst
    have hsemi : u (x, t) = ⨅ z : E, ((t - s) * L ((t - s)⁻¹ • (x - z)) + u (z, s)) :=
      hopfLax_semigroup H hconv hsuper g hgb x hs hst
    have hbdd_rhs : BddBelow (range fun z : E =>
        (t - s) * L ((t - s)⁻¹ • (x - z)) + u (z, s)) := by
      obtain ⟨C, hC⟩ := hgb
      refine ⟨(t - s) * (-H 0) + (s * (-H 0) - C), ?_⟩
      rintro _ ⟨z, rfl⟩
      have hL1 : -H 0 ≤ L ((t - s)⁻¹ • (x - z)) := by
        have := fenchel_young H hconv hsuper 0 ((t - s)⁻¹ • (x - z))
        simpa [L] using this
      have hu_lb : s * (-H 0) - C ≤ u (z, s) := by
        refine le_ciInf fun y => ?_
        have hL2 : -H 0 ≤ L (s⁻¹ • (z - y)) := by
          have := fenchel_young H hconv hsuper 0 (s⁻¹ • (z - y))
          simpa [L] using this
        have hg : -C ≤ g y := (abs_le.mp (hC y)).1
        nlinarith
      nlinarith
    have hup : u (x, t) ≤ u (x, s) + M * (t - s) := by
      rw [hsemi]
      have hle := ciInf_le hbdd_rhs x
      simp only [sub_self, smul_zero] at hle
      nlinarith
    have hlo : u (x, s) - M * (t - s) ≤ u (x, t) := by
      rw [hsemi]
      refine le_ciInf fun z => ?_
      have hL := hB ((t - s)⁻¹ • (x - z))
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hts)] at hL
      have hmul : (K : ℝ) * ‖x - z‖ - (t - s) * B ≤ (t - s) * L ((t - s)⁻¹ • (x - z)) := by
        have := mul_le_mul_of_nonneg_left hL hts.le
        have hsimp : (t - s) * ((K : ℝ) * ((t - s)⁻¹ * ‖x - z‖) - B) =
            (K : ℝ) * ‖x - z‖ - (t - s) * B := by field_simp [hts.ne']
        linarith
      have hsp := hopfLax_lipschitz_space H hconv hsuper g hgLip hgb x z hs
      have hsp' : u (x, s) - u (z, s) ≤ (K : ℝ) * ‖x - z‖ := (le_abs_self _).trans hsp
      nlinarith
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  -- Deduce joint Lipschitz on `univ ×ˢ Ioi 0`, hence ContinuousOn
  have hjoint : ∀ p ∈ univ ×ˢ Ioi (0 : ℝ), ∀ q ∈ univ ×ˢ Ioi (0 : ℝ),
      |u p - u q| ≤ ((K : ℝ) + M) * ‖p - q‖ := by
    rintro ⟨x₁, t₁⟩ ⟨_, ht₁⟩ ⟨x₂, t₂⟩ ⟨_, ht₂⟩
    have hsp : |u (x₁, t₁) - u (x₂, t₁)| ≤ (K : ℝ) * ‖x₁ - x₂‖ :=
      hopfLax_lipschitz_space H hconv hsuper g hgLip hgb x₁ x₂ ht₁
    have htm : |u (x₂, t₁) - u (x₂, t₂)| ≤ M * |t₁ - t₂| := by
      rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · rw [abs_sub_comm, abs_of_neg (sub_neg.mpr hlt), neg_sub]
        exact htime x₂ ht₁ hlt
      · simp
      · rw [abs_of_pos (sub_pos.mpr hgt)]
        exact htime x₂ ht₂ hgt
    have hnx : ‖x₁ - x₂‖ ≤ ‖(x₁, t₁) - (x₂, t₂)‖ := norm_fst_le ((x₁, t₁) - (x₂, t₂))
    have hnt : |t₁ - t₂| ≤ ‖(x₁, t₁) - (x₂, t₂)‖ := by
      simpa only [Prod.snd_sub, Real.norm_eq_abs] using norm_snd_le ((x₁, t₁) - (x₂, t₂))
    calc |u (x₁, t₁) - u (x₂, t₂)|
        = |(u (x₁, t₁) - u (x₂, t₁)) + (u (x₂, t₁) - u (x₂, t₂))| := by ring_nf
      _ ≤ |u (x₁, t₁) - u (x₂, t₁)| + |u (x₂, t₁) - u (x₂, t₂)| := abs_add_le _ _
      _ ≤ (K : ℝ) * ‖x₁ - x₂‖ + M * |t₁ - t₂| := add_le_add hsp htm
      _ ≤ (K : ℝ) * ‖(x₁, t₁) - (x₂, t₂)‖ + M * ‖(x₁, t₁) - (x₂, t₂)‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hnx K.coe_nonneg)
            (mul_le_mul_of_nonneg_left hnt hM_nonneg)
      _ = ((K : ℝ) + M) * ‖(x₁, t₁) - (x₂, t₂)‖ := by ring
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  refine ⟨ε / ((K : ℝ) + M + 1), by positivity, fun q hq hdist => ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hdist
  have h1 := hjoint q hq p hp
  have hpos : 0 < (K : ℝ) + M + 1 := by positivity
  calc |u q - u p|
      ≤ ((K : ℝ) + M) * ‖q - p‖ := h1
    _ ≤ ((K : ℝ) + M + 1) * ‖q - p‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < ((K : ℝ) + M + 1) * (ε / ((K : ℝ) + M + 1)) :=
        mul_lt_mul_of_pos_left hdist hpos
    _ = ε := mul_div_cancel₀ ε hpos.ne'

end Helpers

/-- **The Hopf–Lax formula** (Hopf 1965, Lax 1957; Calder, *Lecture notes on viscosity
solutions*, 2024, §6.2, which defers the full proof to Evans, *Partial Differential Equations*,
Chapter 10). Let `H` be a convex superlinear Hamiltonian on the dual `E*` of a
finite-dimensional real inner product space (`H(p)/‖p‖ → ∞`), `L(v) = sup_p (p v - H(p))` its
Legendre transform, and `g` bounded and Lipschitz. Then
`u(x, t) = inf_y (t L((x - y)/t) + g(y))`
is a viscosity solution of `u_t + H(D_x u) = 0` on `E × (0, ∞)` (the gradient of a function on
`E × ℝ` is a functional `p`, with time component `p (0, 1)` and space component `p ∘ inl`), and
`u(x, t) → g(x)` as `(x', t) → (x, 0)` with `t > 0`. Under these hypotheses `L` and `u` are real
valued. Calder also states that `u` is the unique viscosity solution; uniqueness is not part of
this statement. -/
theorem hopfLax_isViscositySolution (H : (E →L[ℝ] ℝ) → ℝ) (hconv : ConvexOn ℝ univ H)
    (hsuper : Tendsto (fun p => H p / ‖p‖) (cocompact (E →L[ℝ] ℝ)) atTop)
    (g : E → ℝ) (hgLip : ∃ K, LipschitzWith K g) (hgb : ∃ C, ∀ x, |g x| ≤ C) :
    let L : E → ℝ := fun v => ⨆ p : E →L[ℝ] ℝ, (p v - H p)
    let u : E × ℝ → ℝ := fun q => ⨅ y : E, (q.2 * L (q.2⁻¹ • (q.1 - y)) + g y)
    IsViscositySolution (fun _ _ p => p (0, 1) + H (p.comp (ContinuousLinearMap.inl ℝ E ℝ)))
        (univ ×ˢ Ioi 0) u ∧
      ∀ x : E, Tendsto u (𝓝[univ ×ˢ Ioi 0] (x, 0)) (𝓝 (g x)) := by
  intro L u
  obtain ⟨K, hK⟩ := hgLip
  have hH_cont : Continuous H :=
    continuousOn_univ.mp (hconv.continuousOn isOpen_univ)
  have hu_cont : ContinuousOn u (univ ×ˢ Ioi (0 : ℝ)) :=
    hopfLax_continuousOn H hconv hsuper g hK hgb
  have hΩ_open : IsOpen (univ ×ˢ Ioi (0 : ℝ) : Set (E × ℝ)) := isOpen_univ.prod isOpen_Ioi
  refine ⟨⟨⟨hu_cont.upperSemicontinuousOn, ?_⟩, ⟨hu_cont.lowerSemicontinuousOn, ?_⟩⟩, ?_⟩
  · -- Viscosity subsolution
    rintro ⟨x₀, t₀⟩ ⟨_, ht₀⟩ φ hφ hmax
    have hmax_nhds : ∀ᶠ q in 𝓝 (x₀, t₀), u q - φ q ≤ u (x₀, t₀) - φ (x₀, t₀) :=
      hmax.isLocalMax (hΩ_open.mem_nhds ⟨mem_univ _, ht₀⟩)
    let p₀ := fderiv ℝ φ (x₀, t₀)
    let px := p₀.comp (ContinuousLinearMap.inl ℝ E ℝ)
    -- Show p₀ (0, 1) + px v - L v ≤ 0 for every v : E
    have hsub_v : ∀ v : E, p₀ (0, 1) + px v - L v ≤ 0 := fun v => by
      let γ : ℝ → E × ℝ := fun h => (x₀ - h • v, t₀ - h)
      have hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 (x₀, t₀)) := by
        have hcont : Continuous γ :=
          (continuous_const.sub (continuous_id.smul continuous_const)).prodMk
            (continuous_const.sub continuous_id)
        simpa [γ] using (hcont.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto
      have hev_max : ∀ᶠ h in 𝓝[>] (0 : ℝ), u (γ h) - φ (γ h) ≤ u (x₀, t₀) - φ (x₀, t₀) :=
        hγ_tend.eventually hmax_nhds
      have hev_small : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h < t₀ :=
        Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := (0 : ℝ)))
          (eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds ht₀))
      have hev_ineq : ∀ᶠ h in 𝓝[>] (0 : ℝ), (φ (x₀, t₀) - φ (γ h)) / h ≤ L v := by
        filter_upwards [hev_max, hev_small] with h hmax_h ⟨hh_pos, hh_lt⟩
        have hs : 0 < t₀ - h := sub_pos.mpr hh_lt
        have hsemi : u (x₀, t₀) =
            ⨅ z : E, ((t₀ - (t₀ - h)) * L ((t₀ - (t₀ - h))⁻¹ • (x₀ - z)) + u (z, t₀ - h)) :=
          hopfLax_semigroup H hconv hsuper g hgb x₀ hs (by linarith)
        have hbdd_rhs : BddBelow (range fun z : E =>
            (t₀ - (t₀ - h)) * L ((t₀ - (t₀ - h))⁻¹ • (x₀ - z)) + u (z, t₀ - h)) := by
          obtain ⟨C, hC⟩ := hgb
          refine ⟨h * (-H 0) + ((t₀ - h) * (-H 0) - C), ?_⟩
          rintro _ ⟨z, rfl⟩
          have hL1 : -H 0 ≤ L ((t₀ - (t₀ - h))⁻¹ • (x₀ - z)) := by
            have := fenchel_young H hconv hsuper 0 ((t₀ - (t₀ - h))⁻¹ • (x₀ - z))
            simpa [L] using this
          have hu_lb : (t₀ - h) * (-H 0) - C ≤ u (z, t₀ - h) := by
            refine le_ciInf fun y => ?_
            have hL2 : -H 0 ≤ L ((t₀ - h)⁻¹ • (z - y)) := by
              have := fenchel_young H hconv hsuper 0 ((t₀ - h)⁻¹ • (z - y))
              simpa [L] using this
            have hg : -C ≤ g y := (abs_le.mp (hC y)).1
            nlinarith
          have hts_eq : t₀ - (t₀ - h) = h := by ring
          rw [hts_eq] at hL1 ⊢
          nlinarith
        have hle := ciInf_le hbdd_rhs (x₀ - h • v)
        have hts_eq : t₀ - (t₀ - h) = h := by ring
        have hxv : h⁻¹ • (x₀ - (x₀ - h • v)) = v := by
          rw [sub_sub_cancel, smul_smul, inv_mul_cancel₀ hh_pos.ne', one_smul]
        rw [← hsemi, hts_eq, hxv] at hle
        rw [div_le_iff₀ hh_pos]
        dsimp only [γ] at hmax_h
        linarith
      -- Differentiate h ↦ φ (x₀ - h • v, t₀ - h) at h = 0
      have hderiv_γ : HasDerivAt γ (-v, (-1 : ℝ)) 0 := by
        have h1 : HasDerivAt (fun h : ℝ => x₀ - h • v) (-v) 0 := by
          have := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_sub x₀
          simpa using this
        have h2 : HasDerivAt (fun h : ℝ => t₀ - h) (-1 : ℝ) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_sub t₀
        exact h1.prodMk h2
      have hφ_fd : HasFDerivAt φ p₀ (γ 0) := by
        have hγ0 : γ 0 = (x₀, t₀) := by simp [γ]
        rw [hγ0]
        exact ((hφ.differentiable one_ne_zero) (x₀, t₀)).hasFDerivAt
      have hcomp : HasDerivAt (fun h : ℝ => φ (γ h)) (p₀ (-v, (-1 : ℝ))) 0 :=
        hφ_fd.comp_hasDerivAt 0 hderiv_γ
      have hlim : Tendsto (fun h : ℝ => (φ (x₀, t₀) - φ (γ h)) / h)
          (𝓝[>] (0 : ℝ)) (𝓝 (p₀ (v, (1 : ℝ)))) := by
        have hslope := (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
          (nhdsWithin_mono (0 : ℝ) (s := Ioi (0 : ℝ)) (t := ({0} : Set ℝ)ᶜ)
            (fun h hh => ne_of_gt hh))
        have hneg := hslope.neg
        have hp_neg : -p₀ (-v, (-1 : ℝ)) = p₀ (v, (1 : ℝ)) := by
          rw [← map_neg]; congr 1; ext <;> simp
        rw [hp_neg] at hneg
        refine hneg.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with h hh
        simp only [slope_def_field, sub_zero, γ, zero_smul, sub_zero]
        ring
      have hlim_le : p₀ (v, (1 : ℝ)) ≤ L v := le_of_tendsto hlim hev_ineq
      have hsplit : p₀ (v, (1 : ℝ)) = p₀ (0, 1) + px v := by
        have hpair : (v, (1 : ℝ)) = (0, (1 : ℝ)) + (v, (0 : ℝ)) := by ext <;> simp
        conv_lhs => rw [hpair, map_add]
        rfl
      linarith
    -- Pass from `∀ v, p₀ (0, 1) + px v - L v ≤ 0` to `p₀ (0, 1) + H px ≤ 0` via Fenchel–Moreau
    by_contra hpos
    push Not at hpos
    let δ : ℝ := (p₀ (0, 1) + H px) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    obtain ⟨v, hv⟩ := exists_fenchel_moreau_approx H hconv hsuper px hδ
    have hv' : H px - δ ≤ px v - L v := hv
    have h1 := hsub_v v
    dsimp only [δ, p₀, px] at hv' h1 hpos ⊢
    linarith
  · -- Viscosity supersolution
    rintro ⟨x₀, t₀⟩ ⟨_, ht₀⟩ φ hφ hmin
    have hmin_nhds : ∀ᶠ q in 𝓝 (x₀, t₀), u (x₀, t₀) - φ (x₀, t₀) ≤ u q - φ q :=
      hmin.isLocalMin (hΩ_open.mem_nhds ⟨mem_univ _, ht₀⟩)
    let p₀ := fderiv ℝ φ (x₀, t₀)
    by_contra hneg
    push Not at hneg
    let θ : ℝ := -(p₀ (0, 1) + H (p₀.comp (ContinuousLinearMap.inl ℝ E ℝ))) / 2
    have hθ : 0 < θ := by dsimp only [θ, p₀]; linarith
    -- Continuity of q ↦ fderiv φ q (0, 1) + H (fderiv φ q ∘ inl) gives a ball where it is ≤ -θ
    have hFφ_cont : Continuous (fun q : E × ℝ =>
        fderiv ℝ φ q (0, 1) + H ((fderiv ℝ φ q).comp (ContinuousLinearMap.inl ℝ E ℝ))) := by
      have hfd_cont : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
      have h1 : Continuous (fun q : E × ℝ => fderiv ℝ φ q (0, 1)) :=
        (ContinuousLinearMap.apply ℝ ℝ ((0 : E), (1 : ℝ))).continuous.comp hfd_cont
      have h2 : Continuous (fun q : E × ℝ =>
          (fderiv ℝ φ q).comp (ContinuousLinearMap.inl ℝ E ℝ)) :=
        ((ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip
          (ContinuousLinearMap.inl ℝ E ℝ)).continuous.comp hfd_cont
      exact h1.add (hH_cont.comp h2)
    have hFφ_lt : fderiv ℝ φ (x₀, t₀) (0, 1) +
        H ((fderiv ℝ φ (x₀, t₀)).comp (ContinuousLinearMap.inl ℝ E ℝ)) < -θ := by
      dsimp only [p₀, θ]; linarith
    have hev_F : ∀ᶠ q in 𝓝 (x₀, t₀),
        fderiv ℝ φ q (0, 1) + H ((fderiv ℝ φ q).comp (ContinuousLinearMap.inl ℝ E ℝ)) ≤ -θ :=
      (hFφ_cont.continuousAt.eventually (Iio_mem_nhds hFφ_lt)).mono fun _ h => h.le
    obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
      Metric.eventually_nhds_iff.mp (hmin_nhds.and hev_F)
    -- Use superlinearity of L with R = K + 1 to localize near-minimizers in the semigroup infimum
    obtain ⟨B₁, hB₁⟩ := legendre_superlinear H hconv hsuper (by positivity : 0 ≤ (K : ℝ) + 1)
    let R_loc : ℝ := max (L 0 + B₁ + θ / 2) 1
    have hR_pos : 0 < R_loc := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let h : ℝ := min (min (δ / (2 * R_loc)) (δ / 2)) (t₀ / 2)
    have hh_pos : 0 < h :=
      lt_min (lt_min (by positivity) (by positivity)) (half_pos ht₀)
    have hh_lt_t₀ : h < t₀ := by
      have : h ≤ t₀ / 2 := min_le_right _ _
      linarith
    have hh_lt_δ : h < δ := by
      have : h ≤ δ / 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    have hhR_lt_δ : h * R_loc < δ := by
      have h1 : h ≤ δ / (2 * R_loc) := (min_le_left _ _).trans (min_le_left _ _)
      have h2 : h * R_loc ≤ δ / 2 := by
        have := mul_le_mul_of_nonneg_right h1 hR_pos.le
        have hsimp : δ / (2 * R_loc) * R_loc = δ / 2 := by field_simp [hR_pos.ne']
        linarith
      linarith
    have hs : 0 < t₀ - h := sub_pos.mpr hh_lt_t₀
    have hsemi : u (x₀, t₀) =
        ⨅ z : E, ((t₀ - (t₀ - h)) * L ((t₀ - (t₀ - h))⁻¹ • (x₀ - z)) + u (z, t₀ - h)) :=
      hopfLax_semigroup H hconv hsuper g hgb x₀ hs (by linarith)
    have hbdd_rhs : BddBelow (range fun z : E =>
        (t₀ - (t₀ - h)) * L ((t₀ - (t₀ - h))⁻¹ • (x₀ - z)) + u (z, t₀ - h)) := by
      obtain ⟨C, hC⟩ := hgb
      refine ⟨h * (-H 0) + ((t₀ - h) * (-H 0) - C), ?_⟩
      rintro _ ⟨z, rfl⟩
      have hL1 : -H 0 ≤ L ((t₀ - (t₀ - h))⁻¹ • (x₀ - z)) := by
        have := fenchel_young H hconv hsuper 0 ((t₀ - (t₀ - h))⁻¹ • (x₀ - z))
        simpa [L] using this
      have hu_lb : (t₀ - h) * (-H 0) - C ≤ u (z, t₀ - h) := by
        refine le_ciInf fun y => ?_
        have hL2 : -H 0 ≤ L ((t₀ - h)⁻¹ • (z - y)) := by
          have := fenchel_young H hconv hsuper 0 ((t₀ - h)⁻¹ • (z - y))
          simpa [L] using this
        have hg : -C ≤ g y := (abs_le.mp (hC y)).1
        nlinarith
      have hts_eq : t₀ - (t₀ - h) = h := by ring
      rw [hts_eq] at hL1 ⊢
      nlinarith
    -- Pick a near-minimizer z within h * θ / 2 of u (x₀, t₀)
    have hlt_inf : (⨅ z : E, (h * L (h⁻¹ • (x₀ - z)) + u (z, t₀ - h))) <
        u (x₀, t₀) + h * θ / 2 := by
      have hts_eq : t₀ - (t₀ - h) = h := by ring
      have hsemi' : u (x₀, t₀) = ⨅ z : E, (h * L (h⁻¹ • (x₀ - z)) + u (z, t₀ - h)) := by
        simpa only [hts_eq] using hsemi
      rw [← hsemi']
      linarith [mul_pos hh_pos hθ]
    obtain ⟨z, hz_near⟩ := exists_lt_of_ciInf_lt hlt_inf
    -- Prove ‖x₀ - z‖ < δ so the entire segment from (z, t₀ - h) to (x₀, t₀) lies in ball (x₀, t₀) δ
    have hxz_norm : ‖x₀ - z‖ < δ := by
      have hts_eq : t₀ - (t₀ - h) = h := by ring
      have hu_up : u (x₀, t₀) ≤ h * L 0 + u (x₀, t₀ - h) := by
        have hle := ciInf_le hbdd_rhs x₀
        rw [← hsemi] at hle
        simp only [sub_self, smul_zero, hts_eq] at hle
        exact hle
      have hL_lb := hB₁ (h⁻¹ • (x₀ - z))
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh_pos)] at hL_lb
      have hmul : ((K : ℝ) + 1) * ‖x₀ - z‖ - h * B₁ ≤ h * L (h⁻¹ • (x₀ - z)) := by
        have := mul_le_mul_of_nonneg_left hL_lb hh_pos.le
        have hsimp : h * (((K : ℝ) + 1) * (h⁻¹ * ‖x₀ - z‖) - B₁) =
            ((K : ℝ) + 1) * ‖x₀ - z‖ - h * B₁ := by field_simp [hh_pos.ne']
        linarith
      have hsp := hopfLax_lipschitz_space H hconv hsuper g hK hgb x₀ z hs
      have hsp' : u (x₀, t₀ - h) - u (z, t₀ - h) ≤ (K : ℝ) * ‖x₀ - z‖ :=
        (le_abs_self _).trans hsp
      have hle_R : ‖x₀ - z‖ ≤ h * R_loc := by
        have h1 : ‖x₀ - z‖ ≤ h * (L 0 + B₁ + θ / 2) := by linarith
        exact h1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hh_pos.le)
      exact hle_R.trans_lt hhR_lt_δ
    -- Segment γ(τ) = (z + τ • (x₀ - z), (t₀ - h) + τ * h) stays in ball (x₀, t₀) δ for τ ∈ [0, 1]
    let γ : ℝ → E × ℝ := fun τ => (z + τ • (x₀ - z), (t₀ - h) + τ * h)
    have hγ_ball : ∀ τ ∈ Icc (0 : ℝ) 1, dist (γ τ) (x₀, t₀) < δ := fun τ hτ => by
      rw [dist_eq_norm, Prod.norm_def]
      refine max_lt ?_ ?_
      · have h1 : (γ τ).1 - x₀ = -(1 - τ) • (x₀ - z) := by
          dsimp only [γ]
          rw [neg_smul, sub_smul, one_smul]
          abel
        change ‖(γ τ).1 - x₀‖ < δ
        rw [h1, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith [hτ.2])]
        have hle1 : (1 - τ) * ‖x₀ - z‖ ≤ 1 * ‖x₀ - z‖ :=
          mul_le_mul_of_nonneg_right (by linarith [hτ.1]) (norm_nonneg _)
        linarith
      · have h2 : (γ τ).2 - t₀ = -(1 - τ) * h := by dsimp only [γ]; ring
        change ‖(γ τ).2 - t₀‖ < δ
        rw [h2, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by linarith [hτ.2]),
          abs_of_pos hh_pos]
        have hle1 : (1 - τ) * h ≤ 1 * h :=
          mul_le_mul_of_nonneg_right (by linarith [hτ.1]) hh_pos.le
        linarith
    -- Apply MVT to τ ↦ φ (γ τ) on [0, 1]
    have hγ_deriv : ∀ τ : ℝ, HasDerivAt γ (x₀ - z, h) τ := fun τ => by
      have h1 : HasDerivAt (fun s : ℝ => z + s • (x₀ - z)) (x₀ - z) τ := by
        simpa using ((hasDerivAt_id τ).smul_const (x₀ - z)).const_add z
      have h2 : HasDerivAt (fun s : ℝ => (t₀ - h) + s * h) h τ := by
        simpa using ((hasDerivAt_id τ).mul_const h).const_add (t₀ - h)
      exact h1.prodMk h2
    have hcomp_deriv : ∀ τ : ℝ,
        HasDerivAt (fun s : ℝ => φ (γ s)) (fderiv ℝ φ (γ τ) (x₀ - z, h)) τ := fun τ =>
      ((hφ.differentiable one_ne_zero) (γ τ)).hasFDerivAt.comp_hasDerivAt τ (hγ_deriv τ)
    obtain ⟨τ, hτ_mem, hτ_eq⟩ := exists_deriv_eq_slope (fun s : ℝ => φ (γ s)) zero_lt_one
      (fun s _ => (hcomp_deriv s).continuousAt.continuousWithinAt)
      (fun s _ => (hcomp_deriv s).differentiableAt.differentiableWithinAt)
    rw [(hcomp_deriv τ).deriv] at hτ_eq
    have hγ0 : γ 0 = (z, t₀ - h) := by simp [γ]
    have hγ1 : γ 1 = (x₀, t₀) := by simp [γ]
    rw [hγ1, hγ0, sub_zero, div_one] at hτ_eq
    -- Bound φ(x₀, t₀) - φ(z, t₀ - h) using Fenchel–Young and Fφ(γ τ) ≤ -θ
    have hF_τ : fderiv ℝ φ (γ τ) (0, 1) +
        H ((fderiv ℝ φ (γ τ)).comp (ContinuousLinearMap.inl ℝ E ℝ)) ≤ -θ :=
      (hδ_ball (hγ_ball τ (Ioo_subset_Icc_self hτ_mem))).2
    have hsplit_τ : fderiv ℝ φ (γ τ) (x₀ - z, h) =
        h * (fderiv ℝ φ (γ τ) (0, 1) +
          ((fderiv ℝ φ (γ τ)).comp (ContinuousLinearMap.inl ℝ E ℝ)) (h⁻¹ • (x₀ - z))) := by
      have hpair : (x₀ - z, h) = h • ((0 : E), (1 : ℝ)) + h • (h⁻¹ • (x₀ - z), (0 : ℝ)) := by
        ext
        · simp [smul_smul, mul_inv_cancel₀ hh_pos.ne']
        · simp
      conv_lhs => rw [hpair, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rw [mul_add]
      rfl
    have hfy_τ := fenchel_young H hconv hsuper
      ((fderiv ℝ φ (γ τ)).comp (ContinuousLinearMap.inl ℝ E ℝ)) (h⁻¹ • (x₀ - z))
    have hφ_diff : φ (x₀, t₀) - φ (z, t₀ - h) ≤ h * (-θ + L (h⁻¹ • (x₀ - z))) := by
      rw [← hτ_eq, hsplit_τ]
      refine mul_le_mul_of_nonneg_left ?_ hh_pos.le
      linarith
    -- Combine with the local minimum inequality at (z, t₀ - h) ∈ ball (x₀, t₀) δ
    have hmin_z : u (x₀, t₀) - φ (x₀, t₀) ≤ u (z, t₀ - h) - φ (z, t₀ - h) := by
      have h0 := hγ_ball 0 (left_mem_Icc.mpr zero_le_one)
      rw [hγ0] at h0
      exact (hδ_ball h0).1
    linarith [mul_pos hh_pos hθ]
  · -- Initial condition: u(x', t) → g(x) as (x', t) → (x, 0) with t > 0
    intro x
    obtain ⟨B, hB⟩ := legendre_superlinear H hconv hsuper K.coe_nonneg
    have hbound : ∀ q ∈ univ ×ˢ Ioi (0 : ℝ),
        g q.1 - q.2 * B ≤ u q ∧ u q ≤ g q.1 + q.2 * L 0 := by
      rintro ⟨x', t⟩ ⟨_, ht⟩
      have hbdd := bddBelow_hopfLax H hconv hsuper g hgb x' ht
      constructor
      · refine le_ciInf fun y => ?_
        have hL := hB (t⁻¹ • (x' - y))
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)] at hL
        have hmul : (K : ℝ) * ‖x' - y‖ - t * B ≤ t * L (t⁻¹ • (x' - y)) := by
          have := mul_le_mul_of_nonneg_left hL ht.le
          have hsimp : t * ((K : ℝ) * (t⁻¹ * ‖x' - y‖) - B) =
              (K : ℝ) * ‖x' - y‖ - t * B := by field_simp [ht.ne']
          linarith
        have hgl : g x' - g y ≤ (K : ℝ) * ‖x' - y‖ := by
          have := hK.dist_le_mul x' y
          rw [Real.dist_eq, dist_eq_norm] at this
          exact (le_abs_self _).trans this
        linarith
      · have hle := ciInf_le hbdd x'
        simp only [sub_self, smul_zero] at hle
        linarith
    have hlo_tend : Tendsto (fun q : E × ℝ => g q.1 - q.2 * B)
        (𝓝[univ ×ˢ Ioi (0 : ℝ)] (x, 0)) (𝓝 (g x)) := by
      have hcont : Continuous (fun q : E × ℝ => g q.1 - q.2 * B) :=
        (hK.continuous.comp continuous_fst).sub (continuous_snd.mul continuous_const)
      simpa using (hcont.continuousWithinAt (s := univ ×ˢ Ioi (0 : ℝ)) (x := (x, 0))).tendsto
    have hhi_tend : Tendsto (fun q : E × ℝ => g q.1 + q.2 * L 0)
        (𝓝[univ ×ˢ Ioi (0 : ℝ)] (x, 0)) (𝓝 (g x)) := by
      have hcont : Continuous (fun q : E × ℝ => g q.1 + q.2 * L 0) :=
        (hK.continuous.comp continuous_fst).add (continuous_snd.mul continuous_const)
      simpa using (hcont.continuousWithinAt (s := univ ×ˢ Ioi (0 : ℝ)) (x := (x, 0))).tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend hhi_tend
      (eventually_nhdsWithin_of_forall fun q hq => (hbound q hq).1)
      (eventually_nhdsWithin_of_forall fun q hq => (hbound q hq).2)

end MathlibExt.Analysis.ViscositySolutionWanted
