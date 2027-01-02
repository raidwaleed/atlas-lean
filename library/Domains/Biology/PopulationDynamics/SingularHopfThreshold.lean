/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.SingularHopfSeparatrix
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.ODE.Basic
public import MathlibExt.Analysis.ODE.LienardCriticalArc
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separatrix criterion for large-amplitude oscillations near a singular Hopf bifurcation

Sadhu studies one prey and two competing predators on two time scales. Near a folded saddle-node
of type II the system is locally equivalent to the three-dimensional normal form

`u' = v + u²/2 + δ(αu + F₁₃uw + F₁₁₁u³/6)`, `v' = -u`, `w' = δ(H₃w + H₁₁u²/2)`,

in which `α` unfolds the singular Hopf bifurcation and `F₁₃, F₁₁₁, H₃, H₁₁` are explicit in the
ecological parameters; `normalFormJet` is that field, the source's normal form without its `O(δ²)`
remainder. Freezing `w = λ` gives the planar fast system `u' = v + f_{λ,δ}(u)`, `v' = -u` of
`planarField`, with the cubic `f_{λ,δ}` of `frozenDrift`, whose linearisation at the origin has
trace `δ(α + F₁₃λ)`, so that the frozen Hopf value is exactly `lamH = -α/F₁₃` (the source's
`λ_H(α) = -α/F₁₃ + O(δ)`, whose remainder comes from the terms dropped here).

A planar orbit from `(0, v_λ)` with `v_λ > 0` is a graph `v = q(u)` until `u'` first vanishes:
`LienardFirstArc.IsFirstArc` says that `q` solves the orbital equation `q' = -u/(q + f_{λ,δ})` on
such an arc `[0, U]`. The arc is `IsTypeIArc` (small amplitude) when `q'` is monotone on it and
`IsTypeIIArc` (large amplitude) when `q'` has two local extrema there, and `vStar` is the critical
threshold `v*_α(λ)`, whose orbit is the separatrix between the two. In three dimensions,
`IsTypeIIOscillation` says that the trajectory leaves the region `Omega` and, during the same
excursion, crosses the inflection surface `inflectionSurface` outwards, the outward direction
being that of increasing `v - v_-^w(u)`, whose gradient is the surface's normal.

## The threshold

A formula `v*_α(λ) = sup {v_λ > 0 : q'' < 0 on the first arc}` over all heights gives no
threshold: for `F₁₁₁ < 0` every sufficiently high first arc has `q'' < 0` throughout as well
(`highFirstArcs_concave`), so this supremum is infinite (`sSup_all_concaveHeights`). The slope
`f'_{λ,δ}` exceeds `2` only on a bounded interval around `u* = -1/(δF₁₁₁)`, and high arcs pass
over the inflection curve there. The separatrix belongs to the heights next to `0`: `vStar` is the
supremum of the initial interval of heights from which a first arc starts and has `q'' < 0`
throughout. It lies within `O(δ)` of `1`, where the singular canard crosses the `v`-axis
(`abs_vStar_sub_one_le`).

## Main results

* `separatrix_tangent_inflection`: the page's lemma (i), the separatrix is tangent to the
  inflection curve at `u = -1/(δF₁₁₁)`.
* `vStar_strictAntiOn`: the page's lemma (ii), the threshold decreases in `λ` and in `α`.
* `abs_vStar_sub_one_le`: the threshold is local to the canard.
* `isTypeIIArc_iff`: every first arc is of exactly one type, and it is of Type II exactly if it
  starts above the threshold and below a second, upper height, above which the arcs pass over the
  whole inflection curve.
* `disjoint_inflectionSurface_Omega`, `isTypeIIOscillation_iff_of_mem_Omega`: for small `δ` the
  inflection surface lies outside `Omega`, so a trajectory that starts in `Omega` and crosses the
  surface outwards has left `Omega` in the same excursion.

## The early-warning criterion

`EarlyWarningCriterion` is the property that the page's theorem is about: a trajectory makes a
large-amplitude oscillation exactly when it crosses the half-plane `u = 0` above the threshold of
its current slow level, that level being above `λ_c(α)`. It is a definition; nothing is proved
about it here. The thresholds `α_c`, `α_s` and `λ_c` of the theorem are the ones the page
describes rather than computes: the largest unfolding value whose planar orbits miss the singular
canard (`CanardFree`), the bound below which the Hopf cycle stays the unique attractor, and the
level at which the separatrix closes into a periodic orbit (`IsClosingLevel`).

Source: Susmita Sadhu, "Analysis of long-term transients and detection of early warning signs of
major population changes in a two-timescale ecosystem", Journal of Mathematical Biology 85 (2022),
https://doi.org/10.1007/s00285-022-01805-4; preprint arXiv:2105.09411 (2021),
https://doi.org/10.48550/arXiv.2105.09411, Section 2, Theorem 3.1, Section 3.3, Lemmas 3.1 and 3.2
and Theorem 3.3, whose numbering these statements follow. The proofs are derived here.
-/

@[expose] public section

namespace SingularHopfSeparatrix

open Set Filter Topology LienardFirstArc

noncomputable section

/-! ### The frozen drift and its slope -/

/-- The slope `f'(u) = δ(α + F₁₃λ) + u + (δF₁₁₁/2)u²` of the frozen drift, see
`deriv_frozenDrift`. -/
def frozenDriftDeriv (δ α F₁₃ F₁₁₁ lam u : ℝ) : ℝ :=
  δ * (α + F₁₃ * lam) + u + (δ * F₁₁₁ / 2) * u ^ 2

/-- `frozenDriftDeriv` is the derivative of `frozenDrift` in `u`. -/
theorem deriv_frozenDrift (δ α F₁₃ F₁₁₁ lam : ℝ) :
    deriv (frozenDrift δ α F₁₃ F₁₁₁ lam) = frozenDriftDeriv δ α F₁₃ F₁₁₁ lam :=
  funext fun u => (hasDerivAt_frozenDrift δ α F₁₃ F₁₁₁ lam u).deriv

private lemma differentiable_frozenDrift (δ α F₁₃ F₁₁₁ lam : ℝ) :
    Differentiable ℝ (frozenDrift δ α F₁₃ F₁₁₁ lam) :=
  fun u => (hasDerivAt_frozenDrift δ α F₁₃ F₁₁₁ lam u).differentiableAt

private lemma continuous_deriv_frozenDrift (δ α F₁₃ F₁₁₁ lam : ℝ) :
    Continuous (deriv (frozenDrift δ α F₁₃ F₁₁₁ lam)) := by
  rw [deriv_frozenDrift]
  unfold frozenDriftDeriv
  fun_prop

@[simp]
private lemma frozenDrift_zero (δ α F₁₃ F₁₁₁ lam : ℝ) : frozenDrift δ α F₁₃ F₁₁₁ lam 0 = 0 := by
  simp [frozenDrift]

/-- The frozen drift, its slope and every notion built from them depend on the unfolding `α` and
the level `λ` only through `α + F₁₃λ`. -/
theorem frozenDrift_congr {α α' F₁₃ lam lam' : ℝ} (h : α + F₁₃ * lam = α' + F₁₃ * lam')
    (δ F₁₁₁ : ℝ) : frozenDrift δ α F₁₃ F₁₁₁ lam = frozenDrift δ α' F₁₃ F₁₁₁ lam' := by
  funext u
  simp only [frozenDrift, h]

/-- For `δ > 0` and `F₁₁₁ < 0` the frozen drift tends to `-∞` to the right. -/
theorem tendsto_frozenDrift_atTop {δ F₁₁₁ : ℝ} (hδ : 0 < δ) (hF : F₁₁₁ < 0) (α F₁₃ lam : ℝ) :
    Tendsto (frozenDrift δ α F₁₃ F₁₁₁ lam) atTop atBot := by
  set a := δ * (α + F₁₃ * lam) with ha
  set b := -(δ * F₁₁₁ / 6) with hb
  have hb0 : 0 < b := by rw [hb]; nlinarith [mul_neg_of_pos_of_neg hδ hF]
  refine tendsto_atBot_mono' atTop ?_ tendsto_neg_atTop_atBot
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ((|a| + 3 / 2) / b)] with u h1 h2
  rw [div_le_iff₀ hb0] at h2
  have he : frozenDrift δ α F₁₃ F₁₁₁ lam u = a * u + u ^ 2 / 2 - b * u ^ 3 := by
    rw [frozenDrift, ha, hb]; ring
  rw [he]
  have h3 : (|a| + 3 / 2) * u ≤ u * b * u := mul_le_mul_of_nonneg_right h2 (by linarith)
  have h4 : a ≤ |a| * u := (le_abs_self a).trans (le_mul_of_one_le_right (abs_nonneg a) h1)
  have h5 : a + 1 + u / 2 ≤ b * u ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h5 (show 0 ≤ u by linarith)]

/-- The slope of the frozen drift, for `δF₁₁₁ ≠ 0`, is `M + (δF₁₁₁/2)(u - u*)²` with
`u* = -1/(δF₁₁₁)` and `M = δ(α + F₁₃λ) - 1/(2δF₁₁₁)`. -/
theorem frozenDriftDeriv_eq {δ F₁₁₁ : ℝ} (hδ : δ ≠ 0) (hF : F₁₁₁ ≠ 0) (α F₁₃ lam u : ℝ) :
    frozenDriftDeriv δ α F₁₃ F₁₁₁ lam u =
      δ * (α + F₁₃ * lam) - 1 / (2 * δ * F₁₁₁) + δ * F₁₁₁ / 2 * (u - -1 / (δ * F₁₁₁)) ^ 2 := by
  unfold frozenDriftDeriv
  field_simp
  ring

/-- The abscissa `u* = -1/(δF₁₁₁)`, at which the slope of the frozen drift is largest. -/
private lemma peak_pos {δ F₁₁₁ : ℝ} (hδ : 0 < δ) (hF : F₁₁₁ < 0) : 0 < -1 / (δ * F₁₁₁) :=
  div_pos_of_neg_of_neg (by norm_num) (mul_neg_of_pos_of_neg hδ hF)

section Peak

variable {δ F₁₁₁ : ℝ} (hδ : 0 < δ) (hF : F₁₁₁ < 0) (α F₁₃ lam : ℝ)
include hδ hF

private lemma deriv_peak : deriv (frozenDrift δ α F₁₃ F₁₁₁ lam) (-1 / (δ * F₁₁₁)) =
    δ * (α + F₁₃ * lam) - 1 / (2 * δ * F₁₁₁) := by
  rw [deriv_frozenDrift, frozenDriftDeriv_eq hδ.ne' hF.ne]
  simp

private lemma deriv_lt_peak {u : ℝ} (hu : u ≠ -1 / (δ * F₁₁₁)) :
    deriv (frozenDrift δ α F₁₃ F₁₁₁ lam) u <
      deriv (frozenDrift δ α F₁₃ F₁₁₁ lam) (-1 / (δ * F₁₁₁)) := by
  rw [deriv_peak hδ hF, deriv_frozenDrift, frozenDriftDeriv_eq hδ.ne' hF.ne]
  have h1 : 0 < (u - -1 / (δ * F₁₁₁)) ^ 2 := by
    have := sub_ne_zero.2 hu
    positivity
  nlinarith [mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hδ hF) h1]

private lemma monotoneOn_slope :
    MonotoneOn (deriv (frozenDrift δ α F₁₃ F₁₁₁ lam)) (Icc 0 (-1 / (δ * F₁₁₁))) := by
  intro x hx y hy hxy
  rw [deriv_frozenDrift, frozenDriftDeriv_eq hδ.ne' hF.ne, frozenDriftDeriv_eq hδ.ne' hF.ne]
  have h1 : (y - -1 / (δ * F₁₁₁)) ^ 2 ≤ (x - -1 / (δ * F₁₁₁)) ^ 2 := by
    nlinarith [hx.2, hy.2]
  nlinarith [mul_neg_of_pos_of_neg hδ hF]

private lemma antitoneOn_slope :
    AntitoneOn (deriv (frozenDrift δ α F₁₃ F₁₁₁ lam)) (Ici (-1 / (δ * F₁₁₁))) := by
  intro x hx y hy hxy
  rw [deriv_frozenDrift, frozenDriftDeriv_eq hδ.ne' hF.ne, frozenDriftDeriv_eq hδ.ne' hF.ne]
  rw [mem_Ici] at hx hy
  have h1 : (x - -1 / (δ * F₁₁₁)) ^ 2 ≤ (y - -1 / (δ * F₁₁₁)) ^ 2 := by
    nlinarith
  nlinarith [mul_neg_of_pos_of_neg hδ hF]

end Peak

/-! ### The Hopf level and the inflection curve -/

/-- The Hopf value `λ_H = -α/F₁₃` of the frozen planar system: the trace of its linearisation at
the origin is `δ(α + F₁₃λ)`, which vanishes there. -/
def lamH (α F₁₃ : ℝ) : ℝ := -α / F₁₃

/-- The trace of the linearisation at the origin vanishes at the Hopf level. -/
theorem deriv_frozenDrift_lamH {F₁₃ : ℝ} (hF₁₃ : F₁₃ ≠ 0) (δ α F₁₁₁ : ℝ) :
    deriv (frozenDrift δ α F₁₃ F₁₁₁ (lamH α F₁₃)) 0 = 0 := by
  rw [deriv_frozenDrift, frozenDriftDeriv, lamH, mul_div_cancel₀ _ hF₁₃]
  simp

/-- For `F₁₃ > 0` the levels above `λ_H` are those at which `α + F₁₃λ > 0`. -/
theorem lamH_lt_iff {F₁₃ : ℝ} (hF₁₃ : 0 < F₁₃) {α lam : ℝ} :
    lamH α F₁₃ < lam ↔ 0 < α + F₁₃ * lam := by
  rw [lamH, div_lt_iff₀ hF₁₃]
  constructor <;> intro h <;> linarith

/-- The branch `v_-^λ(u) = (-2f + uf' - √(u²(f'² - 4)))/2` of the inflection curve of the frozen
planar system, with `f = f_{λ,δ}` and `f' = f'_{λ,δ}` at `u`. -/
def vMinus (δ α F₁₃ F₁₁₁ lam u : ℝ) : ℝ :=
  (-2 * frozenDrift δ α F₁₃ F₁₁₁ lam u + u * frozenDriftDeriv δ α F₁₃ F₁₁₁ lam u -
      √(u ^ 2 * (frozenDriftDeriv δ α F₁₃ F₁₁₁ lam u ^ 2 - 4))) / 2

/-- For `u ≥ 0`, on `v_-^λ(u)` the speed `v + f_{λ,δ}(u)` is `u` times the smaller root of
`r + 1/r = f'_{λ,δ}(u)`. -/
theorem vMinus_eq {u : ℝ} (hu : 0 ≤ u) (δ α F₁₃ F₁₁₁ lam : ℝ) :
    vMinus δ α F₁₃ F₁₁₁ lam u =
      lowerRatio (frozenDriftDeriv δ α F₁₃ F₁₁₁ lam u) * u - frozenDrift δ α F₁₃ F₁₁₁ lam u := by
  rw [vMinus, lowerRatio, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu]
  ring

/-- Where `f'_{λ,δ}(u*) > 2` at the abscissa `u* = -1/(δF₁₁₁) > 0`, the branch `v_-^λ` has slope
`-1/r` there, `r` the smaller root of `r + 1/r = f'_{λ,δ}(u*)`. -/
private lemma hasDerivAt_vMinus {δ F₁₁₁ : ℝ} (hδ : 0 < δ) (hF : F₁₁₁ < 0) {α F₁₃ lam : ℝ}
    (h₂ : 2 < frozenDriftDeriv δ α F₁₃ F₁₁₁ lam (-1 / (δ * F₁₁₁))) :
    HasDerivAt (vMinus δ α F₁₃ F₁₁₁ lam)
      (-(1 / lowerRatio (frozenDriftDeriv δ α F₁₃ F₁₁₁ lam (-1 / (δ * F₁₁₁)))))
      (-1 / (δ * F₁₁₁)) := by
  set c := -1 / (δ * F₁₁₁) with hc
  have hc0 : 0 < c := peak_pos hδ hF
  set M := frozenDriftDeriv δ α F₁₃ F₁₁₁ lam c with hM
  have hf := hasDerivAt_frozenDrift δ α F₁₃ F₁₁₁ lam c
  have hf' : HasDerivAt (frozenDriftDeriv δ α F₁₃ F₁₁₁ lam) 0 c := by
    have h1 := (((hasDerivAt_id c).const_add (δ * (α + F₁₃ * lam))).add
      (((hasDerivAt_id c).pow 2).const_mul (δ * F₁₁₁ / 2)))
    refine h1.congr_deriv ?_
    have hδ0 := hδ.ne'
    have hF0 := hF.ne
    simp only [id_eq, hc, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
    ring
  have hpos : 0 < c ^ 2 * (M ^ 2 - 4) := by
    have : 0 < M ^ 2 - 4 := by nlinarith
    positivity
  have hs := (((hasDerivAt_id c).pow 2).mul ((hf'.pow 2).sub_const 4)).sqrt (by
    simpa using hpos.ne')
  have hv := (((hf.const_mul (-2)).add ((hasDerivAt_id c).mul hf')).sub hs).div_const 2
  refine hv.congr_deriv ?_
  have hsq : √(c ^ 2 * (M ^ 2 - 4)) = c * √(M ^ 2 - 4) := by
    rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc0.le]
  have hS0 : 0 < √(M ^ 2 - 4) := Real.sqrt_pos.2 (by nlinarith)
  have hS2 : √(M ^ 2 - 4) ^ 2 = M ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  have hr := lowerRatio_pos h₂
  have hinv : 1 / lowerRatio M = (M + √(M ^ 2 - 4)) / 2 := by
    rw [div_eq_iff hr.ne']
    unfold lowerRatio
    nlinarith
  rw [hinv]
  have hM' : δ * (α + F₁₃ * lam) + c + δ * F₁₁₁ / 2 * c ^ 2 = M := rfl
  simp only [Pi.pow_apply, Pi.mul_apply, id_eq, ← hM, hM', hsq, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one]
  field_simp
  linear_combination hS2

/-! ### The critical threshold -/

/-- The critical threshold `v*_α(λ)`, whose orbit is the separatrix between the two types of
planar orbit: the supremum of the heights `v > 0` such that from every height in `(0, v]` there
starts a first arc, and one with `q'' < 0` throughout its interior. So it is the upper end of the
interval of heights next to `0` with such arcs (`concaveHeights_eq_Ioo`); the supremum over all
heights with such an arc is infinite (`sSup_all_concaveHeights`).

Sources: the supremum over all heights is (15) in S. Sadhu, arXiv:2105.09411v1; the restriction to
the heights next to `0` is made here. -/
def vStar (δ α F₁₃ F₁₁₁ lam : ℝ) : ℝ :=
  sSup {v : ℝ | 0 < v ∧ ∀ y ∈ Ioc 0 v, ∃ (q : ℝ → ℝ) (U : ℝ),
    IsFirstArc (frozenDrift δ α F₁₃ F₁₁₁ lam) q U ∧ q 0 = y ∧
      ∀ u ∈ Ioo 0 U, deriv (deriv q) u < 0}

/-- For `δ > 0` and `F₁₁₁ < 0` a first arc of the frozen planar system starts from every positive
height. -/
theorem exists_frozenFirstArc {δ F₁₁₁ : ℝ} (hδ : 0 < δ) (hF : F₁₁₁ < 0) (α F₁₃ lam : ℝ) {v : ℝ}
    (hv : 0 < v) : ∃ (q : ℝ → ℝ) (U : ℝ),
      IsFirstArc (frozenDrift δ α F₁₃ F₁₁₁ lam) q U ∧ q 0 = v :=
  exists_firstArc (differentiable_frozenDrift δ α F₁₃ F₁₁₁ lam).continuous
    (tendsto_frozenDrift_atTop hδ hF α F₁₃ lam) (by simpa using hv)

/-- For `δ > 0` and `F₁₁₁ < 0` the supremum of **all** positive heights whose first arc has
`q'' < 0` throughout is infinite: the set is unbounded, and Lean's real `sSup` of it is `0`. No
first arc starts at `0`, and a threshold that is `0` at every level doesn't decrease; this is why
`vStar` takes only the heights next to `0`.
Sources: derived here for the unrestricted set in S. Sadhu, arXiv:2105.09411v1, (15). -/
theorem sSup_all_concaveHeights {δ F₁₁₁ : ℝ} (hδ : 0 < δ) (hF : F₁₁₁ < 0) (α F₁₃ lam : ℝ) :
    ¬ BddAbove {v : ℝ | 0 < v ∧ ∃ (q : ℝ → ℝ) (U : ℝ),
      IsFirstArc (frozenDrift δ α F₁₃ F₁₁₁ lam) q U ∧ q 0 = v ∧
        ∀ u ∈ Ioo 0 U, deriv (deriv q) u < 0} ∧
    sSup {v : ℝ | 0 < v ∧ ∃ (q : ℝ → ℝ) (U : ℝ),
      IsFirstArc (frozenDrift δ α F₁₃ F₁₁₁ lam) q U ∧ q 0 = v ∧
        ∀ u ∈ Ioo 0 U, deriv (deriv q) u < 0} = 0 := by
  have h := not_bddAbove_concaveHeights hδ hF α F₁₃ lam
    fun v hv => exists_frozenFirstArc hδ hF α F₁₃ lam hv
  exact ⟨h, Real.sSup_of_not_bddAbove h⟩

/-- The supremum over **all** positive heights `v` such that every first arc starting at `v` has
`q'' < 0` throughout its interior, for arbitrary real parameters. It tests `v` alone: it does not
ask that a first arc start at `v`, and it does not test the smaller heights. It is not the
separatrix height `vStar`. Since first arcs from one height coincide, for `δ > 0` and `F₁₁₁ < 0`
the set contains the unbounded set of `sSup_all_concaveHeights`, and Lean's real `sSup` of it is
`0`.

Source: derived here, as a comparison for `vStar`. -/
def supAllHeights (δ α F₁₃ F₁₁₁ lam : ℝ) : ℝ :=
  sSup {v : ℝ | 0 < v ∧ ∀ (U : ℝ) (q : ℝ → ℝ),
    IsFirstArc (frozenDrift δ α F₁₃ F₁₁₁ lam) q U → q 0 = v →
      ∀ u ∈ Ioo 0 U, deriv (deriv q) u < 0}

/-- The first arc with speed `t u*` at `u* = -1/(δF₁₁₁)`. -/
private lemma exists_arc_ratio {δ F₁₁₁ : ℝ} (hδ : 0 < δ) (hF : F₁₁₁ < 0) {α F₁₃ lam : ℝ}
    (h₀ : δ * (α + F₁₃ * lam) < 2) {t : ℝ} (ht : 0 < t) : ∃ (q : ℝ → ℝ) (U : ℝ),
    IsFirstArc (frozenDrift δ α F₁₃ F₁₁₁ lam) q U ∧ -1 / (δ * F₁₁₁) ∈ Ioo 0 U ∧
      q (-1 / (δ * F₁₁₁)) + frozenDrift δ α F₁₃ F₁₁₁ lam (-1 / (δ * F₁₁₁)) =
        t * (-1 / (δ * F₁₁₁)) := by
  have hc := peak_pos hδ hF
  obtain ⟨q, U, hq, hU, hqc⟩ := exists_firstArc_through
    (differentiable_frozenDrift δ α F₁₃ F₁₁₁ lam) (continuous_deriv_frozenDrift δ α F₁₃ F₁₁₁ lam)
    (tendsto_frozenDrift_atTop hδ hF α F₁₃ lam) (by
      rw [deriv_frozenDrift, frozenDriftDeriv]
      simpa using h₀) hc.le
    (v₀ := t * (-1 / (δ * F₁₁₁)) - frozenDrift δ α F₁₃ F₁₁₁ lam (-1 / (δ * F₁₁₁)))
    (by rw [sub_add_cancel]; exact mul_pos ht hc)
  exact ⟨q, U, hq, ⟨hc, hU⟩, by rw [hqc, sub_add_cancel]⟩

section Threshold

variable {δ F₁₁₁ : ℝ} (hδ : 0 < δ) (hF : F₁₁₁ < 0) {α F₁₃ lam : ℝ}
  (h₀ : δ * (α + F₁₃ * lam) < 2) (h₂ : 2 < δ * (α + F₁₃ * lam) - 1 / (2 * δ * F₁₁₁))
include hδ hF h₀ h₂

/-- The separatrix, with its height `v*_α(λ)` and its speed at `u* = -1/(δF₁₁₁)`. -/
private lemma exists_separatrix : ∃ (q : ℝ → ℝ) (U : ℝ),
    IsFirstArc (frozenDrift δ α F₁₃ F₁₁₁ lam) q U ∧ -1 / (δ * F₁₁₁) ∈ Ioo 0 U ∧
      q (-1 / (δ * F₁₁₁)) + frozenDrift δ α F₁₃ F₁₁₁ lam (-1 / (δ * F₁₁₁)) =
        lowerRatio (deriv (frozenDrift δ α F₁₃ F₁₁₁ lam) (-1 / (δ * F₁₁₁))) *
          (-1 / (δ * F₁₁₁)) ∧
      q 0 = vStar δ α F₁₃ F₁₁₁ lam ∧ 0 < q 0 ∧
      {v : ℝ | 0 < v ∧ ∀ y ∈ Ioc 0 v, ∃ (p : ℝ → ℝ) (V : ℝ),
        IsFirstArc (frozenDrift δ α F₁₃ F₁₁₁ lam) p V ∧ p 0 = y ∧
          ∀ u ∈ Ioo 0 V, deriv (deriv p) u < 0} = Ioo 0 (q 0) := by
  obtain ⟨q, U, hq, hU, hqc, -, hset⟩ := exists_criticalArc
    (differentiable_frozenDrift δ α F₁₃ F₁₁₁ lam) (continuous_deriv_frozenDrift δ α F₁₃ F₁₁₁ lam)
    (tendsto_frozenDrift_atTop hδ hF α F₁₃ lam)
    (by rw [deriv_frozenDrift, frozenDriftDeriv]; simpa using h₀) (peak_pos hδ hF)
    (monotoneOn_slope hδ hF α F₁₃ lam) (fun u _ hu => deriv_lt_peak hδ hF α F₁₃ lam hu)
    (by rwa [deriv_peak hδ hF])
  have hq0 : 0 < q 0 := by simpa using hq.speed_pos 0 ⟨le_rfl, hq.turn_pos⟩
  simp only [frozenDrift_zero, add_zero, neg_zero] at hset
  exact ⟨q, U, hq, hU, hqc, by rw [vStar, hset, csSup_Ioo hq0], hq0, hset⟩

/-- The critical threshold is positive as soon as the origin is no unstable node of the frozen
planar system (`δ(α + F₁₃λ) < 2`) and the inflection curve isn't empty
(`δ(α + F₁₃λ) - 1/(2δF₁₁₁) > 2`). Both hold for all small `δ > 0`. -/
theorem vStar_pos : 0 < vStar δ α F₁₃ F₁₁₁ lam := by
  obtain ⟨q, U, -, -, -, h, hpos, -⟩ := exists_separatrix hδ hF h₀ h₂
  rwa [← h]

/-- Under the same conditions the heights `v > 0` such that from every height in `(0, v]` there
starts a first arc with `q'' < 0` throughout are exactly those below the critical threshold. So
they form a bounded interval next to `0`, and `v*_α(λ)` is its upper end. -/
theorem concaveHeights_eq_Ioo : {v : ℝ | 0 < v ∧ ∀ y ∈ Ioc 0 v, ∃ (q : ℝ → ℝ) (U : ℝ),
    IsFirstArc (frozenDrift δ α F₁₃ F₁₁₁ lam) q U ∧ q 0 = y ∧
      ∀ u ∈ Ioo 0 U, deriv (deriv q) u < 0} = Ioo 0 (vStar δ α F₁₃ F₁₁₁ lam) := by
  obtain ⟨q, U, -, -, -, h, -, hset⟩ := exists_separatrix hδ hF h₀ h₂
  rw [hset, h]

/-- **The separatrix is tangent to the inflection curve**, at fixed `δ`. Let `δ > 0`, `F₁₁₁ < 0`,
`δ(α + F₁₃λ) < 2` and `δ(α + F₁₃λ) - 1/(2δF₁₁₁) > 2`. On the first arc from the critical threshold
`v*_α(λ)` the point with abscissa `u* = -1/(δF₁₁₁)` lies before the turn, and there the arc meets
the branch `v_-^λ` of the inflection curve with the same value and the same slope. The proof is
derived here.

Source: Sadhu (2021), Lemma 3.1. -/
theorem separatrix_tangent_inflection_of_lt {q : ℝ → ℝ} {U : ℝ}
    (hq : IsFirstArc (frozenDrift δ α F₁₃ F₁₁₁ lam) q U) (hq0 : q 0 = vStar δ α F₁₃ F₁₁₁ lam) :
    -1 / (δ * F₁₁₁) ∈ Ioo 0 U ∧
      q (-1 / (δ * F₁₁₁)) = vMinus δ α F₁₃ F₁₁₁ lam (-1 / (δ * F₁₁₁)) ∧
      deriv q (-1 / (δ * F₁₁₁)) = deriv (vMinus δ α F₁₃ F₁₁₁ lam) (-1 / (δ * F₁₁₁)) := by
  have hc := peak_pos hδ hF
  obtain ⟨p, V, hp, hV, hpc, hp0, -, -⟩ := exists_separatrix hδ hF h₀ h₂
  obtain ⟨rfl, heq⟩ := hq.unique (differentiable_frozenDrift δ α F₁₃ F₁₁₁ lam).continuous hp
    ⟨le_rfl, hq.turn_pos⟩ hp.turn_pos (hq0.trans hp0.symm)
  rw [← heq (Ioo_subset_Icc_self hV)] at hpc
  rw [deriv_frozenDrift] at hpc
  have h₂' : 2 < frozenDriftDeriv δ α F₁₃ F₁₁₁ lam (-1 / (δ * F₁₁₁)) := by
    rw [← deriv_frozenDrift, deriv_peak hδ hF]; exact h₂
  have hr := lowerRatio_pos h₂'
  refine ⟨hV, ?_, ?_⟩
  · rw [vMinus_eq hc.le, ← hpc]
    ring
  · rw [(hasDerivAt_vMinus hδ hF h₂').deriv, hq.deriv_eq hV, hpc]
    have key : ∀ {x r : ℝ}, x ≠ 0 → r ≠ 0 → -x / (r * x) = -(1 / r) := by
      intro x r hx hr
      field_simp
    exact key hc.ne' hr.ne'

end Threshold

/-- For small `δ > 0`, uniformly for `0 < α + F₁₃λ ≤ A`, the origin is no unstable node and the
inflection curve isn't empty. -/
private lemma exists_small {F₁₁₁ A : ℝ} (hF : F₁₁₁ < 0) (hA : 0 < A) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ μ, 0 < μ → μ ≤ A →
      δ * μ < 2 ∧ 2 < δ * μ - 1 / (2 * δ * F₁₁₁) := by
  refine ⟨min (2 / A) (-1 / (4 * F₁₁₁)), lt_min (by positivity)
    (div_pos_of_neg_of_neg (by norm_num) (by linarith)), fun δ hδ μ hμ hμA => ⟨?_, ?_⟩⟩
  · have h1 : δ * A < 2 := (lt_div_iff₀ hA).1 (hδ.2.trans_le (min_le_left _ _))
    exact (mul_le_mul_of_nonneg_left hμA hδ.1.le).trans_lt h1
  · have h1 : δ * (4 * -F₁₁₁) < 1 := by
      have h2 : -1 / (4 * F₁₁₁) = 1 / (4 * -F₁₁₁) := by
        rw [mul_neg, div_neg, neg_div]
      have h3 := hδ.2.trans_le (min_le_right _ _)
      rw [h2] at h3
      exact (lt_div_iff₀ (by linarith)).1 h3
    have h2 : 0 < 2 * δ * -F₁₁₁ := mul_pos (mul_pos two_pos hδ.1) (neg_pos.2 hF)
    have h3 : 2 < 1 / (2 * δ * -F₁₁₁) := by
      rw [lt_div_iff₀ h2]
      linarith
    have h4 : 1 / (2 * δ * F₁₁₁) = -(1 / (2 * δ * -F₁₁₁)) := by
      rw [mul_neg, div_neg, neg_neg]
    rw [h4]
    linarith [mul_pos hδ.1 hμ]

/-- **The separatrix is tangent to the inflection curve** (Sadhu, Lemma 3.1). For `F₁₃ > 0`,
`F₁₁₁ < 0`, `α > 0`, every small enough `δ > 0` and every frozen level `λ ∈ (λ_H, 0]`, a first arc
starts from the critical threshold `v*_α(λ)`: the separatrix. The point `u* = -1/(δF₁₁₁)` lies on
it before its turn, and there it meets the branch `v_-^λ` of the inflection curve with the same
value and the same slope. One bound on `δ` serves all these levels. The proof is derived here.

Source: Sadhu (2021), Lemma 3.1. -/
theorem separatrix_tangent_inflection {α F₁₃ F₁₁₁ : ℝ} (hF₁₃ : 0 < F₁₃) (hF : F₁₁₁ < 0)
    (hα : 0 < α) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ lam ∈ Ioc (lamH α F₁₃) 0,
      (∃ (q : ℝ → ℝ) (U : ℝ), IsFirstArc (frozenDrift δ α F₁₃ F₁₁₁ lam) q U ∧
        q 0 = vStar δ α F₁₃ F₁₁₁ lam) ∧
      ∀ (q : ℝ → ℝ) (U : ℝ), IsFirstArc (frozenDrift δ α F₁₃ F₁₁₁ lam) q U →
        q 0 = vStar δ α F₁₃ F₁₁₁ lam →
        -1 / (δ * F₁₁₁) ∈ Ioo 0 U ∧
          q (-1 / (δ * F₁₁₁)) = vMinus δ α F₁₃ F₁₁₁ lam (-1 / (δ * F₁₁₁)) ∧
          deriv q (-1 / (δ * F₁₁₁)) = deriv (vMinus δ α F₁₃ F₁₁₁ lam) (-1 / (δ * F₁₁₁)) := by
  obtain ⟨δ₀, hδ₀, h⟩ := exists_small hF hα
  refine ⟨δ₀, hδ₀, fun δ hδ lam hlam => ?_⟩
  obtain ⟨h₀, h₂⟩ := h δ hδ (α + F₁₃ * lam) ((lamH_lt_iff hF₁₃).1 hlam.1)
    (by nlinarith [mul_nonneg hF₁₃.le (neg_nonneg.2 hlam.2)])
  exact ⟨exists_frozenFirstArc hδ.1 hF α F₁₃ lam (vStar_pos hδ.1 hF h₀ h₂),
    fun q U hq hq0 => separatrix_tangent_inflection_of_lt hδ.1 hF h₀ h₂ hq hq0⟩

/-- A first arc whose speed at `c` is less than `4` has speed at most `4` before `c`, if the slope
of the drift is larger than `x / 4` there. -/
private lemma speed_le_four {f q : ℝ → ℝ} {U c : ℝ} (hq : IsFirstArc f q U)
    (hf : Differentiable ℝ f) (hc : c ∈ Ioo 0 U) (hslope : ∀ x ∈ Icc 0 c, x / 4 < deriv f x)
    (h4 : q c + f c < 4) : ∀ x ∈ Icc 0 c, q x + f x ≤ 4 := by
  intro x hx
  by_contra hlt
  rw [not_le] at hlt
  have hsub : Icc x c ⊆ Icc 0 U := fun y hy => ⟨hx.1.trans hy.1, hy.2.trans hc.2.le⟩
  have hcont : ContinuousOn (fun y => -(q y + f y)) (Icc x c) :=
    ((hq.continuousOn.mono hsub).add hf.continuous.continuousOn).neg
  have := image_le_of_deriv_right_lt_deriv_boundary (f := fun y => -(q y + f y))
    (f' := fun y => -(-y / (q y + f y) + deriv f y)) (B := fun _ => -4) (B' := fun _ => 0)
    (a := x) (b := c) hcont
    (fun y hy => (((hq.slope y ⟨hx.1.trans hy.1, hy.2.trans hc.2⟩).mono
      (Ici_subset_Ici.2 (hx.1.trans hy.1))).add (hf y).hasDerivAt.hasDerivWithinAt).neg)
    (by linarith) (fun y => hasDerivAt_const y _) (fun y hy hy4 => by
      have h1 : q y + f y = 4 := by linarith
      have h2 := hslope y ⟨hx.1.trans hy.1, hy.2.le⟩
      rw [h1, neg_div]
      linarith) ⟨hx.2, le_rfl⟩
  linarith

/-- The barrier `54 - 2u + 6u²` of `abs_launch_sub_one_le`, times `u / 4`, beats its own slope and
`1 + u²`. -/
private lemma barrier_pos {G u : ℝ} (hG : 0 < G) (hu : 0 ≤ u) :
    G * (1 + u ^ 2) + (-2 * G + 12 * G * u) < u / 4 * (54 * G - 2 * G * u + 6 * G * u ^ 2) := by
  have h : u / 4 * (54 * G - 2 * G * u + 6 * G * u ^ 2) - (G * (1 + u ^ 2) + (-2 * G + 12 * G * u))
      = G * (3 / 2 * (u * ((u - 1 / 2) ^ 2 + 3 / 4)) + 1) := by ring
  have h2 : 0 < G * (3 / 2 * (u * ((u - 1 / 2) ^ 2 + 3 / 4)) + 1) := by positivity
  linarith

/-- Suppose that the slope of the drift differs from `x` by at most `δG(1 + x²)` on `[0, c]` and
that a first arc has speed at most `4` up to `c`. If its speed left the band
`1 ± δG(54 - 2x + 6x²)` at `0`, it would stay outside up to `c`, where the band covers everything
between `0` and `4`. So the launch speed is within `54Gδ` of `1`. -/
private lemma abs_launch_sub_one_le {f q : ℝ → ℝ} {U c δ G : ℝ} (hq : IsFirstArc f q U)
    (hf : Differentiable ℝ f) (hc : c ∈ Ioo 0 U) (hδ : 0 < δ) (hG : 0 < G)
    (hslope : ∀ x ∈ Icc 0 c, |deriv f x - x| ≤ δ * (G * (1 + x ^ 2)))
    (h4 : ∀ x ∈ Icc 0 c, q x + f x ≤ 4) (hZ : 3 < δ * (54 * G - 2 * G * c + 6 * G * c ^ 2)) :
    |q 0 + f 0 - 1| ≤ 54 * G * δ := by
  set Z : ℝ → ℝ := fun u => δ * (54 * G - 2 * G * u + 6 * G * u ^ 2) with hZdef
  have hZpos : ∀ u, 0 < Z u := by
    intro u
    have : 54 * G - 2 * G * u + 6 * G * u ^ 2 = G * (6 * (u - 1 / 6) ^ 2 + 323 / 6) := by ring
    simp only [hZdef, this]
    positivity
  have hZ' : ∀ u, HasDerivAt Z (δ * (-2 * G + 12 * G * u)) u := by
    intro u
    have h1 := ((((hasDerivAt_id u).const_mul (2 * G)).const_sub (54 * G)).add
      (((hasDerivAt_id u).pow 2).const_mul (6 * G))).const_mul δ
    refine h1.congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hcont : ContinuousOn (fun y => q y + f y) (Icc 0 c) :=
    (hq.continuousOn.mono (Icc_subset_Icc_right hc.2.le)).add hf.continuous.continuousOn
  have hd : ∀ y ∈ Ico 0 c, HasDerivWithinAt (fun y => q y + f y)
      (-y / (q y + f y) + deriv f y) (Ici y) y := fun y hy =>
    ((hq.slope y ⟨hy.1, hy.2.trans hc.2⟩).mono (Ici_subset_Ici.2 hy.1)).add
      (hf y).hasDerivAt.hasDerivWithinAt
  have hs : ∀ y ∈ Icc 0 c, 0 < q y + f y := fun y hy => hq.speed_pos y ⟨hy.1, hy.2.trans_lt hc.2⟩
  -- `y / s` times the barrier beats the remaining terms
  have key : ∀ y ∈ Ico 0 c, δ * (G * (1 + y ^ 2)) + δ * (-2 * G + 12 * G * y) <
      y / (q y + f y) * Z y := by
    intro y hy
    have hy' := Ico_subset_Icc_self hy
    have h1 : y / 4 ≤ y / (q y + f y) := div_le_div_of_nonneg_left hy.1 (hs y hy') (h4 y hy')
    calc δ * (G * (1 + y ^ 2)) + δ * (-2 * G + 12 * G * y)
        = δ * (G * (1 + y ^ 2) + (-2 * G + 12 * G * y)) := by ring
      _ < δ * (y / 4 * (54 * G - 2 * G * y + 6 * G * y ^ 2)) :=
          mul_lt_mul_of_pos_left (barrier_pos hG hy.1) hδ
      _ = y / 4 * Z y := by simp only [hZdef]; ring
      _ ≤ y / (q y + f y) * Z y := mul_le_mul_of_nonneg_right h1 (hZpos y).le
  have hc' : c ∈ Icc 0 c := ⟨hc.1.le, le_rfl⟩
  have hZ0 : Z 0 = 54 * G * δ := by simp only [hZdef]; ring
  rw [abs_le]
  constructor
  · by_contra hlt
    rw [not_le] at hlt
    have := image_le_of_deriv_right_lt_deriv_boundary' (f := fun y => q y + f y)
      (f' := fun y => -y / (q y + f y) + deriv f y) (B := fun y => 1 - Z y)
      (B' := fun y => -(δ * (-2 * G + 12 * G * y))) (a := 0) (b := c) hcont hd
      (by rw [hZ0]; linarith)
      (fun y _ => ((hZ' y).const_sub 1).continuousAt.continuousWithinAt)
      (fun y _ => ((hZ' y).const_sub 1).hasDerivWithinAt) (fun y hy hye => by
        have hy' := Ico_subset_Icc_self hy
        have h1 := key y hy
        have h2 := (abs_le.1 (hslope y hy')).2
        have h3 : -y / (q y + f y) = -y - y / (q y + f y) * Z y := by
          have : Z y = 1 - (q y + f y) := by linarith
          have hne := (hs y hy').ne'
          rw [this]
          field_simp
          ring
        rw [h3]
        linarith) hc'
    have h5 := hs c hc'
    simp only [hZdef] at this
    linarith
  · by_contra hlt
    rw [not_le] at hlt
    have := image_le_of_deriv_right_lt_deriv_boundary' (f := fun y => -(q y + f y))
      (f' := fun y => -(-y / (q y + f y) + deriv f y)) (B := fun y => -(1 + Z y))
      (B' := fun y => -(δ * (-2 * G + 12 * G * y))) (a := 0) (b := c) hcont.neg
      (fun y hy => (hd y hy).neg) (by rw [hZ0]; linarith)
      (fun y _ => ((hZ' y).const_add 1).neg.continuousAt.continuousWithinAt)
      (fun y _ => ((hZ' y).const_add 1).neg.hasDerivWithinAt) (fun y hy hye => by
        have hy' := Ico_subset_Icc_self hy
        have h1 := key y hy
        have h2 := (abs_le.1 (hslope y hy')).1
        have h3 : -y / (q y + f y) = -y + y / (q y + f y) * Z y := by
          have : Z y = q y + f y - 1 := by linarith
          have hne := (hs y hy').ne'
          rw [this]
          field_simp
          ring
        rw [h3]
        linarith) hc'
    have h5 := h4 c hc'
    simp only [hZdef] at this
    linarith

/-- **The threshold is local to the canard.** For `F₁₃ > 0`, `F₁₁₁ < 0`, `α > 0`, every small
enough `δ > 0` and every level `λ ∈ (λ_H, 0]`, the critical threshold `v*_α(λ)` lies within `Cδ`
of `1`, the height at which the singular canard `v = 1 - u²/2` crosses the `v`-axis. The constant
and the bound on `δ` serve all these levels. Derived here. -/
theorem abs_vStar_sub_one_le {α F₁₃ F₁₁₁ : ℝ} (hF₁₃ : 0 < F₁₃) (hF : F₁₁₁ < 0) (hα : 0 < α) :
    ∃ C, ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ lam ∈ Ioc (lamH α F₁₃) 0,
      |vStar δ α F₁₃ F₁₁₁ lam - 1| ≤ C * δ := by
  obtain ⟨δ₁, hδ₁, h⟩ := exists_small hF hα
  have hG : 0 < α - F₁₁₁ / 2 := by linarith
  refine ⟨54 * (α - F₁₁₁ / 2), min δ₁ (-1 / (4 * F₁₁₁)), lt_min hδ₁
    (div_pos_of_neg_of_neg (by norm_num) (by linarith)), fun δ hδ lam hlam => ?_⟩
  have hδ0 := hδ.1
  have hμ0 := (lamH_lt_iff hF₁₃).1 hlam.1
  have hμα : α + F₁₃ * lam ≤ α := by nlinarith [mul_nonneg hF₁₃.le (neg_nonneg.2 hlam.2)]
  obtain ⟨h₀, h₂⟩ := h δ ⟨hδ0, hδ.2.trans_le (min_le_left _ _)⟩ _ hμ0 hμα
  obtain ⟨q, U, hq, hU, hqc, hq0, -, -⟩ := exists_separatrix hδ0 hF h₀ h₂
  have hM := deriv_peak hδ0 hF α F₁₃ lam
  set c := -1 / (δ * F₁₁₁) with hc
  have hc0 : 0 < c := hU.1
  have hδF : δ * F₁₁₁ < 0 := mul_neg_of_pos_of_neg hδ0 hF
  have hcδ : c * (δ * F₁₁₁) = -1 := by rw [hc, div_mul_cancel₀ _ hδF.ne]
  have hc4 : 4 < c := by
    have h1 := hδ.2.trans_le (min_le_right _ _)
    rw [lt_div_iff_of_neg (by linarith)] at h1
    nlinarith
  have hslope : ∀ x ∈ Icc 0 c, x / 4 < deriv (frozenDrift δ α F₁₃ F₁₁₁ lam) x := by
    intro x hx
    rw [deriv_frozenDrift, frozenDriftDeriv]
    have h1 : -1 ≤ δ * F₁₁₁ * x := by nlinarith [hx.2]
    nlinarith [mul_pos hδ0 hμ0, hx.1]
  have hdiff : ∀ x ∈ Icc 0 c, |deriv (frozenDrift δ α F₁₃ F₁₁₁ lam) x - x| ≤
      δ * ((α - F₁₁₁ / 2) * (1 + x ^ 2)) := by
    intro x _
    rw [deriv_frozenDrift, frozenDriftDeriv, abs_le]
    have h1 := mul_pos hδ0 hμ0
    have h3 : δ * (α + F₁₃ * lam) ≤ δ * α := mul_le_mul_of_nonneg_left hμα hδ0.le
    have h5 : 0 ≤ -(δ * F₁₁₁) * x ^ 2 := mul_nonneg (by linarith) (sq_nonneg x)
    have h6 : 0 ≤ δ * α * x ^ 2 := by positivity
    constructor <;> nlinarith
  have hsc : q c + frozenDrift δ α F₁₃ F₁₁₁ lam c < 4 := by
    rw [hqc]
    have hM2 : 2 < deriv (frozenDrift δ α F₁₃ F₁₁₁ lam) c := by rw [hM]; exact h₂
    have h1 := lowerRatio_sq_add_one hM2
    have h3 := lowerRatio_lt_one hM2
    have h4 := lowerRatio_pos hM2
    have h5 : c / 2 ≤ deriv (frozenDrift δ α F₁₃ F₁₁₁ lam) c := by
      have : -(1 / (2 * δ * F₁₁₁)) = c / 2 := by rw [hc]; field_simp
      rw [hM]
      linarith [mul_pos hδ0 hμ0]
    nlinarith [mul_le_mul_of_nonneg_right h5 h4.le]
  have hZ : 3 < δ * (54 * (α - F₁₁₁ / 2) - 2 * (α - F₁₁₁ / 2) * c +
      6 * (α - F₁₁₁ / 2) * c ^ 2) := by
    have h1 : c / 2 ≤ δ * (α - F₁₁₁ / 2) * c ^ 2 := by
      have : δ * (α - F₁₁₁ / 2) * c ^ 2 = δ * α * c ^ 2 - c * (c * (δ * F₁₁₁)) / 2 := by ring
      rw [this, hcδ]
      have : 0 ≤ δ * α * c ^ 2 := by positivity
      linarith
    have h3 : 0 < δ * (α - F₁₁₁ / 2) := mul_pos hδ0 hG
    have h4 : δ * (54 * (α - F₁₁₁ / 2) - 2 * (α - F₁₁₁ / 2) * c + 6 * (α - F₁₁₁ / 2) * c ^ 2) =
        5 * (δ * (α - F₁₁₁ / 2) * c ^ 2) +
          δ * (α - F₁₁₁ / 2) * ((c - 1) ^ 2 + 53) := by ring
    have h5 : 0 < δ * (α - F₁₁₁ / 2) * ((c - 1) ^ 2 + 53) := by positivity
    linarith
  have hfd := differentiable_frozenDrift δ α F₁₃ F₁₁₁ lam
  have := abs_launch_sub_one_le hq hfd hU hδ0 hG hdiff (speed_le_four hq hfd hU hslope hsc) hZ
  rwa [frozenDrift_zero, add_zero, hq0] at this

/-- **The threshold falls as `α + F₁₃λ` rises**, at fixed `δ`. Let `δ > 0`, `F₁₁₁ < 0` and
`α + F₁₃λ < α' + F₁₃λ'`, with the origin no unstable node at `(α', λ')` and the inflection curve
not empty at `(α, λ)`. Then `v*_{α'}(λ') < v*_α(λ)`. The proof is derived here.

Source: Sadhu (2021), Lemma 3.2. -/
theorem vStar_lt_vStar {δ F₁₃ F₁₁₁ α α' lam lam' : ℝ} (hδ : 0 < δ) (hF : F₁₁₁ < 0)
    (h : α + F₁₃ * lam < α' + F₁₃ * lam') (h₀ : δ * (α' + F₁₃ * lam') < 2)
    (h₂ : 2 < δ * (α + F₁₃ * lam) - 1 / (2 * δ * F₁₁₁)) :
    vStar δ α' F₁₃ F₁₁₁ lam' < vStar δ α F₁₃ F₁₁₁ lam := by
  have hlt : δ * (α + F₁₃ * lam) < δ * (α' + F₁₃ * lam') := mul_lt_mul_of_pos_left h hδ
  obtain ⟨q₁, U₁, hq₁, hU₁, hc₁, h₁, -, -⟩ := exists_separatrix hδ hF (hlt.trans h₀) h₂
  obtain ⟨q₂, U₂, hq₂, hU₂, hc₂, h₂', -, -⟩ := exists_separatrix hδ hF h₀
    (h₂.trans (sub_lt_sub_right hlt _))
  have hM : 2 < deriv (frozenDrift δ α F₁₃ F₁₁₁ lam) (-1 / (δ * F₁₁₁)) := by
    rwa [deriv_peak hδ hF]
  have hMM : deriv (frozenDrift δ α F₁₃ F₁₁₁ lam) (-1 / (δ * F₁₁₁)) <
      deriv (frozenDrift δ α' F₁₃ F₁₁₁ lam') (-1 / (δ * F₁₁₁)) := by
    rw [deriv_peak hδ hF, deriv_peak hδ hF]
    exact sub_lt_sub_right hlt _
  have := hq₁.speed_zero_lt_of_deriv_lt hq₂ (differentiable_frozenDrift δ α F₁₃ F₁₁₁ lam)
    (differentiable_frozenDrift δ α' F₁₃ F₁₁₁ lam') hU₁.1.le hU₁.2 hU₂.2 (fun x _ => by
      rw [deriv_frozenDrift, deriv_frozenDrift, frozenDriftDeriv, frozenDriftDeriv]
      linarith) (by
      rw [hc₁, hc₂]
      exact mul_lt_mul_of_pos_right (lowerRatio_lt_lowerRatio hM hMM) hU₁.1)
  simpa [h₁, h₂'] using this

/-- **The threshold falls as the slow level and the unfolding rise** (Sadhu, Lemma 3.2). For
`F₁₃ > 0` and `F₁₁₁ < 0` and a bound `α_max > 0`, one bound on `δ` serves both directions: for
every smaller `δ > 0` the critical threshold `v*_α(λ)` is strictly decreasing in `λ` on
`(λ_H(α), 0]` for each `α ∈ (0, α_max]`, and, for each `λ ≤ 0`, strictly decreasing in `α` on the
unfolding values `α ∈ (0, α_max]` whose interval `(λ_H(α), 0]` contains `λ`. The `α` direction is
the source's Remark 3.1, which keeps Section 3.3's standing bound `α ≤ α_s`; without a bound on
`α` the perturbative picture is lost, and the threshold is no longer decreasing. The proof is
derived here.

Source: Sadhu (2021), Lemma 3.2. -/
theorem vStar_strictAntiOn {F₁₃ F₁₁₁ : ℝ} (hF₁₃ : 0 < F₁₃) (hF : F₁₁₁ < 0) {αmax : ℝ}
    (hαmax : 0 < αmax) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
      (∀ α ∈ Ioc 0 αmax, StrictAntiOn (vStar δ α F₁₃ F₁₁₁) (Ioc (lamH α F₁₃) 0)) ∧
      ∀ lam ≤ 0, StrictAntiOn (fun α => vStar δ α F₁₃ F₁₁₁ lam)
        {α | 0 < α ∧ α ≤ αmax ∧ lamH α F₁₃ < lam} := by
  obtain ⟨δ₀, hδ₀, h⟩ := exists_small hF hαmax
  have hle {α lam : ℝ} (hα : α ≤ αmax) (hlam : lam ≤ 0) : α + F₁₃ * lam ≤ αmax := by
    nlinarith [mul_nonneg hF₁₃.le (neg_nonneg.2 hlam)]
  refine ⟨δ₀, hδ₀, fun δ hδ => ⟨fun α hα lam hlam lam' hlam' hlt => ?_,
    fun lam hlam α hα α' hα' hlt => ?_⟩⟩
  · exact vStar_lt_vStar hδ.1 hF (by linarith [mul_lt_mul_of_pos_left hlt hF₁₃])
      (h δ hδ _ ((lamH_lt_iff hF₁₃).1 hlam'.1) (hle hα.2 hlam'.2)).1
      (h δ hδ _ ((lamH_lt_iff hF₁₃).1 hlam.1) (hle hα.2 hlam.2)).2
  · exact vStar_lt_vStar hδ.1 hF (by linarith)
      (h δ hδ _ ((lamH_lt_iff hF₁₃).1 hα'.2.2) (hle hα'.2.1 hlam)).1
      (h δ hδ _ ((lamH_lt_iff hF₁₃).1 hα.2.2) (hle hα.2.1 hlam)).2

/-! ### The two types of planar orbit -/

/-- A first arc `q` on `[0, U]` is of Type I, the small-amplitude case, when `q'` decreases on it.
The source says that `q'` decreases monotonically; the graph page says only "monotone", which
would also admit an increasing `q'`. -/
def IsTypeIArc (U : ℝ) (q : ℝ → ℝ) : Prop :=
  AntitoneOn (deriv q) (Ioo 0 U)

/-- A first arc `q` on `[0, U]` is of Type II, the large-amplitude case, when `q'` has two local
extrema on it. -/
def IsTypeIIArc (U : ℝ) (q : ℝ → ℝ) : Prop :=
  ∃ u₁ ∈ Ioo 0 U, ∃ u₂ ∈ Ioo 0 U, u₁ < u₂ ∧ IsLocalExtr (deriv q) u₁ ∧ IsLocalExtr (deriv q) u₂

private lemma strictAntiOn_of_deriv_neg_except {g : ℝ → ℝ} {U c : ℝ}
    (hg : ContinuousOn g (Ioo 0 U)) (h : ∀ x ∈ Ioo 0 U, x ≠ c → deriv g x < 0) :
    StrictAntiOn g (Ioo 0 U) := by
  have key : ∀ a ∈ Ioo 0 U, ∀ b ∈ Ioo 0 U, a < b → c ∉ Ioo a b → g b < g a := by
    intro a ha b hb hab hc
    have hsub : Icc a b ⊆ Ioo 0 U := fun x hx => ⟨ha.1.trans_le hx.1, hx.2.trans_lt hb.2⟩
    refine strictAntiOn_of_deriv_neg (convex_Icc a b) (hg.mono hsub) (fun x hx => ?_)
      ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
    rw [interior_Icc] at hx
    exact h x (hsub (Ioo_subset_Icc_self hx)) fun hxc => hc (hxc ▸ hx)
  intro x hx y hy hxy
  by_cases hc : c ∈ Ioo x y
  · have hc' : c ∈ Ioo 0 U := ⟨hx.1.trans hc.1, hc.2.trans hy.2⟩
    exact (key c hc' y hy hc.2 fun h => lt_irrefl _ h.1).trans
      (key x hx c hc' hc.1 fun h => lt_irrefl _ h.2)
  · exact key x hx y hy hxy hc

private lemma not_isTypeIIArc_of_strictAntiOn {U : ℝ} {q : ℝ → ℝ}
    (h : StrictAntiOn (deriv q) (Ioo 0 U)) : ¬ IsTypeIIArc U q := by
  rintro ⟨u, hu, -, -, -, hmin | hmax, -⟩
  · obtain ⟨z, hz, hz'⟩ := ((hmin.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT hu.2)).exists
    exact absurd hz (not_le.2 (h hu ⟨hu.1.trans hz'.1, hz'.2⟩ hz'.1))
  · obtain ⟨z, hz, hz'⟩ := ((hmax.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT hu.1)).exists
    exact absurd hz (not_le.2 (h ⟨hz'.1, hz'.2.trans hu.2⟩ hu hz'.2))

/-- **What the critical threshold decides**, at fixed `δ`. Let `δ > 0`, `F₁₁₁ < 0`,
`δ(α + F₁₃λ) < 2` and `δ(α + F₁₃λ) - 1/(2δF₁₁₁) > 2`. There is an upper height `V > v*_α(λ)` such
that a first arc of the frozen planar system is of Type II exactly if it starts strictly between
`v*_α(λ)` and `V`, and every first arc is of exactly one of the two types. So a crossing of the
half-line `u = 0`, `v > 0` below `V` is followed by a large-amplitude turn of the frozen system
exactly if it lies above the threshold. The arcs from heights above `V` pass over the whole
inflection curve and count as Type I again, and the one from `V` touches its upper branch. The
statement and its proof are derived here. -/
theorem isTypeIIArc_iff {δ F₁₁₁ : ℝ} (hδ : 0 < δ) (hF : F₁₁₁ < 0) {α F₁₃ lam : ℝ}
    (h₀ : δ * (α + F₁₃ * lam) < 2) (h₂ : 2 < δ * (α + F₁₃ * lam) - 1 / (2 * δ * F₁₁₁)) :
    ∃ V, vStar δ α F₁₃ F₁₁₁ lam < V ∧ ∀ (q : ℝ → ℝ) (U : ℝ),
      IsFirstArc (frozenDrift δ α F₁₃ F₁₁₁ lam) q U →
        (IsTypeIIArc U q ↔ vStar δ α F₁₃ F₁₁₁ lam < q 0 ∧ q 0 < V) ∧
        (IsTypeIArc U q ↔ ¬ IsTypeIIArc U q) := by
  set f := frozenDrift δ α F₁₃ F₁₁₁ lam with hf
  set c := -1 / (δ * F₁₁₁) with hc
  have hfd : Differentiable ℝ f := differentiable_frozenDrift δ α F₁₃ F₁₁₁ lam
  have hM : 2 < deriv f c := by rw [hf, hc, deriv_peak hδ hF]; exact h₂
  have hmono : MonotoneOn (deriv f) (Icc 0 c) := monotoneOn_slope hδ hF α F₁₃ lam
  have hanti : AntitoneOn (deriv f) (Ici c) := antitoneOn_slope hδ hF α F₁₃ lam
  have hpeak : ∀ u, 0 < u → u ≠ c → deriv f u < deriv f c :=
    fun u _ hu => deriv_lt_peak hδ hF α F₁₃ lam hu
  set m := lowerRatio (deriv f c) with hm
  have hm0 : 0 < m := lowerRatio_pos hM
  have hm1 : m < 1 := lowerRatio_lt_one hM
  obtain ⟨p, U₁, hp, hU₁, hpc, hp0, -, -⟩ := exists_separatrix hδ hF h₀ h₂
  obtain ⟨r, U₂, hr, hU₂, hrc⟩ := exists_arc_ratio hδ hF h₀ (one_div_pos.2 hm0)
  have hc0 : 0 < c := hU₁.1
  have hrc' : m * (r c + f c) = c := by
    rw [hrc, ← mul_assoc, mul_one_div_cancel hm0.ne', one_mul]
  have hpr : p c < r c := by
    have h1 : m * (p c + f c) < m * (r c + f c) := by
      rw [hrc', hpc]
      nlinarith [mul_lt_mul_of_pos_left hm1 hm0, mul_pos hm0 hc0]
    have := lt_of_mul_lt_mul_left h1 hm0.le
    linarith
  have hpr0 : p 0 < r 0 := hp.lt_of_lt hfd.continuous hr ⟨hc0.le, hU₁.2⟩ hU₂.2 hpr
    ⟨le_rfl, hp.turn_pos⟩ hr.turn_pos
  refine ⟨r 0, hp0 ▸ hpr0, fun q U hq => ?_⟩
  rw [← hp0]
  have h0m {q' : ℝ → ℝ} {U' : ℝ} (h : IsFirstArc f q' U') : (0 : ℝ) ∈ Ico 0 U' :=
    ⟨le_rfl, h.turn_pos⟩
  by_cases hbetween : p 0 < q 0 ∧ q 0 < r 0
  · have hcU : c < U := hU₁.2.trans_le (hp.turn_le_of_lt hfd.continuous hq hbetween.1)
    have h1 : p c < q c := hp.lt_of_lt hfd.continuous hq (h0m hp) hq.turn_pos hbetween.1
      ⟨hc0.le, hU₁.2⟩ hcU
    have h3 : q c < r c := hq.lt_of_lt hfd.continuous hr (h0m hq) hr.turn_pos hbetween.2
      ⟨hc0.le, hcU⟩ hU₂.2
    have hs := hq.speed_pos c ⟨hc0.le, hcU⟩
    have hpos : 0 < deriv (deriv q) c := by
      rw [hq.secondDeriv (hfd c) ⟨hc0, hcU⟩]
      refine div_pos ?_ (pow_pos hs 3)
      have h4 : 0 < q c + f c - m * c := by linarith
      have h5 : 0 < c - m * (q c + f c) := by
        have : m * (q c + f c) < m * (r c + f c) := mul_lt_mul_of_pos_left (by linarith) hm0
        linarith
      have h6 := mul_pos h4 h5
      have h7 := lowerRatio_sq_add_one hM
      rw [← hm] at h7
      have h8 : m * (-(q c + f c) ^ 2 + c * deriv f c * (q c + f c) - c ^ 2) =
          (q c + f c - m * c) * (c - m * (q c + f c)) := by
        linear_combination (-(c * (q c + f c))) * h7
      rw [← h8] at h6
      exact (mul_pos_iff_of_pos_left hm0).1 h6
    have hII : IsTypeIIArc U q := by
      obtain ⟨u₁, hu₁, u₂, hu₂, hmin, hmax⟩ := hq.exists_isLocalMin_isLocalMax hfd
        (continuous_deriv_frozenDrift δ α F₁₃ F₁₁₁ lam) ⟨hc0, hcU⟩ hpos
      exact ⟨u₁, ⟨hu₁.1, hu₁.2.trans hcU⟩, u₂, ⟨hc0.trans hu₂.1, hu₂.2⟩, hu₁.2.trans hu₂.1,
        Or.inl hmin, Or.inr hmax⟩
    refine ⟨iff_of_true hII hbetween, iff_of_false (fun hI => ?_) (not_not.2 hII)⟩
    have := hI.derivWithin_nonpos (x := c)
    rw [derivWithin_of_isOpen isOpen_Ioo ⟨hc0, hcU⟩] at this
    linarith
  · have hneg : ∀ x ∈ Ioo 0 U, x ≠ c → deriv (deriv q) x < 0 := by
      intro x hx hxc
      rcases lt_trichotomy (q 0) (p 0) with hlt | heq | hgt
      · exact hp.secondDeriv_neg_of_lt_critical hfd hU₁ hmono hpeak hM hpc hq hlt x hx
      · obtain ⟨rfl, he⟩ := hq.unique hfd.continuous hp (h0m hq) hp.turn_pos heq
        refine hq.secondDeriv_neg_of_critical hfd hU₁ hmono hpeak hM ?_ hx hxc
        rw [he (Ioo_subset_Icc_self hU₁)]
        exact hpc
      · have hge : r 0 ≤ q 0 := not_lt.1 fun h => hbetween ⟨hgt, h⟩
        have hle : U₂ ≤ U ∧ r c ≤ q c := by
          rcases hge.eq_or_lt with heq | hlt
          · obtain ⟨hU, he⟩ := hr.unique hfd.continuous hq (h0m hr) hq.turn_pos heq
            exact ⟨hU.le, (he (Ioo_subset_Icc_self hU₂)).le⟩
          · have h1 := hr.turn_le_of_lt hfd.continuous hq hlt
            exact ⟨h1, (hr.lt_of_lt hfd.continuous hq (h0m hr) hq.turn_pos hlt
              ⟨hc0.le, hU₂.2⟩ (hU₂.2.trans_le h1)).le⟩
        by_contra hnn
        have h1 := (hq.speed_le_of_secondDeriv_nonneg hfd hc0 hanti hpeak hM
          (hU₂.2.trans_le hle.1) hx (not_lt.1 hnn)).2 hxc
        have h3 : m * (r c + f c) ≤ m * (q c + f c) :=
          mul_le_mul_of_nonneg_left (by linarith [hle.2]) hm0.le
        linarith
    have hcont : ContinuousOn (deriv q) (Ioo 0 U) := by
      refine (continuousOn_id.neg.div ((hq.continuousOn.mono Ioo_subset_Icc_self).add
        hfd.continuous.continuousOn)
        fun x hx => (hq.speed_pos x ⟨hx.1.le, hx.2⟩).ne').congr fun x hx => ?_
      exact hq.deriv_eq hx
    have hstrict := strictAntiOn_of_deriv_neg_except hcont hneg
    have hII := not_isTypeIIArc_of_strictAntiOn hstrict
    exact ⟨iff_of_false hII hbetween, iff_of_true hstrict.antitoneOn hII⟩

/-! ### Orbits of the frozen planar system -/

/-- The frozen planar fast system at level `λ`: `u' = v + f_{λ,δ}(u)`, `v' = -u`. -/
def planarField (δ α F₁₃ F₁₁₁ lam : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2 + frozenDrift δ α F₁₃ F₁₁₁ lam p.1, -p.1)

/-- `v > 0` is a crossing of the positive `v`-axis by a periodic orbit of the frozen planar system
at level `λ`: the orbit through `(0, v)` returns to that point after a positive time. -/
def IsFrozenCycleCrossing (δ α F₁₃ F₁₁₁ lam v : ℝ) : Prop :=
  0 < v ∧ ∃ (T : ℝ) (z : ℝ → ℝ × ℝ), 0 < T ∧ z 0 = (0, v) ∧ z T = (0, v) ∧
    IsIntegralCurveOn z (fun _ => planarField δ α F₁₃ F₁₁₁ lam) (Icc 0 T)

/-- `λ ∈ (λ_H(α), 0]` is a closing level, the source's `λ_c(α)`: the separatrix at this level
closes into a periodic orbit, that is, the critical threshold `v*_α(λ)` is a crossing of the
positive `v`-axis by a periodic orbit of the frozen planar system. It depends on `δ`, as the
source's `λ_c(α) = λ̃_δ(α) + O(δ²)` does. -/
def IsClosingLevel (δ α F₁₃ F₁₁₁ lam : ℝ) : Prop :=
  lamH α F₁₃ < lam ∧ lam ≤ 0 ∧
    IsFrozenCycleCrossing δ α F₁₃ F₁₁₁ lam (vStar δ α F₁₃ F₁₁₁ lam)

/-- The closing level moves with the unfolding along `α + F₁₃λ = const`: if `λ` is one for `α`,
then `λ - (α' - α)/F₁₃` is one for every `α' ≥ α`. In particular the unfolding values that have a
closing level form an upper set. Derived here. -/
theorem IsClosingLevel.shift {δ α α' F₁₃ F₁₁₁ lam : ℝ} (hF₁₃ : 0 < F₁₃)
    (h : IsClosingLevel δ α F₁₃ F₁₁₁ lam) (hα : α ≤ α') :
    IsClosingLevel δ α' F₁₃ F₁₁₁ (lam - (α' - α) / F₁₃) := by
  have he : α' + F₁₃ * (lam - (α' - α) / F₁₃) = α + F₁₃ * lam := by
    field_simp
    ring
  have hf := frozenDrift_congr he δ F₁₁₁
  refine ⟨?_, by linarith [h.2.1, div_nonneg (sub_nonneg.2 hα) hF₁₃.le], ?_⟩
  · rw [lamH_lt_iff hF₁₃, he]
    exact (lamH_lt_iff hF₁₃).1 h.1
  · have h3 := h.2.2
    unfold IsFrozenCycleCrossing planarField vStar at h3 ⊢
    rwa [hf]

/-- The singular canard `Γ⁰`: the level `k = 0` of the first integral `(u² + 2v - 2)e^v = -k` of
the layer problem (`layerFirstIntegral`), that is the parabola `v = 1 - u²/2`. -/
def SingularCanard : Set (ℝ × ℝ) := {p | p.2 = 1 - p.1 ^ 2 / 2}

/-- The singular canard is the zero level of the layer problem's first integral. -/
theorem mem_singularCanard_iff (p : ℝ × ℝ) :
    p ∈ SingularCanard ↔ (p.1 ^ 2 + 2 * p.2 - 2) * Real.exp p.2 = 0 := by
  rw [mul_eq_zero, or_iff_left (Real.exp_pos _).ne', SingularCanard, mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- The unfolding values at most `αs` whose frozen planar solutions from small initial data never
meet the singular canard, at every slow level of `(λ_H(α), 0]`. The source's `α_c` is the supremum
of this set. -/
def CanardFree (δ F₁₃ F₁₁₁ αs : ℝ) : Set ℝ :=
  {α | 0 < α ∧ α ≤ αs ∧ ∀ lam ∈ Ioc (lamH α F₁₃) 0, ∃ ρ > 0, ∀ z : ℝ → ℝ × ℝ,
    IsIntegralCurveOn z (fun _ => planarField δ α F₁₃ F₁₁₁ lam) (Ici 0) →
    (z 0).1 ≠ 0 → |(z 0).1| < ρ → (z 0).2 ≠ 0 → |(z 0).2| < ρ →
    ∀ τ > 0, z τ ∉ SingularCanard}

/-- For `F₁₃ > 0` the canard-free unfolding values form an initial interval of the positive
numbers: a smaller `α` meets only values of `α + F₁₃λ` that a larger one meets, too. So "the
largest canard-free value" and the supremum of `CanardFree` are the same thing. -/
theorem mem_canardFree_of_le {δ F₁₃ F₁₁₁ αs α α' : ℝ} (hF₁₃ : 0 < F₁₃)
    (h : α ∈ CanardFree δ F₁₃ F₁₁₁ αs) (hα' : 0 < α') (hle : α' ≤ α) :
    α' ∈ CanardFree δ F₁₃ F₁₁₁ αs := by
  refine ⟨hα', hle.trans h.2.1, fun lam hlam => ?_⟩
  have he : α + F₁₃ * (lam - (α - α') / F₁₃) = α' + F₁₃ * lam := by
    field_simp
    ring
  have h1 := h.2.2 (lam - (α - α') / F₁₃) ⟨by
      rw [lamH_lt_iff hF₁₃, he]
      exact (lamH_lt_iff hF₁₃).1 hlam.1,
    by linarith [hlam.2, div_nonneg (sub_nonneg.2 hle) hF₁₃.le]⟩
  unfold planarField at h1 ⊢
  rwa [frozenDrift_congr he δ F₁₁₁] at h1

/-! ### Type II oscillations of the three-dimensional normal form -/

/-- The region `Ω(α) = {(a, b, c) : b ≤ 1 - a²/2, c ∈ [λ_H, 0]}` that a large-amplitude
oscillation leaves. -/
def Omega (α F₁₃ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.1 ≤ 1 - p.1 ^ 2 / 2 ∧ p.2.2 ∈ Icc (lamH α F₁₃) 0}

/-- The surface `𝒢 = {(u, v_-^λ(u), λ) : u^λ₁ ≤ u ≤ u^λ₂, λ_H ≤ λ < 0}` of the inflection curves,
the two bounds being the roots of `f'_{λ,δ}(u) = 2`, between which `f'_{λ,δ} ≥ 2`. -/
def inflectionSurface (δ α F₁₃ F₁₁₁ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | lamH α F₁₃ ≤ p.2.2 ∧ p.2.2 < 0 ∧ 2 ≤ frozenDriftDeriv δ α F₁₃ F₁₁₁ p.2.2 p.1 ∧
    p.2.1 = vMinus δ α F₁₃ F₁₁₁ p.2.2 p.1}

/-- A trajectory makes a Type II (large-amplitude) oscillation when it leaves `Ω(α)` and, during
the same excursion out of `Ω(α)`, crosses the inflection surface outwards: it is in `Ω(α)` at a
time `t₀`, stays outside on `(t₀, t₁]`, and at `t₁` it is on the surface while the signed distance
`v - v_-^w(u)`, whose gradient is the surface's normal, increases. -/
def IsTypeIIOscillation (δ α F₁₃ F₁₁₁ : ℝ) (γ : ℝ → ℝ × ℝ × ℝ) : Prop :=
  ∃ t₀ t₁, 0 ≤ t₀ ∧ t₀ < t₁ ∧ γ t₀ ∈ Omega α F₁₃ ∧ (∀ t ∈ Ioc t₀ t₁, γ t ∉ Omega α F₁₃) ∧
    γ t₁ ∈ inflectionSurface δ α F₁₃ F₁₁₁ ∧
      0 < deriv (fun r => (γ r).2.1 - vMinus δ α F₁₃ F₁₁₁ (γ r).2.2 (γ r).1) t₁

/-- The region `Ω(α)` is closed. -/
theorem isClosed_Omega (α F₁₃ : ℝ) : IsClosed (Omega α F₁₃) := by
  have h1 : IsClosed {p : ℝ × ℝ × ℝ | p.2.1 ≤ 1 - p.1 ^ 2 / 2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  exact h1.inter (isClosed_Icc.preimage (continuous_snd.comp continuous_snd))

/-- The algebra behind `disjoint_inflectionSurface_Omega`: a point of the surface inside `Ω` would
need `a = δ(α + F₁₃w)` large enough to beat both `u⁻³` and `δu²`. -/
private lemma surface_core {a b u P r : ℝ} (hb : 0 < b) (hu : 1 < u) (hPeq : P = a + u - b * u ^ 2)
    (hP : 2 ≤ P) (hr : r ^ 2 + 1 = P * r) (hle : r * u ≤ 1 + a * u - b / 3 * u ^ 3) :
    0 < a ∧ u + P ^ 3 * (b / 3 * u ^ 3) ≤ 3 / 2 * (P ^ 3 * (a * u)) := by
  have hu0 : 0 < u := one_pos.trans hu
  have hP0 : 0 < P := by linarith
  have hr1 : 1 ≤ P * r := by linarith [sq_nonneg r]
  have hr2 : 1 ≤ (P * r) ^ 2 := one_le_pow₀ hr1
  have hr3 : P ^ 2 + 1 ≤ P ^ 3 * r := by
    have : P ^ 3 * r = P ^ 2 * (r ^ 2 + 1) := by rw [hr]; ring
    rw [this]
    linarith
  have h1 : (P ^ 2 + 1) * u ≤ P ^ 3 * (1 + a * u - b / 3 * u ^ 3) := by
    calc (P ^ 2 + 1) * u ≤ P ^ 3 * r * u := mul_le_mul_of_nonneg_right hr3 hu0.le
      _ = P ^ 3 * (r * u) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)
  have hu' : P - a + b * u ^ 2 = u := by linarith
  have h2 : P ^ 2 * u = P ^ 2 * (P - a + b * u ^ 2) := by rw [hu']
  have h3 : u + P ^ 3 * (b / 3 * u ^ 3) ≤ P ^ 2 * a + P ^ 3 * (a * u) := by
    have : 0 ≤ P ^ 2 * (b * u ^ 2) := by positivity
    linarith
  have hpos : 0 < P ^ 3 * (b / 3 * u ^ 3) := by positivity
  have ha0 : 0 < a := by
    by_contra hneg
    rw [not_lt] at hneg
    have e1 : P ^ 2 * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg P) hneg
    have e2 : P ^ 3 * (a * u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonpos_of_nonneg hneg hu0.le)
    linarith
  have h4 : P ^ 2 * a * 2 ≤ P ^ 2 * a * (P * u) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (2 : ℝ) = 2 * 1 := by ring
      _ ≤ P * u := mul_le_mul hP hu.le zero_le_one hP0.le
  exact ⟨ha0, by linarith⟩

/-- Two consequences of `surface_core`: `u` is bounded in terms of `a / b`, and `a` is at least of
order `u⁻³`. -/
private lemma surface_bounds {a b u P A : ℝ} (hb : 0 < b) (hu : 1 < u) (hP : 2 ≤ P)
    (hP2 : P ≤ 2 * u) (ha : 0 < a) (haA : a ≤ A)
    (h : u + P ^ 3 * (b / 3 * u ^ 3) ≤ 3 / 2 * (P ^ 3 * (a * u))) :
    b / 3 * u ^ 2 < 3 / 2 * a ∧ 1 < 12 * A * u ^ 3 := by
  have hu0 : 0 < u := one_pos.trans hu
  have hP0 : 0 < P := by linarith
  constructor
  · have e1 : P ^ 3 * u * (b / 3 * u ^ 2) < P ^ 3 * u * (3 / 2 * a) := by linarith
    exact lt_of_mul_lt_mul_left e1 (by positivity)
  · have e1 : P ^ 3 ≤ (2 * u) ^ 3 := pow_le_pow_left₀ hP0.le hP2 3
    have e2 : P ^ 3 * (a * u) ≤ (2 * u) ^ 3 * (A * u) :=
      mul_le_mul e1 (mul_le_mul_of_nonneg_right haA hu0.le) (by positivity) (by positivity)
    have e3 : 0 < P ^ 3 * (b / 3 * u ^ 3) := by positivity
    have e4 : u * 1 < u * (12 * A * u ^ 3) := by linarith
    exact lt_of_mul_lt_mul_left e4 hu0.le

/-- **For small `δ` the inflection surface lies outside `Ω(α)`.** So a trajectory that starts in
`Ω(α)` has to leave it before it can cross the surface. -/
theorem disjoint_inflectionSurface_Omega {α F₁₃ F₁₁₁ : ℝ} (hF₁₃ : 0 < F₁₃) (hF : F₁₁₁ < 0)
    (hα : 0 < α) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, Disjoint (inflectionSurface δ α F₁₃ F₁₁₁) (Omega α F₁₃) := by
  set K := 9 * α / -F₁₁₁ with hK
  have hK0 : 0 < K := div_pos (by positivity) (neg_pos.2 hF)
  refine ⟨min (1 / α) (1 / (12 * α * K ^ 3)), lt_min (by positivity) (by positivity),
    fun δ hδ => disjoint_left.2 ?_⟩
  rintro ⟨u, v, w⟩ ⟨-, hw, hP, hv⟩ ⟨hle, -⟩
  simp only at hw hP hv hle
  have hδ0 := hδ.1
  have hδ₁ : δ * α < 1 := (lt_div_iff₀ hα).1 (hδ.2.trans_le (min_le_left _ _))
  have hδ₂ : δ * (12 * α * K ^ 3) < 1 :=
    (lt_div_iff₀ (by positivity)).1 (hδ.2.trans_le (min_le_right _ _))
  set P := frozenDriftDeriv δ α F₁₃ F₁₁₁ w u with hPdef
  obtain ⟨a, ha⟩ : ∃ a, a = δ * (α + F₁₃ * w) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = -(δ * F₁₁₁ / 2) := ⟨_, rfl⟩
  have hb0 : 0 < b := by linarith [mul_neg_of_pos_of_neg hδ0 hF]
  have haα : a < δ * α := by
    rw [ha]
    exact mul_lt_mul_of_pos_left (by linarith [mul_neg_of_pos_of_neg hF₁₃ hw]) hδ0
  have hPeq : P = a + u - b * u ^ 2 := by rw [hPdef, frozenDriftDeriv, ha, hb]; ring
  have hbu : 0 ≤ b * u ^ 2 := mul_nonneg hb0.le (sq_nonneg u)
  have hu1 : 1 < u := by linarith
  have hu0 : 0 < u := one_pos.trans hu1
  have hr : lowerRatio P ^ 2 + 1 = P * lowerRatio P := by
    have h4 : √(P ^ 2 - 4) ^ 2 = P ^ 2 - 4 :=
      Real.sq_sqrt (by linarith [mul_self_le_mul_self zero_le_two hP, sq P])
    unfold lowerRatio
    linarith
  rw [vMinus_eq hu0.le, ← hPdef] at hv
  have hfe : frozenDrift δ α F₁₃ F₁₁₁ w u = a * u + u ^ 2 / 2 - b / 3 * u ^ 3 := by
    rw [frozenDrift, ha, hb]; ring
  rw [hv, hfe] at hle
  obtain ⟨ha0, h5⟩ := surface_core hb0 hu1 hPeq hP hr (by linarith)
  obtain ⟨h6, h7⟩ := surface_bounds hb0 hu1 hP (by linarith) ha0 haα.le h5
  have huK : u < K := by
    have e3 : δ * (-F₁₁₁ * u ^ 2) < δ * (9 * α) := by rw [hb] at h6; linarith
    have e4 : -F₁₁₁ * u ^ 2 < 9 * α := lt_of_mul_lt_mul_left e3 hδ0.le
    have e5 : u ^ 2 < K := by rw [hK, lt_div_iff₀ (neg_pos.2 hF)]; linarith
    have e6 : u < u ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right hu0 hu1
    exact e6.trans e5
  have h8 : u ^ 3 ≤ K ^ 3 := pow_le_pow_left₀ hu0.le huK.le 3
  have h9 : δ * (12 * α) * u ^ 3 ≤ δ * (12 * α) * K ^ 3 :=
    mul_le_mul_of_nonneg_left h8 (by positivity)
  linarith

/-- A trajectory **leaves `Ω(α)` and crosses the inflection surface outwards**, with no link
between the two events: at some time `t > 0` it is outside `Ω(α)`, and at some time `t > 0`,
possibly another one, it is on the surface while the signed distance `v - v_-^w(u)` increases.
This is the weaker two-time form of `IsTypeIIOscillation` for arbitrary curves: it asks for no
start in `Ω(α)`, no single excursion and no continuity. `IsTypeIIOscillation` implies it, and
`isTypeIIOscillation_iff_of_mem_Omega` gives the converse for a continuous trajectory that starts
in `Ω(α)` when the surface lies outside `Ω(α)`; without these hypotheses the converse can fail,
even for smooth curves. -/
def HasExitAndOutwardCrossing (δ α F₁₃ F₁₁₁ : ℝ) (γ : ℝ → ℝ × ℝ × ℝ) : Prop :=
  (∃ t > 0, γ t ∉ Omega α F₁₃) ∧ ∃ t > 0, γ t ∈ inflectionSurface δ α F₁₃ F₁₁₁ ∧
    0 < deriv (fun r => (γ r).2.1 - vMinus δ α F₁₃ F₁₁₁ (γ r).2.2 (γ r).1) t

/-- For a trajectory that starts in `Ω(α)`, when the inflection surface lies outside `Ω(α)`
(`disjoint_inflectionSurface_Omega`), it makes no difference whether leaving `Ω(α)` and crossing
the surface outwards are asked for in the same excursion or at unrelated times: a crossing alone
already gives the whole excursion. -/
theorem isTypeIIOscillation_iff_of_mem_Omega {δ α F₁₃ F₁₁₁ : ℝ} {γ : ℝ → ℝ × ℝ × ℝ}
    (hγ : ContinuousOn γ (Ici 0)) (h0 : γ 0 ∈ Omega α F₁₃)
    (hd : Disjoint (inflectionSurface δ α F₁₃ F₁₁₁) (Omega α F₁₃)) :
    IsTypeIIOscillation δ α F₁₃ F₁₁₁ γ ↔ HasExitAndOutwardCrossing δ α F₁₃ F₁₁₁ γ := by
  constructor
  · rintro ⟨t₀, t₁, h₀, h₁, -, hout, hG, hder⟩
    exact ⟨⟨t₁, h₀.trans_lt h₁, hout t₁ ⟨h₁, le_rfl⟩⟩, t₁, h₀.trans_lt h₁, hG, hder⟩
  · rintro ⟨-, t₁, h₁, hG, hder⟩
    have hout : γ t₁ ∉ Omega α F₁₃ := disjoint_left.1 hd hG
    have hcl : IsClosed (Icc 0 t₁ ∩ γ ⁻¹' Omega α F₁₃) :=
      (hγ.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_Omega α F₁₃)
    have hcomp : IsCompact (Icc 0 t₁ ∩ γ ⁻¹' Omega α F₁₃) :=
      isCompact_Icc.of_isClosed_subset hcl inter_subset_left
    have hmem := hcomp.sSup_mem ⟨0, ⟨le_rfl, h₁.le⟩, h0⟩
    refine ⟨_, t₁, hmem.1.1, lt_of_le_of_ne hmem.1.2 fun he => hout (he ▸ hmem.2), hmem.2,
      fun t ht hin => ?_, hG, hder⟩
    exact absurd (le_csSup hcomp.bddAbove ⟨⟨hmem.1.1.trans ht.1.le, ht.2⟩, hin⟩) (not_le.2 ht.1)

/-- **The early-warning criterion**, as a property of the parameters and of a level `λ_c`: for
every forward solution of the three-dimensional normal form (`normalFormJet`, without the source's
`O(δ²)` remainder) whose `u(0)` and `v(0)` are nonzero and small enough and whose `w(0)` lies in
`(λ_c, 0)`, the solution makes a Type II oscillation if and only if at some time `τ⁺ > 0` it
crosses the half-plane `u = 0` at a level `w(τ⁺) ∈ (λ_c, 0)` with `v(τ⁺) > v*_α(w(τ⁺))`.

The source's Theorem 3.3 is about this property for `F₁₃ > 0`, `F₁₁₁ < 0`, `H₃ < 0`, `H₁₁ < 0`,
every small enough `δ > 0` and every `α ∈ (α_c, α_s]`. There `λ_c = λ_c(α)` is the level at which
the separatrix closes into a periodic orbit (`IsClosingLevel`). The lower bound `α_c` is the
supremum of the unfolding values at most `α_s` whose frozen planar solutions from small initial
data never meet the singular canard (`CanardFree`). The upper bound `α_s` is the one below which
the Hopf cycle of the three-dimensional system stays the unique attractor, which this module does
not define.

Nothing is proved about the criterion here. The threshold `v*_α` belongs to a frozen level, while
the level `w` drifts during a turn of the three-dimensional system; what the threshold decides at
a frozen level is `isTypeIIArc_iff`.

Source: Sadhu (2021), Theorem 3.3. -/
def EarlyWarningCriterion (δ α F₁₃ F₁₁₁ H₃ H₁₁ lamC : ℝ) : Prop :=
  ∃ ρ > 0, ∀ γ : ℝ → ℝ × ℝ × ℝ,
    IsIntegralCurveOn γ (fun _ => normalFormJet δ α F₁₃ F₁₁₁ H₃ H₁₁) (Ici 0) →
    (γ 0).1 ≠ 0 → |(γ 0).1| < ρ → (γ 0).2.1 ≠ 0 → |(γ 0).2.1| < ρ →
    lamC < (γ 0).2.2 → (γ 0).2.2 < 0 →
    (IsTypeIIOscillation δ α F₁₃ F₁₁₁ γ ↔
      ∃ τ > 0, (γ τ).1 = 0 ∧ (γ τ).2.2 < 0 ∧ lamC < (γ τ).2.2 ∧
        vStar δ α F₁₃ F₁₁₁ (γ τ).2.2 < (γ τ).2.1)

end

end SingularHopfSeparatrix
