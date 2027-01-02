/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.ODE.LienardFirstArc
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Analysis.ODE.ThresholdBarrier

/-! # The critical first arc of a Liénard equation

A first arc (`IsFirstArc`) of `u' = v + f(u)`, `v' = -u` is the graph `v = q(u)` of an orbit from
a point `(0, q 0)` with `u' > 0` up to its first turn, the abscissa `U` at which `u' = 0`. Write
`s = q + f` for the horizontal speed `u'` on it.

* **Order.** Two first arcs of one drift never cross, the lower one turns no later, and any one
  point before the turn determines the whole arc (`IsFirstArc.lt_of_lt`,
  `IsFirstArc.turn_le_of_lt`, `IsFirstArc.unique`).
* **Existence.** If `f(u) → -∞` as `u → ∞`, a first arc starts from every height `v` with
  `v + f(0) > 0` (`exists_firstArc`). If `f` is also continuously differentiable with `f'(0) < 2`,
  the first arcs fill the region `u ≥ 0`, `v + f(u) > 0` (`exists_firstArc_through`).
* **Curvature.** At an interior abscissa `u`, `q''(u) ≥ 0` says that `s/u + u/s ≤ f'(u)`. Let `f'`
  increase up to its strict maximum at `c > 0`, with `f'(c) > 2`, and let `m < 1` be the smaller
  root of `r + 1/r = f'(c)`. The first arc with speed `m c` at `c` is **critical**
  (`exists_criticalArc`): it is tangent to the inflection locus there, with `q''(c) = 0`, and the
  heights below its own are exactly the initial interval of heights whose first arcs are strictly
  concave.
* **Two types.** A first arc that bends upwards somewhere has a local minimum and after it a local
  maximum of its slope (`IsFirstArc.exists_isLocalMin_isLocalMax`).
* **Dependence on the drift.** A steeper drift has a lower critical arc
  (`IsFirstArc.speed_zero_lt_of_deriv_lt`).

The setting is that of S. Sadhu, arXiv:2105.09411v1, §3.3.1, where `f` is a cubic and the critical
arc separates small oscillations from large ones. The general statements and their proofs are
derived here.
-/

@[expose] public section

namespace LienardFirstArc

open Set Filter Topology

variable {f q q₁ q₂ : ℝ → ℝ} {U U₁ U₂ : ℝ}

/-- **A first arc in terms of the orbit.** `q` runs from `q 0` to the first `u = U > 0` at which
`u' = q + f(u)` vanishes, solving the orbital equation `q' = -u / (q + f(u))` in between. For a
continuous drift the equation is needed only inside `(0, U)`; its one-sided form at `0` follows.
The continuity on `[0, U]` is what ties `q` to the orbit through `(0, q 0)`: the equation alone,
on the open interval, is met by every orbit segment over it. -/
theorem isFirstArc_iff (hf : Continuous f) :
    IsFirstArc f q U ↔ 0 < U ∧ ContinuousOn q (Icc 0 U) ∧ (∀ u ∈ Ico 0 U, 0 < q u + f u) ∧
      q U + f U = 0 ∧ ∀ u ∈ Ioo 0 U, HasDerivAt q (-u / (q u + f u)) u := by
  refine ⟨fun h => ⟨h.turn_pos, h.continuousOn, h.speed_pos, h.speed_turn, fun u hu =>
    (h.slope u ⟨hu.1.le, hu.2⟩).hasDerivAt (Ici_mem_nhds hu.1)⟩, ?_⟩
  rintro ⟨hU, hq, hpos, hturn, hd⟩
  refine ⟨hU, hq, hpos, hturn, fun u hu => ?_⟩
  rcases hu.1.eq_or_lt with rfl | h0
  · have hs := hpos 0 hu
    have hq0 : Tendsto q (𝓝[>] 0) (𝓝 (q 0)) :=
      ((hq 0 ⟨le_rfl, hU.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hU)).tendsto
    refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo 0 U)
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      ((hq 0 ⟨le_rfl, hU.le⟩).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsGT hU) ?_
    have hlim : Tendsto (fun x => -x / (q x + f x)) (𝓝[>] 0) (𝓝 (-0 / (q 0 + f 0))) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).neg.div
        (hq0.add (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)) hs.ne'
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hU] with x hx using (hd x hx).deriv.symm
  · exact (hd u ⟨h0, hu.2⟩).hasDerivWithinAt

/-! ### Two first arcs of one drift never cross -/

private lemma hasDerivWithinAt_diff (h₁ : IsFirstArc f q₁ U₁) (h₂ : IsFirstArc f q₂ U₂) {u : ℝ}
    (hu₁ : u ∈ Ico 0 U₁) (hu₂ : u ∈ Ico 0 U₂) :
    HasDerivWithinAt (fun t => q₂ t - q₁ t)
      (u / ((q₁ u + f u) * (q₂ u + f u)) * (q₂ u - q₁ u)) (Ici 0) u := by
  have s₁ := (h₁.speed_pos u hu₁).ne'
  have s₂ := (h₂.speed_pos u hu₂).ne'
  refine ((h₂.slope u hu₂).sub (h₁.slope u hu₁)).congr_deriv ?_
  field_simp
  ring

private lemma diff_eq_zero (hf : Continuous f) (h₁ : IsFirstArc f q₁ U₁)
    (h₂ : IsFirstArc f q₂ U₂) {b c : ℝ} (hb₁ : b < U₁) (hb₂ : b < U₂) (hc : c ∈ Icc 0 b)
    (h : q₂ c = q₁ c) : ∀ x ∈ Icc 0 b, q₂ x - q₁ x = 0 := by
  have m₁ {x : ℝ} (hx : x ∈ Icc 0 b) : x ∈ Ico 0 U₁ := ⟨hx.1, hx.2.trans_lt hb₁⟩
  have m₂ {x : ℝ} (hx : x ∈ Icc 0 b) : x ∈ Ico 0 U₂ := ⟨hx.1, hx.2.trans_lt hb₂⟩
  have c₁ : ContinuousOn q₁ (Icc 0 b) := h₁.continuousOn.mono (Icc_subset_Icc_right hb₁.le)
  have c₂ : ContinuousOn q₂ (Icc 0 b) := h₂.continuousOn.mono (Icc_subset_Icc_right hb₂.le)
  have hd : ContinuousOn (fun t => q₂ t - q₁ t) (Icc 0 b) := c₂.sub c₁
  have hκ : ContinuousOn (fun u => u / ((q₁ u + f u) * (q₂ u + f u))) (Icc 0 b) := by
    refine continuousOn_id.div ((c₁.add hf.continuousOn).mul (c₂.add hf.continuousOn)) ?_
    intro x hx
    exact (mul_pos (h₁.speed_pos x (m₁ hx)) (h₂.speed_pos x (m₂ hx))).ne'
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hκ
  intro x hx
  rcases le_total c x with hcx | hxc
  · refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (a := c) (b := b) (K := K)
      (f := fun t => q₂ t - q₁ t)
      (f' := fun u => u / ((q₁ u + f u) * (q₂ u + f u)) * (q₂ u - q₁ u))
      (hd.mono (Icc_subset_Icc_left hc.1)) ?_ (by simp [h]) ?_ x ⟨hcx, hx.2⟩
    · intro y hy
      have hy' : y ∈ Icc 0 b := ⟨hc.1.trans hy.1, hy.2.le⟩
      exact (hasDerivWithinAt_diff h₁ h₂ (m₁ hy') (m₂ hy')).mono (Ici_subset_Ici.2 hy'.1)
    · intro y hy
      have hy' : y ∈ Icc 0 b := ⟨hc.1.trans hy.1, hy.2.le⟩
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hK y hy') (norm_nonneg _)
  · have hmono : MonotoneOn (fun t => (q₂ t - q₁ t) ^ 2) (Icc 0 c) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 c)
        ((hd.mono (Icc_subset_Icc_right hc.2)).pow 2) ?_ ?_
      · intro y hy
        rw [interior_Icc] at hy
        have hy' : y ∈ Icc 0 b := ⟨hy.1.le, hy.2.le.trans hc.2⟩
        exact (((hasDerivWithinAt_diff h₁ h₂ (m₁ hy') (m₂ hy')).hasDerivAt
          (Ici_mem_nhds hy.1)).pow 2).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        have hy' : y ∈ Icc 0 b := ⟨hy.1.le, hy.2.le.trans hc.2⟩
        have hp := mul_pos (h₁.speed_pos y (m₁ hy')) (h₂.speed_pos y (m₂ hy'))
        rw [(((hasDerivWithinAt_diff h₁ h₂ (m₁ hy') (m₂ hy')).hasDerivAt
          (Ici_mem_nhds hy.1)).fun_pow 2).deriv]
        have hq : 0 ≤ y / ((q₁ y + f y) * (q₂ y + f y)) := div_nonneg hy.1.le hp.le
        have := mul_nonneg hq (sq_nonneg (q₂ y - q₁ y))
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        nlinarith
    have h2 := hmono (⟨hx.1, hxc⟩ : x ∈ Icc 0 c) (⟨hc.1, le_rfl⟩ : c ∈ Icc 0 c) hxc
    have h3 : (q₂ x - q₁ x) ^ 2 ≤ 0 := by simpa [h] using h2
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h3 (sq_nonneg _))

/-- **First arcs don't cross.** For a continuous drift, if one first arc lies strictly below
another at one abscissa that both have reached before their turns, it does so at every such
abscissa. -/
theorem IsFirstArc.lt_of_lt (hf : Continuous f) (h₁ : IsFirstArc f q₁ U₁)
    (h₂ : IsFirstArc f q₂ U₂) {a u : ℝ} (ha₁ : a ∈ Ico 0 U₁) (ha₂ : a < U₂) (h : q₁ a < q₂ a)
    (hu₁ : u ∈ Ico 0 U₁) (hu₂ : u < U₂) : q₁ u < q₂ u := by
  by_contra hcon
  rw [not_lt] at hcon
  set b := max a u with hb
  have hb₁ : b < U₁ := max_lt ha₁.2 hu₁.2
  have hb₂ : b < U₂ := max_lt ha₂ hu₂
  have hsub : uIcc a u ⊆ Icc 0 b := by
    intro x hx
    rw [mem_uIcc] at hx
    rcases hx with hx | hx
    · exact ⟨ha₁.1.trans hx.1, hx.2.trans (le_max_right _ _)⟩
    · exact ⟨hu₁.1.trans hx.1, hx.2.trans (le_max_left _ _)⟩
  have hd : ContinuousOn (fun t => q₂ t - q₁ t) (uIcc a u) :=
    ((h₂.continuousOn.mono (Icc_subset_Icc_right hb₂.le)).sub
      (h₁.continuousOn.mono (Icc_subset_Icc_right hb₁.le))).mono hsub
  have h0 : (0 : ℝ) ∈ uIcc (q₂ a - q₁ a) (q₂ u - q₁ u) :=
    mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
  obtain ⟨c, hc, hc0⟩ := intermediate_value_uIcc hd h0
  have := diff_eq_zero hf h₁ h₂ hb₁ hb₂ (hsub hc) (sub_eq_zero.1 hc0) a
    ⟨ha₁.1, le_max_left _ _⟩
  linarith

/-- If a first arc stays at or below another one, it doesn't turn later. -/
theorem IsFirstArc.turn_le_of_le (h₁ : IsFirstArc f q₁ U₁)
    (h₂ : IsFirstArc f q₂ U₂) (h : ∀ u ∈ Ico 0 (min U₁ U₂), q₁ u ≤ q₂ u) : U₁ ≤ U₂ := by
  by_contra hlt
  rw [not_le] at hlt
  rw [min_eq_right hlt.le] at h
  have hcl : closure (Ico 0 U₂) = Icc 0 U₂ := closure_Ico h₂.turn_pos.ne
  have hle : q₁ U₂ ≤ q₂ U₂ := by
    refine ContinuousWithinAt.closure_le (s := Ico 0 U₂) ?_
      ((h₁.continuousOn U₂ ⟨h₂.turn_pos.le, hlt.le⟩).mono
        (fun x hx => ⟨hx.1, hx.2.le.trans hlt.le⟩))
      ((h₂.continuousOn U₂ ⟨h₂.turn_pos.le, le_rfl⟩).mono Ico_subset_Icc_self) h
    rw [hcl]
    exact ⟨h₂.turn_pos.le, le_rfl⟩
  have := h₁.speed_pos U₂ ⟨h₂.turn_pos.le, hlt⟩
  linarith [h₂.speed_turn]

/-- The first arc that starts lower turns no later. -/
theorem IsFirstArc.turn_le_of_lt (hf : Continuous f) (h₁ : IsFirstArc f q₁ U₁)
    (h₂ : IsFirstArc f q₂ U₂) (h : q₁ 0 < q₂ 0) : U₁ ≤ U₂ :=
  h₁.turn_le_of_le h₂ fun _ hu =>
    (h₁.lt_of_lt hf h₂ ⟨le_rfl, h₁.turn_pos⟩ h₂.turn_pos h
      ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩ (hu.2.trans_le (min_le_right _ _))).le

/-- **A first arc is determined by any one of its points before the turn.** -/
theorem IsFirstArc.unique (hf : Continuous f) (h₁ : IsFirstArc f q₁ U₁)
    (h₂ : IsFirstArc f q₂ U₂) {a : ℝ} (ha₁ : a ∈ Ico 0 U₁) (ha₂ : a < U₂) (h : q₁ a = q₂ a) :
    U₁ = U₂ ∧ EqOn q₁ q₂ (Icc 0 U₁) := by
  have heq : ∀ u ∈ Ico 0 (min U₁ U₂), q₁ u = q₂ u := by
    intro u hu
    have h1 : max a u < U₁ := max_lt ha₁.2 (hu.2.trans_le (min_le_left _ _))
    have h2 : max a u < U₂ := max_lt ha₂ (hu.2.trans_le (min_le_right _ _))
    have := diff_eq_zero hf h₁ h₂ h1 h2 ⟨ha₁.1, le_max_left _ _⟩ h.symm u
      ⟨hu.1, le_max_right _ _⟩
    linarith
  have hU : U₁ = U₂ := le_antisymm (h₁.turn_le_of_le h₂ fun u hu => (heq u hu).le)
    (h₂.turn_le_of_le h₁ fun u hu => (heq u (by rwa [min_comm])).ge)
  subst hU
  refine ⟨rfl, fun u hu => ?_⟩
  rcases hu.2.eq_or_lt with rfl | hlt
  · linarith [h₁.speed_turn, h₂.speed_turn]
  · exact heq u ⟨hu.1, by rwa [min_self]⟩

/-! ### Every point ahead of the first turn lies on a first arc -/

/-- A solution of `q' = -u / (q + f(u))` through a given point of `{q + f(u) > 0}` that can't be
continued: on both sides it leaves every compact subset of that region. -/
private lemma exists_maximal (hf : Continuous f) {u₀ v₀ : ℝ} (h : 0 < v₀ + f u₀) :
    ∃ (I : Set ℝ) (q : ℝ → ℝ), q u₀ = v₀ ∧ IsOpen I ∧ u₀ ∈ I ∧
      (∀ a ∈ I, ∀ b ∈ I, Icc a b ⊆ I) ∧
      (∀ u ∈ I, 0 < q u + f u ∧ HasDerivAt q (-u / (q u + f u)) u) ∧
      ∀ K : Set (ℝ × ℝ), IsCompact K → (∀ p ∈ K, 0 < p.2 + f p.1) →
        (∃ c ∈ I, ∀ t ∈ I, c ≤ t → (t, q t) ∉ K) ∧ ∃ c ∈ I, ∀ t ∈ I, t ≤ c → (t, q t) ∉ K := by
  have hs : Continuous fun p : ℝ × ℝ => p.2 + f p.1 :=
    continuous_snd.add (hf.comp continuous_fst)
  have hlip : ∀ p ∈ {p : ℝ × ℝ | 0 < p.2 + f p.1}, ∃ C : NNReal, ∃ s ∈ 𝓝 p, ∀ t x y : ℝ,
      (t, x) ∈ s ∩ {p : ℝ × ℝ | 0 < p.2 + f p.1} →
      (t, y) ∈ s ∩ {p : ℝ × ℝ | 0 < p.2 + f p.1} →
        dist (-t / (x + f t)) (-t / (y + f t)) ≤ C * dist x y := by
    intro p hp
    have hp' : 0 < p.2 + f p.1 := hp
    set σ := p.2 + f p.1 with hσ
    refine ⟨⟨(|p.1| + 1) / (σ / 2 * (σ / 2)), by positivity⟩,
      {z : ℝ × ℝ | σ / 2 < z.2 + f z.1} ∩ {z : ℝ × ℝ | |z.1| < |p.1| + 1}, ?_, ?_⟩
    · refine inter_mem ((isOpen_lt continuous_const hs).mem_nhds ?_)
        ((isOpen_lt continuous_fst.abs continuous_const).mem_nhds ?_)
      · change σ / 2 < p.2 + f p.1
        rw [← hσ]; linarith
      · change |p.1| < |p.1| + 1
        linarith
    · rintro t x y ⟨⟨hx, ht⟩, -⟩ ⟨⟨hy, -⟩, -⟩
      change σ / 2 < x + f t at hx
      change σ / 2 < y + f t at hy
      change |t| < |p.1| + 1 at ht
      have hx0 : 0 < x + f t := by linarith
      have hy0 : 0 < y + f t := by linarith
      have hprod : σ / 2 * (σ / 2) ≤ (x + f t) * (y + f t) :=
        mul_le_mul hx.le hy.le (by linarith) hx0.le
      change dist (-t / (x + f t)) (-t / (y + f t)) ≤ (|p.1| + 1) / (σ / 2 * (σ / 2)) * dist x y
      rw [Real.dist_eq, Real.dist_eq]
      have he : -t / (x + f t) - -t / (y + f t) = t * (x - y) / ((x + f t) * (y + f t)) := by
        field_simp
        ring
      rw [he, abs_div, abs_mul, abs_of_pos (mul_pos hx0 hy0), div_mul_eq_mul_div]
      have hnum : |t| * |x - y| ≤ (|p.1| + 1) * |x - y| :=
        mul_le_mul_of_nonneg_right ht.le (abs_nonneg _)
      exact div_le_div₀ (by positivity) hnum (by positivity) hprod
  obtain ⟨I, q, hq, hI, hu, hord, hsol, hexit⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact
      {p : ℝ × ℝ | 0 < p.2 + f p.1} (fun p => -p.1 / (p.2 + f p.1)) u₀ v₀
      (isOpen_lt continuous_const hs) h
      (continuous_fst.neg.continuousOn.div hs.continuousOn fun p hp => (ne_of_gt hp)) hlip
  exact ⟨I, q, hq, hI, hu, hord, hsol, fun K hK hK' => hexit K hK hK'⟩

/-- A maximal solution that is defined at `0` gives a first arc, as soon as the drift falls below
every bound to the right. -/
private lemma exists_firstArc_of_maximal (hf : Continuous f) (hlim : Tendsto f atTop atBot)
    {I : Set ℝ} {q : ℝ → ℝ} (hI : IsOpen I) (h0 : (0 : ℝ) ∈ I)
    (hord : ∀ a ∈ I, ∀ b ∈ I, Icc a b ⊆ I)
    (hsol : ∀ u ∈ I, 0 < q u + f u ∧ HasDerivAt q (-u / (q u + f u)) u)
    (hexit : ∀ K : Set (ℝ × ℝ), IsCompact K → (∀ p ∈ K, 0 < p.2 + f p.1) →
      ∃ c ∈ I, ∀ t ∈ I, c ≤ t → (t, q t) ∉ K) :
    ∃ (p : ℝ → ℝ) (U : ℝ), IsFirstArc f p U ∧ (∀ u ∈ I, 0 ≤ u → u < U) ∧
      ∀ u ∈ Ico 0 U, p u = q u := by
  have hanti : AntitoneOn q (I ∩ Ici 0) := by
    intro a ha b hb hab
    have hsub : Icc a b ⊆ I := hord a ha.1 b hb.1
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun x hx => (hsol x (hsub hx)).2.continuousAt.continuousWithinAt)
      (fun x hx => (hsol x (hsub (interior_subset hx))).2.differentiableAt.differentiableWithinAt)
      (fun x hx => ?_) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    rw [interior_Icc] at hx
    rw [(hsol x (hsub (Ioo_subset_Icc_self hx))).2.deriv]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [(mem_Ici.1 ha.2), hx.1])
      (hsol x (hsub (Ioo_subset_Icc_self hx))).1.le
  obtain ⟨R, hR⟩ := (hlim.eventually_le_atBot (-q 0)).exists_forall_of_atTop
  have hbdd : BddAbove (I ∩ Ici 0) := by
    refine ⟨R, fun t ht => ?_⟩
    by_contra hlt
    have h1 := hR t (not_le.1 hlt).le
    have h2 := hanti ⟨h0, le_rfl⟩ ht ht.2
    linarith [(hsol t ht.1).1]
  have hne : (I ∩ Ici (0 : ℝ)).Nonempty := ⟨0, h0, le_rfl⟩
  set U := sSup (I ∩ Ici 0) with hU
  have hlt : ∀ u ∈ I, 0 ≤ u → u < U := by
    intro u hu hu0
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hI u hu
    have : u + ε / 2 ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      exact half_lt_self hε)
    have := le_csSup hbdd ⟨this, mem_Ici.2 (by linarith)⟩
    linarith
  have hmem : ∀ u ∈ Ico 0 U, u ∈ I := by
    intro u hu
    obtain ⟨t, ht, hut⟩ := exists_lt_of_lt_csSup hne hu.2
    exact hord 0 h0 t ht.1 ⟨hu.1, hut.le⟩
  have hU0 : 0 < U := hlt 0 h0 le_rfl
  have hUI : U ∉ I := fun h => lt_irrefl _ (hlt U h hU0.le)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := 0) (b := U)).bddAbove_image hf.continuousOn
  have hbelow : BddBelow (q '' Ioo 0 U) := by
    refine ⟨-B, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have := hB (mem_image_of_mem f (Ioo_subset_Icc_self hu))
    linarith [(hsol u (hmem u ⟨hu.1.le, hu.2⟩)).1]
  obtain ⟨L, hL⟩ : ∃ L, Tendsto q (𝓝[<] U) (𝓝 L) :=
    ⟨_, AntitoneOn.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.2 hU0)
      (hanti.mono fun u hu => ⟨hmem u ⟨hu.1.le, hu.2⟩, hu.1.le⟩) hbelow⟩
  have hcont : ∀ y, Tendsto q (𝓝[<] U) (𝓝 y) →
      ContinuousOn (Function.update q U y) (Icc 0 U) := by
    intro y hy u hu
    rcases hu.2.eq_or_lt with rfl | hlt'
    · have : ContinuousWithinAt (Function.update q U y) (Iic U) U := by
        rw [continuousWithinAt_update_same]
        refine hy.mono_left (nhdsWithin_mono _ ?_)
        intro x hx
        exact lt_of_le_of_ne hx.1 hx.2
      exact this.mono fun x hx => hx.2
    · have hq : ContinuousAt (Function.update q U y) u :=
        ((hsol u (hmem u ⟨hu.1, hlt'⟩)).2.continuousAt).congr
          (by filter_upwards [isOpen_ne.mem_nhds hlt'.ne] with x hx using
            (Function.update_of_ne hx _ _).symm)
      exact hq.continuousWithinAt
  have hLzero : L + f U = 0 := by
    by_contra hne0
    have hnn : 0 ≤ L + f U := by
      refine ge_of_tendsto (hL.add (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)) ?_
      filter_upwards [Ioo_mem_nhdsLT hU0] with x hx
      exact (hsol x (hmem x ⟨hx.1.le, hx.2⟩)).1.le
    have hpos : 0 < L + f U := lt_of_le_of_ne hnn (Ne.symm hne0)
    obtain ⟨c, hc, hcK⟩ := hexit ((fun t => (t, Function.update q U L t)) '' Icc 0 U)
      (isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk (hcont L hL))) (by
        rintro _ ⟨t, ht, rfl⟩
        rcases ht.2.eq_or_lt with rfl | hlt'
        · simpa using hpos
        · simpa [Function.update_of_ne hlt'.ne] using (hsol t (hmem t ⟨ht.1, hlt'⟩)).1)
    have hm : max c 0 ∈ I := by
      rcases le_total c 0 with h | h
      · rwa [max_eq_right h]
      · rwa [max_eq_left h]
    have hm' := hlt _ hm (le_max_right _ _)
    exact hcK _ hm (le_max_left _ _) ⟨max c 0, ⟨le_max_right _ _, hm'.le⟩, by
      simp [Function.update_of_ne hm'.ne]⟩
  refine ⟨Function.update q U L, U, ⟨hU0, hcont L hL, ?_, by simpa using hLzero, ?_⟩, hlt, ?_⟩
  · intro u hu
    rw [Function.update_of_ne hu.2.ne]
    exact (hsol u (hmem u hu)).1
  · intro u hu
    rw [Function.update_of_ne hu.2.ne]
    refine HasDerivAt.hasDerivWithinAt ((hsol u (hmem u hu)).2.congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_ne.mem_nhds hu.2.ne] with x hx using Function.update_of_ne hx _ _
  · intro u hu
    exact Function.update_of_ne hu.2.ne _ _

/-- **First arcs exist at every height.** If the drift `f` is continuous and tends to `-∞` to the
right, then a first arc starts from every height `v` with `v + f 0 > 0`. -/
theorem exists_firstArc (hf : Continuous f) (hlim : Tendsto f atTop atBot) {v : ℝ}
    (hv : 0 < v + f 0) : ∃ (q : ℝ → ℝ) (U : ℝ), IsFirstArc f q U ∧ q 0 = v := by
  obtain ⟨I, q, hq, hI, h0, hord, hsol, hexit⟩ := exists_maximal hf hv
  obtain ⟨p, U, hp, -, hpq⟩ := exists_firstArc_of_maximal hf hlim hI h0 hord hsol
    fun K hK hK' => (hexit K hK hK').1
  exact ⟨p, U, hp, by rw [hpq 0 ⟨le_rfl, hp.turn_pos⟩, hq]⟩

/-- Below a maximal solution's point `u₀` the speed stays away from zero: this is where the slope
of the drift at the origin has to be less than `2`. -/
private lemma exists_speed_lower_bound (hf : Differentiable ℝ f) (hc : Continuous (deriv f))
    (h0 : deriv f 0 < 2) {I : Set ℝ} {q : ℝ → ℝ} {u₀ : ℝ} (hu₀ : 0 < u₀) (hu : u₀ ∈ I)
    (hord : ∀ a ∈ I, ∀ b ∈ I, Icc a b ⊆ I) (hpos : ∀ t ∈ I, t ≤ u₀ → 0 < t)
    (hsol : ∀ u ∈ I, 0 < q u + f u ∧ HasDerivAt q (-u / (q u + f u)) u) :
    ∃ m > 0, (∀ t ∈ I, t ≤ u₀ → m * t ≤ q t + f t) ∧
      ∃ c > 0, ∀ t ∈ I, t ≤ u₀ → c ≤ q t + f t := by
  have hs : ∀ u ∈ I, HasDerivAt (fun t => q t + f t) (-u / (q u + f u) + deriv f u) u :=
    fun u hu' => (hsol u hu').2.add (hf u).hasDerivAt
  obtain ⟨F, hF⟩ := (isCompact_Icc (a := 0) (b := u₀)).exists_bound_of_continuousOn hc.continuousOn
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF 0 ⟨le_rfl, hu₀.le⟩)
  have hF' : ∀ t ∈ Icc 0 u₀, deriv f t ≤ F := fun t ht => (le_abs_self _).trans (hF t ht)
  set m := min ((q u₀ + f u₀) / (2 * u₀)) (1 / (F + 1)) with hm
  have hs₀ := (hsol u₀ hu).1
  have hm0 : 0 < m := lt_min (by positivity) (by positivity)
  have hm1 : m * u₀ < q u₀ + f u₀ := by
    have h1 : m * u₀ ≤ (q u₀ + f u₀) / (2 * u₀) * u₀ :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hu₀.le
    have h2 : (q u₀ + f u₀) / (2 * u₀) * u₀ = (q u₀ + f u₀) / 2 := by field_simp
    linarith
  have hm2 : F + 1 ≤ 1 / m := by
    rw [le_div_iff₀ hm0]
    have := mul_le_mul_of_nonneg_left (min_le_right ((q u₀ + f u₀) / (2 * u₀)) (1 / (F + 1)))
      (show 0 ≤ F + 1 by linarith)
    rwa [mul_one_div_cancel (by linarith : F + 1 ≠ 0)] at this
  have hray : ∀ t ∈ I, t ≤ u₀ → m * t ≤ q t + f t := by
    intro t ht htu
    by_contra hlt
    rw [not_le] at hlt
    have hsub : Icc t u₀ ⊆ I := hord t ht u₀ hu
    have ht0 := hpos t ht htu
    have := image_le_of_deriv_right_lt_deriv_boundary (f := fun x => q x + f x)
      (f' := fun x => -x / (q x + f x) + deriv f x) (B := fun x => m * x) (B' := fun _ => m)
      (a := t) (b := u₀)
      (fun x hx => (hs x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hs x (hsub (Ico_subset_Icc_self hx))).hasDerivWithinAt) hlt.le
      (fun x => by simpa using (hasDerivAt_id x).const_mul m) (fun x hx hxe => by
        have hx0 : 0 < x := ht0.trans_le hx.1
        change q x + f x = m * x at hxe
        have h1 : -x / (q x + f x) = -(1 / m) := by
          rw [hxe]; field_simp
        rw [h1]
        linarith [hF' x ⟨hx0.le, hx.2.le⟩]) ⟨htu, le_rfl⟩
    exact absurd this (not_le.2 hm1)
  refine ⟨m, hm0, hray, ?_⟩
  -- the slope of `f` is at most `κ < 2` on `[0, u₁]`
  set κ := (deriv f 0 + 2) / 2 with hκ
  have hκ2 : 0 < 2 - κ := by rw [hκ]; linarith
  obtain ⟨u₁, hu₁, hu₁₀, hκ'⟩ : ∃ u₁ > 0, u₁ ≤ u₀ ∧ ∀ t ∈ Icc 0 u₁, deriv f t ≤ κ := by
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), deriv f t < κ :=
      hc.continuousAt.eventually_lt continuousAt_const (by rw [hκ]; linarith)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min u₀ (ε / 2), lt_min hu₀ (half_pos hε), min_le_left _ _, fun t ht => (hball ?_).le⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact (ht.2.trans (min_le_right _ _)).trans_lt (half_lt_self hε)
  set u₂ := u₁ * Real.exp (-((F + 1) / (2 - κ))) with hu₂
  have hu₂0 : 0 < u₂ := by positivity
  have hu₂1 : u₂ ≤ u₁ := by
    have : Real.exp (-((F + 1) / (2 - κ))) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ (F + 1) / (2 - κ) := by positivity
      linarith)
    exact mul_le_of_le_one_right hu₁.le this
  refine ⟨min u₂ (m * u₂), lt_min hu₂0 (by positivity), fun t ht htu => ?_⟩
  have ht0 := hpos t ht htu
  rcases le_total u₂ t with h2t | ht2
  · exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left h2t hm0.le).trans (hray t ht htu))
  -- `s / u + (2 - κ) log u` falls, so `s / u` is large at `u₂`
  have hmem : ∀ x ∈ Icc t u₁, x ∈ I := fun x hx => hord t ht u₀ hu ⟨hx.1, hx.2.trans hu₁₀⟩
  have hratio : F + 1 ≤ (q u₂ + f u₂) / u₂ := by
    have hderiv : ∀ x ∈ Icc t u₁, HasDerivAt
        (fun x => (q x + f x) / x + (2 - κ) * Real.log x)
        (((-x / (q x + f x) + deriv f x) * x - (q x + f x) * 1) / x ^ 2 + (2 - κ) * x⁻¹) x := by
      intro x hx
      have hx0 : x ≠ 0 := (ht0.trans_le hx.1).ne'
      exact ((hs x (hmem x hx)).fun_div (hasDerivAt_id x) hx0).add
        ((Real.hasDerivAt_log hx0).const_mul _)
    have hanti : AntitoneOn (fun x => (q x + f x) / x + (2 - κ) * Real.log x) (Icc t u₁) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => ?_)
      have hx' := interior_subset hx
      have hx0 : 0 < x := ht0.trans_le hx'.1
      have hsx := (hsol x (hmem x hx')).1
      rw [(hderiv x hx').deriv]
      have h1 : ((-x / (q x + f x) + deriv f x) * x - (q x + f x) * 1) / x ^ 2 + (2 - κ) * x⁻¹
          = (deriv f x - κ) / x - (q x + f x - x) ^ 2 / ((q x + f x) * x ^ 2) := by
        field_simp
        ring
      rw [h1]
      have h2 : (deriv f x - κ) / x ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [hκ' x ⟨hx0.le, hx'.2⟩]) hx0.le
      have h3 : 0 ≤ (q x + f x - x) ^ 2 / ((q x + f x) * x ^ 2) := by positivity
      linarith
    have h1 := hanti ⟨ht2, hu₂1⟩ ⟨ht2.trans hu₂1, le_rfl⟩ hu₂1
    have h2 : Real.log u₂ = Real.log u₁ - (F + 1) / (2 - κ) := by
      rw [hu₂, Real.log_mul hu₁.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    have h3 : (2 - κ) * ((F + 1) / (2 - κ)) = F + 1 := by field_simp
    have h4 : 0 < (q u₁ + f u₁) / u₁ :=
      div_pos (hsol u₁ (hmem u₁ ⟨ht2.trans hu₂1, le_rfl⟩)).1 hu₁
    simp only [h2, mul_sub, h3] at h1
    linarith
  have hanti : AntitoneOn (fun x => q x + f x - F * x) (Icc t u₂) := by
    have hderiv : ∀ x ∈ Icc t u₂, HasDerivAt (fun x => q x + f x - F * x)
        (-x / (q x + f x) + deriv f x - F * 1) x := fun x hx =>
      (hs x (hmem x ⟨hx.1, hx.2.trans hu₂1⟩)).sub ((hasDerivAt_id x).const_mul F)
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    have hx' := interior_subset hx
    have hx0 : 0 < x := ht0.trans_le hx'.1
    rw [(hderiv x hx').deriv]
    have h1 : -x / (q x + f x) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith)
      (hsol x (hmem x ⟨hx'.1, hx'.2.trans hu₂1⟩)).1.le
    linarith [hF' x ⟨hx0.le, hx'.2.trans (hu₂1.trans hu₁₀)⟩]
  have h1 := hanti ⟨le_rfl, ht2⟩ ⟨ht2, le_rfl⟩ ht2
  have h2 := (le_div_iff₀ hu₂0).1 hratio
  simp only at h1
  refine (min_le_left _ _).trans ?_
  nlinarith [mul_nonneg hF0 ht0.le]

/-- **The first arcs fill the region ahead of the turn.** Let `f` be continuously differentiable
with `f(u) → -∞` as `u → ∞` and `f'(0) < 2`, so that the equilibrium `(0, -f(0))` is no unstable
node. Then every point `(u₀, v₀)` with `u₀ ≥ 0` and `v₀ + f(u₀) > 0` lies on a first arc, before
its turn; by `IsFirstArc.unique` there is only one. -/
theorem exists_firstArc_through (hf : Differentiable ℝ f) (hc : Continuous (deriv f))
    (hlim : Tendsto f atTop atBot) (h0 : deriv f 0 < 2) {u₀ v₀ : ℝ} (hu₀ : 0 ≤ u₀)
    (hv₀ : 0 < v₀ + f u₀) :
    ∃ (q : ℝ → ℝ) (U : ℝ), IsFirstArc f q U ∧ u₀ < U ∧ q u₀ = v₀ := by
  obtain ⟨I, q, hq, hI, hu, hord, hsol, hexit⟩ := exists_maximal hf.continuous hv₀
  have h0I : (0 : ℝ) ∈ I := by
    by_contra h0I
    have hpos : ∀ t ∈ I, t ≤ u₀ → 0 < t := by
      intro t ht htu
      by_contra hle
      exact h0I (hord t ht u₀ hu ⟨not_lt.1 hle, hu₀⟩)
    have hu₀' : 0 < u₀ := hpos u₀ hu le_rfl
    obtain ⟨m, hm, hray, c, hc0, hcs⟩ :=
      exists_speed_lower_bound hf hc h0 hu₀' hu hord hpos hsol
    set α := sInf (I ∩ Iic u₀) with hα
    have hbdd : BddBelow (I ∩ Iic u₀) := ⟨0, fun t ht => (hpos t ht.1 ht.2).le⟩
    have hne : (I ∩ Iic u₀).Nonempty := ⟨u₀, hu, le_rfl⟩
    have hlt : ∀ u ∈ I, u ≤ u₀ → α < u := by
      intro u hu' huu
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hI u hu'
      have h1 : u - ε / 2 ∈ I := hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg,
          abs_of_pos (half_pos hε)]
        exact half_lt_self hε)
      have := csInf_le hbdd ⟨h1, mem_Iic.2 (by linarith)⟩
      linarith
    have hmem : ∀ u ∈ Ioc α u₀, u ∈ I := by
      intro u hu'
      obtain ⟨t, ht, htu⟩ := exists_lt_of_csInf_lt hne hu'.1
      exact hord t ht.1 u₀ hu ⟨htu.le, hu'.2⟩
    have hαu : α < u₀ := hlt u₀ hu le_rfl
    have hsub : ∀ {a b : ℝ}, a ∈ Ioo α u₀ → b ∈ Ioo α u₀ → Icc a b ⊆ I := fun ha hb =>
      hord _ (hmem _ ⟨ha.1, ha.2.le⟩) _ (hmem _ ⟨hb.1, hb.2.le⟩)
    have hanti : AntitoneOn q (Ioo α u₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
        (fun x hx => (hsol x (hmem x ⟨hx.1, hx.2.le⟩)).2.continuousAt.continuousWithinAt)
        (fun x hx => (hsol x (hmem x (Ioo_subset_Ioc_self
          (interior_subset hx)))).2.differentiableAt.differentiableWithinAt) (fun x hx => ?_)
      have hx' := hmem x (Ioo_subset_Ioc_self (interior_subset hx))
      rw [(hsol x hx').2.deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (by linarith [hpos x hx' (interior_subset hx).2.le]) (hsol x hx').1.le
    have hmono : MonotoneOn (fun x => q x + x / m) (Ioc α u₀) := by
      have hderiv : ∀ x ∈ Ioc α u₀, HasDerivAt (fun x => q x + x / m)
          (-x / (q x + f x) + 1 / m) x := fun x hx =>
        (hsol x (hmem x hx)).2.add ((hasDerivAt_id x).div_const m)
      refine monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
        (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => ?_)
      have hx' := interior_subset hx
      have hxI := hmem x hx'
      rw [(hderiv x hx').deriv, neg_div]
      have : x / (q x + f x) ≤ 1 / m := by
        rw [div_le_div_iff₀ (hsol x hxI).1 hm]
        linarith [hray x hxI hx'.2]
      linarith
    have habove : BddAbove (q '' Ioo α u₀) := by
      refine ⟨q u₀ + u₀ / m, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have h1 := hmono ⟨hx.1, hx.2.le⟩ ⟨hαu, le_rfl⟩ hx.2.le
      have h2 : 0 < x / m := div_pos (hpos x (hmem x ⟨hx.1, hx.2.le⟩) hx.2.le) hm
      simp only at h1
      linarith
    obtain ⟨L, hL⟩ : ∃ L, Tendsto q (𝓝[>] α) (𝓝 L) :=
      ⟨_, AntitoneOn.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.2 hαu) hanti habove⟩
    have hLc : c ≤ L + f α := by
      refine ge_of_tendsto
        (hL.add (hf.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)) ?_
      filter_upwards [Ioo_mem_nhdsGT hαu] with x hx
      exact hcs x (hmem x ⟨hx.1, hx.2.le⟩) hx.2.le
    have hcont : ContinuousOn (Function.update q α L) (Icc α u₀) := by
      intro u hu'
      rcases hu'.1.eq_or_lt with rfl | hlt'
      · have : ContinuousWithinAt (Function.update q α L) (Ici α) α := by
          rw [continuousWithinAt_update_same]
          refine hL.mono_left (nhdsWithin_mono _ ?_)
          intro x hx
          exact lt_of_le_of_ne hx.1 (Ne.symm hx.2)
        exact this.mono fun x hx => hx.1
      · have hq' : ContinuousAt (Function.update q α L) u :=
          ((hsol u (hmem u ⟨hlt', hu'.2⟩)).2.continuousAt).congr
            (by filter_upwards [isOpen_ne.mem_nhds hlt'.ne'] with x hx using
              (Function.update_of_ne hx _ _).symm)
        exact hq'.continuousWithinAt
    obtain ⟨d, hd, hdK⟩ := (hexit ((fun t => (t, Function.update q α L t)) '' Icc α u₀)
      (isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hcont)) (by
        rintro _ ⟨t, ht, rfl⟩
        rcases ht.1.eq_or_lt with rfl | hlt'
        · simpa using hc0.trans_le hLc
        · simpa [Function.update_of_ne hlt'.ne'] using (hsol t (hmem t ⟨hlt', ht.2⟩)).1)).2
    have hm' : min d u₀ ∈ I := by
      rcases le_total d u₀ with h | h
      · rwa [min_eq_left h]
      · rwa [min_eq_right h]
    have hm'' := hlt _ hm' (min_le_right _ _)
    exact hdK _ hm' (min_le_left _ _) ⟨min d u₀, ⟨hm''.le, min_le_right _ _⟩, by
      simp [Function.update_of_ne hm''.ne']⟩
  obtain ⟨p, U, hp, hlt, hpq⟩ := exists_firstArc_of_maximal hf.continuous hlim hI h0I hord hsol
    fun K hK hK' => (hexit K hK hK').1
  exact ⟨p, U, hp, hlt u₀ hu hu₀, by rw [hpq u₀ ⟨hu₀, hlt u₀ hu hu₀⟩, hq]⟩

/-! ### Rays through the origin as barriers for the speed -/

/-- A function whose derivative is at least a bounded multiple of it keeps a nonnegative sign. -/
private lemma nonneg_of_mul_le_deriv {w w' k : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b)
    (hw : ∀ x ∈ Icc a b, HasDerivAt w (w' x) x) (h0 : 0 ≤ w a) (hk : ∀ x ∈ Icc a b, k x ≤ K)
    (h : ∀ x ∈ Icc a b, k x * w x ≤ w' x) : 0 ≤ w b := by
  have hm {t : ℝ} (ht : t ∈ Icc 0 (b - a)) : a + t ∈ Icc a b :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have := MathlibExt.Analysis.ODE.ThresholdBarrier.le_of_deriv_le_mul_sub
    (f := fun t => -w (a + t)) (f' := fun t => -w' (a + t)) (c := 0) (L := K) (T := b - a)
    (fun t ht => ((hw _ (hm ht)).comp_const_add a t).neg) (by simpa using h0)
    (fun t ht hpos _ => by
      have hx := hm (Ico_subset_Icc_self ht)
      have h1 := h _ hx
      have h2 : k (a + t) * -w (a + t) ≤ K * -w (a + t) :=
        mul_le_mul_of_nonneg_right (hk _ hx) hpos.le
      linarith) (b - a) ⟨by linarith, le_rfl⟩
  simpa using this

/-- If `f' ≥ r + 1/r` on `[a, b]`, then a first arc whose speed is at least `r a` at `a` has speed
at least `r b` at `b`, and its lead over the ray doesn't shrink. -/
theorem IsFirstArc.ray_le_speed (h : IsFirstArc f q U) (hf : Differentiable ℝ f) {r a b : ℝ}
    (hr : 0 < r) (ha : 0 < a) (hab : a ≤ b) (hb : b < U)
    (hfr : ∀ x ∈ Icc a b, r + 1 / r ≤ deriv f x) (h0 : r * a ≤ q a + f a) :
    q a + f a - r * a ≤ q b + f b - r * b := by
  have hm {x : ℝ} (hx : x ∈ Icc a b) : x ∈ Ioo 0 U := ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
  have hs : ContinuousOn (fun x => q x + f x) (Icc a b) :=
    (h.continuousOn.mono fun x hx => ⟨(hm hx).1.le, (hm hx).2.le⟩).add hf.continuous.continuousOn
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_const.div (continuousOn_const.mul hs) (fun x hx =>
      (mul_pos hr (h.speed_pos x ⟨(hm hx).1.le, (hm hx).2⟩)).ne') :
      ContinuousOn (fun x => 1 / (r * (q x + f x))) (Icc a b))
  have := nonneg_of_mul_le_deriv (w := fun x => q x + f x - r * x - (q a + f a - r * a))
    (w' := fun x => -x / (q x + f x) + deriv f x - r * 1) (k := fun x => 1 / (r * (q x + f x)))
    hab (fun x hx => ((((h.slope x ⟨(hm hx).1.le, (hm hx).2⟩).hasDerivAt
      (Ici_mem_nhds (hm hx).1)).add (hf x).hasDerivAt).sub
      ((hasDerivAt_id x).const_mul r)).sub_const _)
    (by simp) (fun x hx => (le_abs_self _).trans (hK x hx)) (fun x hx => by
      have hsx := h.speed_pos x ⟨(hm hx).1.le, (hm hx).2⟩
      have he : 1 / (r * (q x + f x)) * (q x + f x - r * x) = 1 / r + -x / (q x + f x) := by
        field_simp
        ring
      have hk : 0 ≤ 1 / (r * (q x + f x)) * (q a + f a - r * a) :=
        mul_nonneg (by positivity) (sub_nonneg.2 h0)
      rw [mul_sub, he]
      linarith [hfr x hx])
  linarith

/-- If `f' ≤ r + 1/r` on `[a, b]`, then a first arc whose speed is at most `r a` at `a` has speed
at most `r b` at `b`, and its gap to the ray doesn't shrink. -/
theorem IsFirstArc.speed_le_ray (h : IsFirstArc f q U) (hf : Differentiable ℝ f) {r a b : ℝ}
    (hr : 0 < r) (ha : 0 < a) (hab : a ≤ b) (hb : b < U)
    (hfr : ∀ x ∈ Icc a b, deriv f x ≤ r + 1 / r) (h0 : q a + f a ≤ r * a) :
    r * a - (q a + f a) ≤ r * b - (q b + f b) := by
  have hm {x : ℝ} (hx : x ∈ Icc a b) : x ∈ Ioo 0 U := ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
  have hs : ContinuousOn (fun x => q x + f x) (Icc a b) :=
    (h.continuousOn.mono fun x hx => ⟨(hm hx).1.le, (hm hx).2.le⟩).add hf.continuous.continuousOn
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_const.div (continuousOn_const.mul hs) (fun x hx =>
      (mul_pos hr (h.speed_pos x ⟨(hm hx).1.le, (hm hx).2⟩)).ne') :
      ContinuousOn (fun x => 1 / (r * (q x + f x))) (Icc a b))
  have := nonneg_of_mul_le_deriv (w := fun x => r * x - (q x + f x) - (r * a - (q a + f a)))
    (w' := fun x => r * 1 - (-x / (q x + f x) + deriv f x)) (k := fun x => 1 / (r * (q x + f x)))
    hab (fun x hx => (((hasDerivAt_id x).const_mul r).sub
      (((h.slope x ⟨(hm hx).1.le, (hm hx).2⟩).hasDerivAt
      (Ici_mem_nhds (hm hx).1)).add (hf x).hasDerivAt)).sub_const _)
    (by simp) (fun x hx => (le_abs_self _).trans (hK x hx)) (fun x hx => by
      have hsx := h.speed_pos x ⟨(hm hx).1.le, (hm hx).2⟩
      have he : 1 / (r * (q x + f x)) * (r * x - (q x + f x)) = -(1 / r) - -x / (q x + f x) := by
        field_simp
        ring
      have hk : 0 ≤ 1 / (r * (q x + f x)) * (r * a - (q a + f a)) :=
        mul_nonneg (by positivity) (sub_nonneg.2 h0)
      rw [mul_sub, he]
      linarith [hfr x hx])
  linarith

/-! ### The critical arc -/

/-- The smaller root `(M - √(M² - 4)) / 2` of `r + 1/r = M`, for `M ≥ 2`. On the inflection locus
of the first arcs of a drift `f`, the lower branch at abscissa `u` is the speed `r u` with
`M = f'(u)`. -/
noncomputable def lowerRatio (M : ℝ) : ℝ := (M - √(M ^ 2 - 4)) / 2

/-- For `M > 2` the smaller root of `r + 1/r = M` is positive. -/
theorem lowerRatio_pos {M : ℝ} (hM : 2 < M) : 0 < lowerRatio M := by
  have : √(M ^ 2 - 4) < M := by
    rw [Real.sqrt_lt' (by linarith)]
    linarith
  unfold lowerRatio
  linarith

/-- For `M > 2` the smaller root of `r + 1/r = M` solves `r² + 1 = M r`. -/
theorem lowerRatio_sq_add_one {M : ℝ} (hM : 2 < M) :
    lowerRatio M ^ 2 + 1 = M * lowerRatio M := by
  have : √(M ^ 2 - 4) ^ 2 = M ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  unfold lowerRatio
  linarith

/-- For `M > 2` the smaller root of `r + 1/r = M` is less than `1`. -/
theorem lowerRatio_lt_one {M : ℝ} (hM : 2 < M) : lowerRatio M < 1 := by
  have : M - 2 < √(M ^ 2 - 4) := Real.lt_sqrt_of_sq_lt (by nlinarith)
  unfold lowerRatio
  linarith

/-- For `M > 2` the smaller root of `r + 1/r = M` solves this equation. -/
theorem lowerRatio_add_one_div {M : ℝ} (hM : 2 < M) : lowerRatio M + 1 / lowerRatio M = M := by
  have h := lowerRatio_pos hM
  field_simp
  linarith [lowerRatio_sq_add_one hM]

/-- For `M > 2`, a number `r` with `r² + 1 ≤ M r`, that is `r > 0` and `r + 1/r ≤ M`, isn't below
the smaller root of `r + 1/r = M`. -/
theorem lowerRatio_le_of_sq_add_one_le {M r : ℝ} (hM : 2 < M) (h : r ^ 2 + 1 ≤ M * r) :
    lowerRatio M ≤ r := by
  by_contra hlt
  rw [not_le] at hlt
  have h1 := lowerRatio_sq_add_one hM
  have h2 := lowerRatio_lt_one hM
  have h3 := lowerRatio_pos hM
  -- `(r - m)(r + m - M) ≤ 0` with both factors negative
  nlinarith [mul_pos (sub_pos.2 hlt) (show 0 < M - r - lowerRatio M by linarith)]

/-- The smaller root of `r + 1/r = M` decreases as `M > 2` grows. -/
theorem lowerRatio_lt_lowerRatio {M N : ℝ} (hM : 2 < M) (hMN : M < N) :
    lowerRatio N < lowerRatio M := by
  have hN := hM.trans hMN
  have h1 := lowerRatio_sq_add_one hM
  have h2 := lowerRatio_pos hM
  have h3 : lowerRatio M ^ 2 + 1 < N * lowerRatio M := by
    rw [h1]; exact mul_lt_mul_of_pos_right hMN h2
  refine lt_of_le_of_ne (lowerRatio_le_of_sq_add_one_le hN h3.le) fun he => ?_
  have := lowerRatio_sq_add_one hN
  rw [he] at this
  linarith

/-- At an interior abscissa the second derivative of a first arc is nonnegative exactly if the
speed `s` satisfies `s² + x² ≤ x f'(x) s`, that is if `s/x + x/s ≤ f'(x)`. -/
theorem IsFirstArc.secondDeriv_nonneg_iff (h : IsFirstArc f q U) (hf : Differentiable ℝ f) {x : ℝ}
    (hx : x ∈ Ioo 0 U) :
    0 ≤ deriv (deriv q) x ↔ (q x + f x) ^ 2 + x ^ 2 ≤ x * deriv f x * (q x + f x) := by
  have hs := h.speed_pos x ⟨hx.1.le, hx.2⟩
  rw [h.secondDeriv (hf x) hx, le_div_iff₀ (pow_pos hs 3), zero_mul]
  constructor <;> intro H <;> linarith

/-- **Where a first arc can fail to be concave.** Let `f'` increase on `[0, c]` and have its
strict maximum over `(0, ∞)` at `c`, with `f'(c) > 2`. If a first arc has `q''(x) ≥ 0` at some
interior abscissa `x`, then it reaches `c` before its turn, with speed at least `m c`, where `m`
is the smaller root of `r + 1/r = f'(c)`; the speed there is larger than `m c` unless `x = c`. -/
theorem IsFirstArc.le_speed_of_secondDeriv_nonneg (h : IsFirstArc f q U)
    (hf : Differentiable ℝ f) {c : ℝ} (hc : 0 < c) (hmono : MonotoneOn (deriv f) (Icc 0 c))
    (hpeak : ∀ u, 0 < u → u ≠ c → deriv f u < deriv f c) (h2 : 2 < deriv f c) {x : ℝ}
    (hx : x ∈ Ioo 0 U) (hq : 0 ≤ deriv (deriv q) x) :
    c < U ∧ lowerRatio (deriv f c) * c ≤ q c + f c ∧
      (x ≠ c → lowerRatio (deriv f c) * c < q c + f c) := by
  have hs := h.speed_pos x ⟨hx.1.le, hx.2⟩
  have hx0 := hx.1
  rw [h.secondDeriv_nonneg_iff hf hx] at hq
  set m := lowerRatio (deriv f c) with hm
  set r := (q x + f x) / x with hr
  have hr0 : 0 < r := div_pos hs hx0
  have hrx : r * x = q x + f x := div_mul_cancel₀ _ hx0.ne'
  have hrq : r ^ 2 + 1 ≤ deriv f x * r := by
    have h1 : (r ^ 2 + 1) * x ^ 2 ≤ deriv f x * r * x ^ 2 := by
      have e1 : (r ^ 2 + 1) * x ^ 2 = (q x + f x) ^ 2 + x ^ 2 := by rw [← hrx]; ring
      have e2 : deriv f x * r * x ^ 2 = x * deriv f x * (q x + f x) := by rw [← hrx]; ring
      rw [e1, e2]
      exact hq
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hrr : r + 1 / r ≤ deriv f x := by
    have : r + 1 / r = (r ^ 2 + 1) / r := by field_simp
    rw [this, div_le_iff₀ hr0]
    exact hrq
  -- off the peak the ratio at `x` is larger than `m`
  have hlt : x ≠ c → m < r := by
    intro hxc
    have h1 : r ^ 2 + 1 < deriv f c * r :=
      hrq.trans_lt (mul_lt_mul_of_pos_right (hpeak x hx0 hxc) hr0)
    refine lt_of_le_of_ne (lowerRatio_le_of_sq_add_one_le h2 h1.le) fun he => ?_
    have := lowerRatio_sq_add_one h2
    rw [← hm, he] at this
    linarith
  rcases lt_trichotomy x c with hxc | rfl | hcx
  · have hray : ∀ b, x ≤ b → b ≤ c → b < U → r * b ≤ q b + f b := fun b hxb hbc hbU => by
      have := h.ray_le_speed hf hr0 hx0 hxb hbU (fun y hy => hrr.trans (hmono ⟨hx0.le, hxc.le⟩
        ⟨hx0.le.trans hy.1, hy.2.trans hbc⟩ hy.1)) hrx.le
      linarith
    have hcU : c < U := by
      by_contra hUc
      rw [not_lt] at hUc
      have hcl : closure (Ico x U) = Icc x U := closure_Ico hx.2.ne
      have hcq : ContinuousWithinAt q (Ico x U) U :=
        (h.continuousOn U ⟨h.turn_pos.le, le_rfl⟩).mono
          (fun y (hy : y ∈ Ico x U) => ⟨hx0.le.trans hy.1, hy.2.le⟩)
      have : r * U ≤ q U + f U := by
        refine ContinuousWithinAt.closure_le (s := Ico x U) (f := fun y => r * y)
          (g := fun y => q y + f y) (by rw [hcl]; exact ⟨hx.2.le, le_rfl⟩)
          (continuous_const.mul continuous_id).continuousWithinAt
          (hcq.add hf.continuous.continuousWithinAt)
          fun y hy => hray y hy.1 (hy.2.le.trans hUc) hy.2
      rw [h.speed_turn] at this
      exact absurd this (not_le.2 (mul_pos hr0 h.turn_pos))
    have h1 := hray c hxc.le le_rfl hcU
    have h3 : m * c < r * c := mul_lt_mul_of_pos_right (hlt hxc.ne) hc
    exact ⟨hcU, (h3.trans_le h1).le, fun _ => h3.trans_le h1⟩
  · refine ⟨hx.2, ?_, fun hne => absurd rfl hne⟩
    rw [← hrx]
    exact mul_le_mul_of_nonneg_right (lowerRatio_le_of_sq_add_one_le h2 hrq) hx0.le
  · have hstrict : m * c < q c + f c := by
      by_contra hle
      rw [not_lt] at hle
      have h1 := h.speed_le_ray hf (lowerRatio_pos h2) hc hcx.le hx.2 (fun y hy => by
        rw [lowerRatio_add_one_div h2]
        rcases eq_or_ne y c with rfl | hy'
        · exact le_rfl
        · exact (hpeak y (hc.trans_le hy.1) hy').le) hle
      have h3 : r * x ≤ m * x := by linarith
      exact absurd (le_of_mul_le_mul_right h3 hx0) (not_le.2 (hlt hcx.ne'))
    exact ⟨hcx.trans hx.2, hstrict.le, fun _ => hstrict⟩

/-- At the peak `c` of `f'`, a first arc with speed `m c`, `m` the smaller root of
`r + 1/r = f'(c)`, has second derivative zero. -/
theorem IsFirstArc.secondDeriv_eq_zero_of_critical (h : IsFirstArc f q U) (hf : Differentiable ℝ f)
    {c : ℝ} (hc : c ∈ Ioo 0 U) (h2 : 2 < deriv f c)
    (hs : q c + f c = lowerRatio (deriv f c) * c) : deriv (deriv q) c = 0 := by
  have h1 := lowerRatio_sq_add_one h2
  rw [h.secondDeriv (hf c) hc, hs]
  have : -(lowerRatio (deriv f c) * c) ^ 2 + c * deriv f c * (lowerRatio (deriv f c) * c) - c ^ 2
      = -c ^ 2 * (lowerRatio (deriv f c) ^ 2 + 1 - deriv f c * lowerRatio (deriv f c)) := by ring
  rw [this, h1]
  simp

/-- **Lower first arcs are strictly concave.** With `f'` as in
`IsFirstArc.le_speed_of_secondDeriv_nonneg`, let `q` be the first arc with speed `m c` at `c`.
Every first arc that starts lower has a negative second derivative at every interior abscissa. -/
theorem IsFirstArc.secondDeriv_neg_of_lt_critical (h : IsFirstArc f q U) (hf : Differentiable ℝ f)
    {c : ℝ} (hc : c ∈ Ioo 0 U) (hmono : MonotoneOn (deriv f) (Icc 0 c))
    (hpeak : ∀ u, 0 < u → u ≠ c → deriv f u < deriv f c) (h2 : 2 < deriv f c)
    (hs : q c + f c = lowerRatio (deriv f c) * c) {p : ℝ → ℝ} {V : ℝ} (hp : IsFirstArc f p V)
    (hlt : p 0 < q 0) : ∀ x ∈ Ioo 0 V, deriv (deriv p) x < 0 := by
  intro x hx
  by_contra hq
  obtain ⟨hcV, hle, -⟩ :=
    hp.le_speed_of_secondDeriv_nonneg hf hc.1 hmono hpeak h2 hx (not_lt.1 hq)
  have := hp.lt_of_lt hf.continuous h ⟨le_rfl, hp.turn_pos⟩ h.turn_pos hlt ⟨hc.1.le, hcV⟩ hc.2
  linarith

/-- The critical arc is strictly concave away from the peak `c` of `f'`. -/
theorem IsFirstArc.secondDeriv_neg_of_critical (h : IsFirstArc f q U) (hf : Differentiable ℝ f)
    {c : ℝ} (hc : c ∈ Ioo 0 U) (hmono : MonotoneOn (deriv f) (Icc 0 c))
    (hpeak : ∀ u, 0 < u → u ≠ c → deriv f u < deriv f c) (h2 : 2 < deriv f c)
    (hs : q c + f c = lowerRatio (deriv f c) * c) {x : ℝ} (hx : x ∈ Ioo 0 U) (hxc : x ≠ c) :
    deriv (deriv q) x < 0 := by
  by_contra hq
  have := (h.le_speed_of_secondDeriv_nonneg hf hc.1 hmono hpeak h2 hx (not_lt.1 hq)).2.2 hxc
  linarith

/-- **The initial interval of concave heights.** With `f'` as in
`IsFirstArc.le_speed_of_secondDeriv_nonneg` and `f(u) → -∞` as `u → ∞`, let `q` be the critical
arc, the first arc with speed `m c` at the peak `c` of `f'`. The heights `v > -f(0)` such that
from every height in `(-f(0), v]` there starts a first arc, and a strictly concave one, are
exactly those below `q 0`. -/
theorem IsFirstArc.concaveHeights_eq (h : IsFirstArc f q U) (hf : Differentiable ℝ f)
    (hlim : Tendsto f atTop atBot) {c : ℝ} (hc : c ∈ Ioo 0 U)
    (hmono : MonotoneOn (deriv f) (Icc 0 c)) (hpeak : ∀ u, 0 < u → u ≠ c → deriv f u < deriv f c)
    (h2 : 2 < deriv f c) (hs : q c + f c = lowerRatio (deriv f c) * c) :
    {v : ℝ | 0 < v + f 0 ∧ ∀ y ∈ Ioc (-f 0) v, ∃ (p : ℝ → ℝ) (V : ℝ), IsFirstArc f p V ∧ p 0 = y ∧
      ∀ x ∈ Ioo 0 V, deriv (deriv p) x < 0} = Ioo (-f 0) (q 0) := by
  ext v
  constructor
  · rintro ⟨hv, hall⟩
    refine ⟨by linarith, ?_⟩
    by_contra hle
    obtain ⟨p, V, hp, hp0, hneg⟩ := hall (q 0)
      ⟨by linarith [h.speed_pos 0 ⟨le_rfl, h.turn_pos⟩], not_lt.1 hle⟩
    obtain ⟨rfl, he⟩ := hp.unique hf.continuous h ⟨le_rfl, hp.turn_pos⟩ h.turn_pos hp0
    have := hneg c hc
    rw [hp.secondDeriv_eq_zero_of_critical hf hc h2
      (by rw [he (Ioo_subset_Icc_self hc)]; exact hs)] at this
    exact lt_irrefl _ this
  · rintro ⟨hv, hlt⟩
    refine ⟨by linarith, fun y hy => ?_⟩
    obtain ⟨p, V, hp, hp0⟩ := exists_firstArc hf.continuous hlim (v := y) (by linarith [hy.1])
    exact ⟨p, V, hp, hp0, h.secondDeriv_neg_of_lt_critical hf hc hmono hpeak h2 hs hp
      (by rw [hp0]; exact hy.2.trans_lt hlt)⟩

/-- **The critical arc.** Let `f` be continuously differentiable with `f(u) → -∞` as `u → ∞` and
`f'(0) < 2`. Let `f'` increase on `[0, c]`, `c > 0`, and have its strict maximum over `(0, ∞)` at
`c`, with `f'(c) > 2`, and let `m` be the smaller root of `r + 1/r = f'(c)`. Then some first arc
`q` reaches `c` before its turn with speed `m c` there. It has `q''(c) = 0`, and the heights below
`q 0` are exactly the `v > -f(0)` such that from every height in `(-f(0), v]` there starts a
strictly concave first arc. -/
theorem exists_criticalArc (hf : Differentiable ℝ f) (hc' : Continuous (deriv f))
    (hlim : Tendsto f atTop atBot) (h0 : deriv f 0 < 2) {c : ℝ} (hc : 0 < c)
    (hmono : MonotoneOn (deriv f) (Icc 0 c))
    (hpeak : ∀ u, 0 < u → u ≠ c → deriv f u < deriv f c) (h2 : 2 < deriv f c) :
    ∃ (q : ℝ → ℝ) (U : ℝ), IsFirstArc f q U ∧ c ∈ Ioo 0 U ∧
      q c + f c = lowerRatio (deriv f c) * c ∧ deriv (deriv q) c = 0 ∧
      {v : ℝ | 0 < v + f 0 ∧ ∀ y ∈ Ioc (-f 0) v, ∃ (p : ℝ → ℝ) (V : ℝ), IsFirstArc f p V ∧
        p 0 = y ∧ ∀ x ∈ Ioo 0 V, deriv (deriv p) x < 0} = Ioo (-f 0) (q 0) := by
  obtain ⟨q, U, hq, hU, hqc⟩ := exists_firstArc_through hf hc' hlim h0 hc.le
    (v₀ := lowerRatio (deriv f c) * c - f c)
    (by rw [sub_add_cancel]; exact mul_pos (lowerRatio_pos h2) hc)
  have hs : q c + f c = lowerRatio (deriv f c) * c := by rw [hqc, sub_add_cancel]
  exact ⟨q, U, hq, ⟨hc, hU⟩, hs, hq.secondDeriv_eq_zero_of_critical hf ⟨hc, hU⟩ h2 hs,
    hq.concaveHeights_eq hf hlim ⟨hc, hU⟩ hmono hpeak h2 hs⟩

/-- **A steeper drift has lower first arcs.** Let `f₁' < f₂'` on `[0, c]` and let a first arc of
each reach `c` before its turn, the one of `f₂` with the smaller speed there. Then the one of `f₂`
also starts with the smaller speed. -/
theorem IsFirstArc.speed_zero_lt_of_deriv_lt {f₁ f₂ : ℝ → ℝ} (h₁ : IsFirstArc f₁ q₁ U₁)
    (h₂ : IsFirstArc f₂ q₂ U₂) (hf₁ : Differentiable ℝ f₁) (hf₂ : Differentiable ℝ f₂) {c : ℝ}
    (hc : 0 ≤ c) (hc₁ : c < U₁) (hc₂ : c < U₂) (hd : ∀ x ∈ Icc 0 c, deriv f₁ x < deriv f₂ x)
    (hs : q₂ c + f₂ c < q₁ c + f₁ c) : q₂ 0 + f₂ 0 < q₁ 0 + f₁ 0 := by
  by_contra hle
  rw [not_lt] at hle
  have hcont : ContinuousOn (fun x => q₁ x + f₁ x - (q₂ x + f₂ x)) (Icc 0 c) :=
    ((h₁.continuousOn.mono (Icc_subset_Icc_right hc₁.le)).add hf₁.continuous.continuousOn).sub
      ((h₂.continuousOn.mono (Icc_subset_Icc_right hc₂.le)).add hf₂.continuous.continuousOn)
  have := image_le_of_deriv_right_lt_deriv_boundary
    (f := fun x => q₁ x + f₁ x - (q₂ x + f₂ x))
    (f' := fun x => -x / (q₁ x + f₁ x) + deriv f₁ x - (-x / (q₂ x + f₂ x) + deriv f₂ x))
    (B := fun _ => 0) (B' := fun _ => 0) (a := 0) (b := c) hcont
    (fun x hx => (((h₁.slope x ⟨hx.1, hx.2.trans hc₁⟩).mono (Ici_subset_Ici.2 hx.1)).add
      (hf₁ x).hasDerivAt.hasDerivWithinAt).sub
      (((h₂.slope x ⟨hx.1, hx.2.trans hc₂⟩).mono (Ici_subset_Ici.2 hx.1)).add
      (hf₂ x).hasDerivAt.hasDerivWithinAt))
    (by linarith) (fun x => hasDerivAt_const x 0) (fun x hx hx0 => by
      have : q₁ x + f₁ x = q₂ x + f₂ x := by linarith
      rw [this]
      linarith [hd x (Ico_subset_Icc_self hx)]) ⟨hc, le_rfl⟩
  linarith

/-- The companion bound from above. Let `f'` have its strict maximum over `(0, ∞)` at `c`, with
`f'(c) > 2`, and decrease on `[c, ∞)`, and let `m` be the smaller root of `r + 1/r = f'(c)`. If a
first arc reaches `c` before its turn and has `q''(x) ≥ 0` at some interior abscissa `x`, then its
speed at `c` is at most `c / m`, and smaller than that unless `x = c`. -/
theorem IsFirstArc.speed_le_of_secondDeriv_nonneg (h : IsFirstArc f q U)
    (hf : Differentiable ℝ f) {c : ℝ} (hc : 0 < c) (hanti : AntitoneOn (deriv f) (Ici c))
    (hpeak : ∀ u, 0 < u → u ≠ c → deriv f u < deriv f c) (h2 : 2 < deriv f c) (hcU : c < U) {x : ℝ}
    (hx : x ∈ Ioo 0 U) (hq : 0 ≤ deriv (deriv q) x) :
    lowerRatio (deriv f c) * (q c + f c) ≤ c ∧
      (x ≠ c → lowerRatio (deriv f c) * (q c + f c) < c) := by
  have hs := h.speed_pos x ⟨hx.1.le, hx.2⟩
  have hx0 := hx.1
  rw [h.secondDeriv_nonneg_iff hf hx] at hq
  set m := lowerRatio (deriv f c) with hm
  have hm0 : 0 < m := lowerRatio_pos h2
  -- the reciprocal ratio `t = x / s` satisfies the same inequality
  set t := x / (q x + f x) with ht
  have ht0 : 0 < t := div_pos hx0 hs
  have htx : t * (q x + f x) = x := div_mul_cancel₀ _ hs.ne'
  have htq : t ^ 2 + 1 ≤ deriv f x * t := by
    have h1 : (t ^ 2 + 1) * (q x + f x) ^ 2 ≤ deriv f x * t * (q x + f x) ^ 2 := by
      have e1 : (t ^ 2 + 1) * (q x + f x) ^ 2 = (t * (q x + f x)) ^ 2 + (q x + f x) ^ 2 := by ring
      have e2 : deriv f x * t * (q x + f x) ^ 2 = t * (q x + f x) * deriv f x * (q x + f x) := by
        ring
      rw [e1, e2, htx]
      linarith
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hlt : x ≠ c → m < t := by
    intro hxc
    have h1 : t ^ 2 + 1 < deriv f c * t :=
      htq.trans_lt (mul_lt_mul_of_pos_right (hpeak x hx0 hxc) ht0)
    refine lt_of_le_of_ne (lowerRatio_le_of_sq_add_one_le h2 h1.le) fun he => ?_
    have := lowerRatio_sq_add_one h2
    rw [← hm, he] at this
    linarith
  rcases lt_trichotomy x c with hxc | rfl | hcx
  · have hmx : (q x + f x) * m < x := by
      calc (q x + f x) * m < (q x + f x) * t := mul_lt_mul_of_pos_left (hlt hxc.ne) hs
        _ = x := by rw [mul_comm]; exact htx
    have h1 := h.speed_le_ray hf (one_div_pos.2 hm0) hx0 hxc.le hcU (fun y hy => by
      rw [one_div_one_div, add_comm, lowerRatio_add_one_div h2]
      rcases eq_or_ne y c with rfl | hy'
      · exact le_rfl
      · exact (hpeak y (hx0.trans_le hy.1) hy').le) (by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hm0]
        exact hmx.le)
    have h3 : 0 < 1 / m * x - (q x + f x) := by
      rw [sub_pos, one_div, inv_mul_eq_div, lt_div_iff₀ hm0]
      exact hmx
    have h4 : m * (q c + f c) < c := by
      have h5 : q c + f c < 1 / m * c := by linarith
      have := mul_lt_mul_of_pos_left h5 hm0
      rwa [← mul_assoc, mul_one_div_cancel hm0.ne', one_mul] at this
    exact ⟨h4.le, fun _ => h4⟩
  · refine ⟨?_, fun hne => absurd rfl hne⟩
    calc m * (q x + f x) ≤ t * (q x + f x) :=
          mul_le_mul_of_nonneg_right (lowerRatio_le_of_sq_add_one_le h2 htq) hs.le
      _ = x := htx
  · have h4 : m * (q c + f c) < c := by
      by_contra hle
      rw [not_lt] at hle
      have hsc := h.speed_pos c ⟨hc.le, hcU⟩
      have hr : 1 / t + 1 / (1 / t) ≤ deriv f x := by
        rw [one_div_one_div]
        have : 1 / t + t = (t ^ 2 + 1) / t := by field_simp; ring
        rw [this, div_le_iff₀ ht0]
        exact htq
      have h1 : 1 / t * c < q c + f c := by
        rw [one_div, inv_mul_eq_div, div_lt_iff₀ ht0]
        nlinarith [mul_lt_mul_of_pos_right (hlt hcx.ne') hsc]
      have h3 := h.ray_le_speed hf (one_div_pos.2 ht0) hc hcx.le hx.2 (fun y hy =>
        hr.trans (hanti hy.1 (hy.1.trans hy.2) hy.2)) h1.le
      have h5 : 1 / t * x = q x + f x := by
        rw [one_div, inv_mul_eq_div, div_eq_iff ht0.ne', mul_comm]
        exact htx.symm
      linarith
    exact ⟨h4.le, fun _ => h4⟩

/-! ### The two types of first arcs -/

private lemma exists_isLocalMin_of_deriv {g : ℝ → ℝ} {a b a' b' : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (ha : HasDerivAt g a' a) (ha' : a' < 0)
    (hb : HasDerivAt g b' b) (hb' : 0 < b') : ∃ y ∈ Ioo a b, IsLocalMin g y := by
  obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab.le) hg
  have hya : y ≠ a := by
    rintro rfl
    have h1 : ∀ᶠ z in 𝓝[>] y, slope g y z < 0 :=
      ((hasDerivAt_iff_tendsto_slope.1 ha).eventually (Iio_mem_nhds ha')).filter_mono
        (nhdsWithin_mono _ fun z hz => ne_of_gt hz)
    obtain ⟨z, hz, hz'⟩ := (h1.and (Ioo_mem_nhdsGT hab)).exists
    rw [slope_def_field, div_neg_iff] at hz
    have := hmin (Ioo_subset_Icc_self hz')
    rcases hz with hz | hz
    · linarith [hz.2, hz'.1]
    · exact absurd this (not_le.2 (by linarith [hz.1]))
  have hyb : y ≠ b := by
    rintro rfl
    have h1 : ∀ᶠ z in 𝓝[<] y, 0 < slope g y z :=
      ((hasDerivAt_iff_tendsto_slope.1 hb).eventually (Ioi_mem_nhds hb')).filter_mono
        (nhdsWithin_mono _ fun z hz => ne_of_lt hz)
    obtain ⟨z, hz, hz'⟩ := (h1.and (Ioo_mem_nhdsLT hab)).exists
    rw [slope_def_field, div_pos_iff] at hz
    have := hmin (Ioo_subset_Icc_self hz')
    rcases hz with hz | hz
    · linarith [hz.2, hz'.2]
    · exact absurd this (not_le.2 (by linarith [hz.1]))
  have hy' : y ∈ Ioo a b := ⟨lt_of_le_of_ne hy.1 hya.symm, lt_of_le_of_ne hy.2 hyb⟩
  exact ⟨y, hy', hmin.isLocalMin (Icc_mem_nhds hy'.1 hy'.2)⟩

/-- Inside `(0, U)` the slope of a first arc is `-u / (q + f(u))`. -/
theorem IsFirstArc.deriv_eq (h : IsFirstArc f q U) {x : ℝ} (hx : x ∈ Ioo 0 U) :
    deriv q x = -x / (q x + f x) :=
  ((h.slope x ⟨hx.1.le, hx.2⟩).hasDerivAt (Ici_mem_nhds hx.1)).deriv

private lemma continuousOn_deriv (h : IsFirstArc f q U) (hf : Continuous f) :
    ContinuousOn (deriv q) (Ioo 0 U) := by
  refine (continuousOn_id.neg.div ((h.continuousOn.mono Ioo_subset_Icc_self).add hf.continuousOn)
    fun x hx => (h.speed_pos x ⟨hx.1.le, hx.2⟩).ne').congr fun x hx => ?_
  exact h.deriv_eq hx

/-- **A first arc that bends upwards somewhere has two extrema of its slope.** Let the drift be
continuously differentiable. If `q''(x) > 0` at some interior abscissa `x`, then `q'` has a local
minimum before `x` and a local maximum after `x`. -/
theorem IsFirstArc.exists_isLocalMin_isLocalMax (h : IsFirstArc f q U) (hf : Differentiable ℝ f)
    (hc : Continuous (deriv f)) {x : ℝ} (hx : x ∈ Ioo 0 U) (hq : 0 < deriv (deriv q) x) :
    ∃ u₁ ∈ Ioo 0 x, ∃ u₂ ∈ Ioo x U, IsLocalMin (deriv q) u₁ ∧ IsLocalMax (deriv q) u₂ := by
  have hdiff {y : ℝ} (hy : deriv (deriv q) y ≠ 0) :
      HasDerivAt (deriv q) (deriv (deriv q) y) y :=
    (differentiableAt_of_deriv_ne_zero hy).hasDerivAt
  have hN : ContinuousOn (fun y => y * deriv f y * (q y + f y) - ((q y + f y) ^ 2 + y ^ 2))
      (Icc 0 U) := by
    have hs : ContinuousOn (fun y => q y + f y) (Icc 0 U) :=
      h.continuousOn.add hf.continuous.continuousOn
    exact ((continuousOn_id.mul hc.continuousOn).mul hs).sub
      ((hs.pow 2).add (continuousOn_id.pow 2))
  -- near `0` and near `U` the second derivative is negative
  have hleft : ∃ y ∈ Ioo 0 x, deriv (deriv q) y < 0 := by
    by_contra! hall
    have hcl : closure (Ioo 0 x) = Icc 0 x := closure_Ioo hx.1.ne
    have := ContinuousWithinAt.closure_le (s := Ioo 0 x) (x := 0) (f := fun _ => (0 : ℝ))
      (g := fun y => y * deriv f y * (q y + f y) - ((q y + f y) ^ 2 + y ^ 2))
      (by rw [hcl]; exact ⟨le_rfl, hx.1.le⟩) continuousWithinAt_const
      ((hN 0 ⟨le_rfl, h.turn_pos.le⟩).mono fun y hy => ⟨hy.1.le, (hy.2.trans hx.2).le⟩)
      fun y hy => sub_nonneg.2
        ((h.secondDeriv_nonneg_iff hf ⟨hy.1, hy.2.trans hx.2⟩).1 (hall y hy))
    have h0 := h.speed_pos 0 ⟨le_rfl, h.turn_pos⟩
    simp only [zero_mul] at this
    nlinarith [mul_pos h0 h0]
  have hright : ∃ y ∈ Ioo x U, deriv (deriv q) y < 0 := by
    by_contra! hall
    have hcl : closure (Ioo x U) = Icc x U := closure_Ioo hx.2.ne
    have := ContinuousWithinAt.closure_le (s := Ioo x U) (x := U) (f := fun _ => (0 : ℝ))
      (g := fun y => y * deriv f y * (q y + f y) - ((q y + f y) ^ 2 + y ^ 2))
      (by rw [hcl]; exact ⟨hx.2.le, le_rfl⟩) continuousWithinAt_const
      ((hN U ⟨h.turn_pos.le, le_rfl⟩).mono fun y hy => ⟨(hx.1.trans hy.1).le, hy.2.le⟩)
      fun y hy => sub_nonneg.2
        ((h.secondDeriv_nonneg_iff hf ⟨hx.1.trans hy.1, hy.2⟩).1 (hall y hy))
    simp only [h.speed_turn] at this
    nlinarith [mul_pos h.turn_pos h.turn_pos]
  obtain ⟨a, ha, haq⟩ := hleft
  obtain ⟨b, hb, hbq⟩ := hright
  have hcd := continuousOn_deriv h hf.continuous
  obtain ⟨u₁, hu₁, h₁⟩ := exists_isLocalMin_of_deriv ha.2
    (hcd.mono fun y hy => ⟨ha.1.trans_le hy.1, hy.2.trans_lt hx.2⟩) (hdiff haq.ne) haq
    (hdiff hq.ne') hq
  obtain ⟨u₂, hu₂, h₂⟩ := exists_isLocalMin_of_deriv (g := fun y => -deriv q y) hb.1
    (hcd.neg.mono fun y hy => ⟨hx.1.trans_le hy.1, hy.2.trans_lt hb.2⟩) (hdiff hq.ne').neg
    (by linarith) (hdiff hbq.ne).neg (by linarith)
  exact ⟨u₁, ⟨ha.1.trans hu₁.1, hu₁.2⟩, u₂, ⟨hu₂.1, hu₂.2.trans hb.2⟩, h₁, by
    simpa using h₂.neg⟩

end LienardFirstArc
