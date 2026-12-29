/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Mixed derivatives on rectangles

A mixed partial integrates to an alternating sum over the corners. Computing this sum in
both orders shows that the two mixed partials have equal integrals over every rectangle on
which they are integrable. Separately, two applications of the mean value theorem show that the
mixed partials agree on an open set when one of them is continuous there, without requiring
either pure second partial to exist.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282.
-/

public section

open Set Metric Filter MeasureTheory
open scoped Topology

namespace Real

variable {f p q u v : ℝ × ℝ → ℝ} {a b c d : ℝ}

private lemma integral_Icc_partial {g g' : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x) (hi : IntegrableOn g' (Icc a b)) :
    ∫ x in Icc a b, g' x = g b - g a := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hi)
  simpa only [uIcc_of_le hab] using h

/-- **Corner formula for a mixed partial.** Let $R=[a,b]\times[c,d]$ with $a\le b$ and
$c\le d$. Suppose $f,p,u:\mathbb R^2\to\mathbb R$ satisfy $\partial_x f=p$ and
$\partial_y p=u$ at every point of $R$, and $u$ is Lebesgue integrable on $R$. Then the Lebesgue
integral of $u$ on $R$ is $f(b,d)-f(a,d)-(f(b,c)-f(a,c))$. No continuity of $p$ is needed; the
case of continuous $p$ and $u$ is a special case.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282. -/
theorem integral_mixedPartial_eq_corner_sub (hab : a ≤ b) (hcd : c ≤ d)
    (hp : ∀ z ∈ Icc a b ×ˢ Icc c d, HasDerivAt (fun x ↦ f (x, z.2)) (p z) z.1)
    (hu : ∀ z ∈ Icc a b ×ˢ Icc c d, HasDerivAt (fun y ↦ p (z.1, y)) (u z) z.2)
    (hiu : IntegrableOn u (Icc a b ×ˢ Icc c d)) :
    ∫ z in Icc a b ×ˢ Icc c d, u z = f (b, d) - f (a, d) - (f (b, c) - f (a, c)) := by
  have hprod : Integrable u ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hiu
  -- For almost every `x`, the inner integral of `u` is the increment of `p` in `y`.
  have inner : ∀ᵐ x ∂(volume.restrict (Icc a b)),
      ∫ y in Icc c d, u (x, y) = p (x, d) - p (x, c) := by
    filter_upwards [hprod.prod_right_ae, ae_restrict_mem measurableSet_Icc] with x hx hxI
    exact integral_Icc_partial (g := fun y ↦ p (x, y)) hcd
      (fun y hy ↦ hu (x, y) ⟨hxI, hy⟩) hx
  have hG : IntegrableOn (fun x ↦ p (x, d) - p (x, c)) (Icc a b) :=
    hprod.integral_prod_left.congr inner
  rw [Measure.volume_eq_prod ℝ ℝ, setIntegral_prod u (by rw [← Measure.volume_eq_prod]; exact hiu)]
  calc
    _ = ∫ x in Icc a b, (p (x, d) - p (x, c)) := integral_congr_ae inner
    _ = (f (b, d) - f (b, c)) - (f (a, d) - f (a, c)) :=
      integral_Icc_partial (g := fun x ↦ f (x, d) - f (x, c)) hab
        (fun x hx ↦ (hp (x, d) ⟨hx, right_mem_Icc.mpr hcd⟩).sub
          (hp (x, c) ⟨hx, left_mem_Icc.mpr hcd⟩)) hG
    _ = _ := by ring

/-- **Equal rectangle integrals for mixed partials.** On $R=[a,b]\times[c,d]$, suppose
$f:\mathbb R^2\to\mathbb R$ has first partials $p=\partial_x f$ and $q=\partial_y f$ and mixed
partials $u=\partial_y p$ and $v=\partial_x q$ at every point, and $u,v$ are Lebesgue integrable
on $R$. Then $\int_R u=\int_R v$ for planar Lebesgue measure. No order of the endpoints and no
continuity of $p,q$ is assumed (an empty rectangle gives $0=0$); the case $a\le b$, $c\le d$
with $p,q,u,v$ continuous on $R$ is a special case.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282. -/
theorem integral_mixedPartial_comm
    (hp : ∀ z ∈ Icc a b ×ˢ Icc c d, HasDerivAt (fun x ↦ f (x, z.2)) (p z) z.1)
    (hq : ∀ z ∈ Icc a b ×ˢ Icc c d, HasDerivAt (fun y ↦ f (z.1, y)) (q z) z.2)
    (hu : ∀ z ∈ Icc a b ×ˢ Icc c d, HasDerivAt (fun y ↦ p (z.1, y)) (u z) z.2)
    (hv : ∀ z ∈ Icc a b ×ˢ Icc c d, HasDerivAt (fun x ↦ q (x, z.2)) (v z) z.1)
    (hiu : IntegrableOn u (Icc a b ×ˢ Icc c d)) (hiv : IntegrableOn v (Icc a b ×ˢ Icc c d)) :
    ∫ z in Icc a b ×ˢ Icc c d, u z = ∫ z in Icc a b ×ˢ Icc c d, v z := by
  rcases lt_or_ge b a with hba | hab
  · simp [Icc_eq_empty_of_lt hba]
  rcases lt_or_ge d c with hdc | hcd
  · simp [Icc_eq_empty_of_lt hdc]
  have hswap : MapsTo Prod.swap (Icc c d ×ˢ Icc a b) (Icc a b ×ˢ Icc c d) :=
    fun _ hz ↦ ⟨hz.2, hz.1⟩
  have hiv' : IntegrableOn (v ∘ Prod.swap) (Icc c d ×ˢ Icc a b) := by
    have h1 : Integrable v ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hiv
    have h2 := h1.swap
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at h2
    exact h2
  have h := integral_mixedPartial_eq_corner_sub (f := f ∘ Prod.swap) (p := q ∘ Prod.swap)
    (u := v ∘ Prod.swap) hcd hab (fun z hz ↦ hq z.swap (hswap hz))
    (fun z hz ↦ hv z.swap (hswap hz)) hiv'
  rw [integral_mixedPartial_eq_corner_sub hab hcd hp hu hiu,
    Measure.volume_eq_prod ℝ ℝ, ← setIntegral_prod_swap (Icc a b) (Icc c d) v]
  change _ = ∫ z in Icc c d ×ˢ Icc a b, (v ∘ Prod.swap) z
  rw [h]
  simp only [Function.comp_apply, Prod.swap_prod_mk]
  ring

/-- **Commutation of mixed partials on an open plane set.** Let $G$ be open in
$\mathbb R^2$. Suppose $f:\mathbb R^2\to\mathbb R$ has first partials $p=\partial_x f$ and
$q=\partial_y f$ on $G$, and that $u=\partial_y p$ and $v=\partial_x q$ exist there. If
$u$ is continuous on $G$, then $u=v$ on $G$. No continuity of $p$, $q$ or $v$ is assumed.

Source: proved here, by the two-mean-value argument of the Schwarz theorem in W. Rudin,
*Principles of Mathematical Analysis*, 3rd ed., Theorem 9.41, without assuming that the pure
second partials exist. The $C^2$ case, Jiří Lebl, *Basic Analysis II*, v6.3, Proposition 8.6.2,
p. 60, and the variant in the remark after its proof, p. 62, where both mixed partials are
continuous, are special cases. See also Sheldon Axler, *Measure, Integration & Real Analysis*,
GTM 282. -/
theorem mixedPartial_comm_of_continuousOn {G : Set (ℝ × ℝ)} (hG : IsOpen G)
    (hp : ∀ z ∈ G, HasDerivAt (fun x ↦ f (x, z.2)) (p z) z.1)
    (hq : ∀ z ∈ G, HasDerivAt (fun y ↦ f (z.1, y)) (q z) z.2)
    (hu : ∀ z ∈ G, HasDerivAt (fun y ↦ p (z.1, y)) (u z) z.2)
    (hv : ∀ z ∈ G, HasDerivAt (fun x ↦ q (x, z.2)) (v z) z.1)
    (hcu : ContinuousOn u G) : EqOn u v G := by
  have unit_mvt : ∀ {g d : ℝ → ℝ}, (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g (d s) s) →
      ∃ s ∈ Ioo (0 : ℝ) 1, g 1 - g 0 = d s := by
    intro g d hg
    obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope g d zero_lt_one
      (fun s hs => (hg s hs).continuousAt.continuousWithinAt)
      (fun s hs => hg s (Ioo_subset_Icc_self hs))
    exact ⟨s, hs, by simpa only [sub_zero, div_one] using he.symm⟩
  rintro ⟨a, b⟩ hz
  -- It suffices to show that `x ↦ q (x, b)` has derivative `u (a, b)` at `a`.
  suffices H : HasDerivAt (fun x ↦ q (x, b)) (u (a, b)) a from H.unique (hv (a, b) hz)
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hev : ∀ᶠ w in 𝓝 (a, b), w ∈ G ∧ dist (u w) (u (a, b)) < ε / 2 :=
    Filter.Eventually.and (hG.mem_nhds hz)
      ((hcu.continuousAt (hG.mem_nhds hz)).eventually (ball_mem_nhds _ (half_pos hε)))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hR : ∀ x y : ℝ, |x - a| < δ → |y - b| < δ →
      (x, y) ∈ G ∧ |u (x, y) - u (a, b)| < ε / 2 := by
    intro x y hx hy
    have := @hball (x, y) (by simp only [Prod.dist_eq, Real.dist_eq]; exact max_lt hx hy)
    simpa [Real.dist_eq] using this
  refine ⟨δ, hδ, fun x hx hxa => ?_⟩
  obtain ⟨h, rfl⟩ : ∃ h, x = a + h := ⟨x - a, by ring⟩
  have hh0 : h ≠ 0 := by
    rintro rfl
    exact hx (add_zero a)
  have hhδ : |h| < δ := by simpa [Real.dist_eq] using hxa
  have hlin (c d' s : ℝ) : HasDerivAt (fun s : ℝ => c + s * d') d' s := by
    simpa using ((hasDerivAt_id s).mul_const d').const_add c
  -- Two mean value steps: the rectangle increment is `h * k * u` at an intermediate point.
  have key : ∀ k : ℝ, k ≠ 0 → |k| < δ →
      |(f (a + h, b + k) - f (a + h, b) - (f (a, b + k) - f (a, b))) / (h * k) - u (a, b)|
        < ε / 2 := by
    intro k hk0 hkδ
    have mem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        (a + s * h, b + t * k) ∈ G ∧ |u (a + s * h, b + t * k) - u (a, b)| < ε / 2 := by
      intro s hs t ht
      apply hR
      · rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hs.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hs.2) hhδ
      · rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ht.2) hkδ
    obtain ⟨s, hs, H1⟩ := unit_mvt
      (g := fun s => f (a + s * h, b + k) - f (a + s * h, b))
      (d := fun s => (p (a + s * h, b + k) - p (a + s * h, b)) * h) (fun s hs => by
        have m0 : (a + s * h, b) ∈ G := by
          simpa using (mem s hs 0 ⟨le_rfl, zero_le_one⟩).1
        have m1 : (a + s * h, b + k) ∈ G := by
          simpa using (mem s hs 1 ⟨zero_le_one, le_rfl⟩).1
        have h1 := (hp (a + s * h, b + k) m1).comp s (hlin a h s)
        have h0 := (hp (a + s * h, b) m0).comp s (hlin a h s)
        convert h1.sub h0 using 1
        · rfl
        · ring)
    obtain ⟨t, ht, H2⟩ := unit_mvt (g := fun t => p (a + s * h, b + t * k))
      (d := fun t => u (a + s * h, b + t * k) * k) (fun t ht => by
        have h2 := (hu (a + s * h, b + t * k) (mem s (Ioo_subset_Icc_self hs) t ht).1).comp t
          (hlin b k t)
        exact h2)
    have hΔ : f (a + h, b + k) - f (a + h, b) - (f (a, b + k) - f (a, b)) =
        h * k * u (a + s * h, b + t * k) := by
      simp only [one_mul, zero_mul, add_zero] at H1 H2
      rw [H1, H2]
      ring
    rw [hΔ, mul_div_cancel_left₀ _ (mul_ne_zero hh0 hk0)]
    exact (mem s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht)).2
  -- Let `k → 0` using `hq`.
  have hlim : Tendsto
      (fun k => (f (a + h, b + k) - f (a + h, b) - (f (a, b + k) - f (a, b))) / (h * k))
      (𝓝[≠] 0) (𝓝 ((q (a + h, b) - q (a, b)) / h)) := by
    have e1 : HasDerivAt (fun y ↦ f (a + h, y)) (q (a + h, b)) b :=
      hq (a + h, b) (hR _ _ (by simpa using hhδ) (by simpa using hδ)).1
    have e2 : HasDerivAt (fun y ↦ f (a, y)) (q (a, b)) b := hq (a, b) hz
    rw [hasDerivAt_iff_tendsto_slope_zero] at e1 e2
    refine ((e1.sub e2).div_const h).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk
    have hk0 : k ≠ 0 := hk
    simp only [smul_eq_mul]
    field_simp
  have hle : |(q (a + h, b) - q (a, b)) / h - u (a, b)| ≤ ε / 2 := by
    refine le_of_tendsto (hlim.sub_const (u (a, b))).abs ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℝ) hδ)]
      with k hk0 hkδ
    exact (key k hk0 (by simpa [Real.dist_eq] using hkδ)).le
  rw [Real.dist_eq, slope_def_field, add_sub_cancel_left]
  exact lt_of_le_of_lt hle (half_lt_self hε)

end Real
