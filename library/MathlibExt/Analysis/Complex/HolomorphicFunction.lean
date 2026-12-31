/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Holomorphic functions on a subset of the complex plane

For a set `G` of complex numbers and `f : G → ℂ`, this file defines holomorphy at a point and on an
open subset of `G`. Mathlib's derivatives are for functions `F : ℂ → ℂ`, so here differentiability
at a point of `G` is the existence of the limit of the difference quotients of `f` over `G`.

Every `f : G → ℂ` is the restriction `G.domRestrict F` of some `F : ℂ → ℂ`, for instance of its
extension by `0`. The last two theorems say when such a restriction is holomorphic, in terms of
Mathlib's `DifferentiableOn ℂ F` and `AnalyticAt ℂ F`.

## Main definitions

* `HolomorphicAt f z₀`: `f` is holomorphic at the point `z₀`.
* `HolomorphicOn f E`: `E` is an open subset of `G`, and `f` is holomorphic on it.

## Main results

* `HolomorphicOn.holomorphicAt`: a function holomorphic on `E` is holomorphic at each point of `E`.
* `holomorphicOn_domRestrict_iff`: when a restriction is holomorphic on `E`.
* `holomorphicAt_domRestrict_iff`: when a restriction is holomorphic at `z₀`.

## References

* Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex
  Analysis*, edition 1.6 (August 2025)
-/

@[expose] public section

open Filter Metric
open scoped Topology

namespace MathlibExt.Analysis.Complex

variable {G : Set ℂ}

/-- **Holomorphic on an open set.** Let $G \subseteq \mathbb{C}$ and $f : G \to \mathbb{C}$. For an
open set $E \subseteq G$, the function $f$ is *holomorphic on* $E$ when it is differentiable at
every point of $E$: for each $z_0 \in E$, the difference quotient $\frac{f(z) - f(z_0)}{z - z_0}$
has a limit in $\mathbb{C}$ as $z \to z_0$ with $z \in G$ and $z \ne z_0$. `HolomorphicOn f E`
includes that $E$ is open and that $E \subseteq G$.

Source: Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex
Analysis*, edition 1.6 (August 2025): Definition 2.2.1, §2.2, p. 26 (second
paragraph). -/
def HolomorphicOn (f : G → ℂ) (E : Set ℂ) : Prop :=
  IsOpen E ∧ E ⊆ G ∧ ∀ z₀ : G, (z₀ : ℂ) ∈ E →
    ∃ w : ℂ, Tendsto (fun z : G ↦ (f z - f z₀) / (z - z₀)) (𝓝[≠] z₀) (𝓝 w)

/-- **Holomorphic function.** Let $G \subseteq \mathbb{C}$ and $f : G \to \mathbb{C}$. The function
$f$ is *holomorphic at* a point $z_0 \in \mathbb{C}$ when there is an open disk $D$ centred at
$z_0$, of positive radius and contained in $G$, such that $f$ is differentiable at every point of
$D$, that is, holomorphic on $D$.

For an open set $E \subseteq G$, the function $f$ is *holomorphic on* $E$ (`HolomorphicOn`) when it
is differentiable at every point of $E$: for each $a \in E$, the difference quotient
$\frac{f(z) - f(a)}{z - a}$ has a limit in $\mathbb{C}$ as $z \to a$ with $z \in G$ and $z \ne a$.
Then $f$ is holomorphic at every point of $E$ (`HolomorphicOn.holomorphicAt`).

Source: Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex
Analysis*, edition 1.6 (August 2025): Definition 2.2.1, §2.2, p. 26 (second
paragraph). -/
def HolomorphicAt (f : G → ℂ) (z₀ : ℂ) : Prop :=
  ∃ r > 0, HolomorphicOn f (ball z₀ r)

variable {E : Set ℂ} {z₀ : ℂ} {F : ℂ → ℂ}

/-- A function that is holomorphic on an open set is holomorphic at every point of that set. -/
theorem HolomorphicOn.holomorphicAt {f : G → ℂ} (hf : HolomorphicOn f E) (hz₀ : z₀ ∈ E) :
    HolomorphicAt f z₀ := by
  obtain ⟨hE, hEG, hf⟩ := hf
  obtain ⟨r, hr, hrE⟩ := isOpen_iff.1 hE z₀ hz₀
  exact ⟨r, hr, isOpen_ball, hrE.trans hEG, fun z hz ↦ hf z (hrE hz)⟩

/-- **Holomorphy of a restriction on an open set.** Let $G, E \subseteq \mathbb{C}$ and
$F : \mathbb{C} \to \mathbb{C}$. The restriction of $F$ to $G$ is holomorphic on $E$ if and only if
$E$ is open, $E \subseteq G$ and $F$ is complex differentiable at every point of $E$. -/
theorem holomorphicOn_domRestrict_iff :
    HolomorphicOn (G.domRestrict F) E ↔ IsOpen E ∧ E ⊆ G ∧ DifferentiableOn ℂ F E := by
  refine and_congr_right fun hE ↦ and_congr_right fun hEG ↦ ?_
  have key (a : G) (ha : (a : ℂ) ∈ E) (w : ℂ) :
      Tendsto (fun z : G ↦ (G.domRestrict F z - G.domRestrict F a) / (z - a)) (𝓝[≠] a) (𝓝 w) ↔
        HasDerivAt F w a := by
    have hG : G ∈ 𝓝 (a : ℂ) := mem_of_superset (hE.mem_nhds ha) hEG
    have hne : ((↑) : G → ℂ) ⁻¹' {(a : ℂ)}ᶜ = {a}ᶜ := by ext; simp [Subtype.ext_iff]
    refine Iff.trans ?_ ⟨fun h ↦ h.hasDerivAt hG, HasDerivAt.hasDerivWithinAt⟩
    rw [hasDerivWithinAt_iff_tendsto_slope, slope_fun_def_field, sdiff_eq,
      tendsto_nhdsWithin_inter_iff_subtype a.2, hne]
    rfl
  constructor
  · intro h a ha
    obtain ⟨w, hw⟩ := h ⟨a, hEG ha⟩ ha
    exact ((key _ ha w).1 hw).differentiableAt.differentiableWithinAt
  · intro h a ha
    exact ⟨_, (key a ha _).2 (h.hasDerivAt (hE.mem_nhds ha))⟩

/-- **Holomorphy of a restriction at a point.** Let $G \subseteq \mathbb{C}$,
$F : \mathbb{C} \to \mathbb{C}$ and $z_0 \in \mathbb{C}$. The restriction of $F$ to $G$ is
holomorphic at $z_0$ if and only if $G$ is a neighbourhood of $z_0$ and $F$ is analytic at $z_0$,
that is, near $z_0$ it is the sum of a convergent power series in $z - z_0$. -/
theorem holomorphicAt_domRestrict_iff :
    HolomorphicAt (G.domRestrict F) z₀ ↔ G ∈ 𝓝 z₀ ∧ AnalyticAt ℂ F z₀ := by
  simp only [HolomorphicAt, holomorphicOn_domRestrict_iff, isOpen_ball, true_and]
  constructor
  · rintro ⟨r, hr, hrG, hF⟩
    exact ⟨mem_of_superset (ball_mem_nhds _ hr) hrG, hF.analyticAt (ball_mem_nhds _ hr)⟩
  · rintro ⟨hG, hF⟩
    obtain ⟨r, hr, h⟩ := eventually_nhds_iff_ball.1 (hF.eventually_analyticAt.and hG)
    exact ⟨r, hr, fun z hz ↦ (h z hz).2,
      fun z hz ↦ (h z hz).1.differentiableAt.differentiableWithinAt⟩

end MathlibExt.Analysis.Complex
