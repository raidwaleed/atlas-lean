/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecificLimits.Basic
import MathlibExt.Analysis.ODE.MaximalSolution

/-!
# Periodic solutions of a scalar impulsive differential equation

Let `g : ℝ → ℝ` be Lipschitz on `U ⊆ ℝ`, where `U = ℝ`, or `g 0 = 0` and `U` is `[0, ∞)` or
`(-∞, 0]` (`IsAdmissibleDomain`), and let `ω > 0` and `α > -1`. This file states and proves the
results of Girel and Crauste on the impulsive equation

  `X' = g(X)` for `t ≠ kω`,   `X(kω⁺) = (1 + α) X(kω⁻)` for `k ≥ 1`,   `X(0) = X₀ ∈ U`,

with right-continuous solutions, and on its periodic solutions, together with their theorem on
the convexity of the time map of a scalar autonomous equation.

## Main definitions

* `IsAdmissibleDomain g U`: the state spaces `U` allowed for `g`.
* `IsFlowOn g U φ`: `φ` is a flow of `x' = g(x)` on `U`, for all real times.
* `impulsiveSolution φ ω α X₀`: the function `X(t) = φ_{t - kω} (F^[k] X₀)` for
  `kω ≤ t < (k + 1) ω`, where `F x = (1 + α) φ_ω x`.
* `IsImpulsiveSolution g U ω α X₀ X`: `X` solves the impulsive equation on `[0, ∞)`.
* `IsAttractiveOn`, `IsRepulsiveOn`: attraction and repulsion of a point, read on the values at
  the impulse times.
* `IsSemiflowOn h S φ`: `φ` is a forward flow of `x' = h(x)` on `S`.

## Main results

* `exists_isFlowOn`, `IsFlowOn.unique`, `IsFlowOn.strictMonoOn`, `IsFlowOn.bijOn`,
  `IsAdmissibleDomain.mul_mem`: the flow exists for all real times and is unique, each time map
  is an increasing bijection of `U`, and `U` is stable under `x ↦ c x` for `c ≥ 0`.
* `isImpulsiveSolution_impulsiveSolution`, `IsImpulsiveSolution.eqOn_impulsiveSolution`: the
  explicit function is a solution, and every solution equals it on `[0, ∞)`;
  `continuousWithinAt_impulsiveSolution` and `absolutelyContinuousOnInterval_impulsiveSolution`:
  it is right-continuous, and absolutely continuous between the impulse times.
* `impulsiveSolution_nat_mul`, `strictMonoOn_stroboscopic`: its values at the impulse times
  form the orbit of the increasing map `F`.
* `strictMono_impulsiveSolution_nat_mul`, `strictAnti_impulsiveSolution_nat_mul`,
  `periodic_iff_apply_period_eq`: monotonicity of that orbit, and `ω`-periodicity iff
  `X(ω) = X(0)`.
* `periodic_iff_mul_flow_eq`, `periodic_iff_eq_div_sub_one`: the solution is periodic iff
  `(1 + α) φ_ω X₀ = X₀`, that is, iff `α = X₀ / φ_ω X₀ - 1` when `φ_ω X₀ ≠ 0`, with the cases
  `φ_ω X₀ = 0`.
* `isLeast_period_of_periodic`: a nonconstant periodic solution has least period `ω`.
* `tendsto_of_lt_mul_flow`, `tendsto_of_mul_flow_lt`: convergence to the periodic solution
  through the nearest fixed point of `F` in the direction of motion, or divergence;
  `exists_tendsto_periodic_of_bounded`: every bounded solution converges to a periodic one.
* `isAttractiveOn_of_sign`, `isRepulsiveOn_of_sign`, `isAttractiveOn_of_div`,
  `isRepulsiveOn_of_div`, `isAttractiveOn_of_div_of_neg`, `isRepulsiveOn_of_div_of_neg`:
  attraction and repulsion from the sign of `F x - x`, or of `x / φ_ω x - 1 - α` where `φ_ω` has
  a fixed sign, on both sides of a fixed point.
* `IsFlowOn.hasDerivAt_apply_of_ne_zero`: for a flow on `ℝ` of a Lipschitz `h`, the derivative of
  each time map in the initial value at a point where `h ≠ 0`.
* `exists_isSemiflowOn`, `IsSemiflowOn.hasDerivAt_apply`, `IsSemiflowOn.deriv_deriv_apply`,
  `strictConvexOn_of_deriv_lt_deriv_apply`, `strictConcaveOn_of_deriv_apply_lt_deriv`: for
  `x' = h(x)` with `h` of class `C¹` on `[a, b]`, positive on `(a, b)` and `h b = 0`, the forward
  flow on `[a, b]` exists, its first and second derivatives in the initial value, and the strict
  convexity (concavity) of the time map near `X₀ ∈ (a, b)` when `h' (φ_t X₀) > h' X₀` (`<`).

## Implementation notes

* The flow is an argument `φ` satisfying `IsFlowOn`; `exists_isFlowOn` and `IsFlowOn.unique`
  give its existence and uniqueness. Every result about the impulsive equation is stated for the
  explicit `impulsiveSolution`, which `IsImpulsiveSolution.eqOn_impulsiveSolution` identifies
  with every solution on `[0, ∞)`.
* `impulsiveSolution` uses the natural floor of `t / ω`, with Lean's `t / 0 = 0`.
* `IsImpulsiveSolution` asks for the derivative `g (X t)` at every `t > 0` that is not an impulse
  time, where Girel and Crauste ask for absolute continuity between the impulse times.
* Periodic means `X (t + P) = X t` for every `t ≥ 0`, for some `P > 0`.
* The statements use the sign of `(1 + α) φ_ω x - x`, the ATLAS roadmap page's `γ_{ω,α}(x)`;
  Girel and Crauste write `γ_{ω,α}(x) = φ_ω x - x / (1 + α)`.

## References

* [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
  differential equation and application to CD8 T-cell differentiation*][girel2018impulsive]
* The ATLAS roadmap page *Periodic solutions of a scalar impulsive differential equation*
-/

public section

open Set Filter Topology
open scoped NNReal

namespace MathlibExt.Analysis.ODE.ImpulsivePeriodicSolutions

variable {g : ℝ → ℝ} {U : Set ℝ} {φ : ℝ → ℝ → ℝ} {K : ℝ≥0}

/-! ### Flows of the equation without impulses -/

/-- **Admissible state space of the scalar impulsive equation.** For $g : \mathbb{R} \to \mathbb{R}$
and $U \subseteq \mathbb{R}$: $U = \mathbb{R}$, or $g(0) = 0$ and $U$ is $[0, \infty)$ or
$(-\infty, 0]$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 2,
p. 4)][girel2018impulsive]. -/
def IsAdmissibleDomain (g : ℝ → ℝ) (U : Set ℝ) : Prop :=
  U = univ ∨ (g 0 = 0 ∧ (U = Ici 0 ∨ U = Iic 0))

-- Unfolds `IsAdmissibleDomain`.
theorem isAdmissibleDomain_iff :
    IsAdmissibleDomain g U ↔ U = univ ∨ (g 0 = 0 ∧ (U = Ici 0 ∨ U = Iic 0)) := by
  unfold IsAdmissibleDomain
  exact Iff.rfl

/-- **Flow of a scalar autonomous equation on a set.** For $g : \mathbb{R} \to \mathbb{R}$,
$U \subseteq \mathbb{R}$ and $\varphi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, written
$\varphi_t(x) = \varphi(t, x)$: for every $x \in U$, $\varphi_0(x) = x$, $\varphi_t(x) \in U$ for
every real $t$, and $t \mapsto \varphi_t(x)$ has derivative $g(\varphi_t(x))$ at every real $t$.

Source: introduced here, for the time-$\omega$ map $\varphi_\omega$ of [S. Girel and F. Crauste,
*Existence and stability of periodic solutions of an impulsive differential equation and application
to CD8 T-cell differentiation* (Section 3, (6), p. 7)][girel2018impulsive], which is defined there,
for $\omega > 0$, as the map sending $X_0 \in U$ to the value at time $\omega$ of the solution of
$x' = g(x)$ starting at $X_0$. -/
structure IsFlowOn (g : ℝ → ℝ) (U : Set ℝ) (φ : ℝ → ℝ → ℝ) : Prop where
  /-- At time $0$ the flow is the identity on $U$. -/
  map_zero : ∀ x ∈ U, φ 0 x = x
  /-- Every time map sends $U$ into $U$. -/
  mapsTo : ∀ t, MapsTo (φ t) U U
  /-- The flow lines solve $x' = g(x)$. -/
  hasDerivAt : ∀ x ∈ U, ∀ t, HasDerivAt (fun s => φ s x) (g (φ t x)) t

namespace IsFlowOn

private theorem continuous_apply (hφ : IsFlowOn g U φ) {x : ℝ} (hx : x ∈ U) :
    Continuous fun s => φ s x :=
  continuous_iff_continuousAt.2 fun s => (hφ.hasDerivAt x hx s).continuousAt

private theorem eq_of_hasDerivAt (hφ : IsFlowOn g U φ) (hg : LipschitzOnWith K g U)
    {y : ℝ → ℝ} (hy : ∀ t, HasDerivAt y (g (y t)) t) (hyU : ∀ t, y t ∈ U) (t₀ t : ℝ) :
    y t = φ (t - t₀) (y t₀) := by
  have h1 : ∀ s, HasDerivAt (fun s => φ (s - t₀) (y t₀)) (g (φ (s - t₀) (y t₀))) s := by
    intro s
    exact (hφ.hasDerivAt (y t₀) (hyU t₀) (s - t₀)).comp_sub_const s t₀
  have := ODE_solution_unique_univ (v := fun _ => g) (s := fun _ => U) (K := K) (t₀ := t₀)
    (fun _ => hg) (fun s => ⟨hy s, hyU s⟩)
    (fun s => ⟨h1 s, hφ.mapsTo _ (hyU t₀)⟩) (by simp [hφ.map_zero _ (hyU t₀)])
  exact congrFun this t

private theorem add_apply (hφ : IsFlowOn g U φ) (hg : LipschitzOnWith K g U) {x : ℝ} (hx : x ∈ U)
    (s t : ℝ) : φ (s + t) x = φ s (φ t x) := by
  have h := hφ.eq_of_hasDerivAt hg (y := fun r => φ (r + t) x)
    (fun r => (hφ.hasDerivAt x hx (r + t)).comp_add_const r t)
    (fun r => hφ.mapsTo _ hx) 0 s
  simpa using h

private theorem neg_apply_apply (hφ : IsFlowOn g U φ) (hg : LipschitzOnWith K g U) {x : ℝ}
    (hx : x ∈ U)
    (t : ℝ) : φ (-t) (φ t x) = x := by
  rw [← hφ.add_apply hg hx, neg_add_cancel, hφ.map_zero x hx]

private theorem apply_neg_apply (hφ : IsFlowOn g U φ) (hg : LipschitzOnWith K g U) {x : ℝ}
    (hx : x ∈ U)
    (t : ℝ) : φ t (φ (-t) x) = x := by
  rw [← hφ.add_apply hg hx, add_neg_cancel, hφ.map_zero x hx]

/-- **Uniqueness of the flow.** Let $g : \mathbb{R} \to \mathbb{R}$ be Lipschitz on
$U \subseteq \mathbb{R}$ and let $\varphi$, $\psi$ be flows of $x' = g(x)$ on $U$: for every
$x \in U$, $\varphi_0(x) = \psi_0(x) = x$, $\varphi_t(x), \psi_t(x) \in U$ and the derivatives in
$t$ are $g(\varphi_t(x))$ and $g(\psi_t(x))$, at every real $t$. Then $\varphi_t(x) = \psi_t(x)$
for every $x \in U$ and every real $t$.

Source: derived here. -/
theorem unique {ψ : ℝ → ℝ → ℝ} (hφ : IsFlowOn g U φ) (hψ : IsFlowOn g U ψ)
    (hg : LipschitzOnWith K g U) {x : ℝ} (hx : x ∈ U) (t : ℝ) : φ t x = ψ t x := by
  have := hφ.eq_of_hasDerivAt hg (y := fun s => ψ s x) (hψ.hasDerivAt x hx)
    (fun s => hψ.mapsTo s hx) 0 t
  simp only [sub_zero, hψ.map_zero x hx] at this
  exact this.symm

/-- **The time maps of the flow are increasing.** Let $g : \mathbb{R} \to \mathbb{R}$ be Lipschitz
on $U \subseteq \mathbb{R}$ and let $\varphi$ be a flow of $x' = g(x)$ on $U$ ($\varphi_0(x) = x$,
$\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every $x \in U$ and every
real $t$). Then for every real $t$ the map $x \mapsto \varphi_t(x)$ is strictly increasing on $U$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 3,
p. 8)][girel2018impulsive], which states it for the time-$\omega$ map with $\omega > 0$. -/
theorem strictMonoOn (hφ : IsFlowOn g U φ) (hg : LipschitzOnWith K g U) (t : ℝ) :
    StrictMonoOn (φ t) U := by
  intro x hx y hy hxy
  by_contra hle
  rw [not_lt] at hle
  have hcont : ContinuousOn (fun s => φ s y - φ s x) (uIcc 0 t) :=
    ((hφ.continuous_apply hy).sub (hφ.continuous_apply hx)).continuousOn
  have h0 : (0 : ℝ) ∈ uIcc ((fun s => φ s y - φ s x) 0) ((fun s => φ s y - φ s x) t) := by
    simp only [hφ.map_zero x hx, hφ.map_zero y hy]
    rw [mem_uIcc]
    right
    constructor <;> linarith
  obtain ⟨s, -, hs0⟩ := intermediate_value_uIcc hcont h0
  have hxs : φ s x = φ s y := by simp only at hs0; linarith
  have := congrArg (φ (-s)) hxs
  rw [hφ.neg_apply_apply hg hx, hφ.neg_apply_apply hg hy] at this
  exact (ne_of_lt hxy) this

private theorem injOn (hφ : IsFlowOn g U φ) (hg : LipschitzOnWith K g U) (t : ℝ) :
    InjOn (φ t) U :=
  (hφ.strictMonoOn hg t).injOn

/-- **The time maps of the flow are bijections.** Let $g : \mathbb{R} \to \mathbb{R}$ be Lipschitz
on $U \subseteq \mathbb{R}$ and let $\varphi$ be a flow of $x' = g(x)$ on $U$ ($\varphi_0(x) = x$,
$\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every $x \in U$ and every
real $t$). Then for every real $t$ the map $x \mapsto \varphi_t(x)$ is a bijection from $U$ onto
$U$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 3,
p. 8)][girel2018impulsive], which states it for the time-$\omega$ map with $\omega > 0$. -/
theorem bijOn (hφ : IsFlowOn g U φ) (hg : LipschitzOnWith K g U) (t : ℝ) :
    BijOn (φ t) U U :=
  ⟨hφ.mapsTo t, hφ.injOn hg t, fun y hy =>
    ⟨φ (-t) y, hφ.mapsTo _ hy, hφ.apply_neg_apply hg hy t⟩⟩

private theorem dist_le (hφ : IsFlowOn g U φ) (hg : LipschitzOnWith K g U) {x y : ℝ} (hx : x ∈ U)
    (hy : y ∈ U) {t : ℝ} (ht : 0 ≤ t) :
    dist (φ t x) (φ t y) ≤ dist x y * Real.exp (K * t) := by
  have := dist_le_of_trajectories_ODE_of_mem (v := fun _ => g) (s := fun _ => U) (K := K)
    (f := fun s => φ s x) (g := fun s => φ s y) (a := 0) (b := t) (δ := dist x y)
    (fun _ _ => hg) (hφ.continuous_apply hx).continuousOn
    (fun s _ => (hφ.hasDerivAt x hx s).hasDerivWithinAt) (fun s _ => hφ.mapsTo s hx)
    (hφ.continuous_apply hy).continuousOn
    (fun s _ => (hφ.hasDerivAt y hy s).hasDerivWithinAt) (fun s _ => hφ.mapsTo s hy)
    (by simp [hφ.map_zero x hx, hφ.map_zero y hy]) t ⟨ht, le_rfl⟩
  simpa using this

private theorem continuousOn_apply (hφ : IsFlowOn g U φ) (hg : LipschitzOnWith K g U) {t : ℝ}
    (ht : 0 ≤ t) : ContinuousOn (φ t) U :=
  (LipschitzOnWith.of_dist_le_mul (K := ⟨Real.exp (K * t), (Real.exp_pos _).le⟩)
    fun x hx y hy => by
      change _ ≤ Real.exp (K * t) * dist x y
      rw [mul_comm]
      exact hφ.dist_le hg hx hy ht).continuousOn

private theorem apply_eq_self_of_eq_zero (hφ : IsFlowOn g U φ) (hg : LipschitzOnWith K g U) {x : ℝ}
    (hx : x ∈ U) (h0 : g x = 0) (t : ℝ) : φ t x = x := by
  have := hφ.eq_of_hasDerivAt hg (y := fun _ => x)
    (fun s => by simpa [h0] using hasDerivAt_const s x)
    (fun _ => hx) 0 t
  rw [sub_zero] at this
  exact this.symm

private theorem apply_eq_zero_of_apply_eq (hφ : IsFlowOn g U φ) (hg : LipschitzOnWith K g U)
    {x T : ℝ}
    (hx : x ∈ U) (hT : 0 < T) (hret : φ T x = x) : g x = 0 := by
  -- By Rolle's theorem `g` vanishes at some `φ s x`. The flow fixes that point, so it is `x`.
  obtain ⟨s, -, hs⟩ := exists_hasDerivAt_eq_zero hT (hφ.continuous_apply hx).continuousOn
    ((hφ.map_zero x hx).trans hret.symm) fun s _ => hφ.hasDerivAt x hx s
  have h := hφ.apply_eq_self_of_eq_zero hg (hφ.mapsTo s hx) hs (-s)
  rw [hφ.neg_apply_apply hg hx] at h
  exact (congrArg g h).trans hs

end IsFlowOn

private theorem isFlowOn_univ_of_lipschitzWith (hg : LipschitzWith K g) :
    ∃ φ : ℝ → ℝ → ℝ, IsFlowOn g univ φ := by
  have h := fun x₀ : ℝ =>
    (MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
      (fun _ => g) 0 x₀ K (hg.continuous.comp continuous_snd) (fun _ => hg)).exists
  choose y hy0 hy using h
  exact ⟨fun t x => y x t, fun x _ => hy0 x, fun t x _ => trivial, fun x _ t => hy x t⟩

private theorem IsAdmissibleDomain.isClosed (hU : IsAdmissibleDomain g U) : IsClosed U := by
  rcases hU with rfl | ⟨-, rfl | rfl⟩
  · exact isClosed_univ
  · exact isClosed_Ici
  · exact isClosed_Iic

/-- **Admissible state spaces are stable under nonnegative scaling.** Let
$g : \mathbb{R} \to \mathbb{R}$ and $U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or $g(0) = 0$
and $U$ is $[0, \infty)$ or $(-\infty, 0]$. Then $c\,x \in U$ for every real $c \ge 0$ and every
$x \in U$; in particular $(1 + \alpha)\,x \in U$ for every $\alpha > -1$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 2,
p. 4)][girel2018impulsive], which states it for $c = 1 + \alpha$ with $\alpha > -1$. -/
theorem IsAdmissibleDomain.mul_mem (hU : IsAdmissibleDomain g U) {c x : ℝ} (hc : 0 ≤ c)
    (hx : x ∈ U) : c * x ∈ U := by
  rcases hU with rfl | ⟨-, rfl | rfl⟩
  · trivial
  · exact mul_nonneg hc hx
  · exact mul_nonpos_of_nonneg_of_nonpos hc hx

/-- **The flow of the equation without impulses.** Let $g : \mathbb{R} \to \mathbb{R}$ be Lipschitz
on $U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or $g(0) = 0$ and $U$ is $[0, \infty)$ or
$(-\infty, 0]$. Then $x' = g(x)$ has a flow on $U$: a map
$\varphi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, written $\varphi_t(x)$, with
$\varphi_0(x) = x$, $\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every
$x \in U$ and every real $t$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 2, p. 4;
Proposition 1, p. 5)][girel2018impulsive], which states that the solutions of $x' = g(x)$ starting
in $U$ exist for all $t \ge 0$ and stay in $U$; the ATLAS roadmap page *Periodic solutions of a
scalar impulsive differential equation* states that the flow is defined for all times. -/
theorem exists_isFlowOn (hU : IsAdmissibleDomain g U) (hg : LipschitzOnWith K g U) :
    ∃ φ : ℝ → ℝ → ℝ, IsFlowOn g U φ := by
  -- Global existence for a globally Lipschitz field (`isFlowOn_univ_of_lipschitzWith`, from
  -- `MaximalSolutionWanted.ode_global_exists_of_global_lipschitz`), applied to a Lipschitz
  -- extension `f` of `g`. If `U` is a half-line, the time maps of its flow are increasing and fix
  -- `0`, so they map `U` into `U`.
  obtain ⟨f, hf, heq⟩ := hg.extend_real
  obtain ⟨φ, hφ⟩ := isFlowOn_univ_of_lipschitzWith hf
  have hmaps : ∀ t, MapsTo (φ t) U U := by
    intro t x hx
    have hmono := (hφ.strictMonoOn hf.lipschitzOnWith t).monotoneOn
    have h0 : g 0 = 0 → 0 ∈ U → φ t 0 = 0 := fun hg0 h0U =>
      hφ.apply_eq_self_of_eq_zero hf.lipschitzOnWith trivial ((heq h0U).symm.trans hg0) t
    rcases hU with rfl | ⟨hg0, rfl | rfl⟩
    · trivial
    · exact (h0 hg0 self_mem_Ici).ge.trans (hmono trivial trivial hx)
    · exact (hmono trivial trivial hx).trans (h0 hg0 self_mem_Iic).le
  exact ⟨φ, fun x _ => hφ.map_zero x trivial, hmaps, fun x hx t => by
    simpa only [heq (hmaps t hx)] using hφ.hasDerivAt x trivial t⟩

/-! ### The impulsive equation and its solution -/

/-- **Explicit solution of the scalar impulsive equation.** For
$\varphi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, written $\varphi_t(x)$, and reals $\omega$,
$\alpha$, $X_0$: let $F(x) = (1 + \alpha)\,\varphi_\omega(x)$, with $k$-th iterate $F^k$, and for
real $t$ let $k(t) = \lfloor t / \omega \rfloor$ when $\omega \ne 0$ and $t / \omega \ge 0$, and
$k(t) = 0$ otherwise.
The value at $t$ is $\varphi_{t - k(t)\,\omega}\big(F^{k(t)}(X_0)\big)$.

Source: introduced here, for the solution $X(\cdot\,; X_0, \alpha)$ of [S. Girel and F. Crauste,
*Existence and stability of periodic solutions of an impulsive differential equation and application
to CD8 T-cell differentiation* (Section 2, Definition 1, pp. 4–5, with (H3) and (H4),
p. 6)][girel2018impulsive], which is defined there as a function on $[0, \infty)$ satisfying
Definition 1 for the impulse times $k\omega$, $k \ge 1$, and the impulse size $\alpha$. -/
noncomputable def impulsiveSolution (φ : ℝ → ℝ → ℝ) (ω α X₀ t : ℝ) : ℝ :=
  φ (t - ⌊t / ω⌋₊ * ω) ((fun x => (1 + α) * φ ω x)^[⌊t / ω⌋₊] X₀)

-- Unfolds `impulsiveSolution`.
theorem impulsiveSolution_def (φ : ℝ → ℝ → ℝ) (ω α X₀ t : ℝ) :
    impulsiveSolution φ ω α X₀ t =
      φ (t - ⌊t / ω⌋₊ * ω) ((fun x => (1 + α) * φ ω x)^[⌊t / ω⌋₊] X₀) := by
  unfold impulsiveSolution
  rfl

/-- **Solution of the scalar impulsive equation with periodic impulses.** For
$g : \mathbb{R} \to \mathbb{R}$, $U \subseteq \mathbb{R}$ and reals $\omega$, $\alpha$, $X_0$, a
function $X : \mathbb{R} \to \mathbb{R}$ satisfies the conditions below; for $\omega > 0$ they say
that $X$ solves $X' = g(X)$ off the times $k\omega$, $X(k\omega^+) = (1 + \alpha)\,X(k\omega^-)$ for
$k \ge 1$ and $X(0) = X_0$, on $[0, \infty)$ with values in $U$:

* $X(0) = X_0$, and $X(t) \in U$ for every $t \ge 0$;
* $X$ has derivative $g(X(t))$ at every $t > 0$ that is not of the form $k\omega$ with $k \ge 1$ an
  integer;
* $X$ is right-continuous at $k\omega$ for every integer $k \ge 0$;
* for every integer $k \ge 1$, $X$ has a left limit $L$ at $k\omega$ and
  $X(k\omega) = (1 + \alpha) L$.

Source: introduced here, for Definition 1 of [S. Girel and F. Crauste, *Existence and stability of
periodic solutions of an impulsive differential equation and application to CD8 T-cell
differentiation* (Section 2, pp. 4–5)][girel2018impulsive] with the impulse times $k\omega$ and the
impulse size $\alpha$ ((H3) and (H4), p. 6), which is stated there with absolute continuity of $X$
on $[0, \tau_1)$ and on each $(\tau_k, \tau_{k+1})$, right and left limits at each $\tau_k$ with
$X(\tau_k^+) = X(\tau_k)$, and $X$ satisfying the equation. -/
structure IsImpulsiveSolution (g : ℝ → ℝ) (U : Set ℝ) (ω α X₀ : ℝ) (X : ℝ → ℝ) : Prop where
  /-- The initial value. -/
  initial : X 0 = X₀
  /-- The values on $[0, \infty)$ lie in $U$. -/
  mem : ∀ t, 0 ≤ t → X t ∈ U
  /-- The equation $X' = g(X)$ off the impulse times. -/
  hasDerivAt : ∀ t, 0 < t → (∀ k : ℕ, t ≠ (k + 1) * ω) → HasDerivAt X (g (X t)) t
  /-- Right continuity at $0$ and at the impulse times. -/
  continuousWithinAt : ∀ k : ℕ, ContinuousWithinAt X (Ici (k * ω)) (k * ω)
  /-- The impulse: the left limit at $(k + 1)\omega$ is multiplied by $1 + \alpha$. -/
  jump : ∀ k : ℕ, ∃ L, Tendsto X (𝓝[<] ((k + 1) * ω)) (𝓝 L) ∧ X ((k + 1) * ω) = (1 + α) * L

section Solution

variable {ω α X₀ : ℝ}

private theorem mem_Ico_floor (hω : 0 < ω) {t : ℝ} (ht : 0 ≤ t) :
    t ∈ Ico (⌊t / ω⌋₊ * ω) ((⌊t / ω⌋₊ + 1) * ω) :=
  ⟨(le_div_iff₀ hω).1 (Nat.floor_le (div_nonneg ht hω.le)),
    (div_lt_iff₀ hω).1 (Nat.lt_floor_add_one _)⟩

private theorem floor_eq_of_mem_Ico (hω : 0 < ω) {k : ℕ} {t : ℝ} (ht : t ∈ Ico (k * ω)
    ((k + 1) * ω)) :
    ⌊t / ω⌋₊ = k := by
  have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
  exact (Nat.floor_eq_iff (div_nonneg ht0 hω.le)).2
    ⟨(le_div_iff₀ hω).2 ht.1, (div_lt_iff₀ hω).2 ht.2⟩

private theorem tendsto_floor_div (hω : 0 < ω) : Tendsto (fun t : ℝ => ⌊t / ω⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hω)

private theorem impulsiveSolution_eq_of_mem_Ico (hω : 0 < ω) (k : ℕ) {t : ℝ}
    (ht : t ∈ Ico (k * ω) ((k + 1) * ω)) :
    impulsiveSolution φ ω α X₀ t = φ (t - k * ω) ((fun x => (1 + α) * φ ω x)^[k] X₀) := by
  simp only [impulsiveSolution, floor_eq_of_mem_Ico hω ht]

private theorem impulsiveSolution_add (hω : 0 < ω) (k : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hsω : s < ω) :
    impulsiveSolution φ ω α X₀ (k * ω + s) = φ s ((fun x => (1 + α) * φ ω x)^[k] X₀) := by
  rw [impulsiveSolution_eq_of_mem_Ico hω k ⟨by linarith, by linarith⟩, add_sub_cancel_left]

private theorem mapsTo_stroboscopic (hU : IsAdmissibleDomain g U) (hφ : IsFlowOn g U φ)
    (hα : -1 < α) : MapsTo (fun x => (1 + α) * φ ω x) U U :=
  fun _ hx => hU.mul_mem (by linarith) (hφ.mapsTo ω hx)

private theorem iterate_mem (hU : IsAdmissibleDomain g U) (hφ : IsFlowOn g U φ) (hα : -1 < α)
    (hX₀ : X₀ ∈ U) (k : ℕ) : (fun x => (1 + α) * φ ω x)^[k] X₀ ∈ U :=
  (mapsTo_stroboscopic hU hφ hα).iterate k hX₀

/-- **Values at the impulse times.** Let $g : \mathbb{R} \to \mathbb{R}$ and
$U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or $g(0) = 0$ and $U$ is $[0, \infty)$ or
$(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$ ($\varphi_0(x) = x$,
$\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every $x \in U$ and every
real $t$); let $\omega > 0$ and $\alpha > -1$, and let $X_0 \in U$; let
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, with $k$-th iterate $F^k$, and let
$X(t) = \varphi_{t - k\omega}(F^k(X_0))$ for $k\omega \le t < (k + 1)\omega$, $k \in \mathbb{N}$.
Then $X(k\omega) = F^k(X_0)$ for every $k \in \mathbb{N}$.

Source: the ATLAS roadmap page *Periodic solutions of a scalar impulsive differential equation*; the
case $k = 1$ is (7) of [S. Girel and F. Crauste, *Existence and stability of periodic solutions of
an impulsive differential equation and application to CD8 T-cell differentiation* (Section 3,
p. 7)][girel2018impulsive]. -/
theorem impulsiveSolution_nat_mul (hU : IsAdmissibleDomain g U) (hφ : IsFlowOn g U φ)
    (hω : 0 < ω) (hα : -1 < α) (hX₀ : X₀ ∈ U) (k : ℕ) :
    impulsiveSolution φ ω α X₀ (k * ω) = (fun x => (1 + α) * φ ω x)^[k] X₀ := by
  have := impulsiveSolution_add (φ := φ) (α := α) (X₀ := X₀) hω k le_rfl hω
  rw [add_zero] at this
  rw [this, hφ.map_zero _ (iterate_mem (ω := ω) hU hφ hα hX₀ k)]

private theorem impulsiveSolution_mem (hU : IsAdmissibleDomain g U) (hφ : IsFlowOn g U φ)
    (hω : 0 < ω) (hα : -1 < α) (hX₀ : X₀ ∈ U) {t : ℝ} (ht : 0 ≤ t) :
    impulsiveSolution φ ω α X₀ t ∈ U := by
  rw [impulsiveSolution_eq_of_mem_Ico hω _ (mem_Ico_floor hω ht)]
  exact hφ.mapsTo _ (iterate_mem (ω := ω) hU hφ hα hX₀ _)

private theorem impulsiveSolution_eventuallyEq (hω : 0 < ω) (k : ℕ) {t : ℝ}
    (ht : t ∈ Ioo (k * ω) ((k + 1) * ω)) :
    impulsiveSolution φ ω α X₀ =ᶠ[𝓝 t]
      fun u => φ (u - k * ω) ((fun x => (1 + α) * φ ω x)^[k] X₀) := by
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  exact impulsiveSolution_eq_of_mem_Ico hω k (Ioo_subset_Ico_self hu)

private theorem hasDerivAt_impulsiveSolution (hU : IsAdmissibleDomain g U) (hφ : IsFlowOn g U φ)
    (hω : 0 < ω) (hα : -1 < α) (hX₀ : X₀ ∈ U) (k : ℕ) {t : ℝ}
    (ht : t ∈ Ioo (k * ω) ((k + 1) * ω)) :
    HasDerivAt (impulsiveSolution φ ω α X₀) (g (impulsiveSolution φ ω α X₀ t)) t := by
  have heq := impulsiveSolution_eventuallyEq (φ := φ) (α := α) (X₀ := X₀) hω k ht
  have hd := (hφ.hasDerivAt _ (iterate_mem (ω := ω) hU hφ hα hX₀ k) (t - k * ω)).comp_sub_const
    t (k * ω)
  rw [heq.eq_of_nhds]
  exact hd.congr_of_eventuallyEq heq

/-- **The solution is right-continuous.** Let $g : \mathbb{R} \to \mathbb{R}$ and
$U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or $g(0) = 0$ and $U$ is $[0, \infty)$ or
$(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$ ($\varphi_0(x) = x$,
$\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every $x \in U$ and every
real $t$); let $\omega > 0$ and $\alpha > -1$, and let $X_0 \in U$; let
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, with $k$-th iterate $F^k$, and let
$X(t) = \varphi_{t - k\omega}(F^k(X_0))$ for $k\omega \le t < (k + 1)\omega$, $k \in \mathbb{N}$.
Then $X$ is right-continuous at every $t \ge 0$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 2, Definition 1 (ii),
p. 4, and Proposition 1, p. 5)][girel2018impulsive]. -/
theorem continuousWithinAt_impulsiveSolution (hU : IsAdmissibleDomain g U)
    (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α) (hX₀ : X₀ ∈ U) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt (impulsiveSolution φ ω α X₀) (Ici t) t := by
  have hmem := mem_Ico_floor hω ht
  set k := ⌊t / ω⌋₊
  have heq : impulsiveSolution φ ω α X₀ =ᶠ[𝓝[≥] t]
      fun u => φ (u - k * ω) ((fun x => (1 + α) * φ ω x)^[k] X₀) := by
    filter_upwards [Ico_mem_nhdsGE hmem.2] with u hu
    exact impulsiveSolution_eq_of_mem_Ico hω k ⟨hmem.1.trans hu.1, hu.2⟩
  have hc : ContinuousAt (fun u => φ (u - k * ω) ((fun x => (1 + α) * φ ω x)^[k] X₀)) t :=
    ((hφ.continuous_apply (iterate_mem (ω := ω) hU hφ hα hX₀ k)).comp
      (continuous_sub_right _)).continuousAt
  exact hc.continuousWithinAt.congr_of_eventuallyEq heq (heq.eq_of_nhdsWithin (mem_Ici.2 le_rfl))

private theorem tendsto_impulsiveSolution_nhdsLT (hω : 0 < ω) (hφ : IsFlowOn g U φ)
    (hU : IsAdmissibleDomain g U) (hα : -1 < α) (hX₀ : X₀ ∈ U) (k : ℕ) :
    Tendsto (impulsiveSolution φ ω α X₀) (𝓝[<] ((k + 1) * ω))
      (𝓝 (φ ω ((fun x => (1 + α) * φ ω x)^[k] X₀))) := by
  have hlt : (k : ℝ) * ω < (k + 1) * ω := by nlinarith
  have heq : impulsiveSolution φ ω α X₀ =ᶠ[𝓝[<] ((k + 1) * ω)]
      fun u => φ (u - k * ω) ((fun x => (1 + α) * φ ω x)^[k] X₀) := by
    filter_upwards [Ioo_mem_nhdsLT hlt] with u hu
    exact impulsiveSolution_eq_of_mem_Ico hω k (Ioo_subset_Ico_self hu)
  have hc := ((hφ.continuous_apply (iterate_mem (ω := ω) hU hφ hα hX₀ k)).comp
    (continuous_sub_right ((k : ℝ) * ω))).tendsto ((k + 1) * ω)
  have hval : ((k : ℝ) + 1) * ω - k * ω = ω := by ring
  simp only [Function.comp_def, hval] at hc
  exact (hc.mono_left nhdsWithin_le_nhds).congr' heq.symm

/-- **Existence of the solution.** Let $g : \mathbb{R} \to \mathbb{R}$ and $U \subseteq \mathbb{R}$,
where $U = \mathbb{R}$, or $g(0) = 0$ and $U$ is $[0, \infty)$ or $(-\infty, 0]$; let $\varphi$ be a
flow of $x' = g(x)$ on $U$ ($\varphi_0(x) = x$, $\varphi_t(x) \in U$ and
$\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every $x \in U$ and every real $t$); let
$\omega > 0$ and $\alpha > -1$, and let $X_0 \in U$; let $F(x) = (1 + \alpha)\,\varphi_\omega(x)$,
with $k$-th iterate $F^k$, and let $X(t) = \varphi_{t - k\omega}(F^k(X_0))$ for
$k\omega \le t < (k + 1)\omega$, $k \in \mathbb{N}$. Then $X$ solves the impulsive equation on
$[0, \infty)$ with values in $U$: $X(0) = X_0$, $X(t) \in U$ for $t \ge 0$, $X$ has derivative
$g(X(t))$ at every $t > 0$ that is not of the form $k\omega$ with $k \ge 1$ an integer, $X$ is
right-continuous at every $k\omega$ with $k \ge 0$, and for every $k \ge 1$ the left limit $L$ of
$X$ at $k\omega$ exists and $X(k\omega) = (1 + \alpha) L$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 2, Proposition 1,
p. 5)][girel2018impulsive], which states the existence of a solution in the sense of its
Definition 1. -/
theorem isImpulsiveSolution_impulsiveSolution (hU : IsAdmissibleDomain g U)
    (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α) (hX₀ : X₀ ∈ U) :
    IsImpulsiveSolution g U ω α X₀ (impulsiveSolution φ ω α X₀) where
  initial := by
    have := impulsiveSolution_nat_mul hU hφ hω hα hX₀ 0
    simpa using this
  mem t ht := impulsiveSolution_mem hU hφ hω hα hX₀ ht
  hasDerivAt t ht hne := by
    have hmem := mem_Ico_floor hω ht.le
    refine hasDerivAt_impulsiveSolution hU hφ hω hα hX₀ _ ⟨lt_of_le_of_ne hmem.1 ?_, hmem.2⟩
    intro heq
    rcases Nat.eq_zero_or_eq_succ_pred ⌊t / ω⌋₊ with h0 | hs
    · rw [h0] at heq; simp at heq; linarith
    · rw [hs] at heq
      exact hne _ (by rw [← heq]; push_cast; ring)
  continuousWithinAt k := by
    exact continuousWithinAt_impulsiveSolution hU hφ hω hα hX₀ (by positivity)
  jump k := by
    refine ⟨_, tendsto_impulsiveSolution_nhdsLT hω hφ hU hα hX₀ k, ?_⟩
    have := impulsiveSolution_nat_mul hU hφ hω hα hX₀ (k + 1)
    push_cast at this
    rw [this, Function.iterate_succ_apply']

private theorem eq_flow_of_hasDerivAt_Ioo (hφ : IsFlowOn g U φ) (hg : LipschitzOnWith K g U)
    {Y : ℝ → ℝ} {a b : ℝ} (hY : ∀ u ∈ Ioo a b, HasDerivAt Y (g (Y u)) u)
    (hYU : ∀ u ∈ Ico a b, Y u ∈ U) (hcont : ContinuousWithinAt Y (Ici a) a) :
    ∀ u ∈ Ico a b, Y u = φ (u - a) (Y a) := by
  intro u hu
  rcases hu.1.eq_or_lt with rfl | hau
  · simp [hφ.map_zero _ (hYU _ hu)]
  · have huU := hYU u hu
    have hz : ∀ v ∈ Ioo a b, Y v = φ (v - u) (Y u) := by
      have := ODE_solution_unique_of_mem_Ioo (v := fun _ => g) (s := fun _ => U) (K := K)
        (t₀ := u) (f := Y) (g := fun v => φ (v - u) (Y u)) (fun _ _ => hg) ⟨hau, hu.2⟩
        (fun v hv => ⟨hY v hv, hYU v (Ioo_subset_Ico_self hv)⟩)
        (fun v hv => ⟨(hφ.hasDerivAt _ huU (v - u)).comp_sub_const v u, hφ.mapsTo _ huU⟩)
        (by simp [hφ.map_zero _ huU])
      exact this
    have h1 : Tendsto Y (𝓝[>] a) (𝓝 (Y a)) := (hcont.mono Ioi_subset_Ici_self).tendsto
    have h2 : Tendsto (fun v => φ (v - u) (Y u)) (𝓝[>] a) (𝓝 (φ (a - u) (Y u))) :=
      (((hφ.continuous_apply huU).comp (continuous_sub_right u)).tendsto a).mono_left
        nhdsWithin_le_nhds
    have h3 : Y =ᶠ[𝓝[>] a] fun v => φ (v - u) (Y u) := by
      filter_upwards [Ioo_mem_nhdsGT (hau.trans hu.2)] with v hv using hz v hv
    have hYa : Y a = φ (a - u) (Y u) := tendsto_nhds_unique (h1.congr' h3) h2
    rw [hYa, ← hφ.add_apply hg huU]
    simp [hφ.map_zero _ huU]

/-- **Uniqueness of the solution.** Let $g : \mathbb{R} \to \mathbb{R}$ be Lipschitz on
$U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or $g(0) = 0$ and $U$ is $[0, \infty)$ or
$(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$ ($\varphi_0(x) = x$,
$\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every $x \in U$ and every
real $t$); let $\omega > 0$ and $\alpha > -1$, and let $X_0 \in U$; let
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, with $k$-th iterate $F^k$, and let
$X(t) = \varphi_{t - k\omega}(F^k(X_0))$ for $k\omega \le t < (k + 1)\omega$, $k \in \mathbb{N}$. If
$Y : \mathbb{R} \to \mathbb{R}$ satisfies $Y(0) = X_0$, $Y(t) \in U$ for $t \ge 0$, has derivative
$g(Y(t))$ at every $t > 0$ that is not of the form $k\omega$ with $k \ge 1$ an integer, is
right-continuous at every $k\omega$ with $k \ge 0$, and for every $k \ge 1$ has a left limit $L$ at
$k\omega$ with $Y(k\omega) = (1 + \alpha) L$, then $Y(t) = X(t)$ for every $t \ge 0$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 2, Proposition 1,
p. 5)][girel2018impulsive], which states the uniqueness of the solution in the sense of its
Definition 1. -/
theorem IsImpulsiveSolution.eqOn_impulsiveSolution (hU : IsAdmissibleDomain g U)
    (hg : LipschitzOnWith K g U)
    (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α) (hX₀ : X₀ ∈ U) {Y : ℝ → ℝ}
    (hY : IsImpulsiveSolution g U ω α X₀ Y) :
    EqOn Y (impulsiveSolution φ ω α X₀) (Ici 0) := by
  set x := fun k : ℕ => (fun x => (1 + α) * φ ω x)^[k] X₀ with hx
  have hpiece : ∀ k : ℕ, Y (k * ω) = x k →
      ∀ u ∈ Ico ((k : ℝ) * ω) ((k + 1) * ω), Y u = φ (u - k * ω) (x k) := by
    intro k hk u hu
    have hk0 : (0 : ℝ) ≤ k * ω := by positivity
    have h := eq_flow_of_hasDerivAt_Ioo hφ hg (Y := Y) (a := k * ω) (b := (k + 1) * ω)
      (fun v hv => hY.hasDerivAt v (hk0.trans_lt hv.1) fun j hj => by
        rw [hj, mem_Ioo, mul_lt_mul_iff_left₀ hω, mul_lt_mul_iff_left₀ hω] at hv
        norm_cast at hv
        omega)
      (fun v hv => hY.mem v (hk0.trans hv.1)) (hY.continuousWithinAt k) u hu
    rw [h, hk]
  have hval : ∀ k : ℕ, Y (k * ω) = x k := by
    intro k
    induction k with
    | zero => simpa [hx] using hY.initial
    | succ k ih =>
      obtain ⟨L, hL, hjump⟩ := hY.jump k
      have hlt : (k : ℝ) * ω < (k + 1) * ω := by nlinarith
      have heq : impulsiveSolution φ ω α X₀ =ᶠ[𝓝[<] ((k + 1) * ω)] Y := by
        filter_upwards [Ioo_mem_nhdsLT hlt] with u hu
        rw [hpiece k ih u (Ioo_subset_Ico_self hu),
          impulsiveSolution_eq_of_mem_Ico hω k (Ioo_subset_Ico_self hu)]
      have hL' : L = φ ω (x k) :=
        tendsto_nhds_unique hL ((tendsto_impulsiveSolution_nhdsLT hω hφ hU hα hX₀ k).congr' heq)
      push_cast
      rw [hjump, hL', hx]
      simp only [Function.iterate_succ_apply']
  intro t ht
  have hmem := mem_Ico_floor hω ht
  rw [hpiece _ (hval _) t hmem, impulsiveSolution_eq_of_mem_Ico hω _ hmem]

/-- **The solution is absolutely continuous between the impulses.** Let
$g : \mathbb{R} \to \mathbb{R}$ be Lipschitz on $U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or
$g(0) = 0$ and $U$ is $[0, \infty)$ or $(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$
($\varphi_0(x) = x$, $\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every
$x \in U$ and every real $t$); let $\omega > 0$ and $\alpha > -1$, and let $X_0 \in U$; let
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, with $k$-th iterate $F^k$, and let
$X(t) = \varphi_{t - k\omega}(F^k(X_0))$ for $k\omega \le t < (k + 1)\omega$, $k \in \mathbb{N}$.
Then for every $k \in \mathbb{N}$ and every $t$ with $k\omega \le t < (k + 1)\omega$, $X$ is
absolutely continuous on $[k\omega, t]$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 2, Definition 1 (i),
p. 4, and Proposition 1, p. 5)][girel2018impulsive]. -/
theorem absolutelyContinuousOnInterval_impulsiveSolution (hU : IsAdmissibleDomain g U)
    (hg : LipschitzOnWith K g U) (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α)
    (hX₀ : X₀ ∈ U) (k : ℕ) {t : ℝ} (ht : t ∈ Ico (k * ω) ((k + 1) * ω)) :
    AbsolutelyContinuousOnInterval (impulsiveSolution φ ω α X₀) (k * ω) t := by
  have hxkU := iterate_mem (ω := ω) hU hφ hα hX₀ k
  set xk := (fun x => (1 + α) * φ ω x)^[k] X₀
  have hd (u : ℝ) : HasDerivAt (fun u => φ (u - k * ω) xk) (g (φ (u - k * ω) xk)) u :=
    (hφ.hasDerivAt xk hxkU _).comp_sub_const u (k * ω)
  have hC1 : ContDiff ℝ 1 fun u => φ (u - k * ω) xk := contDiff_one_iff_deriv.2
    ⟨fun u => (hd u).differentiableAt, by
      rw [funext fun u => (hd u).deriv]
      exact hg.continuousOn.comp_continuous
        ((hφ.continuous_apply hxkU).comp (continuous_sub_right _)) fun u => hφ.mapsTo _ hxkU⟩
  refine hC1.contDiffOn.absolutelyContinuousOnInterval.congr fun u hu => ?_
  rw [uIcc_of_le ht.1] at hu
  exact (impulsiveSolution_eq_of_mem_Ico hω k ⟨hu.1, hu.2.trans_lt ht.2⟩).symm

end Solution

/-! ### Periodic solutions -/

section Periodic

variable {ω α X₀ : ℝ}

private theorem strictMono_iterate_of_lt {F : ℝ → ℝ} (hF : StrictMonoOn F U)
    (hFU : MapsTo F U U) {x : ℝ} (hx : x ∈ U) (hlt : x < F x) :
    StrictMono fun k : ℕ => F^[k] x := by
  have h : StrictMono (hFU.restrict F U U) := fun a b hab => hF a.2 b.2 hab
  intro i j hij
  simpa only [← Subtype.coe_lt_coe, hFU.coe_iterate_restrict] using
    h.strictMono_iterate_of_lt_map (x := ⟨x, hx⟩) hlt hij

private theorem strictAnti_iterate_of_gt {F : ℝ → ℝ} (hF : StrictMonoOn F U)
    (hFU : MapsTo F U U) {x : ℝ} (hx : x ∈ U) (hlt : F x < x) :
    StrictAnti fun k : ℕ => F^[k] x := by
  have h : StrictMono (hFU.restrict F U U) := fun a b hab => hF a.2 b.2 hab
  intro i j hij
  simpa only [← Subtype.coe_lt_coe, hFU.coe_iterate_restrict] using
    h.strictAnti_iterate_of_map_lt (x := ⟨x, hx⟩) hlt hij

private theorem exists_tendsto_iterate {F : ℝ → ℝ} (hF : StrictMonoOn F U) (hFU : MapsTo F U U)
    {x m M : ℝ} (hx : x ∈ U) (hmM : ∃ᶠ k : ℕ in atTop, F^[k] x ∈ Icc m M) :
    ∃ L, Tendsto (fun k : ℕ => F^[k] x) atTop (𝓝 L) := by
  rcases lt_trichotomy x (F x) with h | h | h
  · refine (tendsto_atTop_of_monotone
      (strictMono_iterate_of_lt hF hFU hx h).monotone).resolve_left fun h' => ?_
    obtain ⟨k, hk, hk'⟩ := (hmM.and_eventually (h'.eventually_gt_atTop M)).exists
    exact hk'.not_ge hk.2
  · exact ⟨x, by simpa only [Function.iterate_fixed h.symm] using tendsto_const_nhds⟩
  · refine (tendsto_atTop_of_antitone
      (strictAnti_iterate_of_gt hF hFU hx h).antitone).resolve_left fun h' => ?_
    obtain ⟨k, hk, hk'⟩ := (hmM.and_eventually (h'.eventually_lt_atBot m)).exists
    exact hk'.not_ge hk.1

/-- **The map sending the value after an impulse to the value after the next one is increasing.**
Let $g : \mathbb{R} \to \mathbb{R}$ be Lipschitz on $U \subseteq \mathbb{R}$, let $\varphi$ be a
flow of $x' = g(x)$ on $U$ ($\varphi_0(x) = x$, $\varphi_t(x) \in U$ and
$\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every $x \in U$ and every real $t$), and let
$\omega$ and $\alpha > -1$ be reals. Then $x \mapsto (1 + \alpha)\,\varphi_\omega(x)$ is strictly
increasing on $U$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 2, Remark 1, p. 5, and
Section 3, p. 8)][girel2018impulsive], which states it for $\omega > 0$. -/
theorem strictMonoOn_stroboscopic (hφ : IsFlowOn g U φ) (hg : LipschitzOnWith K g U)
    (hα : -1 < α) : StrictMonoOn (fun x => (1 + α) * φ ω x) U :=
  fun x hx y hy hxy => mul_lt_mul_of_pos_left (hφ.strictMonoOn hg ω hx hy hxy) (by linarith)

private theorem continuousOn_stroboscopic (hφ : IsFlowOn g U φ) (hg : LipschitzOnWith K g U)
    (hω : 0 ≤ ω) : ContinuousOn (fun x => (1 + α) * φ ω x) U :=
  continuousOn_const.mul (hφ.continuousOn_apply hg hω)

private theorem impulsiveSolution_add_period (hω : 0 < ω) {t : ℝ} (ht : 0 ≤ t) :
    impulsiveSolution φ ω α X₀ (t + ω) = impulsiveSolution φ ω α ((1 + α) * φ ω X₀) t := by
  have h : ⌊(t + ω) / ω⌋₊ = ⌊t / ω⌋₊ + 1 := by
    rw [add_div, div_self hω.ne', Nat.floor_add_one (div_nonneg ht hω.le)]
  simp only [impulsiveSolution, h, Function.iterate_succ_apply]
  congr 1
  push_cast
  ring

private theorem impulsiveSolution_add_period_of_fixed (hω : 0 < ω) (hfix : (1 + α) * φ ω X₀ = X₀)
    {t : ℝ} (ht : 0 ≤ t) :
    impulsiveSolution φ ω α X₀ (t + ω) = impulsiveSolution φ ω α X₀ t := by
  rw [impulsiveSolution_add_period hω ht, hfix]

private theorem dist_impulsiveSolution_le (hU : IsAdmissibleDomain g U) (hg : LipschitzOnWith K g U)
    (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α) {X₀ Y₀ : ℝ} (hX₀ : X₀ ∈ U) (hY₀ : Y₀ ∈ U)
    {t : ℝ} (ht : 0 ≤ t) :
    dist (impulsiveSolution φ ω α X₀ t) (impulsiveSolution φ ω α Y₀ t) ≤
      dist ((fun x => (1 + α) * φ ω x)^[⌊t / ω⌋₊] X₀)
        ((fun x => (1 + α) * φ ω x)^[⌊t / ω⌋₊] Y₀) * Real.exp (K * ω) := by
  have hmem := mem_Ico_floor hω ht
  rw [impulsiveSolution_eq_of_mem_Ico hω _ hmem, impulsiveSolution_eq_of_mem_Ico hω _ hmem]
  calc _ ≤ _ * Real.exp (K * (t - ⌊t / ω⌋₊ * ω)) :=
        hφ.dist_le hg (iterate_mem (ω := ω) hU hφ hα hX₀ _) (iterate_mem (ω := ω) hU hφ hα hY₀ _)
          (by linarith [hmem.1])
    _ ≤ _ := by
        gcongr
        linarith [hmem.2]

private theorem impulsiveSolution_zero (hU : IsAdmissibleDomain g U) (hφ : IsFlowOn g U φ)
    (hω : 0 < ω) (hα : -1 < α) (hX₀ : X₀ ∈ U) : impulsiveSolution φ ω α X₀ 0 = X₀ := by
  have := impulsiveSolution_nat_mul hU hφ hω hα hX₀ 0
  simpa using this

private theorem impulsiveSolution_period (hU : IsAdmissibleDomain g U) (hφ : IsFlowOn g U φ)
    (hω : 0 < ω) (hα : -1 < α) (hX₀ : X₀ ∈ U) :
    impulsiveSolution φ ω α X₀ ω = (1 + α) * φ ω X₀ := by
  have := impulsiveSolution_nat_mul hU hφ hω hα hX₀ 1
  simpa using this

private theorem mul_flow_eq_of_periodic (hU : IsAdmissibleDomain g U) (hg : LipschitzOnWith K g U)
    (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α) (hX₀ : X₀ ∈ U) {P : ℝ} (hP : 0 < P)
    (hper : ∀ t, 0 ≤ t → impulsiveSolution φ ω α X₀ (t + P) = impulsiveSolution φ ω α X₀ t) :
    (1 + α) * φ ω X₀ = X₀ := by
  -- Let `x k = X(kω)` and `k n = ⌊nP / ω⌋`. As `X(nP) = X₀`, `x (k n) = φ (-s) X₀` with
  -- `0 ≤ s < ω` is bounded, so the monotone sequence `x` converges. Hence the solutions from `x 1`
  -- and `x 0` approach each other; at the times `nP` they are `x 1` and `x 0`.
  set F := fun x => (1 + α) * φ ω x
  have hperN (n : ℕ) : ∀ t, 0 ≤ t →
      impulsiveSolution φ ω α X₀ (t + n * P) = impulsiveSolution φ ω α X₀ t := by
    induction n with
    | zero => intro t _; simp
    | succ n ih =>
      intro t ht
      push_cast
      rw [show t + (n + 1) * P = (t + n * P) + P by ring, hper _ (by positivity), ih t ht]
  have hX (n : ℕ) : impulsiveSolution φ ω α X₀ (n * P) = X₀ := by
    simpa only [zero_add, impulsiveSolution_zero hU hφ hω hα hX₀] using hperN n 0 le_rfl
  have hnP (n : ℕ) : (0 : ℝ) ≤ n * P := by positivity
  have hk : Tendsto (fun n : ℕ => ⌊n * P / ω⌋₊) atTop atTop :=
    (tendsto_floor_div hω).comp (tendsto_natCast_atTop_atTop.atTop_mul_const hP)
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := ω)).exists_bound_of_continuousOn
    ((hφ.continuous_apply hX₀).comp continuous_neg).continuousOn
  obtain ⟨L, hL⟩ := exists_tendsto_iterate (F := F) (m := -R) (M := R)
    (strictMonoOn_stroboscopic hφ hg hα) (mapsTo_stroboscopic hU hφ hα) hX₀ <|
      hk.frequently <| .of_forall fun n => by
        have hmem := mem_Ico_floor hω (hnP n)
        have h := hX n
        rw [impulsiveSolution_eq_of_mem_Ico hω _ hmem] at h
        rw [mem_Icc, ← abs_le, ← hφ.neg_apply_apply hg (iterate_mem hU hφ hα hX₀ _)
          (n * P - ⌊n * P / ω⌋₊ * ω), h]
        exact hR _ ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hle (n : ℕ) : dist (F X₀) X₀ ≤
      dist (F^[⌊n * P / ω⌋₊] (F X₀)) (F^[⌊n * P / ω⌋₊] X₀) * Real.exp (K * ω) := by
    have h := dist_impulsiveSolution_le hU hg hφ hω hα
      (mapsTo_stroboscopic (ω := ω) hU hφ hα hX₀) hX₀ (hnP n)
    rwa [← impulsiveSolution_add_period hω (hnP n), add_comm _ ω, hperN n ω hω.le, hX,
      impulsiveSolution_period hU hφ hω hα hX₀] at h
  refine dist_le_zero.1 (ge_of_tendsto' (x := atTop) ?_ hle)
  simpa using (((hL.comp (tendsto_add_atTop_nat 1)).dist hL).comp hk).mul_const (Real.exp (K * ω))

/-- **The values at the impulse times increase when $X(\omega) > X(0)$.** Let
$g : \mathbb{R} \to \mathbb{R}$ be Lipschitz on $U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or
$g(0) = 0$ and $U$ is $[0, \infty)$ or $(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$
($\varphi_0(x) = x$, $\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every
$x \in U$ and every real $t$); let $\omega > 0$ and $\alpha > -1$, and let $X_0 \in U$; let
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, with $k$-th iterate $F^k$, and let
$X(t) = \varphi_{t - k\omega}(F^k(X_0))$ for $k\omega \le t < (k + 1)\omega$, $k \in \mathbb{N}$. If
$X(0) < X(\omega)$, then $k \mapsto X(k\omega)$ is strictly increasing on $\mathbb{N}$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 2, Lemma 2 (i),
p. 6)][girel2018impulsive], which states it for $k \ge 1$. -/
theorem strictMono_impulsiveSolution_nat_mul (hU : IsAdmissibleDomain g U)
    (hg : LipschitzOnWith K g U) (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α)
    (hX₀ : X₀ ∈ U) (h : impulsiveSolution φ ω α X₀ 0 < impulsiveSolution φ ω α X₀ ω) :
    StrictMono fun k : ℕ => impulsiveSolution φ ω α X₀ (k * ω) := by
  rw [impulsiveSolution_zero hU hφ hω hα hX₀, impulsiveSolution_period hU hφ hω hα hX₀] at h
  have := strictMono_iterate_of_lt (strictMonoOn_stroboscopic hφ hg hα)
    (mapsTo_stroboscopic hU hφ hα) hX₀ h
  simpa only [impulsiveSolution_nat_mul hU hφ hω hα hX₀] using this

/-- **The values at the impulse times decrease when $X(\omega) < X(0)$.** Let
$g : \mathbb{R} \to \mathbb{R}$ be Lipschitz on $U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or
$g(0) = 0$ and $U$ is $[0, \infty)$ or $(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$
($\varphi_0(x) = x$, $\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every
$x \in U$ and every real $t$); let $\omega > 0$ and $\alpha > -1$, and let $X_0 \in U$; let
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, with $k$-th iterate $F^k$, and let
$X(t) = \varphi_{t - k\omega}(F^k(X_0))$ for $k\omega \le t < (k + 1)\omega$, $k \in \mathbb{N}$. If
$X(\omega) < X(0)$, then $k \mapsto X(k\omega)$ is strictly decreasing on $\mathbb{N}$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 2, Lemma 2 (i),
p. 6)][girel2018impulsive], which states it for $k \ge 1$. -/
theorem strictAnti_impulsiveSolution_nat_mul (hU : IsAdmissibleDomain g U)
    (hg : LipschitzOnWith K g U) (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α)
    (hX₀ : X₀ ∈ U) (h : impulsiveSolution φ ω α X₀ ω < impulsiveSolution φ ω α X₀ 0) :
    StrictAnti fun k : ℕ => impulsiveSolution φ ω α X₀ (k * ω) := by
  rw [impulsiveSolution_zero hU hφ hω hα hX₀, impulsiveSolution_period hU hφ hω hα hX₀] at h
  have := strictAnti_iterate_of_gt (strictMonoOn_stroboscopic hφ hg hα)
    (mapsTo_stroboscopic hU hφ hα) hX₀ h
  simpa only [impulsiveSolution_nat_mul hU hφ hω hα hX₀] using this

/-- **The solution is $\omega$-periodic iff $X(\omega) = X(0)$.** Let
$g : \mathbb{R} \to \mathbb{R}$ and $U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or $g(0) = 0$
and $U$ is $[0, \infty)$ or $(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$
($\varphi_0(x) = x$, $\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every
$x \in U$ and every real $t$); let $\omega > 0$ and $\alpha > -1$, and let $X_0 \in U$; let
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, with $k$-th iterate $F^k$, and let
$X(t) = \varphi_{t - k\omega}(F^k(X_0))$ for $k\omega \le t < (k + 1)\omega$, $k \in \mathbb{N}$.
Then $X(t + \omega) = X(t)$ for every $t \ge 0$ if and only if $X(\omega) = X(0)$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 2, Lemma 2 (ii),
p. 6)][girel2018impulsive]. -/
theorem periodic_iff_apply_period_eq (hU : IsAdmissibleDomain g U) (hφ : IsFlowOn g U φ)
    (hω : 0 < ω) (hα : -1 < α) (hX₀ : X₀ ∈ U) :
    (∀ t, 0 ≤ t → impulsiveSolution φ ω α X₀ (t + ω) = impulsiveSolution φ ω α X₀ t) ↔
      impulsiveSolution φ ω α X₀ ω = impulsiveSolution φ ω α X₀ 0 := by
  constructor
  · intro h
    simpa using h 0 le_rfl
  · intro h t ht
    rw [impulsiveSolution_zero hU hφ hω hα hX₀, impulsiveSolution_period hU hφ hω hα hX₀] at h
    exact impulsiveSolution_add_period_of_fixed hω h ht

/-- **The solution is periodic iff the impulse undoes the flow over one period.** Let
$g : \mathbb{R} \to \mathbb{R}$ be Lipschitz on $U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or
$g(0) = 0$ and $U$ is $[0, \infty)$ or $(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$
($\varphi_0(x) = x$, $\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every
$x \in U$ and every real $t$); let $\omega > 0$ and $\alpha > -1$, and let $X_0 \in U$; let
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, with $k$-th iterate $F^k$, and let
$X(t) = \varphi_{t - k\omega}(F^k(X_0))$ for $k\omega \le t < (k + 1)\omega$, $k \in \mathbb{N}$.
Then $X$ is periodic (that is, $X(t + P) = X(t)$ for every $t \ge 0$, for some $P > 0$) if and only
if $(1 + \alpha)\,\varphi_\omega(X_0) = X_0$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 3, proof of
Proposition 4, p. 8)][girel2018impulsive]. -/
theorem periodic_iff_mul_flow_eq (hU : IsAdmissibleDomain g U) (hg : LipschitzOnWith K g U)
    (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α) (hX₀ : X₀ ∈ U) :
    (∃ P > 0, ∀ t, 0 ≤ t →
        impulsiveSolution φ ω α X₀ (t + P) = impulsiveSolution φ ω α X₀ t) ↔
      (1 + α) * φ ω X₀ = X₀ :=
  ⟨fun ⟨_, hP, hper⟩ => mul_flow_eq_of_periodic hU hg hφ hω hα hX₀ hP hper,
    fun h => ⟨ω, hω, fun _ ht => impulsiveSolution_add_period_of_fixed hω h ht⟩⟩

/-- **Periodicity criterion.** Let $g : \mathbb{R} \to \mathbb{R}$ be Lipschitz on
$U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or $g(0) = 0$ and $U$ is $[0, \infty)$ or
$(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$ ($\varphi_0(x) = x$,
$\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every $x \in U$ and every
real $t$); let $\omega > 0$ and $\alpha > -1$, and let $X_0 \in U$; let
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, with $k$-th iterate $F^k$, and let
$X(t) = \varphi_{t - k\omega}(F^k(X_0))$ for $k\omega \le t < (k + 1)\omega$, $k \in \mathbb{N}$.

* If $\varphi_\omega(X_0) \ne 0$, then $X$ is periodic (that is, $X(t + P) = X(t)$ for every
  $t \ge 0$, for some $P > 0$) if and only if $\alpha = X_0 / \varphi_\omega(X_0) - 1$.
* If $\varphi_\omega(X_0) = 0$ and $g(0) = 0$, then $X(t) = 0$ for every $t \ge 0$.
* If $\varphi_\omega(X_0) = 0$ and $g(0) \ne 0$, then $X$ is not periodic: there is no $P > 0$ with
  $X(t + P) = X(t)$ for every $t \ge 0$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 3, Proposition 4,
p. 8)][girel2018impulsive], where $X_0 / \varphi_\omega(X_0) - 1$ is $\Gamma_\omega(X_0)$ ((8),
p. 8). -/
theorem periodic_iff_eq_div_sub_one (hU : IsAdmissibleDomain g U) (hg : LipschitzOnWith K g U)
    (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α) (hX₀ : X₀ ∈ U) :
    (φ ω X₀ ≠ 0 → ((∃ P > 0, ∀ t, 0 ≤ t →
        impulsiveSolution φ ω α X₀ (t + P) = impulsiveSolution φ ω α X₀ t) ↔
        α = X₀ / φ ω X₀ - 1)) ∧
    (φ ω X₀ = 0 → g 0 = 0 → ∀ t, 0 ≤ t → impulsiveSolution φ ω α X₀ t = 0) ∧
    (φ ω X₀ = 0 → g 0 ≠ 0 → ¬ ∃ P > 0, ∀ t, 0 ≤ t →
        impulsiveSolution φ ω α X₀ (t + P) = impulsiveSolution φ ω α X₀ t) := by
  refine ⟨fun hne => ?_, fun h0 hg0 => ?_, fun h0 hg0 => ?_⟩
  · rw [periodic_iff_mul_flow_eq hU hg hφ hω hα hX₀, eq_sub_iff_add_eq', eq_div_iff hne]
  · have h0U : (0 : ℝ) ∈ U := h0 ▸ hφ.mapsTo ω hX₀
    have hφ0 : ∀ t, φ t 0 = 0 := hφ.apply_eq_self_of_eq_zero hg h0U hg0
    have hX0 : X₀ = 0 := hφ.injOn hg ω hX₀ h0U (by rw [h0, hφ0])
    subst hX0
    intro t ht
    have hit : ∀ k : ℕ, (fun x => (1 + α) * φ ω x)^[k] 0 = 0 :=
      fun k => Function.iterate_fixed (by simp [hφ0]) k
    rw [impulsiveSolution_eq_of_mem_Ico hω _ (mem_Ico_floor hω ht), hit, hφ0]
  · rw [periodic_iff_mul_flow_eq hU hg hφ hω hα hX₀, h0, mul_zero]
    intro hX0
    have h0' : φ ω 0 = 0 := by rw [← hX0] at h0; exact h0
    exact hg0 (hφ.apply_eq_zero_of_apply_eq hg (by rw [hX0]; exact hX₀) hω h0')

/-- **A nonconstant periodic solution has least period $\omega$.** Let
$g : \mathbb{R} \to \mathbb{R}$ be Lipschitz on $U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or
$g(0) = 0$ and $U$ is $[0, \infty)$ or $(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$
($\varphi_0(x) = x$, $\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every
$x \in U$ and every real $t$); let $\omega > 0$ and $\alpha > -1$, and let $X_0 \in U$; let
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, with $k$-th iterate $F^k$, and let
$X(t) = \varphi_{t - k\omega}(F^k(X_0))$ for $k\omega \le t < (k + 1)\omega$, $k \in \mathbb{N}$. If
$X$ is periodic (that is, $X(t + P) = X(t)$ for every $t \ge 0$, for some $P > 0$), and
$X(t) \ne X(0)$ for some $t \ge 0$, then $\omega$ is the least $P > 0$ with $X(t + P) = X(t)$ for
every $t \ge 0$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 2, Proposition 3,
p. 6)][girel2018impulsive]. -/
theorem isLeast_period_of_periodic (hU : IsAdmissibleDomain g U) (hg : LipschitzOnWith K g U)
    (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α) (hX₀ : X₀ ∈ U)
    (hper : ∃ P > 0, ∀ t, 0 ≤ t →
      impulsiveSolution φ ω α X₀ (t + P) = impulsiveSolution φ ω α X₀ t)
    (hnc : ∃ t, 0 ≤ t ∧ impulsiveSolution φ ω α X₀ t ≠ impulsiveSolution φ ω α X₀ 0) :
    IsLeast {P | 0 < P ∧ ∀ t, 0 ≤ t →
      impulsiveSolution φ ω α X₀ (t + P) = impulsiveSolution φ ω α X₀ t} ω := by
  obtain ⟨P, hP, hper⟩ := hper
  have hfix := mul_flow_eq_of_periodic hU hg hφ hω hα hX₀ hP hper
  refine ⟨⟨hω, fun t ht => impulsiveSolution_add_period_of_fixed hω hfix ht⟩,
    fun P' ⟨hP', hper'⟩ => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have h1 := hper' 0 le_rfl
  have hXP' : impulsiveSolution φ ω α X₀ P' = φ P' X₀ := by
    have := impulsiveSolution_add (φ := φ) (α := α) (X₀ := X₀) hω 0 hP'.le hlt
    simpa using this
  have hX0 := impulsiveSolution_zero hU hφ hω hα hX₀
  have hret : φ P' X₀ = X₀ := by rw [zero_add, hXP', hX0] at h1; exact h1
  have hg0 : g X₀ = 0 := hφ.apply_eq_zero_of_apply_eq hg hX₀ hP' hret
  obtain ⟨t, ht, hne⟩ := hnc
  apply hne
  rw [hX0, impulsiveSolution_eq_of_mem_Ico hω _ (mem_Ico_floor hω ht),
    Function.iterate_fixed hfix, hφ.apply_eq_self_of_eq_zero hg hX₀ hg0]

end Periodic

/-! ### Convergence to periodic solutions -/

section Convergence

variable {ω α X₀ : ℝ}

private theorem periodic_of_tendsto_iterate (hU : IsAdmissibleDomain g U)
    (hg : LipschitzOnWith K g U) (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α)
    (hX₀ : X₀ ∈ U) {L : ℝ}
    (hL : Tendsto (fun k : ℕ => (fun x => (1 + α) * φ ω x)^[k] X₀) atTop (𝓝 L)) :
    (L ∈ U ∧ (1 + α) * φ ω L = L) ∧
      (∀ t, 0 ≤ t → impulsiveSolution φ ω α L (t + ω) = impulsiveSolution φ ω α L t) ∧
      Tendsto (fun t => impulsiveSolution φ ω α X₀ t - impulsiveSolution φ ω α L t) atTop
        (𝓝 0) := by
  have hxU := iterate_mem (ω := ω) hU hφ hα hX₀
  have hLU : L ∈ U := hU.isClosed.mem_of_tendsto hL (Eventually.of_forall hxU)
  -- `F` is continuous on `U`, so it fixes the limit `L` of its iterates
  have h1 := ((continuousOn_stroboscopic (α := α) hφ hg hω.le) L hLU).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hL, Eventually.of_forall hxU⟩)
  have hfix : (1 + α) * φ ω L = L := tendsto_nhds_unique
    (h1.congr fun k => (Function.iterate_succ_apply' _ k X₀).symm)
    (hL.comp (tendsto_add_atTop_nat 1))
  have h2 := ((hL.dist (tendsto_const_nhds (x := L))).comp (tendsto_floor_div hω)).mul_const
    (Real.exp (K * ω))
  refine ⟨⟨hLU, hfix⟩, fun t ht => impulsiveSolution_add_period_of_fixed hω hfix ht,
    squeeze_zero_norm' ?_ (by simpa using h2)⟩
  filter_upwards [eventually_ge_atTop 0] with t ht
  have := dist_impulsiveSolution_le hU hg hφ hω hα hX₀ hLU ht
  rwa [Function.iterate_fixed (f := fun x => (1 + α) * φ ω x) hfix, dist_eq_norm] at this

private theorem tendsto_atTop_of_tendsto_iterate (hU : IsAdmissibleDomain g U)
    (hg : LipschitzOnWith K g U) (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α) (hX₀ : X₀ ∈ U)
    (hx : Tendsto (fun k : ℕ => (fun x => (1 + α) * φ ω x)^[k] X₀) atTop atTop) :
    Tendsto (impulsiveSolution φ ω α X₀) atTop atTop := by
  have hxU := iterate_mem (ω := ω) hU hφ hα hX₀
  refine tendsto_atTop.2 fun M => ?_
  -- Let `y ≥ M` be a value at an impulse time and let `R` bound `φ (-s) y` above for `s ∈ [0, ω]`.
  -- Once the values at the impulse times are `≥ R`, the solution is `≥ φ s (φ (-s) y) = y`.
  obtain ⟨j, hj⟩ := (hx.eventually_ge_atTop M).exists
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := ω)).bddAbove_image
    ((hφ.continuous_apply (hxU j)).comp continuous_neg).continuousOn
  filter_upwards [eventually_ge_atTop 0,
    (tendsto_floor_div hω).eventually (hx.eventually_ge_atTop R)] with t ht hRt
  have hmem := mem_Ico_floor hω ht
  rw [impulsiveSolution_eq_of_mem_Ico hω _ hmem]
  refine (hj.trans (hφ.apply_neg_apply hg (hxU j) (t - ⌊t / ω⌋₊ * ω)).ge).trans ?_
  exact (hφ.strictMonoOn hg _).monotoneOn (hφ.mapsTo _ (hxU j)) (hxU _)
    ((hR ⟨_, ⟨by linarith [hmem.1], by linarith [hmem.2]⟩, rfl⟩).trans hRt)

/-- **Convergence of a solution moving up.** Let $g : \mathbb{R} \to \mathbb{R}$ be Lipschitz on
$U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or $g(0) = 0$ and $U$ is $[0, \infty)$ or
$(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$ ($\varphi_0(x) = x$,
$\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every $x \in U$ and every
real $t$); let $\omega > 0$ and $\alpha > -1$, and let $X_0 \in U$; let
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, with $k$-th iterate $F^k$, and let
$X(t) = \varphi_{t - k\omega}(F^k(X_0))$ for $k\omega \le t < (k + 1)\omega$, $k \in \mathbb{N}$,
and $X_{Y}$ the same function started at $Y$ in place of $X_0$. Suppose
$X_0 < (1 + \alpha)\,\varphi_\omega(X_0)$, and let $K^+$ be the set of $y \in U$ with $y > X_0$ and
$(1 + \alpha)\,\varphi_\omega(y) = y$.

* If $K^+$ is nonempty, it has a least element $Y$, the function $X_Y$ satisfies
  $X_Y(t + \omega) = X_Y(t)$ for every $t \ge 0$, and $X(t) - X_Y(t) \to 0$ as $t \to \infty$.
* If $K^+$ is empty, then $X(t) \to +\infty$ as $t \to \infty$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 3, Lemma 3 (i),
pp. 8–9)][girel2018impulsive], where $(1 + \alpha)\,\varphi_\omega(y) - y$ is $1 + \alpha > 0$ times
$\gamma_{\omega,\alpha}(y)$ ((9), p. 8). -/
theorem tendsto_of_lt_mul_flow (hU : IsAdmissibleDomain g U) (hg : LipschitzOnWith K g U)
    (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α) (hX₀ : X₀ ∈ U)
    (hlt : X₀ < (1 + α) * φ ω X₀) :
    ((∃ y ∈ U, X₀ < y ∧ (1 + α) * φ ω y = y) →
      ∃ Y, IsLeast {y | y ∈ U ∧ X₀ < y ∧ (1 + α) * φ ω y = y} Y ∧
        (∀ t, 0 ≤ t →
          impulsiveSolution φ ω α Y (t + ω) = impulsiveSolution φ ω α Y t) ∧
        Tendsto (fun t => impulsiveSolution φ ω α X₀ t - impulsiveSolution φ ω α Y t) atTop
          (𝓝 0)) ∧
    ((¬ ∃ y ∈ U, X₀ < y ∧ (1 + α) * φ ω y = y) →
      Tendsto (impulsiveSolution φ ω α X₀) atTop atTop) := by
  have hFm := strictMonoOn_stroboscopic (ω := ω) hφ hg hα
  have hmono := strictMono_iterate_of_lt hFm (mapsTo_stroboscopic hU hφ hα) hX₀ hlt
  -- the values at the impulse times increase and do not pass a fixed point of `F` above `X₀`
  have hle {y : ℝ} (hy : y ∈ U ∧ X₀ < y ∧ (1 + α) * φ ω y = y) (k : ℕ) :
      (fun x => (1 + α) * φ ω x)^[k] X₀ ≤ y := by
    induction k with
    | zero => exact hy.2.1.le
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← hy.2.2]
      exact hFm.monotoneOn (iterate_mem hU hφ hα hX₀ k) hy.1 ih
  rcases tendsto_atTop_of_monotone hmono.monotone with hx | ⟨L, hL⟩
  · refine ⟨fun ⟨y, hy⟩ => ?_, fun _ => tendsto_atTop_of_tendsto_iterate hU hg hφ hω hα hX₀ hx⟩
    obtain ⟨k, hk⟩ := (hx.eventually_gt_atTop y).exists
    exact absurd (hle hy k) hk.not_ge
  · obtain ⟨⟨hLU, hfix⟩, hlim⟩ := periodic_of_tendsto_iterate hU hg hφ hω hα hX₀ hL
    have hXL : X₀ < L := (hmono zero_lt_one).trans_le (hmono.monotone.ge_of_tendsto hL 1)
    exact ⟨fun _ => ⟨L, ⟨⟨hLU, hXL, hfix⟩, fun y hy => le_of_tendsto' hL (hle hy)⟩, hlim⟩,
      fun hn => absurd ⟨L, hLU, hXL, hfix⟩ hn⟩

-- The substitution `x ↦ -x` turns a flow of `x' = g(x)` on `U` into a flow of `x' = -g(-x)` on
-- `-U`, and the explicit solution `X` into `-X`.
open scoped Pointwise in
private theorem IsFlowOn.reflect (hφ : IsFlowOn g U φ) (hU : IsAdmissibleDomain g U)
    (hg : LipschitzOnWith K g U) :
    IsAdmissibleDomain (fun x => -g (-x)) (-U) ∧ LipschitzOnWith K (fun x => -g (-x)) (-U) ∧
      IsFlowOn (fun x => -g (-x)) (-U) fun t x => -φ t (-x) := by
  refine ⟨?_, .of_dist_le_mul fun x hx y hy => ?_, fun x hx => ?_, fun t x hx => ?_,
    fun x hx t => ?_⟩
  · rcases hU with rfl | ⟨h, rfl | rfl⟩ <;> simp [IsAdmissibleDomain, *]
  · simpa [dist_neg_neg] using hg.dist_le_mul _ hx _ hy
  · simp [hφ.map_zero _ hx]
  · simpa using hφ.mapsTo t hx
  · simpa using (hφ.hasDerivAt (-x) hx t).fun_neg

private theorem impulsiveSolution_reflect (x t : ℝ) :
    impulsiveSolution (fun t x => -φ t (-x)) ω α (-x) t = -impulsiveSolution φ ω α x t := by
  have h : Function.Semiconj Neg.neg (fun x => (1 + α) * φ ω x) fun x => (1 + α) * -φ ω (-x) :=
    fun x => by simp
  simp only [impulsiveSolution, ← (h.iterate_right _).eq, neg_neg]

/-- **Convergence of a solution moving down.** Let $g : \mathbb{R} \to \mathbb{R}$ be Lipschitz on
$U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or $g(0) = 0$ and $U$ is $[0, \infty)$ or
$(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$ ($\varphi_0(x) = x$,
$\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every $x \in U$ and every
real $t$); let $\omega > 0$ and $\alpha > -1$, and let $X_0 \in U$; let
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, with $k$-th iterate $F^k$, and let
$X(t) = \varphi_{t - k\omega}(F^k(X_0))$ for $k\omega \le t < (k + 1)\omega$, $k \in \mathbb{N}$,
and $X_{Y}$ the same function started at $Y$ in place of $X_0$. Suppose
$(1 + \alpha)\,\varphi_\omega(X_0) < X_0$, and let $K^-$ be the set of $y \in U$ with $y < X_0$ and
$(1 + \alpha)\,\varphi_\omega(y) = y$.

* If $K^-$ is nonempty, it has a greatest element $Y$, the function $X_Y$ satisfies
  $X_Y(t + \omega) = X_Y(t)$ for every $t \ge 0$, and $X(t) - X_Y(t) \to 0$ as $t \to \infty$.
* If $K^-$ is empty, then $X(t) \to -\infty$ as $t \to \infty$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 3, Lemma 3 (ii),
pp. 8–9)][girel2018impulsive], where $(1 + \alpha)\,\varphi_\omega(y) - y$ is $1 + \alpha > 0$ times
$\gamma_{\omega,\alpha}(y)$ ((9), p. 8). -/
theorem tendsto_of_mul_flow_lt (hU : IsAdmissibleDomain g U) (hg : LipschitzOnWith K g U)
    (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α) (hX₀ : X₀ ∈ U)
    (hlt : (1 + α) * φ ω X₀ < X₀) :
    ((∃ y ∈ U, y < X₀ ∧ (1 + α) * φ ω y = y) →
      ∃ Y, IsGreatest {y | y ∈ U ∧ y < X₀ ∧ (1 + α) * φ ω y = y} Y ∧
        (∀ t, 0 ≤ t →
          impulsiveSolution φ ω α Y (t + ω) = impulsiveSolution φ ω α Y t) ∧
        Tendsto (fun t => impulsiveSolution φ ω α X₀ t - impulsiveSolution φ ω α Y t) atTop
          (𝓝 0)) ∧
    ((¬ ∃ y ∈ U, y < X₀ ∧ (1 + α) * φ ω y = y) →
      Tendsto (impulsiveSolution φ ω α X₀) atTop atBot) := by
  -- `tendsto_of_lt_mul_flow` after the substitution `x ↦ -x`
  obtain ⟨hU', hg', hφ'⟩ := hφ.reflect hU hg
  have h := tendsto_of_lt_mul_flow (X₀ := -X₀) hU' hg' hφ' hω hα (by simpa using hX₀)
    (by simpa using hlt)
  refine ⟨fun ⟨y, hyU, hy, hfix⟩ => ?_, fun hn => ?_⟩
  · obtain ⟨Y, hY, hper, hlim⟩ := h.1 ⟨-y, by simpa using hyU, neg_lt_neg hy, by simpa using hfix⟩
    obtain ⟨Y, rfl⟩ := neg_surjective Y
    simp only [impulsiveSolution_reflect, neg_inj] at hper hlim
    refine ⟨Y, ⟨⟨by simpa using hY.1.1, neg_lt_neg_iff.1 hY.1.2.1, by simpa using hY.1.2.2⟩,
      fun z hz => neg_le_neg_iff.1
        (hY.2 ⟨by simpa using hz.1, neg_lt_neg hz.2.1, by simpa using hz.2.2⟩)⟩, hper, ?_⟩
    simpa [neg_add_eq_sub] using hlim.neg
  · have := h.2 fun ⟨y, hyU, hy, hf⟩ => hn ⟨-y, hyU, by linarith, by linarith⟩
    simpa [Function.comp_def, impulsiveSolution_reflect] using tendsto_neg_atTop_atBot.comp this

/-- **Every bounded solution converges to a periodic solution.** Let $g : \mathbb{R} \to \mathbb{R}$
be Lipschitz on $U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or $g(0) = 0$ and $U$ is
$[0, \infty)$ or $(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$ ($\varphi_0(x) = x$,
$\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every $x \in U$ and every
real $t$); let $\omega > 0$ and $\alpha > -1$, and let $X_0 \in U$; let
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, with $k$-th iterate $F^k$, and let
$X(t) = \varphi_{t - k\omega}(F^k(X_0))$ for $k\omega \le t < (k + 1)\omega$, $k \in \mathbb{N}$,
and $X_{Y}$ the same function started at $Y$ in place of $X_0$. If $B$ is a real with $|X(t)| \le B$
for every $t \ge 0$, then there is $Y \in U$ with $X_Y(t + \omega) = X_Y(t)$ for every $t \ge 0$ and
$X(t) - X_Y(t) \to 0$ as $t \to \infty$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 2, Proposition 2,
p. 6)][girel2018impulsive], where convergence of one solution to another is Definition 2 (p. 6). -/
theorem exists_tendsto_periodic_of_bounded (hU : IsAdmissibleDomain g U)
    (hg : LipschitzOnWith K g U) (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α)
    (hX₀ : X₀ ∈ U) {B : ℝ} (hB : ∀ t, 0 ≤ t → |impulsiveSolution φ ω α X₀ t| ≤ B) :
    ∃ Y₀ ∈ U, (∀ t, 0 ≤ t →
        impulsiveSolution φ ω α Y₀ (t + ω) = impulsiveSolution φ ω α Y₀ t) ∧
      Tendsto (fun t => impulsiveSolution φ ω α X₀ t - impulsiveSolution φ ω α Y₀ t) atTop
        (𝓝 0) := by
  obtain ⟨L, hL⟩ := exists_tendsto_iterate (m := -B) (M := B) (strictMonoOn_stroboscopic hφ hg hα)
    (mapsTo_stroboscopic hU hφ hα) hX₀ <| .of_forall fun k => by
      rw [← impulsiveSolution_nat_mul hU hφ hω hα hX₀, mem_Icc, ← abs_le]
      exact hB _ (by positivity)
  obtain ⟨⟨hLU, -⟩, hlim⟩ := periodic_of_tendsto_iterate hU hg hφ hω hα hX₀ hL
  exact ⟨L, hLU, hlim⟩

end Convergence

/-! ### Attraction and repulsion -/

section Stability

variable {ω α : ℝ}

/-- **Attraction at the impulse times.** For $\varphi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$,
written $\varphi_t(x)$, reals $\omega$, $\alpha$, $X_*$ and $I \subseteq \mathbb{R}$: for every
$X_0 \in I$, the sequence $|X(k\omega; X_0) - X_*|$, $k \in \mathbb{N}$, is nonincreasing and tends
to $0$, where $X(\cdot\,; X_0)$ is the function
$t \mapsto \varphi_{t - k(t)\,\omega}(F^{k(t)}(X_0))$ with $F(x) = (1 + \alpha)\,\varphi_\omega(x)$,
$F^k$ its $k$-th iterate, and $k(t) = \lfloor t / \omega \rfloor$ when $\omega \ne 0$ and
$t / \omega \ge 0$, and $k(t) = 0$ otherwise.

Source: introduced here, for the attractive periodic solutions of [S. Girel and F. Crauste,
*Existence and stability of periodic solutions of an impulsive differential equation and application
to CD8 T-cell differentiation* (Section 3, Definition 3 (iv), p. 9)][girel2018impulsive], which are
defined there for an interval $I \subseteq U$ and a point $X_* \in U$ with
$\Gamma_\omega(X_*) = \alpha$, under (H3) and (H4). -/
def IsAttractiveOn (φ : ℝ → ℝ → ℝ) (ω α Xstar : ℝ) (I : Set ℝ) : Prop :=
  ∀ X₀ ∈ I, Antitone (fun k : ℕ => |impulsiveSolution φ ω α X₀ (k * ω) - Xstar|) ∧
    Tendsto (fun k : ℕ => |impulsiveSolution φ ω α X₀ (k * ω) - Xstar|) atTop (𝓝 0)

-- Unfolds `IsAttractiveOn`.
theorem isAttractiveOn_iff {Xstar : ℝ} {I : Set ℝ} :
    IsAttractiveOn φ ω α Xstar I ↔
      ∀ X₀ ∈ I, Antitone (fun k : ℕ => |impulsiveSolution φ ω α X₀ (k * ω) - Xstar|) ∧
        Tendsto (fun k : ℕ => |impulsiveSolution φ ω α X₀ (k * ω) - Xstar|) atTop (𝓝 0) := by
  unfold IsAttractiveOn
  exact Iff.rfl

/-- **Repulsion at the impulse times.** For $\varphi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$,
written $\varphi_t(x)$, reals $\omega$, $\alpha$, $X_*$ and $I \subseteq \mathbb{R}$: for every
$X_0 \in I$, the sequence $|X(k\omega; X_0) - X_*|$, $k \in \mathbb{N}$, is nondecreasing, where
$X(\cdot\,; X_0)$ is the function $t \mapsto \varphi_{t - k(t)\,\omega}(F^{k(t)}(X_0))$ with
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, $F^k$ its $k$-th iterate, and
$k(t) = \lfloor t / \omega \rfloor$ when $\omega \ne 0$ and $t / \omega \ge 0$, and $k(t) = 0$
otherwise.

Source: introduced here, for the repulsive periodic solutions of [S. Girel and F. Crauste,
*Existence and stability of periodic solutions of an impulsive differential equation and application
to CD8 T-cell differentiation* (Section 3, Definition 3 (v), p. 9)][girel2018impulsive], which are
defined there for an interval $I \subseteq U$ and a point $X_* \in U$ with
$\Gamma_\omega(X_*) = \alpha$, under (H3) and (H4). -/
def IsRepulsiveOn (φ : ℝ → ℝ → ℝ) (ω α Xstar : ℝ) (I : Set ℝ) : Prop :=
  ∀ X₀ ∈ I, Monotone (fun k : ℕ => |impulsiveSolution φ ω α X₀ (k * ω) - Xstar|)

-- Unfolds `IsRepulsiveOn`.
theorem isRepulsiveOn_iff {Xstar : ℝ} {I : Set ℝ} :
    IsRepulsiveOn φ ω α Xstar I ↔
      ∀ X₀ ∈ I, Monotone (fun k : ℕ => |impulsiveSolution φ ω α X₀ (k * ω) - Xstar|) := by
  unfold IsRepulsiveOn
  exact Iff.rfl

private theorem mul_flow_eq_of_sign (hg : LipschitzOnWith K g U) (hφ : IsFlowOn g U φ)
    (hω : 0 < ω) {a b Xs : ℝ} (hI : Ioo a b ⊆ U) (hXs : Xs ∈ Ioo a b)
    (h : ∀ x ∈ Ioo a Xs, ∀ y ∈ Ioo Xs b,
      ((1 + α) * φ ω x - x) * ((1 + α) * φ ω y - y) ≤ 0) : (1 + α) * φ ω Xs = Xs := by
  have hc : ContinuousAt (fun x => (1 + α) * φ ω x - x) Xs :=
    ((continuousOn_stroboscopic hφ hg hω.le).sub continuousOn_id).continuousAt
      (mem_of_superset (Ioo_mem_nhds hXs.1 hXs.2) hI)
  -- let `x ↑ Xs` and `y ↓ Xs`
  have h0 : ((1 + α) * φ ω Xs - Xs) * ((1 + α) * φ ω Xs - Xs) ≤ 0 :=
    le_of_tendsto (((hc.mono_left nhdsWithin_le_nhds).comp tendsto_fst).mul
      ((hc.mono_left nhdsWithin_le_nhds).comp tendsto_snd))
      (mem_of_superset (prod_mem_prod (Ioo_mem_nhdsLT hXs.1) (Ioo_mem_nhdsGT hXs.2))
        fun p hp => h p.1 hp.1 p.2 hp.2)
  exact sub_eq_zero.1 (mul_self_eq_zero.1 (h0.antisymm (mul_self_nonneg _)))

/-- **Attraction from the sign of $(1 + \alpha)\varphi_\omega - \mathrm{id}$.** Let
$g : \mathbb{R} \to \mathbb{R}$ be Lipschitz on $U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or
$g(0) = 0$ and $U$ is $[0, \infty)$ or $(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$
($\varphi_0(x) = x$, $\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every
$x \in U$ and every real $t$); let $\omega > 0$ and $\alpha > -1$; let $a < X_* < b$ with
$(a, b) \subseteq U$. If $x < (1 + \alpha)\,\varphi_\omega(x)$ for every $x \in (a, X_*)$ and
$(1 + \alpha)\,\varphi_\omega(x) < x$ for every $x \in (X_*, b)$, then for every $X_0 \in (a, b)$
the sequence $|X(k\omega; X_0) - X_*|$, $k \in \mathbb{N}$, is nonincreasing and tends to $0$, where
$X(\cdot\,; X_0)$ is the function $t \mapsto \varphi_{t - k(t)\,\omega}(F^{k(t)}(X_0))$ with
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, $F^k$ its $k$-th iterate, and
$k(t) = \lfloor t / \omega \rfloor$ when $\omega \ne 0$ and $t / \omega \ge 0$, and $k(t) = 0$
otherwise.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 3, Lemma 3 and
Remark 3, pp. 8–9)][girel2018impulsive], which reads the stability of a periodic solution off the
sign of $\gamma_{\omega,\alpha}$ to the left and to the right of its initial value. -/
theorem isAttractiveOn_of_sign (hU : IsAdmissibleDomain g U) (hg : LipschitzOnWith K g U)
    (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α) {a b Xs : ℝ} (hI : Ioo a b ⊆ U)
    (hXs : Xs ∈ Ioo a b) (hleft : ∀ x ∈ Ioo a Xs, x < (1 + α) * φ ω x)
    (hright : ∀ x ∈ Ioo Xs b, (1 + α) * φ ω x < x) :
    IsAttractiveOn φ ω α Xs (Ioo a b) := by
  have hfix : (1 + α) * φ ω Xs = Xs := mul_flow_eq_of_sign hg hφ hω hI hXs fun x hx y hy =>
    mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 (hleft x hx)).le (sub_neg.2 (hright y hy)).le
  have hFm := strictMonoOn_stroboscopic (ω := ω) hφ hg hα
  -- `F` moves every point of `(a, b)` towards `Xs` and not beyond it
  have hstep : ∀ x ∈ Ioo a b, (1 + α) * φ ω x ∈ uIcc x Xs := by
    intro x hx
    rcases lt_trichotomy x Xs with h | rfl | h
    · exact Icc_subset_uIcc ⟨(hleft x ⟨hx.1, h⟩).le, (hFm (hI hx) (hI hXs) h).le.trans_eq hfix⟩
    · simp [hfix]
    · exact Icc_subset_uIcc' ⟨hfix.ge.trans (hFm (hI hXs) (hI hx) h).le, (hright x ⟨h, hx.2⟩).le⟩
  intro X₀ hX₀
  have hsub : uIcc X₀ Xs ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset hX₀ hXs
  have hmem : ∀ k : ℕ, (fun x => (1 + α) * φ ω x)^[k] X₀ ∈ uIcc X₀ Xs := by
    intro k
    induction k with
    | zero => exact left_mem_uIcc
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact uIcc_subset_uIcc_right ih (hstep _ (hsub ih))
  simp only [impulsiveSolution_nat_mul hU hφ hω hα (hI hX₀)]
  obtain ⟨L, hL⟩ :=
    exists_tendsto_iterate hFm (mapsTo_stroboscopic hU hφ hα) (hI hX₀) (.of_forall hmem)
  have hLfix := (periodic_of_tendsto_iterate hU hg hφ hω hα (hI hX₀) hL).1.2
  have hLI := hsub (isClosed_Icc.mem_of_tendsto hL (Eventually.of_forall hmem))
  obtain rfl : L = Xs := (not_lt.1 fun h => (hright L ⟨h, hLI.2⟩).ne hLfix).antisymm
    (not_lt.1 fun h => (hleft L ⟨hLI.1, h⟩).ne' hLfix)
  refine ⟨antitone_nat_of_succ_le fun k => ?_, by simpa using (hL.sub_const L).abs⟩
  rw [Function.iterate_succ_apply']
  simpa only [abs_sub_comm L] using abs_sub_right_of_mem_uIcc (hstep _ (hsub (hmem k)))

/-- **Repulsion from the sign of $(1 + \alpha)\varphi_\omega - \mathrm{id}$.** Let
$g : \mathbb{R} \to \mathbb{R}$ be Lipschitz on $U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or
$g(0) = 0$ and $U$ is $[0, \infty)$ or $(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$
($\varphi_0(x) = x$, $\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every
$x \in U$ and every real $t$); let $\omega > 0$ and $\alpha > -1$; let $a < X_* < b$ with
$(a, b) \subseteq U$. If $(1 + \alpha)\,\varphi_\omega(x) < x$ for every $x \in (a, X_*)$ and
$x < (1 + \alpha)\,\varphi_\omega(x)$ for every $x \in (X_*, b)$, then for every $X_0 \in (a, b)$
the sequence $|X(k\omega; X_0) - X_*|$, $k \in \mathbb{N}$, is nondecreasing, where
$X(\cdot\,; X_0)$ is the function $t \mapsto \varphi_{t - k(t)\,\omega}(F^{k(t)}(X_0))$ with
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, $F^k$ its $k$-th iterate, and
$k(t) = \lfloor t / \omega \rfloor$ when $\omega \ne 0$ and $t / \omega \ge 0$, and $k(t) = 0$
otherwise.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 3, Lemma 3 and
Remark 3, pp. 8–9)][girel2018impulsive], which reads the stability of a periodic solution off the
sign of $\gamma_{\omega,\alpha}$ to the left and to the right of its initial value. -/
theorem isRepulsiveOn_of_sign (hU : IsAdmissibleDomain g U) (hg : LipschitzOnWith K g U)
    (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α) {a b Xs : ℝ} (hI : Ioo a b ⊆ U)
    (hXs : Xs ∈ Ioo a b) (hleft : ∀ x ∈ Ioo a Xs, (1 + α) * φ ω x < x)
    (hright : ∀ x ∈ Ioo Xs b, x < (1 + α) * φ ω x) :
    IsRepulsiveOn φ ω α Xs (Ioo a b) := by
  have hfix : (1 + α) * φ ω Xs = Xs := mul_flow_eq_of_sign hg hφ hω hI hXs fun x hx y hy =>
    mul_nonpos_of_nonpos_of_nonneg (sub_neg.2 (hleft x hx)).le (sub_pos.2 (hright y hy)).le
  have hFm := strictMonoOn_stroboscopic (ω := ω) hφ hg hα
  have hFU := mapsTo_stroboscopic (ω := ω) hU hφ hα
  have habs {u : ℕ → ℝ} (hu : Monotone u) (h0 : 0 ≤ u 0) : Monotone fun k => |u k| :=
    fun i j hij => abs_le_abs_of_nonneg (h0.trans (hu (Nat.zero_le i))) (hu hij)
  intro X₀ hX₀
  simp only [impulsiveSolution_nat_mul hU hφ hω hα (hI hX₀)]
  rcases lt_trichotomy X₀ Xs with h | rfl | h
  · have hx := (strictAnti_iterate_of_gt hFm hFU (hI hX₀) (hleft X₀ ⟨hX₀.1, h⟩)).antitone
    simpa only [abs_sub_comm Xs] using
      habs (fun i j hij => sub_le_sub_left (hx hij) Xs) (sub_nonneg.2 h.le)
  · simpa only [Function.iterate_fixed (f := fun x => (1 + α) * φ ω x) hfix] using monotone_const
  · have hx := (strictMono_iterate_of_lt hFm hFU (hI hX₀) (hright X₀ ⟨h, hX₀.2⟩)).monotone
    exact habs (fun i j hij => sub_le_sub_right (hx hij) Xs) (sub_nonneg.2 h.le)

/-- **Attraction from the sign of $\Gamma_\omega - \alpha$.** Let $g : \mathbb{R} \to \mathbb{R}$ be
Lipschitz on $U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or $g(0) = 0$ and $U$ is
$[0, \infty)$ or $(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$ ($\varphi_0(x) = x$,
$\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every $x \in U$ and every
real $t$); let $\omega > 0$ and $\alpha > -1$; let $a < X_* < b$ with $(a, b) \subseteq U$ and
$\varphi_\omega(x) > 0$ for every $x \in (a, b)$. If $x / \varphi_\omega(x) - 1 < \alpha$ for every
$x \in (a, X_*)$ and $\alpha < x / \varphi_\omega(x) - 1$ for every $x \in (X_*, b)$, then for every
$X_0 \in (a, b)$ the sequence $|X(k\omega; X_0) - X_*|$, $k \in \mathbb{N}$, is nonincreasing and
tends to $0$, where $X(\cdot\,; X_0)$ is the function
$t \mapsto \varphi_{t - k(t)\,\omega}(F^{k(t)}(X_0))$ with $F(x) = (1 + \alpha)\,\varphi_\omega(x)$,
$F^k$ its $k$-th iterate, and $k(t) = \lfloor t / \omega \rfloor$ when $\omega \ne 0$ and
$t / \omega \ge 0$, and $k(t) = 0$ otherwise. The sign condition on $\varphi_\omega$ is needed
because its sign decides which sign change of $\Gamma_\omega - \alpha$ attracts.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 3, Remark 3,
pp. 9–10)][girel2018impulsive], which states that where $\varphi_\omega > 0$ the sign of
$\gamma_{\omega,\alpha}$ is that of $\alpha - \Gamma_\omega$, with
$\Gamma_\omega(x) = x / \varphi_\omega(x) - 1$ ((8), p. 8). -/
theorem isAttractiveOn_of_div (hU : IsAdmissibleDomain g U) (hg : LipschitzOnWith K g U)
    (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α) {a b Xs : ℝ} (hI : Ioo a b ⊆ U)
    (hXs : Xs ∈ Ioo a b) (hpos : ∀ x ∈ Ioo a b, 0 < φ ω x)
    (hleft : ∀ x ∈ Ioo a Xs, x / φ ω x - 1 < α) (hright : ∀ x ∈ Ioo Xs b, α < x / φ ω x - 1) :
    IsAttractiveOn φ ω α Xs (Ioo a b) :=
  isAttractiveOn_of_sign hU hg hφ hω hα hI hXs
    (fun x hx => (div_lt_iff₀ (hpos x ⟨hx.1, hx.2.trans hXs.2⟩)).1
      (sub_lt_iff_lt_add'.1 (hleft x hx)))
    (fun x hx => (lt_div_iff₀ (hpos x ⟨hXs.1.trans hx.1, hx.2⟩)).1
      (lt_sub_iff_add_lt'.1 (hright x hx)))

/-- **Repulsion from the sign of $\Gamma_\omega - \alpha$.** Let $g : \mathbb{R} \to \mathbb{R}$ be
Lipschitz on $U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or $g(0) = 0$ and $U$ is
$[0, \infty)$ or $(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$ ($\varphi_0(x) = x$,
$\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every $x \in U$ and every
real $t$); let $\omega > 0$ and $\alpha > -1$; let $a < X_* < b$ with $(a, b) \subseteq U$ and
$\varphi_\omega(x) > 0$ for every $x \in (a, b)$. If $\alpha < x / \varphi_\omega(x) - 1$ for every
$x \in (a, X_*)$ and $x / \varphi_\omega(x) - 1 < \alpha$ for every $x \in (X_*, b)$, then for every
$X_0 \in (a, b)$ the sequence $|X(k\omega; X_0) - X_*|$, $k \in \mathbb{N}$, is nondecreasing, where
$X(\cdot\,; X_0)$ is the function $t \mapsto \varphi_{t - k(t)\,\omega}(F^{k(t)}(X_0))$ with
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, $F^k$ its $k$-th iterate, and
$k(t) = \lfloor t / \omega \rfloor$ when $\omega \ne 0$ and $t / \omega \ge 0$, and $k(t) = 0$
otherwise. The sign condition on $\varphi_\omega$ is needed because its sign decides which sign
change of $\Gamma_\omega - \alpha$ attracts.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 3, Remark 3,
pp. 9–10)][girel2018impulsive], which states that where $\varphi_\omega > 0$ the sign of
$\gamma_{\omega,\alpha}$ is that of $\alpha - \Gamma_\omega$, with
$\Gamma_\omega(x) = x / \varphi_\omega(x) - 1$ ((8), p. 8). -/
theorem isRepulsiveOn_of_div (hU : IsAdmissibleDomain g U) (hg : LipschitzOnWith K g U)
    (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α) {a b Xs : ℝ} (hI : Ioo a b ⊆ U)
    (hXs : Xs ∈ Ioo a b) (hpos : ∀ x ∈ Ioo a b, 0 < φ ω x)
    (hleft : ∀ x ∈ Ioo a Xs, α < x / φ ω x - 1) (hright : ∀ x ∈ Ioo Xs b, x / φ ω x - 1 < α) :
    IsRepulsiveOn φ ω α Xs (Ioo a b) :=
  isRepulsiveOn_of_sign hU hg hφ hω hα hI hXs
    (fun x hx => (lt_div_iff₀ (hpos x ⟨hx.1, hx.2.trans hXs.2⟩)).1
      (lt_sub_iff_add_lt'.1 (hleft x hx)))
    (fun x hx => (div_lt_iff₀ (hpos x ⟨hXs.1.trans hx.1, hx.2⟩)).1
      (sub_lt_iff_lt_add'.1 (hright x hx)))

/-- **Attraction from the sign of $\Gamma_\omega - \alpha$ where $\varphi_\omega < 0$.** Let
$g : \mathbb{R} \to \mathbb{R}$ be Lipschitz on $U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or
$g(0) = 0$ and $U$ is $[0, \infty)$ or $(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$
($\varphi_0(x) = x$, $\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every
$x \in U$ and every real $t$); let $\omega > 0$ and $\alpha > -1$; let $a < X_* < b$ with
$(a, b) \subseteq U$ and $\varphi_\omega(x) < 0$ for every $x \in (a, b)$. If
$\alpha < x / \varphi_\omega(x) - 1$ for every $x \in (a, X_*)$ and
$x / \varphi_\omega(x) - 1 < \alpha$ for every $x \in (X_*, b)$, then for every $X_0 \in (a, b)$ the
sequence $|X(k\omega; X_0) - X_*|$, $k \in \mathbb{N}$, is nonincreasing and tends to $0$, where
$X(\cdot\,; X_0)$ is the function $t \mapsto \varphi_{t - k(t)\,\omega}(F^{k(t)}(X_0))$ with
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, $F^k$ its $k$-th iterate, and
$k(t) = \lfloor t / \omega \rfloor$ when $\omega \ne 0$ and $t / \omega \ge 0$, and $k(t) = 0$
otherwise. The sign condition on $\varphi_\omega$ is needed because its sign decides which sign
change of $\Gamma_\omega - \alpha$ attracts.

Source: the ATLAS roadmap page *Periodic solutions of a scalar impulsive differential equation*,
which states attraction or repulsion according to the sign changes of $\Gamma_\omega - \alpha$ with
no sign condition on $\varphi_\omega$, where $\Gamma_\omega(x) = x / \varphi_\omega(x) - 1$; [S.
Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive differential
equation and application to CD8 T-cell differentiation* (Section 3, Remark 3,
pp. 9–10)][girel2018impulsive] states the sign relation where $\varphi_\omega > 0$. -/
theorem isAttractiveOn_of_div_of_neg (hU : IsAdmissibleDomain g U) (hg : LipschitzOnWith K g U)
    (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α) {a b Xs : ℝ} (hI : Ioo a b ⊆ U)
    (hXs : Xs ∈ Ioo a b) (hneg : ∀ x ∈ Ioo a b, φ ω x < 0)
    (hleft : ∀ x ∈ Ioo a Xs, α < x / φ ω x - 1) (hright : ∀ x ∈ Ioo Xs b, x / φ ω x - 1 < α) :
    IsAttractiveOn φ ω α Xs (Ioo a b) :=
  isAttractiveOn_of_sign hU hg hφ hω hα hI hXs
    (fun x hx => (lt_div_iff_of_neg (hneg x ⟨hx.1, hx.2.trans hXs.2⟩)).1
      (lt_sub_iff_add_lt'.1 (hleft x hx)))
    (fun x hx => (div_lt_iff_of_neg (hneg x ⟨hXs.1.trans hx.1, hx.2⟩)).1
      (sub_lt_iff_lt_add'.1 (hright x hx)))

/-- **Repulsion from the sign of $\Gamma_\omega - \alpha$ where $\varphi_\omega < 0$.** Let
$g : \mathbb{R} \to \mathbb{R}$ be Lipschitz on $U \subseteq \mathbb{R}$, where $U = \mathbb{R}$, or
$g(0) = 0$ and $U$ is $[0, \infty)$ or $(-\infty, 0]$; let $\varphi$ be a flow of $x' = g(x)$ on $U$
($\varphi_0(x) = x$, $\varphi_t(x) \in U$ and $\frac{d}{dt}\varphi_t(x) = g(\varphi_t(x))$ for every
$x \in U$ and every real $t$); let $\omega > 0$ and $\alpha > -1$; let $a < X_* < b$ with
$(a, b) \subseteq U$ and $\varphi_\omega(x) < 0$ for every $x \in (a, b)$. If
$x / \varphi_\omega(x) - 1 < \alpha$ for every $x \in (a, X_*)$ and
$\alpha < x / \varphi_\omega(x) - 1$ for every $x \in (X_*, b)$, then for every $X_0 \in (a, b)$ the
sequence $|X(k\omega; X_0) - X_*|$, $k \in \mathbb{N}$, is nondecreasing, where $X(\cdot\,; X_0)$ is
the function $t \mapsto \varphi_{t - k(t)\,\omega}(F^{k(t)}(X_0))$ with
$F(x) = (1 + \alpha)\,\varphi_\omega(x)$, $F^k$ its $k$-th iterate, and
$k(t) = \lfloor t / \omega \rfloor$ when $\omega \ne 0$ and $t / \omega \ge 0$, and $k(t) = 0$
otherwise. The sign condition on $\varphi_\omega$ is needed because its sign decides which sign
change of $\Gamma_\omega - \alpha$ attracts.

Source: the ATLAS roadmap page *Periodic solutions of a scalar impulsive differential equation*,
which states attraction or repulsion according to the sign changes of $\Gamma_\omega - \alpha$ with
no sign condition on $\varphi_\omega$, where $\Gamma_\omega(x) = x / \varphi_\omega(x) - 1$; [S.
Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive differential
equation and application to CD8 T-cell differentiation* (Section 3, Remark 3,
pp. 9–10)][girel2018impulsive] states the sign relation where $\varphi_\omega > 0$. -/
theorem isRepulsiveOn_of_div_of_neg (hU : IsAdmissibleDomain g U) (hg : LipschitzOnWith K g U)
    (hφ : IsFlowOn g U φ) (hω : 0 < ω) (hα : -1 < α) {a b Xs : ℝ} (hI : Ioo a b ⊆ U)
    (hXs : Xs ∈ Ioo a b) (hneg : ∀ x ∈ Ioo a b, φ ω x < 0)
    (hleft : ∀ x ∈ Ioo a Xs, x / φ ω x - 1 < α) (hright : ∀ x ∈ Ioo Xs b, α < x / φ ω x - 1) :
    IsRepulsiveOn φ ω α Xs (Ioo a b) :=
  isRepulsiveOn_of_sign hU hg hφ hω hα hI hXs
    (fun x hx => (div_lt_iff_of_neg (hneg x ⟨hx.1, hx.2.trans hXs.2⟩)).1
      (sub_lt_iff_lt_add'.1 (hleft x hx)))
    (fun x hx => (lt_div_iff_of_neg (hneg x ⟨hXs.1.trans hx.1, hx.2⟩)).1
      (lt_sub_iff_add_lt'.1 (hright x hx)))

end Stability

/-! ### Convexity of the flow -/

section Convexity

variable {h : ℝ → ℝ}

/-- **Forward flow of a scalar autonomous equation on a set.** For $h : \mathbb{R} \to \mathbb{R}$,
$S \subseteq \mathbb{R}$ and $\varphi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, written
$\varphi_t(x) = \varphi(t, x)$: for every $x \in S$, $\varphi_0(x) = x$, $\varphi_t(x) \in S$ for
every $t \ge 0$, and $t \mapsto \varphi_t(x)$ has derivative $h(\varphi_t(x))$ within $[0, \infty)$
at every $t \ge 0$.

Source: introduced here, for the flow $\varphi_\omega$ of the equation (21) of [S. Girel and F.
Crauste, *Existence and stability of periodic solutions of an impulsive differential equation and
application to CD8 T-cell differentiation* (Section 4.2, p. 14)][girel2018impulsive], which is
defined there, for $h$ continuously differentiable on $[a, b]$, positive on $(a, b)$ with
$h(b) = 0$, as the map sending $X_0 \in [a, b]$ to the value at time $\omega > 0$ of the solution of
$x' = h(x)$ starting at $X_0$. -/
structure IsSemiflowOn (h : ℝ → ℝ) (S : Set ℝ) (φ : ℝ → ℝ → ℝ) : Prop where
  /-- At time $0$ the flow is the identity on $S$. -/
  map_zero : ∀ x ∈ S, φ 0 x = x
  /-- The flow stays in $S$ for nonnegative times. -/
  mem : ∀ x ∈ S, ∀ t, 0 ≤ t → φ t x ∈ S
  /-- The flow lines solve $x' = h(x)$ for nonnegative times. -/
  isIntegralCurveOn : ∀ x ∈ S, IsIntegralCurveOn (fun s => φ s x) (fun _ => h) (Ici 0)

/-- **Derivative of the flow in the initial value.** Let $h : \mathbb{R} \to \mathbb{R}$ be
Lipschitz and let $\varphi$ be a flow of $x' = h(x)$ on $\mathbb{R}$: $\varphi_0(x) = x$ and
$\frac{d}{dt}\varphi_t(x) = h(\varphi_t(x))$ for all real $x$ and $t$. If $h(x) \ne 0$, then for
every real $t$ the map $y \mapsto \varphi_t(y)$ has derivative $h(\varphi_t(x)) / h(x)$ at $x$.

Source: the ATLAS roadmap page *Periodic solutions of a scalar impulsive differential equation*,
which states it for the time-$\omega$ map of $x' = h(x)$ on $[a, b]$. -/
theorem IsFlowOn.hasDerivAt_apply_of_ne_zero (hφ : IsFlowOn h univ φ) (hh : LipschitzWith K h)
    {x : ℝ} (hx : h x ≠ 0) (t : ℝ) : HasDerivAt (φ t) (h (φ t x) / h x) x := by
  have hlip : LipschitzOnWith K h univ := hh.lipschitzOnWith
  have hγ : ∀ s, HasDerivAt (fun s => φ s x) (h (φ s x)) s := hφ.hasDerivAt x trivial
  have hγs : HasStrictDerivAt (fun s => φ s x) (h (φ 0 x)) 0 :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt (Eventually.of_forall hγ)
      (hh.continuous.comp (hφ.continuous_apply (x := x) trivial)).continuousAt
  have hγ0 : φ 0 x = x := hφ.map_zero x trivial
  rw [hγ0] at hγs
  have hσ := hγs.to_localInverse hx
  have hright := hγs.eventually_right_inverse hx
  have hleft := hγs.eventually_left_inverse hx
  set σ := hγs.localInverse (fun s => φ s x) (h x) 0 hx
  simp only [hγ0] at hσ hright
  have hσx : σ x = 0 := by
    have := hleft.self_of_nhds
    simp only [hγ0] at this
    exact this
  have heq : φ t =ᶠ[𝓝 x] fun y => φ (σ y) (φ t x) := by
    filter_upwards [hright] with y hy
    calc φ t y = φ t (φ (σ y) x) := by rw [hy]
      _ = φ (t + σ y) x := (hφ.add_apply hlip trivial t (σ y)).symm
      _ = φ (σ y + t) x := by rw [add_comm]
      _ = φ (σ y) (φ t x) := hφ.add_apply hlip trivial (σ y) t
  have hd : HasDerivAt (fun y => φ (σ y) (φ t x)) (h (φ (σ x) (φ t x)) * (h x)⁻¹) x :=
    (hφ.hasDerivAt (φ t x) trivial (σ x)).comp x hσ.hasDerivAt
  rw [hσx, hφ.map_zero _ trivial] at hd
  rw [div_eq_mul_inv]
  exact hd.congr_of_eventuallyEq heq

private theorem exists_extension {a b : ℝ} (hab : a < b) (hd : ContDiffOn ℝ 1 h (Icc a b))
    (hpos : ∀ x ∈ Ioo a b, 0 < h x) (hb : h b = 0) :
    ∃ (h' : ℝ → ℝ) (K : ℝ≥0) (ψ : ℝ → ℝ → ℝ), LipschitzWith K h' ∧ IsFlowOn h' univ ψ ∧
      EqOn h' h (Icc a b) ∧ (∀ x ∈ Icc a b, ∀ t, 0 ≤ t → ψ t x ∈ Icc a b) ∧
      LipschitzOnWith K h (Icc a b) := by
  obtain ⟨K, hK⟩ := hd.exists_lipschitzOnWith one_ne_zero (convex_Icc a b) isCompact_Icc
  have hext : LipschitzWith K (IccExtend hab.le ((Icc a b).domRestrict h)) := by
    simpa only [mul_one] using! hK.to_restrict.comp (LipschitzWith.projIcc hab.le)
  have heq : EqOn (IccExtend hab.le ((Icc a b).domRestrict h)) h (Icc a b) := fun y hy =>
    IccExtend_of_mem hab.le _ hy
  obtain ⟨ψ, hψ⟩ := isFlowOn_univ_of_lipschitzWith hext
  have hnn : ∀ y ∈ Icc a b, 0 ≤ h y := by
    have hd' := hd.continuousOn
    rw [← closure_Ioo hab.ne] at hd' ⊢
    exact le_on_closure (fun x hx => (hpos x hx).le) continuousOn_const hd'
  have hψb : ∀ t, ψ t b = b := hψ.apply_eq_self_of_eq_zero hext.lipschitzOnWith trivial
    ((heq (right_mem_Icc.2 hab.le)).trans hb)
  refine ⟨_, K, ψ, hext, hψ, heq, fun x hx t ht => ⟨?_, ?_⟩, hK⟩
  · have hmono : Monotone fun s => ψ s x := monotone_of_hasDerivAt_nonneg
      (hψ.hasDerivAt x trivial) fun s => hnn _ (projIcc a b hab.le _).2
    exact hx.1.trans (by simpa only [hψ.map_zero x trivial] using hmono ht)
  · simpa only [hψb] using
      (hψ.strictMonoOn hext.lipschitzOnWith t).monotoneOn trivial trivial hx.2

private theorem semiflow_eq_flow {a b : ℝ} {K : ℝ≥0} {h' : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ}
    (hψ : IsFlowOn h' univ ψ) (heq : EqOn h' h (Icc a b))
    (hψmem : ∀ x ∈ Icc a b, ∀ t, 0 ≤ t → ψ t x ∈ Icc a b) (hK : LipschitzOnWith K h (Icc a b))
    (hφ : IsSemiflowOn h (Icc a b) φ) {x : ℝ} (hx : x ∈ Icc a b) {t : ℝ} (ht : 0 ≤ t) :
    φ t x = ψ t x := by
  have := ODE_solution_unique_of_mem_Icc_right (v := fun _ => h) (s := fun _ => Icc a b)
    (K := K) (a := 0) (b := t) (f := fun s => φ s x) (g := fun s => ψ s x) (fun _ _ => hK)
    ((hφ.isIntegralCurveOn x hx).continuousOn.mono Icc_subset_Ici_self)
    (fun r hr => ((hφ.isIntegralCurveOn x hx) r hr.1).mono (Ici_subset_Ici.2 hr.1))
    (fun r hr => hφ.mem x hx r hr.1) (hψ.continuous_apply trivial).continuousOn
    (fun r hr => by
      have := (hψ.hasDerivAt x trivial r).hasDerivWithinAt (s := Ici r)
      rwa [heq (hψmem x hx r hr.1)] at this)
    (fun r hr => hψmem x hx r hr.1) (by simp [hφ.map_zero x hx, hψ.map_zero x trivial])
    ⟨ht, le_rfl⟩
  exact this

/-- **Existence of the forward flow on $[a, b]$.** Let $a$, $b$ be reals and let
$h : \mathbb{R} \to \mathbb{R}$ be continuously differentiable on $[a, b]$, positive on $(a, b)$,
with $h(b) = 0$, and $a < b$. Then $x' = h(x)$ has a forward flow on $[a, b]$: a map $\varphi$,
written $\varphi_t(x)$, such that for every $x \in [a, b]$, $\varphi_0(x) = x$,
$\varphi_t(x) \in [a, b]$ for every $t \ge 0$, and $t \mapsto \varphi_t(x)$ has derivative
$h(\varphi_t(x))$ within $[0, \infty)$ at every $t \ge 0$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 4.2,
p. 14)][girel2018impulsive], which states that $h(b) = 0$ keeps the solutions of $x' = h(x)$
starting in $[a, b]$ in $[a, b]$. -/
theorem exists_isSemiflowOn {a b : ℝ} (hab : a < b) (hd : ContDiffOn ℝ 1 h (Icc a b))
    (hpos : ∀ x ∈ Ioo a b, 0 < h x) (hb : h b = 0) : ∃ φ, IsSemiflowOn h (Icc a b) φ := by
  obtain ⟨h', K, ψ, -, hψ, heq, hψmem, -⟩ := exists_extension hab hd hpos hb
  refine ⟨ψ, fun x _ => hψ.map_zero x trivial, fun x hx t ht => hψmem x hx t ht,
    fun x hx t ht => ?_⟩
  have := (hψ.hasDerivAt x trivial t).hasDerivWithinAt (s := Ici 0)
  rwa [heq (hψmem x hx t ht)] at this

/-- **Derivative of the forward flow in the initial value.** Let $a$, $b$ be reals and let
$h : \mathbb{R} \to \mathbb{R}$ be continuously differentiable on $[a, b]$, positive on $(a, b)$,
with $h(b) = 0$; let $\varphi$ be a forward flow of $x' = h(x)$ on $[a, b]$: for every
$x \in [a, b]$, $\varphi_0(x) = x$, $\varphi_t(x) \in [a, b]$ for $t \ge 0$, and
$t \mapsto \varphi_t(x)$ has derivative $h(\varphi_t(x))$ within $[0, \infty)$ at every $t \ge 0$;
and let $t \ge 0$ and $x \in (a, b)$. Then $y \mapsto \varphi_t(y)$ has derivative
$h(\varphi_t(x)) / h(x)$ at $x$.

Source: the ATLAS roadmap page *Periodic solutions of a scalar impulsive differential equation*,
which states it for $t = \omega$. -/
theorem IsSemiflowOn.hasDerivAt_apply {a b t x : ℝ} (hd : ContDiffOn ℝ 1 h (Icc a b))
    (hpos : ∀ x ∈ Ioo a b, 0 < h x) (hb : h b = 0) (hφ : IsSemiflowOn h (Icc a b) φ)
    (ht : 0 ≤ t) (hx : x ∈ Ioo a b) : HasDerivAt (φ t) (h (φ t x) / h x) x := by
  have hab : a < b := hx.1.trans hx.2
  obtain ⟨h', K, ψ, hh', hψ, heq, hψmem, hK⟩ := exists_extension hab hd hpos hb
  have hxI : x ∈ Icc a b := Ioo_subset_Icc_self hx
  have hφψ : ∀ y ∈ Icc a b, φ t y = ψ t y := fun y hy =>
    semiflow_eq_flow hψ heq hψmem hK hφ hy ht
  have hev : φ t =ᶠ[𝓝 x] ψ t := Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)
    fun y hy => hφψ y (Ioo_subset_Icc_self hy)
  have hh'x : h' x ≠ 0 := by
    rw [heq hxI]
    exact (hpos x hx).ne'
  rw [hφψ x hxI, ← heq (hψmem x hxI t ht), ← heq hxI]
  exact (hψ.hasDerivAt_apply_of_ne_zero hh' hh'x t).congr_of_eventuallyEq hev

private theorem IsSemiflowOn.mapsTo_Ioo {a b t : ℝ} (hd : ContDiffOn ℝ 1 h (Icc a b))
    (hpos : ∀ x ∈ Ioo a b, 0 < h x) (hb : h b = 0) (hφ : IsSemiflowOn h (Icc a b) φ)
    (ht : 0 ≤ t) : MapsTo (φ t) (Ioo a b) (Ioo a b) := by
  intro x hx
  have hab : a < b := hx.1.trans hx.2
  obtain ⟨h', K, ψ, hh', hψ, heq, hψmem, hK⟩ := exists_extension hab hd hpos hb
  -- `ψ t` is increasing and maps `[a, b]` into itself
  have hx' := ((hψ.strictMonoOn hh'.lipschitzOnWith t).mono (subset_univ _)).mapsTo_Ioo hx
  rw [semiflow_eq_flow hψ heq hψmem hK hφ (Ioo_subset_Icc_self hx) ht]
  exact ⟨(hψmem a (left_mem_Icc.2 hab.le) t ht).1.trans_lt hx'.1,
    hx'.2.trans_le (hψmem b (right_mem_Icc.2 hab.le) t ht).2⟩

/-- **Second derivative of the forward flow in the initial value.** Let $a$, $b$ be reals and let
$h : \mathbb{R} \to \mathbb{R}$ be continuously differentiable on $[a, b]$, positive on $(a, b)$,
with $h(b) = 0$; let $\varphi$ be a forward flow of $x' = h(x)$ on $[a, b]$: for every
$x \in [a, b]$, $\varphi_0(x) = x$, $\varphi_t(x) \in [a, b]$ for $t \ge 0$, and
$t \mapsto \varphi_t(x)$ has derivative $h(\varphi_t(x))$ within $[0, \infty)$ at every $t \ge 0$;
and let $t \ge 0$ and $x \in (a, b)$. Then the second derivative of $y \mapsto \varphi_t(y)$ at $x$
is $h(\varphi_t(x))\,\big(h'(\varphi_t(x)) - h'(x)\big) / h(x)^2$, where $h'$ is the derivative of
$h$.

Source: the ATLAS roadmap page *Periodic solutions of a scalar impulsive differential equation*,
which states for $t = \omega$ that this second derivative has the sign of
$h'(\varphi_\omega(x)) - h'(x)$; the formula is derived here. -/
theorem IsSemiflowOn.deriv_deriv_apply {a b t x : ℝ} (hd : ContDiffOn ℝ 1 h (Icc a b))
    (hpos : ∀ x ∈ Ioo a b, 0 < h x) (hb : h b = 0) (hφ : IsSemiflowOn h (Icc a b) φ)
    (ht : 0 ≤ t) (hx : x ∈ Ioo a b) :
    deriv (deriv (φ t)) x = h (φ t x) * (deriv h (φ t x) - deriv h x) / h x ^ 2 := by
  have hdiff : ∀ z ∈ Ioo a b, HasDerivAt h (deriv h z) z := fun z hz =>
    ((hd.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hz.1 hz.2)).hasDerivAt
  have heq : deriv (φ t) =ᶠ[𝓝 x] fun z => h (φ t z) / h z := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
    exact (hφ.hasDerivAt_apply hd hpos hb ht hz).deriv
  have hq : HasDerivAt (fun z => h (φ t z) / h z) _ x :=
    ((hdiff _ (hφ.mapsTo_Ioo hd hpos hb ht hx)).comp x
      (hφ.hasDerivAt_apply hd hpos hb ht hx)).div (hdiff x hx) (hpos x hx).ne'
  rw [heq.deriv_eq, hq.deriv, Function.comp_apply]
  have := (hpos x hx).ne'
  field_simp

private theorem IsSemiflowOn.exists_mul_deriv2_pos {a b t X₀ : ℝ} (hd : ContDiffOn ℝ 1 h (Icc a b))
    (hpos : ∀ x ∈ Ioo a b, 0 < h x) (hb : h b = 0) (hφ : IsSemiflowOn h (Icc a b) φ)
    (ht : 0 ≤ t) (hX₀ : X₀ ∈ Ioo a b) (hne : deriv h (φ t X₀) - deriv h X₀ ≠ 0) :
    ∃ ε > 0, ContinuousOn (φ t) (Icc (X₀ - ε) (X₀ + ε)) ∧ ∀ z ∈ Icc (X₀ - ε) (X₀ + ε),
      0 < (deriv h (φ t X₀) - deriv h X₀) * deriv^[2] (φ t) z := by
  -- Near `X₀` the second derivative `h(φ_t z) (h'(φ_t z) - h'(z)) / h(z)²` of `φ_t` has the sign of
  -- `h'(φ_t X₀) - h'(X₀)`, by continuity.
  have hφc : ∀ z ∈ Ioo a b, ContinuousAt (φ t) z := fun z hz =>
    (hφ.hasDerivAt_apply hd hpos hb ht hz).continuousAt
  have hc : ∀ z ∈ Ioo a b, ContinuousAt (deriv h) z := fun z hz =>
    ((hd.mono Ioo_subset_Icc_self).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).continuousAt
      (isOpen_Ioo.mem_nhds hz)
  have hq := (((hc _ (hφ.mapsTo_Ioo hd hpos hb ht hX₀)).comp (hφc X₀ hX₀)).sub
    (hc X₀ hX₀)).const_mul (deriv h (φ t X₀) - deriv h X₀)
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((isOpen_Ioo.eventually_mem hX₀).and (hq.eventually (lt_mem_nhds (mul_self_pos.2 hne))))
  rw [Real.closedBall_eq_Icc] at hball
  refine ⟨ε, hε, fun z hz => (hφc z (hball hz).1).continuousWithinAt, fun z hz => ?_⟩
  obtain ⟨hz, hlt⟩ := hball hz
  change 0 < _ * deriv (deriv (φ t)) z
  rw [hφ.deriv_deriv_apply hd hpos hb ht hz, ← mul_div_assoc, mul_left_comm]
  exact div_pos (mul_pos (hpos _ (hφ.mapsTo_Ioo hd hpos hb ht hz)) hlt) (pow_pos (hpos z hz) 2)

/-- **Convexity of the flow.** Let $a$, $b$ be reals and let $h : \mathbb{R} \to \mathbb{R}$ be
continuously differentiable on $[a, b]$, positive on $(a, b)$, with $h(b) = 0$; let $\varphi$ be a
forward flow of $x' = h(x)$ on $[a, b]$: for every $x \in [a, b]$, $\varphi_0(x) = x$,
$\varphi_t(x) \in [a, b]$ for $t \ge 0$, and $t \mapsto \varphi_t(x)$ has derivative
$h(\varphi_t(x))$ within $[0, \infty)$ at every $t \ge 0$; and let $t \ge 0$ and $X_0 \in (a, b)$.
If $h'(X_0) < h'(\varphi_t(X_0))$, where $h'$ is the derivative of $h$, then there is
$\varepsilon > 0$ such that $\varphi_t$ is strictly convex on
$[X_0 - \varepsilon, X_0 + \varepsilon]$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 4.2, Theorem 1,
p. 14)][girel2018impulsive], which states it for $t = \omega > 0$ with convexity on a neighbourhood
of $X_0$. -/
theorem strictConvexOn_of_deriv_lt_deriv_apply {a b t X₀ : ℝ} (hd : ContDiffOn ℝ 1 h (Icc a b))
    (hpos : ∀ x ∈ Ioo a b, 0 < h x) (hb : h b = 0) (hφ : IsSemiflowOn h (Icc a b) φ)
    (ht : 0 ≤ t) (hX₀ : X₀ ∈ Ioo a b) (hlt : deriv h X₀ < deriv h (φ t X₀)) :
    ∃ ε > 0, StrictConvexOn ℝ (Icc (X₀ - ε) (X₀ + ε)) (φ t) := by
  obtain ⟨ε, hε, hc, hs⟩ := hφ.exists_mul_deriv2_pos hd hpos hb ht hX₀ (sub_pos.2 hlt).ne'
  exact ⟨ε, hε, strictConvexOn_of_deriv2_pos' (convex_Icc _ _) hc fun z hz =>
    (pos_iff_pos_of_mul_pos (hs z hz)).1 (sub_pos.2 hlt)⟩

/-- **Concavity of the flow.** Let $a$, $b$ be reals and let $h : \mathbb{R} \to \mathbb{R}$ be
continuously differentiable on $[a, b]$, positive on $(a, b)$, with $h(b) = 0$; let $\varphi$ be a
forward flow of $x' = h(x)$ on $[a, b]$: for every $x \in [a, b]$, $\varphi_0(x) = x$,
$\varphi_t(x) \in [a, b]$ for $t \ge 0$, and $t \mapsto \varphi_t(x)$ has derivative
$h(\varphi_t(x))$ within $[0, \infty)$ at every $t \ge 0$; and let $t \ge 0$ and $X_0 \in (a, b)$.
If $h'(\varphi_t(X_0)) < h'(X_0)$, where $h'$ is the derivative of $h$, then there is
$\varepsilon > 0$ such that $\varphi_t$ is strictly concave on
$[X_0 - \varepsilon, X_0 + \varepsilon]$.

Source: [S. Girel and F. Crauste, *Existence and stability of periodic solutions of an impulsive
differential equation and application to CD8 T-cell differentiation* (Section 4.2, Theorem 1,
p. 14)][girel2018impulsive], which states it for $t = \omega > 0$ with concavity on a neighbourhood
of $X_0$. -/
theorem strictConcaveOn_of_deriv_apply_lt_deriv {a b t X₀ : ℝ} (hd : ContDiffOn ℝ 1 h (Icc a b))
    (hpos : ∀ x ∈ Ioo a b, 0 < h x) (hb : h b = 0) (hφ : IsSemiflowOn h (Icc a b) φ)
    (ht : 0 ≤ t) (hX₀ : X₀ ∈ Ioo a b) (hlt : deriv h (φ t X₀) < deriv h X₀) :
    ∃ ε > 0, StrictConcaveOn ℝ (Icc (X₀ - ε) (X₀ + ε)) (φ t) := by
  obtain ⟨ε, hε, hc, hs⟩ := hφ.exists_mul_deriv2_pos hd hpos hb ht hX₀ (sub_neg.2 hlt).ne
  exact ⟨ε, hε, strictConcaveOn_of_deriv2_neg' (convex_Icc _ _) hc fun z hz =>
    (neg_iff_neg_of_mul_pos (hs z hz)).1 (sub_neg.2 hlt)⟩

end Convexity

end MathlibExt.Analysis.ODE.ImpulsivePeriodicSolutions
