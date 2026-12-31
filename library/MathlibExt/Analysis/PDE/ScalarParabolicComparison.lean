/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonnegativity of classical scalar parabolic solutions

For a classical solution of `c_t - D * c_xx + k * c = s` on the closed
cylinder `[0, T] × [0, L]`, with `D > 0`, nonnegative reaction and source
fields, and nonnegative initial and Dirichlet boundary data, the solution
is nonnegative on the whole cylinder, including the initial and boundary
faces. The statement is conditional on the displayed derivative data; it
is a comparison theorem for a given classical solution, not an existence
claim.

## Key results

- `parabolic_solution_nonneg`: the nonnegative-data comparison theorem.
- `parabolic_solution_nonneg_of_oneSided`: the nonlinear comparison theorem
  under a one-sided reaction bound at attained nonpositive values.
- `parabolic_solution_nonneg_of_lipschitzOn`, `oneSided_of_lipschitzOn`: the
  bounded-state-box Lipschitz form of the one-sided bound.
- `massAction_oneSided`, `massAction_lipschitzOn`: the mass-action fixture.
- `sqrtReaction_solution`, `sqrtReaction_negative`,
  `sqrtReaction_not_oneSided`: quasi-positivity alone does not suffice.

The proof is the compact negative-minimum argument: if a negative value
occurred, perturbing by `ε * (t + 1)` would force a strictly negative
minimum at an interior spatial point and a positive time, where the
Fermat conditions and the equation contradict the sign of the source.
-/

@[expose] public section

namespace MathlibExt.Analysis.PDE.ScalarParabolicComparison

private theorem time_deriv_nonpos {T : ℝ} {f : ℝ → ℝ} {f' tstar : ℝ}
    (hmem : tstar ∈ Set.Ioc 0 T)
    (hmin : ∀ t ∈ Set.Icc 0 T, f tstar ≤ f t)
    (hderiv : HasDerivWithinAt f f' (Set.Icc 0 T) tstar) :
    f' ≤ 0 := by
  have hcone : 0 - tstar ∈ posTangentConeAt (Set.Icc 0 T) tstar :=
    sub_mem_posTangentConeAt_of_segment_subset <|
      (convex_Icc 0 T).segment_subset ⟨hmem.1.le, hmem.2⟩ ⟨le_rfl, hmem.1.le.trans hmem.2⟩
  have h := (show IsMinOn f (Set.Icc 0 T) tstar from hmin).isLocalMinOn.hasFDerivWithinAt_nonneg
    hderiv.hasFDerivWithinAt hcone
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h
  nlinarith [hmem.1]

private theorem second_deriv_nonneg {L : ℝ} {g g' : ℝ → ℝ} {g'' xstar : ℝ}
    (hmem : xstar ∈ Set.Ioo 0 L)
    (hmin : ∀ x ∈ Set.Icc 0 L, g xstar ≤ g x)
    (hderiv1 : ∀ x ∈ Set.Ioo 0 L, HasDerivAt g (g' x) x)
    (hderiv2 : HasDerivAt g' g'' xstar) :
    0 ≤ g'' := by
  by_contra! hneg
  have hU : Set.Ioo 0 L ∈ nhds xstar := Ioo_mem_nhds hmem.1 hmem.2
  have hlmin : IsLocalMin g xstar := by
    filter_upwards [hU] with x hx using hmin x (Set.Ioo_subset_Icc_self hx)
  have hd : deriv g =ᶠ[nhds xstar] g' := by
    filter_upwards [hU] with x hx using (hderiv1 x hx).deriv
  have hdd : deriv (deriv g) xstar = g'' := hd.deriv_eq.trans hderiv2.deriv
  -- With a negative second derivative the minimum is also a local maximum, so `g` is locally
  -- constant and its second derivative vanishes.
  have hlmax := isLocalMax_of_deriv_deriv_neg (hdd ▸ hneg) hlmin.deriv_eq_zero
    (hderiv1 _ hmem).continuousAt
  have hc : g =ᶠ[nhds xstar] fun _ => g xstar := by
    filter_upwards [hlmin, hlmax] with x h1 h2 using le_antisymm h2 h1
  have h0 : deriv (deriv g) xstar = 0 := by simp [hc.deriv.deriv_eq]
  exact hneg.ne (hdd.symm.trans h0)

/-- Nonlinear comparison with one-sided control. Let `c` be a classical
solution of `c_t - D * c_xx = r(c, x, t)` on the parabolic interior
`(0, T] × (0, L)`, continuous on the closed cylinder `[0, T] × [0, L]`,
with `D ≥ 0`. Suppose the reaction is bounded below by `K * c` wherever
the solution is nonpositive, with one constant `K` uniform over the
cylinder. Then nonnegative initial data on `[0, L]` and nonnegative
Dirichlet data at `x = 0` and `x = L` on `[0, T]` give `c ≥ 0` on the
whole closed cylinder. The bound is evaluated only at values the solution
attains; quasi-positivity `r(0) ≥ 0` alone is not assumed to suffice.
Intended proof: negative-minimum argument for
`exp (-K * t) * c t x + ε * (1 + t)`, then `ε → 0`. -/
theorem parabolic_solution_nonneg_of_oneSided {D L T K : ℝ} (hD : 0 ≤ D)
    {c ct cx cxx : ℝ → ℝ → ℝ} {r : ℝ → ℝ → ℝ → ℝ}
    (hct : ∀ t x : ℝ, t ∈ Set.Ioc 0 T → x ∈ Set.Ioo 0 L →
      HasDerivWithinAt (fun τ : ℝ => c τ x) (ct t x) (Set.Icc 0 T) t)
    (hcx : ∀ t x : ℝ, t ∈ Set.Ioc 0 T → x ∈ Set.Ioo 0 L →
      HasDerivAt (fun y : ℝ => c t y) (cx t x) x)
    (hcxx : ∀ t x : ℝ, t ∈ Set.Ioc 0 T → x ∈ Set.Ioo 0 L →
      HasDerivAt (fun y : ℝ => cx t y) (cxx t x) x)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => c p.1 p.2)
      (Set.Icc 0 T ×ˢ Set.Icc 0 L))
    (hPDE : ∀ t x : ℝ, t ∈ Set.Ioc 0 T → x ∈ Set.Ioo 0 L →
      ct t x - D * cxx t x = r (c t x) x t)
    (hbound : ∀ t x : ℝ, t ∈ Set.Ioc 0 T → x ∈ Set.Ioo 0 L →
      c t x ≤ 0 → K * c t x ≤ r (c t x) x t)
    (hinit : ∀ x : ℝ, x ∈ Set.Icc 0 L → 0 ≤ c 0 x)
    (hb0 : ∀ t : ℝ, t ∈ Set.Icc 0 T → 0 ≤ c t 0)
    (hbL : ∀ t : ℝ, t ∈ Set.Icc 0 T → 0 ≤ c t L)
    {t x : ℝ} (ht : t ∈ Set.Icc 0 T) (hx : x ∈ Set.Icc 0 L) :
    0 ≤ c t x := by
  by_contra! hneg
  obtain ⟨ε, hε, hεt⟩ := exists_pos_mul_lt
    (neg_pos.2 (mul_neg_of_pos_of_neg (Real.exp_pos (-K * t)) hneg)) (1 + t)
  have hcontV : ContinuousOn
      (fun p : ℝ × ℝ => Real.exp (-K * p.1) * c p.1 p.2 + ε * (1 + p.1))
      (Set.Icc 0 T ×ˢ Set.Icc 0 L) :=
    ((by fun_prop : Continuous fun p : ℝ × ℝ => Real.exp (-K * p.1)).continuousOn.mul
      hcont).add (by fun_prop)
  obtain ⟨⟨τ, ξ⟩, ⟨hτ, hξ⟩, hmin⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMinOn ⟨(t, x), ht, hx⟩ hcontV
  dsimp only at hτ hξ
  have hE := Real.exp_pos (-K * τ)
  have hlt : Real.exp (-K * τ) * c τ ξ + ε * (1 + τ) < 0 :=
    (hmin (a := (t, x)) ⟨ht, hx⟩).trans_lt (by linarith)
  have hcneg : c τ ξ < 0 := by
    by_contra! h
    linarith [mul_nonneg hE.le h, mul_pos hε (show 0 < 1 + τ by linarith [hτ.1])]
  have hτ' : τ ∈ Set.Ioc 0 T :=
    ⟨hτ.1.lt_of_ne (by rintro rfl; exact (hinit ξ hξ).not_gt hcneg), hτ.2⟩
  have hξ' : ξ ∈ Set.Ioo 0 L :=
    ⟨hξ.1.lt_of_ne (by rintro rfl; exact (hb0 τ hτ).not_gt hcneg),
      hξ.2.lt_of_ne (by rintro rfl; exact (hbL τ hτ).not_gt hcneg)⟩
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-K * s)) (Real.exp (-K * τ) * (-K)) τ := by
    simpa using ((hasDerivAt_id τ).const_mul (-K)).exp
  have hlin : HasDerivAt (fun s : ℝ => ε * (1 + s)) ε τ := by
    simpa using ((hasDerivAt_id τ).const_add 1).const_mul ε
  have h1 := time_deriv_nonpos hτ' (fun s hs => hmin (a := (s, ξ)) ⟨hs, hξ⟩)
    ((hexp.hasDerivWithinAt.mul (hct τ ξ hτ' hξ')).add hlin.hasDerivWithinAt)
  have h2 := second_deriv_nonneg hξ' (fun y hy => hmin (a := (τ, y)) ⟨hτ, hy⟩)
    (fun y hy => ((hcx τ y hτ' hy).const_mul _).add_const _)
    ((hcxx τ ξ hτ' hξ').const_mul _)
  have h3 := mul_le_mul_of_nonneg_left (hbound τ ξ hτ' hξ' hcneg.le) hE.le
  rw [← hPDE τ ξ hτ' hξ'] at h3
  linarith [mul_nonneg hD h2]

/-- Discharging the one-sided bound on a bounded state box: if the reaction
is `K`-Lipschitz in the state on `[-M, 0]` and quasi-positive at `0`, then
`r(u) ≥ K * u` for every `u ∈ [-M, 0]`. -/
theorem oneSided_of_lipschitzOn {M : ℝ} {K : NNReal} {f : ℝ → ℝ}
    (hLip : LipschitzOnWith K f (Set.Icc (-M) 0)) (hf0 : 0 ≤ f 0)
    {u : ℝ} (hu : u ∈ Set.Icc (-M) 0) :
    (K : ℝ) * u ≤ f u := by
  have h := hLip.dist_le_mul u hu 0 ⟨hu.1.trans hu.2, le_rfl⟩
  rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonpos hu.2] at h
  linarith [neg_abs_le (f u - f 0)]

/-- Bounded-state-box corollary: on the parabolic interior the solution stays
in `[-M, ∞)`, and there the reaction is uniformly `K`-Lipschitz in the state
on `[-M, 0]` with `r(0, x, t) ≥ 0`. Then nonnegative initial and Dirichlet
data are preserved. -/
theorem parabolic_solution_nonneg_of_lipschitzOn {D L T M : ℝ} {K : NNReal}
    (hD : 0 ≤ D)
    {c ct cx cxx : ℝ → ℝ → ℝ} {r : ℝ → ℝ → ℝ → ℝ}
    (hct : ∀ t x : ℝ, t ∈ Set.Ioc 0 T → x ∈ Set.Ioo 0 L →
      HasDerivWithinAt (fun τ : ℝ => c τ x) (ct t x) (Set.Icc 0 T) t)
    (hcx : ∀ t x : ℝ, t ∈ Set.Ioc 0 T → x ∈ Set.Ioo 0 L →
      HasDerivAt (fun y : ℝ => c t y) (cx t x) x)
    (hcxx : ∀ t x : ℝ, t ∈ Set.Ioc 0 T → x ∈ Set.Ioo 0 L →
      HasDerivAt (fun y : ℝ => cx t y) (cxx t x) x)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => c p.1 p.2)
      (Set.Icc 0 T ×ˢ Set.Icc 0 L))
    (hPDE : ∀ t x : ℝ, t ∈ Set.Ioc 0 T → x ∈ Set.Ioo 0 L →
      ct t x - D * cxx t x = r (c t x) x t)
    (hbox : ∀ t x : ℝ, t ∈ Set.Ioc 0 T → x ∈ Set.Ioo 0 L → -M ≤ c t x)
    (hLip : ∀ t x : ℝ, t ∈ Set.Ioc 0 T → x ∈ Set.Ioo 0 L →
      LipschitzOnWith K (fun u : ℝ => r u x t) (Set.Icc (-M) 0))
    (hr0 : ∀ t x : ℝ, t ∈ Set.Ioc 0 T → x ∈ Set.Ioo 0 L → 0 ≤ r 0 x t)
    (hinit : ∀ x : ℝ, x ∈ Set.Icc 0 L → 0 ≤ c 0 x)
    (hb0 : ∀ t : ℝ, t ∈ Set.Icc 0 T → 0 ≤ c t 0)
    (hbL : ∀ t : ℝ, t ∈ Set.Icc 0 T → 0 ≤ c t L)
    {t x : ℝ} (ht : t ∈ Set.Icc 0 T) (hx : x ∈ Set.Icc 0 L) :
    0 ≤ c t x :=
  parabolic_solution_nonneg_of_oneSided hD hct hcx hcxx hcont hPDE
    (fun t x ht hx hc0 =>
      oneSided_of_lipschitzOn (hLip t x ht hx) (hr0 t x ht hx) ⟨hbox t x ht hx, hc0⟩)
    hinit hb0 hbL ht hx

/-! ### Fixtures -/

/-- Nonzero fixture: the mass-action reaction `r(u) = a - b * u ^ 2`
(constant production `a ≥ 0`, dimerization rate `b ≥ 0`) satisfies the
one-sided bound with `K = b * M` on the state range `[-M, 0]`. -/
theorem massAction_oneSided {a b M u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : u ∈ Set.Icc (-M) 0) :
    (b * M) * u ≤ a - b * u ^ 2 := by
  obtain ⟨hlo, hhi⟩ := hu
  have hM : 0 ≤ M := by linarith
  have h1 : 0 ≤ -u := by linarith
  have h2 : 0 ≤ M + u := by linarith
  have h3 : 0 ≤ b * (-u) * (M + u) := by positivity
  nlinarith [h3]

/-- The same mass-action reaction is `(2 * b * M)`-Lipschitz on `[-M, 0]`,
so the bounded-box corollary also applies to it. -/
theorem massAction_lipschitzOn {a b M : ℝ} (hb : 0 ≤ b) (hM : 0 ≤ M) :
    LipschitzOnWith (Real.toNNReal (2 * b * M)) (fun u : ℝ => a - b * u ^ 2)
      (Set.Icc (-M) 0) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq,
    show a - b * x ^ 2 - (a - b * y ^ 2) = b * -(x + y) * (x - y) by ring, abs_mul,
    abs_of_nonneg (mul_nonneg hb (by linarith [hx.2, hy.2]))]
  exact mul_le_mul_of_nonneg_right (by nlinarith [hx.1, hy.1]) (abs_nonneg _)

/-- Invalid example, part 1: `c(t) = -t ^ 2 / 4` solves the spatially
constant (Neumann/ODE) problem `c_t = -√|c|` for `t ≥ 0`, with `c(0) = 0`
and quasi-positive reaction `r(0) = 0`, yet `c(t) < 0` for `t > 0`. -/
theorem sqrtReaction_solution {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun τ : ℝ => -τ ^ 2 / 4) (-Real.sqrt |(-t ^ 2 / 4)|) t := by
  rw [neg_div, abs_neg, abs_of_nonneg (by positivity), show t ^ 2 / 4 = (t / 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
  exact ((hasDerivAt_pow 2 t).neg.div_const 4).congr_deriv (by push_cast; ring)

theorem sqrtReaction_negative {t : ℝ} (ht : 0 < t) : -t ^ 2 / 4 < 0 := by
  have ht2 : 0 < t ^ 2 := by positivity
  linarith

/-- Invalid example, part 2: the reaction `r(u) = -√|u|` satisfies no
one-sided bound `r(u) ≥ K * u` on any nontrivial state range `[-M, 0]`,
whatever the constant `K`. -/
theorem sqrtReaction_not_oneSided (K : ℝ) {M : ℝ} (hM : 0 < M) :
    ∃ u ∈ Set.Icc (-M) 0, -Real.sqrt |u| < K * u := by
  set δ : ℝ := min M (1 / (K ^ 2 + 1))
  have hδ : 0 < δ := lt_min hM (by positivity)
  have h1 : δ * (K ^ 2 + 1) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  refine ⟨-δ, ⟨neg_le_neg (min_le_left _ _), by linarith⟩, ?_⟩
  rw [abs_neg, abs_of_pos hδ]
  linarith [Real.lt_sqrt_of_sq_lt (show (K * δ) ^ 2 < δ by nlinarith)]

/-- Nonnegativity for a classical scalar parabolic solution: let
`c` solve `c_t - D * c_xx + k * c = s` on the closed cylinder
`[0, T] × [0, L]` in the sense that its time derivative `ct`,
first and second spatial derivatives `cx`, `cxx` are given
functions related by the displayed `HasDerivAt` data, with
`D > 0`, `k ≥ 0`, `s ≥ 0` pointwise on the cylinder, nonnegative
initial data `c 0 x ≥ 0` on `[0, L]`, and nonnegative Dirichlet
data `c t 0 ≥ 0`, `c t L ≥ 0` on `[0, T]`. Then `c t x ≥ 0` on the
whole cylinder. This is a comparison theorem for a given
classical solution, not an existence claim. The proof is the
compact negative-minimum argument applied to
`c + ε * (t + 1)`, then `ε → 0`. -/
theorem parabolic_solution_nonneg {D L T : ℝ} (hD : 0 < D)
    {c ct cx cxx k s : ℝ → ℝ → ℝ}
    (hct : ∀ t x : ℝ, t ∈ Set.Icc 0 T → x ∈ Set.Icc 0 L →
      HasDerivAt (fun τ : ℝ => c τ x) (ct t x) t)
    (hcx : ∀ t x : ℝ, t ∈ Set.Icc 0 T → x ∈ Set.Icc 0 L →
      HasDerivAt (fun y : ℝ => c t y) (cx t x) x)
    (hcxx : ∀ t x : ℝ, t ∈ Set.Icc 0 T → x ∈ Set.Icc 0 L →
      HasDerivAt (fun y : ℝ => cx t y) (cxx t x) x)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => c p.1 p.2)
      (Set.Icc 0 T ×ˢ Set.Icc 0 L))
    (hPDE : ∀ t x : ℝ, t ∈ Set.Icc 0 T → x ∈ Set.Icc 0 L →
      ct t x - D * cxx t x + k t x * c t x = s t x)
    (hk : ∀ t x : ℝ, t ∈ Set.Icc 0 T → x ∈ Set.Icc 0 L → 0 ≤ k t x)
    (hs : ∀ t x : ℝ, t ∈ Set.Icc 0 T → x ∈ Set.Icc 0 L → 0 ≤ s t x)
    (hinit : ∀ x : ℝ, x ∈ Set.Icc 0 L → 0 ≤ c 0 x)
    (hb0 : ∀ t : ℝ, t ∈ Set.Icc 0 T → 0 ≤ c t 0)
    (hbL : ∀ t : ℝ, t ∈ Set.Icc 0 T → 0 ≤ c t L)
    {t x : ℝ} (ht : t ∈ Set.Icc 0 T) (hx : x ∈ Set.Icc 0 L) :
    0 ≤ c t x := by
  have hO := Set.Ioc_subset_Icc_self (a := (0 : ℝ)) (b := T)
  have hI := Set.Ioo_subset_Icc_self (a := (0 : ℝ)) (b := L)
  refine parabolic_solution_nonneg_of_oneSided (K := 0) (r := fun u x t => s t x - k t x * u)
    hD.le (fun t x ht hx => (hct t x (hO ht) (hI hx)).hasDerivWithinAt)
    (fun t x ht hx => hcx t x (hO ht) (hI hx)) (fun t x ht hx => hcxx t x (hO ht) (hI hx))
    hcont (fun t x ht hx => by linarith [hPDE t x (hO ht) (hI hx)])
    (fun t x ht hx hc0 => ?_) hinit hb0 hbL ht hx
  linarith [hs t x (hO ht) (hI hx),
    mul_nonpos_of_nonneg_of_nonpos (hk t x (hO ht) (hI hx)) hc0]

end MathlibExt.Analysis.PDE.ScalarParabolicComparison
