/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# The scalar Riccati equation of one-compartment control

## Main results

* `riccati_eq_div_hamiltonian`: for the one-compartment finite-horizon regulator, the terminal
  Riccati problem has a unique $C^1$ solution on $[0, T]$, the solution is nonnegative, the
  Hamiltonian system has solutions, and the Riccati solution is the ratio $\Lambda / X$ of any of
  them, whose first component does not vanish on $[0, T]$.
-/

@[expose] public section

namespace Domains.Biology.Pharmacokinetics.OneCompartmentRiccati

open Set Real

/-- A linear scalar equation `D' = c D` on `[a, b]` with continuous `c` and `D` vanishing at one
endpoint has only the zero solution there. -/
private lemma eqOn_zero_of_hasDerivWithinAt_mul {c D : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn c (Icc a b))
    (hD : ∀ t ∈ Icc a b, HasDerivWithinAt D (c t * D t) (Icc a b) t)
    (h0 : D a = 0 ∨ D b = 0) : EqOn D 0 (Icc a b) := by
  -- `x ↦ c t * x` is Lipschitz with a bound of `|c|` on `[a, b]`, so the zero solution is the only
  -- one (Mathlib's Gronwall-based uniqueness, forward from `a` or backward from `b`).
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  set K : NNReal := Real.toNNReal C
  have hlip : ∀ t ∈ Icc a b, LipschitzOnWith K (fun x : ℝ => c t * x) univ := by
    intro t ht
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
    have h1 : |c t| ≤ (K : ℝ) := (Real.norm_eq_abs _ ▸ hC t ht).trans (Real.le_coe_toNNReal C)
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have hDc : ContinuousOn D (Icc a b) := fun t ht => (hD t ht).continuousWithinAt
  have hz : ∀ t, ∀ s : Set ℝ,
      HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) (c t * (fun _ : ℝ => (0 : ℝ)) t) s t :=
    fun t s => by simpa using hasDerivWithinAt_const t s (0 : ℝ)
  rcases h0 with ha | hb
  · exact ODE_solution_unique_of_mem_Icc_right (v := fun t x => c t * x) (s := fun _ => univ)
      (fun t ht => hlip t (Ico_subset_Icc_self ht)) hDc
      (fun t ht => (hD t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht)) (fun _ _ => mem_univ _) continuousOn_const
      (fun t _ => hz t _) (fun _ _ => mem_univ _) ha
  · exact ODE_solution_unique_of_mem_Icc_left (v := fun t x => c t * x) (s := fun _ => univ)
      (fun t ht => hlip t (Ioc_subset_Icc_self ht)) hDc
      (fun t ht => (hD t (Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ht)) (fun _ _ => mem_univ _) continuousOn_const
      (fun t _ => hz t _) (fun _ _ => mem_univ _) hb

/-- Any solution `P` of the terminal Riccati problem and any solution `(X, Λ)` of the Hamiltonian
system on `[0, T]` satisfy `X ≠ 0` and `P = Λ / X` there. -/
private lemma riccati_eq_div {T k q c qT : ℝ} {P X Λ : ℝ → ℝ}
    (hPc : ContinuousOn P (Icc 0 T))
    (hP : ∀ t ∈ Icc 0 T, HasDerivWithinAt P (2 * k * P t + P t ^ 2 / c - q) (Icc 0 T) t)
    (hPT : P T = qT)
    (hX : ∀ t ∈ Icc 0 T, HasDerivWithinAt X (-k * X t - Λ t / c) (Icc 0 T) t)
    (hΛ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Λ (-q * X t + k * Λ t) (Icc 0 T) t)
    (hXT : X T = 1) (hΛT : Λ T = qT) :
    ∀ t ∈ Icc 0 T, X t ≠ 0 ∧ P t = Λ t / X t := by
  -- `D = P X - Λ` solves `D' = (k + P / c) D` with `D(T) = 0`, so `Λ = P X`; then
  -- `X' = -(k + P / c) X` with `X(T) = 1`, so `X` has no zero on `[0, T]`.
  have hcc : ContinuousOn (fun t => k + P t / c) (Icc 0 T) :=
    continuousOn_const.add (hPc.div_const c)
  have hD : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => P t * X t - Λ t)
      ((k + P t / c) * (P t * X t - Λ t)) (Icc 0 T) t := by
    intro t ht
    convert ((hP t ht).mul (hX t ht)).sub (hΛ t ht) using 1
    ring
  have hD0 := eqOn_zero_of_hasDerivWithinAt_mul hcc hD (Or.inr (by simp [hPT, hXT, hΛT]))
  have hΛeq : ∀ t ∈ Icc 0 T, Λ t = P t * X t := fun t ht => by
    have := hD0 ht
    simp only [Pi.zero_apply] at this
    linarith
  have hXne : ∀ t ∈ Icc 0 T, X t ≠ 0 := by
    intro t₀ ht₀ hX0
    have hsub : Icc t₀ T ⊆ Icc 0 T := Icc_subset_Icc_left ht₀.1
    have hXd : ∀ t ∈ Icc t₀ T, HasDerivWithinAt X (-(k + P t / c) * X t) (Icc t₀ T) t := by
      intro t ht
      convert (hX t (hsub ht)).mono hsub using 1
      rw [hΛeq t (hsub ht)]
      ring
    have hX0' := eqOn_zero_of_hasDerivWithinAt_mul ((hcc.mono hsub).neg) hXd (Or.inl hX0)
    have := hX0' ⟨ht₀.2, le_rfl⟩
    simp [hXT] at this
  exact fun t ht => ⟨hXne t ht, by rw [eq_div_iff (hXne t ht), hΛeq t ht]⟩

/-- The Hamiltonian system with constant coefficients has an explicit solution, with `X ≥ 1` and
`Λ ≥ 0` before the terminal time. -/
private lemma exists_hamiltonian_solution {T k q c qT : ℝ} (hk : 0 < k) (hq : 0 ≤ q)
    (hc : 0 < c) (hqT : 0 ≤ qT) :
    ∃ X Λ : ℝ → ℝ, (∀ t, HasDerivAt X (-k * X t - Λ t / c) t) ∧
      (∀ t, HasDerivAt Λ (-q * X t + k * Λ t) t) ∧ X T = 1 ∧ Λ T = qT ∧
      (∀ t ≤ T, 1 ≤ X t) ∧ (∀ t ≤ T, 0 ≤ Λ t) ∧ ContDiff ℝ 1 X ∧ ContDiff ℝ 1 Λ := by
  -- With `μ = √(k² + q / c)`, `X(t) = cosh(μ(t - T)) - (k + qT / c) / μ * sinh(μ(t - T))` and
  -- `Λ(t) = qT cosh(μ(t - T)) + (k qT - q) / μ * sinh(μ(t - T))`.
  set μ := Real.sqrt (k ^ 2 + q / c) with hμ
  have hμ2 : μ ^ 2 = k ^ 2 + q / c := Real.sq_sqrt (by positivity)
  have hqc : 0 ≤ q / c := div_nonneg hq hc.le
  have hμ2c : μ ^ 2 * c = k ^ 2 * c + q := by rw [hμ2]; field_simp
  have hkμ : k ≤ μ := Real.le_sqrt_of_sq_le (by linarith)
  have hμ0 : 0 < μ := lt_of_lt_of_le hk hkμ
  set a := k + qT / c with ha
  set b := k * qT - q with hb
  refine ⟨fun t => cosh (μ * (t - T)) - a / μ * sinh (μ * (t - T)),
    fun t => qT * cosh (μ * (t - T)) + b / μ * sinh (μ * (t - T)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    have hu : HasDerivAt (fun t : ℝ => μ * (t - T)) μ t := by
      simpa using ((hasDerivAt_id t).sub_const T).const_mul μ
    have h1 : HasDerivAt (fun t => cosh (μ * (t - T))) (sinh (μ * (t - T)) * μ) t :=
      (Real.hasDerivAt_cosh _).comp t hu
    have h2 : HasDerivAt (fun t => sinh (μ * (t - T))) (cosh (μ * (t - T)) * μ) t :=
      (Real.hasDerivAt_sinh _).comp t hu
    convert h1.sub (h2.const_mul (a / μ)) using 1
    rw [ha, hb]
    field_simp
    linear_combination (-sinh (μ * (t - T))) * hμ2c
  · intro t
    have hu : HasDerivAt (fun t : ℝ => μ * (t - T)) μ t := by
      simpa using ((hasDerivAt_id t).sub_const T).const_mul μ
    have h1 : HasDerivAt (fun t => cosh (μ * (t - T))) (sinh (μ * (t - T)) * μ) t :=
      (Real.hasDerivAt_cosh _).comp t hu
    have h2 : HasDerivAt (fun t => sinh (μ * (t - T))) (cosh (μ * (t - T)) * μ) t :=
      (Real.hasDerivAt_sinh _).comp t hu
    convert (h1.const_mul qT).add (h2.const_mul (b / μ)) using 1
    rw [ha, hb]
    field_simp
    linear_combination (-qT * sinh (μ * (t - T))) * hμ2c
  · simp
  · simp
  · intro t ht
    have hu : μ * (t - T) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ0.le (by linarith)
    have hs : sinh (μ * (t - T)) ≤ 0 := Real.sinh_nonpos_iff.mpr hu
    have hch : 1 ≤ cosh (μ * (t - T)) := Real.one_le_cosh _
    have haμ : 0 ≤ a / μ := by positivity
    nlinarith
  · intro t ht
    have hu : μ * (t - T) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ0.le (by linarith)
    have hs : sinh (μ * (t - T)) ≤ 0 := Real.sinh_nonpos_iff.mpr hu
    have hsc : -cosh (μ * (t - T)) ≤ sinh (μ * (t - T)) := by
      have := Real.cosh_add_sinh (μ * (t - T))
      have := Real.exp_pos (μ * (t - T))
      linarith
    have hbμ : b / μ ≤ qT := by
      rw [div_le_iff₀ hμ0]
      nlinarith
    have hch : 0 ≤ cosh (μ * (t - T)) := (Real.cosh_pos _).le
    by_cases hb0 : b ≤ 0
    · have : 0 ≤ b / μ * sinh (μ * (t - T)) :=
        mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg hb0 hμ0.le) hs
      nlinarith
    · nlinarith
  · fun_prop
  · fun_prop

/-- **The scalar Riccati equation of one-compartment control is solved by the Hamiltonian
system.** Let $T, k, V, q, r > 0$ and $q_T \ge 0$. For the one-compartment dynamics with
elimination rate $k$ and volume $V$, take the scalar case $n = m = 1$ of the finite-horizon
regulator with coefficients $A = -k$, $B = 1/V$, $Q = q$, $R = r$ and terminal weight $S = q_T$.
The terminal problem

$$P' = 2kP + \frac{P^2}{rV^2} - q, \qquad P(T) = q_T$$

has a unique real $C^1$ solution on $[0, T]$, and $P(t) \ge 0$ throughout this interval. The
Hamiltonian system

$$X' = -kX - \frac{\Lambda}{rV^2}, \qquad \Lambda' = -qX + k\Lambda, \qquad X(T) = 1, \quad
\Lambda(T) = q_T$$

has real solutions $X, \Lambda$ on $[0, T]$, and for every such solution $X(t) \ne 0$ and
$P(t) = \Lambda(t)/X(t)$ for every $t \in [0, T]$. Derivatives on $[0, T]$
are taken within the interval, so they are one-sided at its endpoints.

The hypothesis $T > 0$ is the page's; the proof does not need it, as for $T \le 0$ the interval
$[0, T]$ has at most one point.

Source: as stated on the repository page `graph/roadmap/Biology/pharmacokinetics/`
`optimal-combination-therapy-for-positive-bilinear-systems/therapeutic-window-dosing-control/`
`scalar-riccati-equation-for-one-compartment-control.md`, which credits [E. D. Sontag,
*Mathematical Control Theory: Deterministic Finite Dimensional Systems* (§8.2, Theorem 37 and its
proof, pp. 363–366, and the Hamiltonian system, (8.36) and Remark 8.2.10,
pp. 370–371)][sontag1998mathematical] (not read; unverified). -/
theorem riccati_eq_div_hamiltonian (T k V q r qT : ℝ) (_hT : 0 < T) (hk : 0 < k) (hV : 0 < V)
    (hq : 0 < q) (hr : 0 < r) (hqT : 0 ≤ qT) :
    ∃ P : ℝ → ℝ, (ContDiffOn ℝ 1 P (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T,
          HasDerivWithinAt P (2 * k * P t + P t ^ 2 / (r * V ^ 2) - q) (Icc 0 T) t) ∧
        P T = qT) ∧
      (∀ P' : ℝ → ℝ, ContDiffOn ℝ 1 P' (Icc 0 T) →
        (∀ t ∈ Icc 0 T,
          HasDerivWithinAt P' (2 * k * P' t + P' t ^ 2 / (r * V ^ 2) - q) (Icc 0 T) t) →
        P' T = qT → EqOn P' P (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, 0 ≤ P t) ∧
      (∃ X Λ : ℝ → ℝ,
        (∀ t ∈ Icc 0 T, HasDerivWithinAt X (-k * X t - Λ t / (r * V ^ 2)) (Icc 0 T) t) ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt Λ (-q * X t + k * Λ t) (Icc 0 T) t) ∧
        X T = 1 ∧ Λ T = qT) ∧
      ∀ X Λ : ℝ → ℝ,
        (∀ t ∈ Icc 0 T, HasDerivWithinAt X (-k * X t - Λ t / (r * V ^ 2)) (Icc 0 T) t) →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt Λ (-q * X t + k * Λ t) (Icc 0 T) t) →
        X T = 1 → Λ T = qT → ∀ t ∈ Icc 0 T, X t ≠ 0 ∧ P t = Λ t / X t := by
  -- The explicit Hamiltonian solution gives `P = Λ / X`; `riccati_eq_div` gives uniqueness and the
  -- ratio formula for every Hamiltonian solution.
  have hc : 0 < r * V ^ 2 := by positivity
  obtain ⟨X₀, Λ₀, hX₀, hΛ₀, hX₀T, hΛ₀T, hX₀1, hΛ₀0, hX₀c, hΛ₀c⟩ :=
    exists_hamiltonian_solution (T := T) (qT := qT) hk hq.le hc hqT
  have hX₀pos : ∀ t ∈ Icc 0 T, 0 < X₀ t := fun t ht => lt_of_lt_of_le one_pos (hX₀1 t ht.2)
  set P₀ : ℝ → ℝ := fun t => Λ₀ t / X₀ t with hP₀
  have hP₀d : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt P₀ (2 * k * P₀ t + P₀ t ^ 2 / (r * V ^ 2) - q) (Icc 0 T) t := by
    intro t ht
    have hne := (hX₀pos t ht).ne'
    convert ((hΛ₀ t).div (hX₀ t) hne).hasDerivWithinAt (s := Icc 0 T) using 1
    simp only [hP₀]
    field_simp
    ring
  have hP₀c : ContDiffOn ℝ 1 P₀ (Icc 0 T) :=
    hΛ₀c.contDiffOn.div hX₀c.contDiffOn fun t ht => (hX₀pos t ht).ne'
  have hP₀T : P₀ T = qT := by simp [hP₀, hX₀T, hΛ₀T]
  refine ⟨P₀, ⟨hP₀c, hP₀d, hP₀T⟩, ?_, ?_, ⟨X₀, Λ₀, fun t _ => (hX₀ t).hasDerivWithinAt,
    fun t _ => (hΛ₀ t).hasDerivWithinAt, hX₀T, hΛ₀T⟩, ?_⟩
  · intro P' hP'c hP' hP'T t ht
    exact (riccati_eq_div hP'c.continuousOn hP' hP'T (fun s _ => (hX₀ s).hasDerivWithinAt)
      (fun s _ => (hΛ₀ s).hasDerivWithinAt) hX₀T hΛ₀T t ht).2
  · exact fun t ht => div_nonneg (hΛ₀0 t ht.2) (hX₀pos t ht).le
  · exact fun X Λ hX hΛ hXT hΛT =>
      riccati_eq_div hP₀c.continuousOn hP₀d hP₀T hX hΛ hXT hΛT

end Domains.Biology.Pharmacokinetics.OneCompartmentRiccati
