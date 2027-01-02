/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ProjectedLambdaReturn

/-!
# Approximation error at the projected TD(λ) fixed point

Let $P$ be a stochastic matrix on a finite state space with strictly positive stationary weights,
$g$ a real transition reward, $0\le\gamma<1$, $0\le\lambda\le1$ and $\Phi$ a real feature matrix
with linearly independent columns. The projected TD(λ) equation is
$\Phi r^*=\Pi T^{(\lambda)}(\Phi r^*)$, where $T^{(\lambda)}$ is the λ-return operator and $\Pi$
the projection onto the span of the features in the stationary norm $\lVert\cdot\rVert_D$. This
file shows that exactly one such $r^*$ exists and that the distance from its prediction to the
discounted value $J^*$ is at most $(1 - \gamma\lambda)/(1 - \gamma)$ times that of the best
linear approximation $\Pi J^*$. At $\lambda = 1$ the prediction is exactly $\Pi J^*$.

* `Cslib.Algorithms.Lean.MarkovDecision.Simplex.projected_td_fixedPoint`: existence and uniqueness
  of $r^*$, the error bound and the case $\lambda = 1$.

The projection and the contraction of the projected λ-return come from
`CSLibExt.Algorithms.Lean.MDP.ProjectedLambdaReturn`.
-/

@[expose] public section

open Finset Matrix MathlibExt.Probability.AbsoluteSpectralGap

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

variable {S ι : Type*} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]

-- The λ-return is affine: `T V = T 0 + M V` with `M = I + γ R P - R`, `R` the resolvent.
private theorem lambdaReturnOperator_eq_add_mulVec {P : Matrix S S ℝ}
    (hP : P ∈ rowStochastic ℝ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {lam : ℝ} (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (g : S → S → ℝ) (V : S → ℝ) :
    lambdaReturnOperator P hP hγ0 hγ1 lam g V = lambdaReturnOperator P hP hγ0 hγ1 lam g 0 +
      (1 + γ • ((1 - (γ * lam) • P)⁻¹ * P) - (1 - (γ * lam) • P)⁻¹) *ᵥ V := by
  have hspec := (lambdaReturnOperator_spec hP hγ0 hγ1 g (c := fun i ↦ ∑ j, P i j * g i j)
    fun _ ↦ rfl).2.2.1 lam hl0 hl1
  have hV := hspec.2 V
  have h0 := hspec.2 0
  rw [sub_eq_iff_eq_add] at hV h0
  rw [hV, h0]
  simp only [mulVec_zero, smul_zero, add_zero, sub_zero, mulVec_sub, mulVec_add,
    add_mulVec, sub_mulVec, one_mulVec, smul_mulVec, mulVec_smul, ← mulVec_mulVec]
  abel

/-- **Approximation error at the projected TD(λ) fixed point. Let $S$ and $\iota$ be finite sets,
$P$ a stochastic matrix on $S$, $\pi$ a vector on $S$ with positive entries and $\pi P = \pi$,
$D = \operatorname{diag}(\pi)$, $\lVert v \rVert_D = (\sum_i \pi_i v_i^2)^{1/2}$, and $\Phi$ a real
$S \times \iota$ matrix with linearly independent columns. Let $g : S \times S \to \mathbb R$ be a
transition reward with mean reward $\bar g_i = \sum_j P_{ij} g(i, j)$, $0 \le \gamma < 1$ a
discount, $J^* = \sum_{k \ge 0} \gamma^k P^k \bar g$ the discounted value, $0 \le \lambda \le 1$,
$T = T^{(\lambda)}$ the λ-return operator and $\Pi = \Phi (\Phi^\top D \Phi)^{-1} \Phi^\top D$ the
weighted projection. Then exactly one $r^* \in \mathbb R^\iota$ satisfies
$\Phi r^* = \Pi T (\Phi r^*)$; it satisfies
$\lVert \Phi r^* - J^* \rVert_D \le C \lVert \Pi J^* - J^* \rVert_D$ with
$C = (1 - \gamma\lambda)/(1 - \gamma)$, and $\Phi r^* = \Pi J^*$ when $\lambda = 1$.**

Here $J^*$ is the discounted value of the Markov reward process, the unique solution of
$J^* = \bar g + \gamma P J^*$, and the vector $c$ of the statement is $\bar g$. The columns of
$\Phi$ are linearly independent when $\Phi u = 0$ only for $u = 0$. The stationary vector need not
sum to $1$.

Source: derived here. -/
theorem projected_td_fixedPoint {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S) {π : S → ℝ}
    (hπ : ∀ s, 0 < π s) (hπP : π ᵥ* P = π) {Φ : Matrix S ι ℝ} (hΦ : ∀ u, Φ *ᵥ u = 0 → u = 0)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (g : S → S → ℝ) {c : S → ℝ} (hc : ∀ i, c i = ∑ j, P i j * g i j) :
    (∃! r : ι → ℝ,
      Φ *ᵥ r = weightedProjection Φ π *ᵥ lambdaReturnOperator P hP hγ0 hγ1 lam g (Φ *ᵥ r)) ∧
    ∀ r : ι → ℝ,
      Φ *ᵥ r = weightedProjection Φ π *ᵥ lambdaReturnOperator P hP hγ0 hγ1 lam g (Φ *ᵥ r) →
      √(weightedPairing π (Φ *ᵥ r - mrpValue P hP hγ0 hγ1 c) (Φ *ᵥ r - mrpValue P hP hγ0 hγ1 c)) ≤
        (1 - γ * lam) / (1 - γ) *
          √(weightedPairing π (weightedProjection Φ π *ᵥ mrpValue P hP hγ0 hγ1 c -
            mrpValue P hP hγ0 hγ1 c) (weightedProjection Φ π *ᵥ mrpValue P hP hγ0 hγ1 c -
              mrpValue P hP hγ0 hγ1 c)) ∧
      (lam = 1 → Φ *ᵥ r = weightedProjection Φ π *ᵥ mrpValue P hP hγ0 hγ1 c) := by
  have hπ0 : ∀ s, 0 ≤ π s := fun s ↦ (hπ s).le
  have hq1 : γ * lam < 1 := by nlinarith
  have hcon := projected_lambdaReturn_contraction hP hπ hπP hΦ hγ0 hγ1 hl0 hl1 g
  obtain ⟨β, hβ⟩ : ∃ β, β = γ * (1 - lam) / (1 - γ * lam) := ⟨_, rfl⟩
  have hβ1 : β < 1 := hβ ▸ hcon.2.2.2.1
  have hβ0 : 0 ≤ β := hβ ▸ div_nonneg (mul_nonneg hγ0 (by linarith)) (by linarith)
  obtain ⟨T, hT⟩ : ∃ T, T = lambdaReturnOperator P hP hγ0 hγ1 lam g := ⟨_, rfl⟩
  obtain ⟨Pr, hPr⟩ : ∃ Pr, Pr = weightedProjection Φ π := ⟨_, rfl⟩
  rw [← hT, ← hPr]
  rw [← hβ, ← hT, ← hPr] at hcon
  -- the projected λ-return contracts the stationary norm by `β`
  have hcontr : ∀ J K : S → ℝ, √(weightedPairing π (Pr *ᵥ T J - Pr *ᵥ T K) (Pr *ᵥ T J - Pr *ᵥ T K))
      ≤ β * √(weightedPairing π (J - K) (J - K)) := fun J K ↦
    (hcon.2.2.2.2.1 J K).1.trans (hcon.2.2.2.2.1 J K).2
  -- the projection is `Φ B` with `B = (Φᵀ D Φ)⁻¹ Φᵀ D`
  obtain ⟨B, hB⟩ : ∃ B, B = (Φᵀ * diagonal π * Φ)⁻¹ * (Φᵀ * diagonal π) := ⟨_, rfl⟩
  have hPrB : ∀ v, Pr *ᵥ v = Φ *ᵥ (B *ᵥ v) := fun v ↦ by
    rw [hPr, hB, weightedProjection, mulVec_mulVec]
    simp only [Matrix.mul_assoc]
  have hinj : ∀ x y : ι → ℝ, Φ *ᵥ x = Φ *ᵥ y → x = y := fun x y h ↦
    sub_eq_zero.1 (hΦ _ (by rw [mulVec_sub, h, sub_self]))
  -- the λ-return is affine
  obtain ⟨M, hM⟩ : ∃ M : Matrix S S ℝ,
      M = 1 + γ • ((1 - (γ * lam) • P)⁻¹ * P) - (1 - (γ * lam) • P)⁻¹ := ⟨_, rfl⟩
  have hTV : ∀ V, T V = T 0 + M *ᵥ V := fun V ↦ by
    rw [hT, hM]
    exact lambdaReturnOperator_eq_add_mulVec hP hγ0 hγ1 hl0 hl1 g V
  -- a vector of the span with `Φ x = Π (M Φ x)` is zero
  have hzero : ∀ x : ι → ℝ, Φ *ᵥ x = Pr *ᵥ (M *ᵥ (Φ *ᵥ x)) → x = 0 := by
    intro x hx
    have h := hcontr (Φ *ᵥ x) 0
    rw [hTV (Φ *ᵥ x), mulVec_add, add_sub_cancel_left, ← hx, sub_zero] at h
    have hn : √(weightedPairing π (Φ *ᵥ x) (Φ *ᵥ x)) = 0 := by
      have := Real.sqrt_nonneg (weightedPairing π (Φ *ᵥ x) (Φ *ᵥ x))
      nlinarith
    have hw : weightedPairing π (Φ *ᵥ x) (Φ *ᵥ x) = 0 :=
      (Real.sqrt_eq_zero (weightedPairing_self_nonneg hπ0 _)).1 hn
    by_contra hne
    exact (weightedPairing_self_pos hπ (fun h0 ↦ hne (hΦ _ h0))).ne' hw
  -- the fixed-point equation as a linear system
  have key : ∀ r, (1 - B * M * Φ) *ᵥ r = r - B *ᵥ (M *ᵥ (Φ *ᵥ r)) := fun r ↦ by
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  have hfix : ∀ r : ι → ℝ, Φ *ᵥ r = Pr *ᵥ T (Φ *ᵥ r) ↔
      (1 - B * M * Φ) *ᵥ r = B *ᵥ T 0 := by
    intro r
    rw [key, hTV, hPrB, mulVec_add]
    exact ⟨fun h ↦ sub_eq_of_eq_add (hinj _ _ h),
      fun h ↦ congrArg (Φ *ᵥ ·) (eq_add_of_sub_eq h)⟩
  have hA : Function.Injective fun r : ι → ℝ ↦ (1 - B * M * Φ) *ᵥ r := by
    intro x y hxy
    refine sub_eq_zero.1 (hzero _ ?_)
    have h : (1 - B * M * Φ) *ᵥ (x - y) = 0 := by
      simp only at hxy
      rw [mulVec_sub, hxy, sub_self]
    rw [key, sub_eq_zero] at h
    rw [hPrB]
    exact congrArg (Φ *ᵥ ·) h
  have hAu : IsUnit (1 - B * M * Φ) := mulVec_injective_iff_isUnit.1 hA
  have hdet := (isUnit_iff_isUnit_det _).1 hAu
  refine ⟨⟨(1 - B * M * Φ)⁻¹ *ᵥ (B *ᵥ T 0), (hfix _).2 ?_, fun r hr ↦ ?_⟩,
    fun r hr ↦ ⟨?_, fun h1 ↦ ?_⟩⟩
  · rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  · have hr' := (hfix r).1 hr
    rw [← hr', mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  · -- the error bound
    have hJ := (lambdaReturnOperator_spec hP hγ0 hγ1 g hc).2.2.2.1 lam hl0 hl1
    rw [← hT] at hJ
    obtain ⟨Js, hJs⟩ : ∃ Js, Js = mrpValue P hP hγ0 hγ1 c := ⟨_, rfl⟩
    rw [← hJs] at hJ ⊢
    have hsplit : Φ *ᵥ r - Js = (Pr *ᵥ T (Φ *ᵥ r) - Pr *ᵥ T Js) + (Pr *ᵥ Js - Js) := by
      rw [hJ, ← hr]
      abel
    have htri := sqrt_weightedPairing_add_le hπ0 (Pr *ᵥ T (Φ *ᵥ r) - Pr *ᵥ T Js) (Pr *ᵥ Js - Js)
    rw [← hsplit] at htri
    have h2 := hcontr (Φ *ᵥ r) Js
    have hne2 : 1 - γ * lam ≠ 0 := (sub_pos.2 hq1).ne'
    have h1β : 1 - β = (1 - γ) / (1 - γ * lam) := by
      rw [hβ, eq_div_iff hne2, sub_mul, div_mul_cancel₀ _ hne2]
      ring
    have hfac : (1 - γ * lam) / (1 - γ) = 1 / (1 - β) := by
      rw [h1β, one_div_div]
    rw [hfac, one_div, ← div_eq_inv_mul, le_div_iff₀ (by linarith)]
    nlinarith
  · -- at `λ = 1` the λ-return is constant, equal to `J*`
    have hconst : ∀ V, T V = mrpValue P hP hγ0 hγ1 c := fun V ↦ by
      have hcg : (fun i ↦ ∑ j, P i j * g i j) = c := funext fun i ↦ (hc i).symm
      rw [hT, lambdaReturnOperator]
      simp only [h1, ↓reduceIte, hcg]
    rw [hr, hconst]

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
