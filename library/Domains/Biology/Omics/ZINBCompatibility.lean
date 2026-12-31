/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.ZeroInflatedNegativeBinomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mean interactions in compatible zero-inflated negative binomial conditionals

Fix the remaining coordinates of a conditional model. The sizes are fixed positive numbers, the log
means are affine in the other count and the dropout probabilities are below one. Write the same
two-coordinate mass table in two ways, each as a positive marginal weight times a conditional
probability. On positive counts, the zero-inflation factor enters only the marginal part of the log
mass. Comparing the mixed differences on a two-by-three rectangle then rules out a nonzero log-mean
slope.

Source for the model: Nguyen, Van den Berge, Chiogna and Risso (2020), arXiv:2011.12044, §3
(not read; unverified). The finite-size obstruction below is a direct argument.
-/

open ProbabilityTheory

namespace Domains.Biology.Omics

private noncomputable def ratio (θ u : ℝ) : ℝ := Real.exp u / (θ + Real.exp u)

private theorem rigid {θ u b : ℝ} (hθ : 0 < θ)
    (he : Real.log (ratio θ (u + b)) + Real.log (ratio θ (u + b * 3)) =
      2 * Real.log (ratio θ (u + b * 2))) : b = 0 := by
  have hr (x : ℝ) : 0 < ratio θ x := div_pos (Real.exp_pos _) (by positivity)
  have hmul := congrArg Real.exp he
  rw [Real.exp_add, Real.exp_log (hr _), Real.exp_log (hr _), two_mul,
    Real.exp_add, Real.exp_log (hr _), ← sq] at hmul
  have hpow (n : ℕ) : Real.exp (u + b * n) = Real.exp u * Real.exp b ^ n := by
    rw [Real.exp_add, mul_comm b, Real.exp_nat_mul]
  have h2 : Real.exp (u + b * 2) = Real.exp u * Real.exp b ^ 2 := by simpa using hpow 2
  have h3 : Real.exp (u + b * 3) = Real.exp u * Real.exp b ^ 3 := by simpa using hpow 3
  unfold ratio at hmul
  rw [Real.exp_add, h2, h3] at hmul
  let x := Real.exp u
  let t := Real.exp b
  have hx : 0 < x := Real.exp_pos _
  have ht : 0 < t := Real.exp_pos _
  change x * t / (θ + x * t) * (x * t ^ 3 / (θ + x * t ^ 3)) =
    (x * t ^ 2 / (θ + x * t ^ 2)) ^ 2 at hmul
  field_simp at hmul
  have hz : θ * x * t * (t - 1) ^ 2 = 0 := by linarith only [hmul]
  have hv : t = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hz).resolve_left (by positivity)))
  exact Real.exp_injective (hv.trans Real.exp_zero.symm)

private theorem separate {θ ν b : ℝ} (hθ : 0 < θ) (w : ℕ → ℝ) (hw : ∀ y, 0 < w y)
    (π : ℕ → Set.Icc (0 : ℝ) 1) (hπ : ∀ y, (π y : ℝ) < 1) (P : ℕ → ℕ → ℝ)
    (hp : ∀ x y, P x y = w y * (zinbMeasure (π y) θ (Real.exp (ν + b * y))).real {x}) :
    ∃ C D : ℕ → ℝ, ∀ x y : ℕ, 0 < x → Real.log (P x y) =
      C x + D y + x * Real.log (ratio θ (ν + b * y)) := by
  let c := fun k : ℕ => (ascPochhammer ℝ k).eval θ / k.factorial
  let m := fun y : ℕ => Real.exp (ν + b * y)
  let d := fun y => w y * (1 - (π y : ℝ)) * (θ / (θ + m y)) ^ θ
  refine ⟨fun k => Real.log (c k), fun y => Real.log (d y), ?_⟩
  intro x y hx
  have hm : 0 < m y := Real.exp_pos _
  have hc : 0 < c x := div_pos (ascPochhammer_pos x θ hθ) (by positivity)
  have hd : 0 < d y := mul_pos (mul_pos (hw y) (sub_pos.mpr (hπ y)))
    (Real.rpow_pos_of_pos (div_pos hθ (by positivity)) _)
  have hr : 0 < ratio θ (ν + b * y) := div_pos hm (add_pos hθ hm)
  have he : P x y = c x * d y * ratio θ (ν + b * y) ^ x := by
    rw [hp, zinbMeasure_real_singleton _ hθ hm.le, ite_eq_right hx.ne', zero_add]
    unfold c d ratio m negBinomialReal
    ring
  rw [he, Real.log_mul (mul_pos hc hd).ne' (pow_pos hr _).ne',
    Real.log_mul hc.ne' hd.ne', Real.log_pow]

private theorem slope {θ ν β : ℝ} (hθ : 0 < θ) (P : ℕ → ℕ → ℝ) (r : ℕ → ℝ)
    (h₁ : ∃ C D : ℕ → ℝ, ∀ x y : ℕ, 0 < x → Real.log (P x y) =
      C x + D y + x * Real.log (ratio θ (ν + β * y)))
    (h₂ : ∃ A B : ℕ → ℝ, ∀ y x : ℕ, 0 < y → Real.log (P x y) = A y + B x + y * r x) :
    β = 0 := by
  obtain ⟨C, D, hc⟩ := h₁
  obtain ⟨A, B, ha⟩ := h₂
  have he (y : ℕ) (hy : 0 < y) :=
    congrArg₂ (· - ·) ((hc 2 y (by decide)).symm.trans (ha y 2 hy))
      ((hc 1 y (by decide)).symm.trans (ha y 1 hy))
  have e1 := he 1 (by decide)
  have e2 := he 2 (by decide)
  have e3 := he 3 (by decide)
  norm_num at e1 e2 e3
  apply rigid (u := ν) hθ
  linarith only [e1, e2, e3]

/-- **Log-mean slopes of compatible zero-inflated negative binomial conditionals.**
Fix two count coordinates and the values of any other conditioning variables. Let $P(x,y)$
be a real table on pairs of natural numbers. Suppose it has both factorizations

$$
P(x,y)=w(y)f_1(x\mid y)=v(x)f_2(y\mid x)
$$

with strictly positive weights $w,v$. Here $f_1$ and $f_2$ are zero-inflated negative binomial
masses with respective positive finite sizes $\theta,\phi$, constant in the conditioning
counts. The negative binomial means are $\exp(\nu+\beta y)$ and $\exp(\eta+\delta x)$.
The extra masses assigned to zero have arbitrary mixing probabilities $\pi(y),\rho(x)$ in
$[0,1)$. Then $\beta=\delta=0$. No normalization of the weights is needed.

Source for the model: Nguyen et al. (2020), §3, arXiv:2011.12044 (not read; unverified). -/
public theorem zinb_compatible_slopes_eq_zero (P : ℕ → ℕ → ℝ) (θ φ ν η β δ : ℝ)
    (hθ : 0 < θ) (hφ : 0 < φ) (w v : ℕ → ℝ) (hw : ∀ y, 0 < w y) (hv : ∀ x, 0 < v x)
    (π ρ : ℕ → Set.Icc (0 : ℝ) 1) (hπ : ∀ y, (π y : ℝ) < 1) (hρ : ∀ x, (ρ x : ℝ) < 1)
    (hx : ∀ x y, P x y = w y * (zinbMeasure (π y) θ (Real.exp (ν + β * y))).real {x})
    (hy : ∀ x y, P x y = v x * (zinbMeasure (ρ x) φ (Real.exp (η + δ * x))).real {y}) :
    β = 0 ∧ δ = 0 := by
  have h₁ := separate (ν := ν) (b := β) hθ w hw π hπ P hx
  have h₂ := separate (ν := η) (b := δ) hφ v hv ρ hρ (fun y x => P x y) (fun y x => hy x y)
  exact ⟨slope hθ P (fun x => Real.log (ratio φ (η + δ * x))) h₁ h₂,
    slope hφ (fun y x => P x y) (fun y => Real.log (ratio θ (ν + β * y))) h₂ h₁⟩

end Domains.Biology.Omics
