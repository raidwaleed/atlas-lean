/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

public section

namespace WantedExt.Biology.OptimalAMRPreventiveControlWanted

open MeasureTheory

/-- **Existence of an optimal AMR preventive control.** In the dimensional model for
sensitive and resistant populations, suppose all parameters and cost coefficients are
positive, $\beta_R\leq\beta_S$, and $T>0$. Start at a nonnegative, nonzero equilibrium
for constant efficacies in $[0,1]^2$, and leave the terminal state free. Some measurable
control $h:[0,T]\to[0,1]^2$ and its state minimize
$J[h]=\int_0^T[cR+(w_1+w_2h_1)h_1+(b_1+b_2h_2)h_2]\,dt$.

For every minimizing pair, write $F$ for the state velocity, $L$ for the running cost,
and $H=L+\lambda\cdot F$. There is an absolutely continuous adjoint with
$\lambda(T)=0$ and $\dot\lambda=-\nabla_{(S,R)}H$ almost everywhere. Almost everywhere
the control minimizes $H$ over $[0,1]^2$: writing $\delta=\lambda_2-\lambda_1$ and
$P(z)=\max(0,\min(1,z))$, its entries are
$P((\delta\bar q\Lambda S-w_1)/(2w_2))$ and $P((\delta aRS-b_1)/(2b_2))$.

Source: Alissen Peterson, Jhoana P. Romero-Leiton, Pablo Aguirre, Kamal R. Acharya,
and Bouchra Nasri, “Assessing the impact of mutations and horizontal gene transfer on
the AMR control: a mathematical model”, arXiv:2302.02280 (2023), §4, Theorem 4. -/
theorem_wanted exists_optimal_preventive_control
    (K βS βR Λ α γ q a T c w₁ w₂ b₁ b₂ S₀ R₀ : ℝ)
    (_hK : 0 < K) (_hβS : 0 < βS) (_hβR : 0 < βR) (_hβ : βR ≤ βS)
    (_hΛ : 0 < Λ) (_hα : 0 < α) (_hγ : 0 < γ) (_hq : 0 < q) (_ha : 0 < a)
    (_hT : 0 < T) (_hc : 0 < c) (_hw₁ : 0 < w₁) (_hw₂ : 0 < w₂)
    (_hb₁ : 0 < b₁) (_hb₂ : 0 < b₂)
    (_hS₀ : 0 ≤ S₀) (_hR₀ : 0 ≤ R₀) (_hne : 0 < S₀ + R₀) :
    let I : Set ℝ := Set.Icc 0 T
    let U : Set (ℝ × ℝ) := Set.prod (Set.Icc 0 1) (Set.Icc 0 1)
    let m (u : ℝ × ℝ) : ℝ := (1 - u.1) * q * Λ
    let k (u : ℝ × ℝ) : ℝ := (1 - u.2) * a
    let F (x u : ℝ × ℝ) : ℝ × ℝ :=
      let growth := 1 - (x.1 + x.2) / K
      let flow := (m u + k u * x.2) * x.1
      (βS * x.1 * growth - (α * Λ + γ) * x.1 - flow,
       βR * x.2 * growth + flow - γ * x.2)
    let L (x u : ℝ × ℝ) : ℝ :=
      c * x.2 + (w₁ + w₂ * u.1) * u.1 + (b₁ + b₂ * u.2) * u.2
    let H (x u p : ℝ × ℝ) : ℝ :=
      L x u + p.1 * (F x u).1 + p.2 * (F x u).2
    let gradH (x u p : ℝ × ℝ) : ℝ × ℝ :=
      (p.1 * (βS * (1 - (2 * x.1 + x.2) / K) - (α * Λ + γ))
         - p.2 * βR * x.2 / K + (p.2 - p.1) * (m u + k u * x.2),
       c - p.1 * βS * x.1 / K
         + p.2 * (βR * (1 - (x.1 + 2 * x.2) / K) - γ)
         + (p.2 - p.1) * k u * x.1)
    let feasible (h x : ℝ → ℝ × ℝ) : Prop :=
      AEMeasurable h (volume.restrict I) ∧
      (∀ t ∈ I, h t ∈ U) ∧
      IntegrableOn (fun t => F (x t) (h t)) I ∧
      (∀ t ∈ I, x t = (S₀, R₀) +
        (∫ s in Set.Icc (0 : ℝ) t, F (x s) (h s))) ∧
      IntegrableOn (fun t => L (x t) (h t)) I
    let J (h x : ℝ → ℝ × ℝ) : ℝ := ∫ t in I, L (x t) (h t)
    let optimal (h x : ℝ → ℝ × ℝ) : Prop :=
      feasible h x ∧ ∀ v y : ℝ → ℝ × ℝ, feasible v y → J h x ≤ J v y
    let clip (z : ℝ) : ℝ := max 0 (min 1 z)
    (∃ u₀ ∈ U, F (S₀, R₀) u₀ = (0, 0)) →
      (∃ h x : ℝ → ℝ × ℝ, optimal h x) ∧
      ∀ h x : ℝ → ℝ × ℝ, optimal h x →
        ∃ p : ℝ → ℝ × ℝ,
          p T = (0, 0) ∧
          IntegrableOn (fun s => gradH (x s) (h s) (p s)) I ∧
          (∀ t ∈ I, p t =
            (∫ s in Set.Icc t T, gradH (x s) (h s) (p s))) ∧
          (∀ᵐ t ∂(volume.restrict I),
            (∀ v ∈ U, H (x t) (h t) (p t) ≤ H (x t) v (p t)) ∧
            h t =
              (clip ((((p t).2 - (p t).1) * q * Λ * (x t).1 - w₁) / (2 * w₂)),
               clip ((((p t).2 - (p t).1) * a * (x t).2 * (x t).1 - b₁) / (2 * b₂))))

end WantedExt.Biology.OptimalAMRPreventiveControlWanted
