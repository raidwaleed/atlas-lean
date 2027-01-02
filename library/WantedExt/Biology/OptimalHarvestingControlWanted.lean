/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib

@[expose] public section

open Function MeasureTheory Set
open scoped RealInnerProductSpace

namespace WantedExt.Biology.OptimalHarvestingControlWanted

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Existence of an optimal harvesting control.** Let $\Omega\subset\mathbb R^n$ be a
nonempty bounded domain of positive dimension with $C^2$ boundary and outward unit normal
$\eta$. Fix $0<H<1$, $0<c<2(1-H)$, $q>0$, and effort costs $B_1,B_2>0$. The admissible
efforts are the functions $h\in L^2(\Omega)$ with $0\le h\le H$ almost everywhere.

Let $K^*>0$ and $\Lambda$ be thresholds such that, whenever $K>K^*$, $\lambda>0$, and
$\lambda>\Lambda(K)$, each admissible effort has a unique positive state $u_h$. This state
belongs to $H^1(\Omega)$ and is positive almost everywhere in $\Omega$. Write
$f_h(u)=u-u^2/K-c\,u^2/(1+u^2)-hu$. For every $v\in H^1(\Omega)$ the product
$f_h(u_h)v$ is integrable and the weak Robin equation is
$$\int_\Omega \nabla u_h\cdot\nabla v\,dx
  +q\int_{\partial\Omega}(\operatorname{Tr}u_h)(\operatorname{Tr}v)\,dS
  =\lambda\int_\Omega f_h(u_h)v\,dx.$$
Here the gradients are weak gradients, and the boundary values are Sobolev traces
with respect to surface area $dS$. In this regime some admissible
effort maximizes $\int_\Omega h u_h\,dx-\int_\Omega (B_1+B_2h)h\,dx$.

Mohan Mallick, Ardra A and Sarath Sasi, “Optimal harvesting for a logistic model with
grazing,” arXiv:2401.07264 (2024), Theorem 1.2. -/
theorem_wanted exists_optimal_harvesting_control
    (_hn : 0 < n) (Ω : Set E) (η : E → E)
    (_hopen : IsOpen Ω) (_hconn : IsConnected Ω) (_hbounded : Bornology.IsBounded Ω)
    (_hboundary : ∀ x ∈ frontier Ω, ‖η x‖ = 1 ∧
      ∃ V : Set E, IsOpen V ∧ x ∈ V ∧
        ∃ ρ : E → ℝ, ContDiffOn ℝ 2 ρ V ∧ ρ x = 0 ∧
          (∀ y ∈ V, y ∈ Ω ↔ ρ y < 0) ∧
          ∃ a : ℝ, 0 < a ∧ gradient ρ x = a • η x)
    (H c q B₁ B₂ : ℝ) (_hHpos : 0 < H) (_hHlt : H < 1)
    (_hcpos : 0 < c) (_hcsmall : c < 2 * (1 - H)) (_hq : 0 < q)
    (_hB₁ : 0 < B₁) (_hB₂ : 0 < B₂)
    (Kcrit : ℝ) (_hcrit : 0 < Kcrit) (Λ : ℝ → ℝ) :
    let μ : Measure E := volume.restrict Ω
    let U : Set (Lp ℝ 2 μ) := {h | ∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ H}
    -- Interior tests identify the weak gradient g; tests crossing the boundary identify the
    -- trace t.
    let green (σ : Measure E) (w : E → ℝ) (g : E → E) (t : E → ℝ) : Prop :=
      ∀ φ : E → ℝ, ContDiff ℝ 1 φ → IsCompact (tsupport φ) → ∀ e : E,
        (∫ x, w x * (fderiv ℝ φ x) e + φ x * ⟪g x, e⟫ ∂μ) =
          ∫ x, φ x * t x * ⟪η x, e⟫ ∂σ
    -- The flux formula for the constant function one characterizes ordinary boundary area.
    let surface (σ : Measure E) : Prop :=
      σ ((frontier Ω)ᶜ) = 0 ∧ σ univ < ⊤ ∧
        green σ (fun _ => 1) (fun _ => 0) (fun _ => 1)
    let state (k l : ℝ) (h u : Lp ℝ 2 μ) : Prop :=
      let f : E → ℝ := fun x =>
        u x - (u x) ^ 2 / k - c * (u x) ^ 2 / (1 + (u x) ^ 2) - h x * u x
      (∀ᵐ x ∂μ, 0 < u x) ∧
        ∃ σ : Measure E, surface σ ∧
          ∃ (g : Lp E 2 μ) (t : Lp ℝ 2 σ),
            green σ (fun x => u x) (fun x => g x) (fun x => t x) ∧
              ∀ (v : Lp ℝ 2 μ) (d : Lp E 2 μ) (s : Lp ℝ 2 σ),
                green σ (fun x => v x) (fun x => d x) (fun x => s x) →
                Integrable (fun x => f x * v x) μ ∧
                  (∫ x, ⟪g x, d x⟫ ∂μ) + q * (∫ x, t x * s x ∂σ) =
                    l * (∫ x, f x * v x ∂μ)
    let J (h u : Lp ℝ 2 μ) : ℝ :=
      (∫ x, h x * u x ∂μ) - (∫ x, (B₁ + B₂ * h x) * h x ∂μ)
    ∀ (_hthreshold : ∀ k l : ℝ, Kcrit < k → 0 < l → Λ k < l →
        ∀ h ∈ U, ∃! u : Lp ℝ 2 μ, state k l h u)
      (K lam : ℝ) (_hK : Kcrit < K) (_hlam : 0 < lam) (_hlarge : Λ K < lam),
      ∃ hOpt ∈ U, ∃ uOpt : Lp ℝ 2 μ, state K lam hOpt uOpt ∧
        ∀ h ∈ U, ∀ u : Lp ℝ 2 μ, state K lam h u → J h u ≤ J hOpt uOpt

end WantedExt.Biology.OptimalHarvestingControlWanted
