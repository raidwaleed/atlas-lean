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

namespace WantedExt.Biology.ThreeStageHIVEquilibriaWanted

open MeasureTheory
open scoped BigOperators Interval NNReal

/-- **Equilibria of a three-stage HIV model.** Let $\Lambda,\mu,\varepsilon>0$ and
$\delta\geq 0$. The infectivity and progression rates are nonnegative and essentially
bounded, are Lipschitz on sets of full measure in $(0,\infty)$, and are positive on an
open interval in every age tail. The essentially bounded death rates satisfy
$d_j\geq\mu$ almost everywhere. Put $\gamma_3=0$ and define
$D_j(a)=\exp(-\int_0^a(\gamma_j(s)+d_j(s))\,ds)$,
$\Omega_j=\int_0^\infty\beta(a)D_j(a)\,da$, and
$\Gamma_j=\int_0^\infty\gamma_j(a)D_j(a)\,da$ for $j=1,2$ in the last formula.

An equilibrium is a nonnegative constant mild solution with susceptible count $S$
and infected profile $i\in L^1((0,\infty);\mathbb R^3)$. The identically zero
boundary-state coordinate is suppressed. If $B_j$ is the influx into stage $j$,
the integrated profile $t i_j$ has an integrable weak derivative
$-(\gamma_j+d_j)t i_j$ and trace $tB_j$ at zero. The first influx uses the susceptible
fraction of the total population.

For $\mathcal R_0=\Omega_1+\varepsilon\Omega_2\Gamma_1+
\delta\Omega_3\Gamma_1\Gamma_2$, the disease-free state $(\Lambda/\mu,0)$ is always
an equilibrium and is the only one if $\mathcal R_0\leq 1$. If $\mathcal R_0>1$,
there is exactly one other equilibrium. Writing
$(w_1,w_2,w_3)=(1,\Gamma_1,\Gamma_1\Gamma_2)$,
$\bar D=\sum_{j=1}^3 w_j\int_0^\infty D_j(a)\,da$, and
$I_0^*=\Lambda(\mathcal R_0-1)/(\mu\bar D+\mathcal R_0-1)$, its coordinates are
$S^*=I_0^*\bar D/(\mathcal R_0-1)$ and $i_j^*(a)=I_0^*w_jD_j(a)$ almost everywhere.

Source: Mboya Ba, Ramsès Djidjou-Demasse, Mountaga Lam and Jean-Jules Tewa,
“Optimal intervention strategies of staged progression HIV infections through an
age-structured model with probabilities of ART drop out,” arXiv:1911.06703v1,
equation (1.1), Assumption 1.1, equation (2.3) and Theorem 2.1 (p. 6),
and Proposition 2.2 (p. 8). -/
theorem_wanted equilibria_of_three_stage_hiv
    (Λ μ ε δ : ℝ) (β γ₁ γ₂ : ℝ → ℝ) (d : Fin 3 → ℝ → ℝ)
    (_hΛ : 0 < Λ) (_hμ : 0 < μ) (_hε : 0 < ε) (_hδ : 0 ≤ δ) :
    let m : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
    let regular : (ℝ → ℝ) → Prop := fun f =>
      MemLp f ⊤ m ∧
      (∀ᵐ a ∂m, 0 ≤ f a) ∧
      (∃ (U : Set ℝ) (K : ℝ≥0), U ⊆ Set.Ioi 0 ∧
        (∀ᵐ a ∂m, a ∈ U) ∧ LipschitzOnWith K f U) ∧
      (∀ u : ℝ, 0 < u → ∃ v w : ℝ, u < v ∧ v < w ∧
        ∀ a ∈ Set.Ioo v w, 0 < f a)
    ∀ (_hβ : regular β) (_hγ₁ : regular γ₁) (_hγ₂ : regular γ₂)
      (_hd : ∀ j : Fin 3, MemLp (d j) ⊤ m ∧ (∀ᵐ a ∂m, μ ≤ d j a)),
      let γ : Fin 3 → ℝ → ℝ := ![γ₁, γ₂, fun _ => 0]
      let loss : Fin 3 → ℝ → ℝ := fun j a => γ j a + d j a
      let D : Fin 3 → ℝ → ℝ := fun j a =>
        Real.exp (-(∫ s in (0 : ℝ)..a, loss j s))
      let Ω : Fin 3 → ℝ := fun j => ∫ a, β a * D j a ∂m
      let Γ₁ : ℝ := ∫ a, γ₁ a * D 0 a ∂m
      let Γ₂ : ℝ := ∫ a, γ₂ a * D 1 a ∂m
      let R₀ := Ω 0 + ε * Ω 1 * Γ₁ + δ * Ω 2 * Γ₁ * Γ₂
      let State := ℝ × Lp (Fin 3 → ℝ) 1 m
      let equilibrium : State → Prop := fun x =>
        let S := x.1
        let i := x.2
        let P := S + (∫ a, i a 0 + i a 1 + i a 2 ∂m)
        let B : Fin 3 → ℝ :=
          ![S / P * (∫ a, β a * (i a 0 + ε * i a 1 + δ * i a 2) ∂m),
            (∫ a, γ₁ a * i a 0 ∂m),
            (∫ a, γ₂ a * i a 1 ∂m)]
        0 ≤ S ∧ (∀ j : Fin 3, ∀ᵐ a ∂m, 0 ≤ i a j) ∧
          ∀ t : ℝ, 0 ≤ t →
            S = S + t * (Λ - μ * S - B 0) ∧
            ∀ j : Fin 3,
              let q : ℝ → ℝ := fun a => -(loss j a * (t * i a j))
              Integrable q m ∧
                (∀ᵐ a ∂m, t * i a j = t * B j + (∫ s in (0 : ℝ)..a, q s))
      let E₀ : State := (Λ / μ, 0)
      equilibrium E₀ ∧
        (R₀ ≤ 1 → ∀ x : State, equilibrium x ↔ x = E₀) ∧
        (1 < R₀ →
          let w : Fin 3 → ℝ := ![1, Γ₁, Γ₁ * Γ₂]
          let Dbar : ℝ := ∑ j : Fin 3, w j * (∫ a, D j a ∂m)
          let Istar := Λ * (R₀ - 1) / (μ * Dbar + (R₀ - 1))
          ∃ E : State, E.2 ≠ 0 ∧
            E.1 = Istar * Dbar / (R₀ - 1) ∧
            (∀ j : Fin 3, ∀ᵐ a ∂m, E.2 a j = Istar * w j * D j a) ∧
            (∀ x : State, equilibrium x ↔ x = E₀ ∨ x = E))

end WantedExt.Biology.ThreeStageHIVEquilibriaWanted
