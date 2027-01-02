/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib

public section

namespace WantedExt.Biology.AMRMutationTransferEquilibriaWanted

/-- **Equilibria of the AMR mutation–transfer model.** Assume
$\beta_s\ge\beta_r\ge0$, $\alpha\ge0$, $\gamma>0$, $q>0$, and constant
efficacies $h_1,h_2\in[0,1]$. Write $D=\alpha+\gamma+q(1-h_1)$,
$R_s=\beta_s/D$, $R_r=\beta_r/\gamma$, $h_s=(1-h_2)/D$,
$h_{r1}=(1-h_1)/\gamma$, and $h_{r2}=(1-h_2)/\gamma$.

In the triangle $\Omega=\{(x,y):x\ge0,\ y\ge0,\ x+y\le1\}$, the origin is
always an equilibrium. A resistant-only equilibrium exists exactly when
$R_r>1$, and then it is $(0,(R_r-1)/R_r)$. Every coexistence equilibrium
has $R_s>1$ and lies on the line
$x=X(y)=(R_s-1)/R_s-((R_s+h_s)/R_s)y$.

Set $a_2=h_{r2}(R_s+h_s)-h_sR_r$,
$a_1=h_{r2}(R_s-1)-h_{r1}q(R_s+h_s)+R_r-R_s$, and
$a_0=h_{r1}q(R_s-1)$. If $R_s>1$ and $0<h_1,h_2<1$, the polynomial
$-a_2y^2+a_1y+a_0$ has exactly one positive root,
$Y=(a_1+\sqrt{a_1^2+4a_2a_0})/(2a_2)$. Every coexistence equilibrium then
has $y=Y$. If also $R_r(h_s+1)<h_s+R_s$, the point $(X(Y),Y)$ is a
coexistence equilibrium in $\Omega$.

For $R_s>1$, the following are also sufficient for coexistence: $h_1=1$,
$h_2<1$, $a_1>0$, and $R_r(h_s+1)<h_s+R_s$; or $h_1<1$, $h_2=1$, and
$R_r<R_s$; or $h_1=h_2=1$ and $R_r=R_s$. Here $\Omega$ specifies
feasibility; its forward invariance is not an equilibrium claim.

Source: Alissen Peterson, Jhoana P. Romero-Leiton, Pablo Aguirre, Kamal R.
Acharya, and Bouchra Nasri, “Assessing the impact of mutations and horizontal
gene transfer on the AMR control: a mathematical model,” arXiv:2302.02280
(2023), Section 3, Theorem 2, and Section 3.1. -/
theorem_wanted mutationTransfer_equilibria
    (βs βr α γ q h₁ h₂ : ℝ)
    (_hβr : 0 ≤ βr) (_hβ : βr ≤ βs) (_hα : 0 ≤ α) (_hγ : 0 < γ) (_hq : 0 < q)
    (_hh₁ : h₁ ∈ Set.Icc (0 : ℝ) 1) (_hh₂ : h₂ ∈ Set.Icc (0 : ℝ) 1) :
    let D := α + γ + q * (1 - h₁)
    let Rr := βr / γ
    let Rs := βs / D
    let hs := (1 - h₂) / D
    let hr₁ := (1 - h₁) / γ
    let hr₂ := (1 - h₂) / γ
    let a₂ := hr₂ * (Rs + hs) - hs * Rr
    let a₁ := hr₂ * (Rs - 1) - hr₁ * q * (Rs + hs) + Rr - Rs
    let a₀ := hr₁ * q * (Rs - 1)
    let X (y : ℝ) := (Rs - 1) / Rs - ((Rs + hs) / Rs) * y
    let poly (y : ℝ) := -a₂ * y ^ 2 + a₁ * y + a₀
    let Y := (a₁ + Real.sqrt (a₁ ^ 2 + 4 * a₂ * a₀)) / (2 * a₂)
    let inΩ (x y : ℝ) : Prop := 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1
    let stationary (x y : ℝ) : Prop :=
      βs * x * (1 - (x + y)) - (α + γ) * x - (1 - h₁) * q * x -
        (1 - h₂) * x * y = 0 ∧
      βr * y * (1 - (x + y)) + (1 - h₁) * q * x + (1 - h₂) * x * y -
        γ * y = 0
    let coexist (x y : ℝ) : Prop := 0 < x ∧ 0 < y ∧ inΩ x y ∧ stationary x y
    (inΩ 0 0 ∧ stationary 0 0) ∧
    (∀ y : ℝ, (0 < y ∧ inΩ 0 y ∧ stationary 0 y) ↔
      1 < Rr ∧ y = (Rr - 1) / Rr) ∧
    (∀ x y : ℝ, coexist x y → 1 < Rs ∧ x = X y) ∧
    (1 < Rs → 0 < h₁ → h₁ < 1 → 0 < h₂ → h₂ < 1 →
      (∀ y : ℝ, (0 < y ∧ poly y = 0) ↔ y = Y) ∧
      (∀ x y : ℝ, coexist x y → y = Y) ∧
      (Rr * (hs + 1) < hs + Rs → coexist (X Y) Y)) ∧
    (1 < Rs →
      ((h₁ = 1 ∧ h₂ < 1 ∧ 0 < a₁ ∧ Rr * (hs + 1) < hs + Rs) ∨
       (h₁ < 1 ∧ h₂ = 1 ∧ Rr < Rs) ∨
       (h₁ = 1 ∧ h₂ = 1 ∧ Rr = Rs)) →
      ∃ x y : ℝ, coexist x y)

end WantedExt.Biology.AMRMutationTransferEquilibriaWanted
