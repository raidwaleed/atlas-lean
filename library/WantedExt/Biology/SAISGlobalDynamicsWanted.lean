/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

namespace WantedExt.Biology.SAISGlobalDynamicsWanted

open Filter Set
open scoped Topology

/-- **Global dynamics of SAIS without awareness decay.** Consider the forward mean-field
system $\dot s=(1-s-a)(\delta-(\kappa+\beta)s)$,
$\dot a=(1-s-a)(\kappa s-\beta_a a)$ on the triangle
$R=\{(s,a)\mid s\ge 0,\ a\ge 0,\ s+a\le 1\}$. The infection, awareness and recovery
rates are positive, and $\beta_a<\beta$ means that awareness reduces susceptibility.
Every point of the disease-free edge $L=\{(u,1-u)\mid 0\le u\le 1\}$ is an equilibrium.

If $\beta\le\delta$, each trajectory starting in $R\setminus L$ converges to a point
of $L$, with $s+a$ strictly increasing to $1$.

If $\beta_a<\delta<\beta$, let $s_0^*=\frac{\delta-\beta_a}{\beta-\beta_a}$ and
$\kappa^*=\frac{\beta_a(\beta-\delta)}{\delta-\beta_a}$. On $L$, the equilibria with
$s>s_0^*$ are unstable and those with $s<s_0^*$ are Lyapunov stable relative to $R$.
For $\kappa\ge\kappa^*$, each trajectory starting in $R\setminus L$ converges to
$(u,1-u)$ with $0\le u\le s_0^*$. For $\kappa<\kappa^*$, the endemic equilibrium
$E(\kappa)=\bigl(\frac{\delta}{\kappa+\beta},
\frac{\kappa\delta}{\beta_a(\kappa+\beta)}\bigr)$ attracts every such trajectory
with $a(0)<1-s_0^*$. This branch tends to $(s_0^*,1-s_0^*)$ as $\kappa$ increases
to $\kappa^*$ and equals that point at $\kappa^*$.

If $\delta<\beta_a<\beta$, $E(\kappa)$ is Lyapunov stable relative to $R\setminus L$
and attracts every trajectory starting there.

Source: David Juher, Istvan Z. Kiss and Joan Saldana, “Analysis of an epidemic model
with awareness decay on regular random networks”, arXiv:1406.3075v2, Theorem 4.2
and its proof. -/
theorem_wanted globalDynamicsWithoutAwarenessDecay
    (β βa κ δ : ℝ) (_hβ : 0 < β) (_hβa : 0 < βa) (_hκ : 0 < κ)
    (_hδ : 0 < δ) (_hReduced : βa < β) :
    let R : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
    let infectedRegion : Set (ℝ × ℝ) := {p | p ∈ R ∧ p.1 + p.2 < 1}
    let edge : ℝ → ℝ × ℝ := fun u => (u, 1 - u)
    let vectorField : (ℝ × ℝ) → ℝ × ℝ := fun p =>
      ((1 - p.1 - p.2) * (δ - (κ + β) * p.1),
       (1 - p.1 - p.2) * (κ * p.1 - βa * p.2))
    let solves : (ℝ → ℝ × ℝ) → Prop := fun x =>
      ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x (vectorField (x t)) (Ici 0) t
    let insideTraj : (ℝ → ℝ × ℝ) → Prop := fun x =>
      solves x ∧ x 0 ∈ infectedRegion
    let isEndemic : (ℝ × ℝ) → Prop := fun p =>
      p ∈ infectedRegion ∧ vectorField p = (0, 0)
    let stableOn : Set (ℝ × ℝ) → (ℝ × ℝ) → Prop := fun D p =>
      ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
        ∀ x : ℝ → ℝ × ℝ, solves x → x 0 ∈ D → dist (x 0) p < η →
          ∀ t : ℝ, 0 ≤ t → dist (x t) p < ε
    let sStar := (δ - βa) / (β - βa)
    let κStar := βa * (β - δ) / (δ - βa)
    let E : ℝ → ℝ × ℝ := fun q =>
      (δ / (q + β), (q * δ) / (βa * (q + β)))
    (∀ u ∈ Icc (0 : ℝ) 1, edge u ∈ R ∧ vectorField (edge u) = (0, 0)) ∧
    (β ≤ δ →
      ∀ x, insideTraj x →
        (∃ u ∈ Icc (0 : ℝ) 1, Tendsto x atTop (𝓝 (edge u))) ∧
        StrictMonoOn (fun t : ℝ => (x t).1 + (x t).2) (Ici 0) ∧
        Tendsto (fun t : ℝ => (x t).1 + (x t).2) atTop (𝓝 1)) ∧
    (βa < δ ∧ δ < β →
      0 < sStar ∧ sStar < 1 ∧
      (∀ u ∈ Icc (0 : ℝ) 1, sStar < u → ¬ stableOn R (edge u)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, u < sStar → stableOn R (edge u)) ∧
      (κStar ≤ κ →
        ∀ x, insideTraj x →
          ∃ u ∈ Icc (0 : ℝ) sStar, Tendsto x atTop (𝓝 (edge u))) ∧
      E κStar = edge sStar ∧
      Tendsto E (𝓝[<] κStar) (𝓝 (edge sStar)) ∧
      (κ < κStar →
        isEndemic (E κ) ∧
        ∀ x, insideTraj x → (x 0).2 < 1 - sStar →
          Tendsto x atTop (𝓝 (E κ)))) ∧
    (δ < βa →
      isEndemic (E κ) ∧ stableOn infectedRegion (E κ) ∧
      ∀ x, insideTraj x → Tendsto x atTop (𝓝 (E κ)))

end WantedExt.Biology.SAISGlobalDynamicsWanted
