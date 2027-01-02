/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.ThreeStageHIV
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

noncomputable section

namespace WantedExt.Biology.ThreeStageHIVGlobalAttractorWanted

open Filter MeasureTheory
open scoped NNReal ENNReal
open Domains.Biology.Epidemiology.ThreeStageHIV (Phase)

local notation "ν" => (volume.restrict (Set.Ioi (0 : ℝ)))
local notation "AgeL1" => (Lp ℝ 1 ν)

/-- **Global attractor of the three-stage HIV model.** Suppose recruitment and natural
mortality are positive, the relative infectivities satisfy $\varepsilon>0$ and
$\delta\ge 0$, and the rates are nonnegative and essentially bounded, with
$d_j\ge\mu$ almost everywhere. Infectivity and the two progression rates have
Lipschitz representatives positive on open intervals arbitrarily far out in stage age.

On the nonnegative population states the model generates a unique strongly continuous
semiflow. Each orbit is the unique mild solution from its initial state and satisfies
the characteristic formula with the model's own boundary inflows. In the mild
equation it is $\int_0^t i_j(s)\,ds$ that has an integrable age derivative and whose
trace is the integrated inflow; no trace of an arbitrary initial density is required.
Incidence at the empty state is zero. The semiflow is bounded dissipative and
asymptotically smooth, and has a nonempty compact invariant set attracting every
bounded set.

Mboya Ba, Ramsès Djidjou-Demasse, Mountaga Lam, and Jean-Jules Tewa,
“Optimal intervention strategies of staged progression HIV infections through an
age-structured model with probabilities of ART drop out,” arXiv:1911.06703v1 (2019),
Assumption 1.1, §2, equations (2.3)–(2.4), Theorem 2.1. -/
theorem_wanted existsUnique_threeStageHIV_semiflow
    (Λ μ ε δ : ℝ) (β γ₁ γ₂ : ℝ → ℝ) (d : Fin 3 → ℝ → ℝ)
    (_hΛ : 0 < Λ) (_hμ : 0 < μ) (_hε : 0 < ε) (_hδ : 0 ≤ δ)
    (_hd : ∀ j : Fin 3, MemLp (d j) ⊤ ν ∧ (∀ᵐ a ∂ν, μ ≤ d j a))
    (_hrates : ∀ f ∈ ([β, γ₁, γ₂] : List (ℝ → ℝ)),
      MemLp f ⊤ ν ∧ (∀ᵐ a ∂ν, 0 ≤ f a) ∧
        ∃ (g : ℝ → ℝ) (K : ℝ≥0), f =ᵐ[ν] g ∧
          LipschitzOnWith K g (Set.Ioi (0 : ℝ)) ∧
          ∀ a : ℝ, 0 < a → ∃ l r : ℝ, a < l ∧ l < r ∧
            ∀ z ∈ Set.Ioo l r, 0 < g z) :
    let population : Phase → ℝ := fun x =>
      x.val.1 + (∫ a, x.val.2 0 a + x.val.2 1 a + x.val.2 2 a ∂ν)
    let inflow : Phase → Fin 3 → ℝ := fun x j =>
      if j = 0 then
        (x.val.1 / population x) *
          (∫ a, β a * (x.val.2 0 a + ε * x.val.2 1 a + δ * x.val.2 2 a) ∂ν)
      else if j = 1 then
        ∫ a, γ₁ a * x.val.2 0 a ∂ν
      else
        ∫ a, γ₂ a * x.val.2 1 a ∂ν
    let loss : Fin 3 → ℝ → ℝ := fun j a =>
      d j a + (if j = 0 then γ₁ a else if j = 1 then γ₂ a else 0)
    let survival : Fin 3 → ℝ → ℝ → ℝ := fun j l r =>
      Real.exp (-(∫ a in Set.Ioc l r, loss j a))
    let mild : Phase → (ℝ≥0 → Phase) → Prop := fun x u =>
      let v : ℝ → Phase := fun s => u s.toNNReal
      Continuous u ∧ u 0 = x ∧
        ∀ t : ℝ≥0,
          (u t).val.1 = x.val.1 +
            (∫ s in Set.Ioc (0 : ℝ) (t : ℝ), Λ - μ * (v s).val.1 - inflow (v s) 0) ∧
          ∀ j : Fin 3,
            let U : AgeL1 := ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), (v s).val.2 j
            let B : ℝ := ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), inflow (v s) j
            ∃ w : AgeL1,
              (∀ᵐ a ∂ν, U a = B + (∫ r in Set.Ioc (0 : ℝ) a, w r)) ∧
              (∀ᵐ a ∂ν, (u t).val.2 j a = x.val.2 j a - w a - loss j a * U a)
    let attracts : (ℝ≥0 → Phase → Phase) → Set Phase → Set Phase → Prop :=
      fun Φ E K => ∀ r : ℝ, 0 < r → ∃ T : ℝ≥0, ∀ t ≥ T,
        ∀ x ∈ E, ∃ y ∈ K, dist (Φ t x) y < r
    ∃! Φ : ℝ≥0 → Phase → Phase,
      (∀ x : Phase, Φ 0 x = x) ∧
      (∀ (s t : ℝ≥0) (x : Phase), Φ (s + t) x = Φ s (Φ t x)) ∧
      Continuous (fun z : ℝ≥0 × Phase => Φ z.1 z.2) ∧
      (∀ (x : Phase) (u : ℝ≥0 → Phase), mild x u ↔ u = (fun t => Φ t x)) ∧
      (∀ (x : Phase) (t : ℝ≥0) (j : Fin 3), ∀ᵐ a ∂ν,
        (Φ t x).val.2 j a =
          if a < (t : ℝ) then
            inflow (Φ ((t : ℝ) - a).toNNReal x) j * survival j 0 a
          else
            x.val.2 j (a - (t : ℝ)) * survival j (a - (t : ℝ)) a) ∧
      (∃ D : Set Phase, Bornology.IsBounded D ∧
        ∀ E : Set Phase, Bornology.IsBounded E →
          ∃ T : ℝ≥0, ∀ t ≥ T, Set.MapsTo (Φ t) E D) ∧
      (∀ E : Set Phase, E.Nonempty → IsClosed E → Bornology.IsBounded E →
        (∀ t : ℝ≥0, Set.MapsTo (Φ t) E E) →
          ∃ K : Set Phase, K.Nonempty ∧ IsCompact K ∧ K ⊆ E ∧ attracts Φ E K) ∧
      (∃ A : Set Phase, A.Nonempty ∧ IsCompact A ∧
        (∀ t : ℝ≥0, (Φ t) '' A = A) ∧
        ∀ E : Set Phase, Bornology.IsBounded E → attracts Φ E A)

end WantedExt.Biology.ThreeStageHIVGlobalAttractorWanted
