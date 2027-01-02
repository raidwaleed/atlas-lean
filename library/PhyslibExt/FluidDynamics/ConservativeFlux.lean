/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Elasticity.WeakAndVirtualWork
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.Probability.Diffusion.KolmogorovEquations

/-!
# Conservative momentum balance with variable density and forcing

The outward current of each momentum component subtracts the corresponding traction.

## i. Overview

On an open space-time cylinder the mass and material momentum equations imply the local
balance used in `ControlVolumes.hasDerivAt_momentum_box`. We use its time-first coordinate
fields and `ControlVolumes.momentumFlux`. Only spatial derivatives of stress enter.

## ii. Key results

- `FluidDynamics.ConservativeFlux.component_momentum_current`: the forced balance and the
  pressure and viscous parts of its current.

## iii. Table of contents

- A. Local transport identity
- B. Momentum current on an open cylinder

## iv. References

- [H. Lamb, *Hydrodynamics* (6th ed., Dover reprint, 1945)][lamb1945hydrodynamics]
  (not read; unverified).
- G. I. Ogilvie, *Astrophysical fluid dynamics*, J. Plasma Phys. 82 (2016), 205820301,
  §4.6, (4.44)–(4.45), p. 26 (not read; unverified).
-/

open ControlVolumes (momentumFlux)
open Elasticity (IsSymmetricStress traction)
open Elasticity.WeakAndVirtualWork (stressDivergence)
open MathlibExt.Probability.FokkerPlanck (divergence pderiv pderiv_mul pderiv_sub)

namespace FluidDynamics.ConservativeFlux

local notation "X" => Fin 3 → ℝ
local notation "Stress" => Matrix (Fin 3) (Fin 3) ℝ

/-! ## A. Local transport identity -/

private lemma momentum_balance_at {ρ : ℝ → X → ℝ} {u : ℝ → X → X} {σ : X → Stress}
    {t : ℝ} {x : X} {i : Fin 3} {f : ℝ}
    (hρ : DifferentiableAt ℝ (Function.uncurry ρ) (t, x))
    (hu : DifferentiableAt ℝ (Function.uncurry u) (t, x))
    (hσ : ∀ j, DifferentiableAt ℝ (fun y => σ y i j) x)
    (hmass : deriv (fun s => ρ s x) t + divergence (fun y j => ρ t y * u t y j) x = 0)
    (hmom : ρ t x * (deriv (fun s => u s x i) t +
      ∑ j, u t x j * pderiv j (fun y => u t y i) x) = f + stressDivergence σ x i) :
    deriv (fun s => ρ s x * u s x i) t + divergence (momentumFlux (ρ t) (u t) σ i) x = f := by
  have hρt : DifferentiableAt ℝ (fun s => ρ s x) t :=
    hρ.comp (f := fun s => (s, x)) t (differentiableAt_id.prodMk (differentiableAt_const x))
  have hρx : DifferentiableAt ℝ (ρ t) x :=
    hρ.comp (f := fun y => (t, y)) x ((differentiableAt_const t).prodMk differentiableAt_id)
  have hut : DifferentiableAt ℝ (fun s => u s x i) t :=
    (differentiableAt_pi.mp hu i).comp (f := fun s => (s, x)) t
      (differentiableAt_id.prodMk (differentiableAt_const x))
  have hux (j) : DifferentiableAt ℝ (fun y => u t y j) x :=
    (differentiableAt_pi.mp hu j).comp (f := fun y => (t, y)) x
      ((differentiableAt_const t).prodMk differentiableAt_id)
  have hflux (j : Fin 3) : pderiv j (fun y => momentumFlux (ρ t) (u t) σ i y j) x =
      u t x i * pderiv j (fun y => ρ t y * u t y j) x +
        ρ t x * (u t x j * pderiv j (fun y => u t y i) x) - pderiv j (fun y => σ y i j) x := by
    have he : (fun y => momentumFlux (ρ t) (u t) σ i y j) =
        fun y => ρ t y * u t y j * u t y i - σ y i j := by
      funext y
      simp only [momentumFlux, mul_right_comm]
    rw [he, pderiv_sub ((hρx.fun_mul (hux j)).fun_mul (hux i)) (hσ j),
      pderiv_mul (hρx.fun_mul (hux j)) (hux i)]
    ring
  rw [deriv_fun_mul hρt hut]
  simp only [stressDivergence, divergence, hflux, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum] at hmass hmom ⊢
  linear_combination u t x i * hmass + hmom

/-! ## B. Momentum current on an open cylinder -/

/-- **Conservative momentum balance with variable density and forcing.** On an open time
interval $I$ and an open spatial region $U$ in three dimensions, let the positive density $ρ$
and velocity $u$ be jointly $C^1$ and the specific body force $b$ continuous. Pressure $p$ and
viscous stress $τ$ are spatially $C^1$ at each time. The symmetric stress $σ=-p\,\mathrm{Id}+τ$
acts by traction $σn$ on a face with unit normal $n$, with the face index last.

Assume mass continuity $∂_tρ+∂_j(ρu_j)=0$ and the material equations
$ρ(∂_t u_i+u_j∂_j u_i)=ρb_i+∂_jσ_{ij}$, summing over $j$. Then each momentum component
satisfies $∂_t(ρu_i)+∂_jΠ_{ij}=ρb_i$. Its outward current has entries
$Π_{ij}=ρu_i u_j-σ_{ij}=ρu_i u_j+pδ_{ij}-τ_{ij}$, with $σ_{ij}$ the $i$th traction component
on a face normal to $e_j$. Zero viscous stress gives the pressure-only Euler flux.

The balance is derived here without a constitutive law. The local identity does not require
positivity, continuity of $b$, symmetry of $σ$, or connectedness of $I$. These assumptions
are retained to specify the physical setting.

Source: [H. Lamb, *Hydrodynamics* (6th ed., Dover reprint, 1945, Arts. 5 (1) and 6, p. 3,
Art. 7 (5), p. 6, Art. 323, p. 572, Art. 325 (4), p. 573, Art. 326 (5)–(6), p. 574,
and Art. 328 (1), p. 576)][lamb1945hydrodynamics] (not read; unverified), for the material
laws, forces, and stress convention.

Source: G. I. Ogilvie, *Astrophysical fluid dynamics*, J. Plasma Phys. 82 (2016), 205820301,
§4.6, (4.44)–(4.45), p. 26 (not read; unverified), for the unforced flux convention. -/
public theorem component_momentum_current {I : Set ℝ} {U : Set X}
    (hI : IsOpen I) (_hinterval : Set.OrdConnected I) (hU : IsOpen U)
    (ρ p : ℝ → X → ℝ) (u b : ℝ → X → X) (τ : ℝ → X → Stress)
    (_hpos : ∀ t ∈ I, ∀ x ∈ U, 0 < ρ t x)
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ) (I ×ˢ U))
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ U))
    (_hb : ContinuousOn (Function.uncurry b) (I ×ˢ U))
    (hp : ∀ t ∈ I, ContDiffOn ℝ 1 (p t) U)
    (hτ : ∀ t ∈ I, ∀ i j, ContDiffOn ℝ 1 (fun x => τ t x i j) U)
    (hmass : ∀ t ∈ I, ∀ x ∈ U,
      deriv (fun s => ρ s x) t + divergence (fun y j => ρ t y * u t y j) x = 0) :
    let σ := fun t x => (-p t x) • (1 : Stress) + τ t x
    let J := fun t i => momentumFlux (ρ t) (u t) (σ t) i
    ∀ _hsym : (∀ t ∈ I, ∀ x ∈ U, IsSymmetricStress (σ t x)),
    (∀ t ∈ I, ∀ x ∈ U, ∀ i, ρ t x * (deriv (fun s => u s x i) t +
      ∑ j, u t x j * pderiv j (fun y => u t y i) x) =
        ρ t x * b t x i + stressDivergence (σ t) x i) →
    ∀ t ∈ I, ∀ x ∈ U, ∀ i,
      deriv (fun s => ρ s x * u s x i) t + divergence (J t i) x = ρ t x * b t x i ∧
      ∀ j, traction (σ t x) (Pi.single j 1) i = σ t x i j ∧
        J t i x j = ρ t x * u t x i * u t x j - σ t x i j ∧
        J t i x j = ρ t x * u t x i * u t x j + p t x * (if i = j then 1 else 0) - τ t x i j ∧
        (τ t x = 0 → J t i x j = ρ t x * u t x i * u t x j + p t x * (if i = j then 1 else 0)) := by
  intro σ J _hsym hmom t ht x hx i
  constructor
  · have htx := (hI.prod hU).mem_nhds (show (t, x) ∈ I ×ˢ U from ⟨ht, hx⟩)
    have hσ (j) : DifferentiableAt ℝ (fun y => σ t y i j) x :=
      (((hp t ht).contDiffAt (hU.mem_nhds hx)).differentiableAt_one.neg.mul_const
        ((1 : Stress) i j)).add ((hτ t ht i j).contDiffAt (hU.mem_nhds hx)).differentiableAt_one
    exact momentum_balance_at (hρ.contDiffAt htx).differentiableAt_one
      (hu.contDiffAt htx).differentiableAt_one hσ (hmass t ht x hx) (hmom t ht x hx i)
  · intro j
    have hJ : J t i x j = ρ t x * u t x i * u t x j +
        p t x * (if i = j then 1 else 0) - τ t x i j := by
      simp only [J, momentumFlux, σ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply]
      ring
    refine ⟨?_, rfl, hJ, fun h => ?_⟩
    · rw [traction, Matrix.mulVec_single_one, Matrix.col_apply]
    · simp [hJ, h]

end FluidDynamics.ConservativeFlux
