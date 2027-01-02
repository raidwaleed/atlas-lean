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

namespace WantedExt.Biology.BuruliUlcerMycolactoneBoundsWanted

open Filter MeasureTheory Set
open scoped BigOperators Topology

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Buruli ulcer system: bounds on mycolactone.** On a bounded smooth domain
$\Omega\subset\mathbb R^d$, let $(u,m,v,n)$ be a nonnegative classical solution
of the nondimensional no-flux system on its maximal interval $[0,T_{\max})$.
The rates are positive; the diffusion tensor is uniformly elliptic, is
$C^{2,\rho}$ in $\Omega$ for some $0<\rho<1$, and is continuous on
$\overline\Omega$. The nonnegative, boundary-compatible initial data have
$u_0\in W^{1,\infty}(\Omega)$ and $m_0,v_0,n_0\in W^{2,\infty}(\Omega)$.
Throughout the interval,
$|m(t,x)|\leq\|m_0\|_{L^\infty(\Omega)}+\delta/\lambda$, and there is a
single $C>0$ such that
$|\nabla m(t,x)|\leq C(\|\nabla m_0\|_{L^\infty(\Omega)}+1)$.
Here the spatial norms of the initial data are suprema over $\Omega$.
Source: S. Chettiparambil Mohanan, C. Surulescu and N. N. Pelen,
“Mathematical modeling of Buruli ulcer spread,” arXiv:2503.14230v1,
Section 2, assumption (A1), and Lemma 3.3. -/
theorem_wanted mycolactone_bounds
    (Ω : Set E) (D : Fin d → Fin d → E → ℝ)
    (γ₁ γ₂ δ lam β₁ β₂ γ : ℝ)
    (u₀ m₀ v₀ n₀ : E → ℝ) (T : WithTop ℝ)
    (u m v n : ℝ → E → ℝ)
    (_hDomain : IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω)
    (_hTime : 0 < T)
    (_hRates : 0 < γ₁ ∧ 0 < γ₂ ∧ 0 < δ ∧ 0 < lam ∧
      0 < β₁ ∧ 0 < β₂ ∧ 0 < γ)
    (_hData : ∀ x ∈ Ω, 0 ≤ u₀ x ∧ 0 ≤ m₀ x ∧ 0 ≤ v₀ x ∧ 0 ≤ n₀ x) :
    let dx (i : Fin d) (f : E → ℝ) (x : E) : ℝ :=
      fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))
    -- A local defining function has a nonzero outward normal at the boundary.
    let definesAt (b : E) (r : E → ℝ) : Prop :=
      ∃ O : Set E, IsOpen O ∧ b ∈ O ∧
        (∀ k : ℕ, ContDiffOn ℝ k r O) ∧ r b = 0 ∧ fderiv ℝ r b ≠ 0 ∧
        ∀ x ∈ O, (x ∈ Ω ↔ r x < 0)
    let tensorRegular : Prop :=
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ i j : Fin d,
        ContinuousOn (D i j) (closure Ω) ∧ ContDiffOn ℝ 2 (D i j) Ω ∧
        ∃ H : ℝ, 0 ≤ H ∧ ∀ k l : Fin d, ∀ x ∈ Ω, ∀ y ∈ Ω,
          |dx k (dx l (D i j)) x - dx k (dx l (D i j)) y| ≤
            H * dist x y ^ ρ
    let elliptic : Prop :=
      ∃ Λ : ℝ, 0 < Λ ∧ ∀ x ∈ Ω, ∀ ξ : E,
        Λ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, ξ i * D i j x * ξ j
    -- Distributional derivatives are tested only against bumps supported in Ω.
    let boundedFn (f : E → ℝ) : Prop := MemLp f ⊤ (volume.restrict Ω)
    let weakPartial (i : Fin d) (f g : E → ℝ) : Prop :=
      ∀ φ : E → ℝ, (∀ k : ℕ, ContDiff ℝ k φ) →
        HasCompactSupport φ → tsupport φ ⊆ Ω →
        (∫ x in Ω, f x * dx i φ x) = -(∫ x in Ω, g x * φ x)
    let wOne (f : E → ℝ) : Prop :=
      boundedFn f ∧ ∀ i : Fin d, ∃ g : E → ℝ, boundedFn g ∧ weakPartial i f g
    let wTwo (f : E → ℝ) : Prop :=
      boundedFn f ∧ ∀ i : Fin d, ∃ g : E → ℝ, wOne g ∧ weakPartial i f g
    let flux (U V N : E → ℝ) (i : Fin d) (x : E) : ℝ :=
      ∑ j, D i j x * (dx j U x -
        U x * (γ₁ * dx j N x + γ₂ * dx j V x) / (1 + N x + V x) ^ 2)
    -- Take the interior trace where the spatial derivatives are defined;
    -- the values of arbitrary extensions outside Ω do not enter the flux.
    let noFlux (U M V N : E → ℝ) : Prop :=
      ∀ b ∈ frontier Ω, ∀ r : E → ℝ, definesAt b r →
        Tendsto (fun x => ∑ i, dx i r b * dx i M x)
          (𝓝[{x ∈ Ω | DifferentiableAt ℝ M x}] b) (𝓝 0) ∧
        Tendsto (fun x => ∑ i, dx i r b * flux U V N i x)
          (𝓝[{x ∈ Ω | DifferentiableAt ℝ U x ∧ DifferentiableAt ℝ V x ∧
            DifferentiableAt ℝ N x}] b) (𝓝 0)
    let times (S : WithTop ℝ) : Set ℝ := {t | 0 ≤ t ∧ (t : WithTop ℝ) < S}
    let positiveTimes (S : WithTop ℝ) : Set ℝ := {t | 0 < t ∧ (t : WithTop ℝ) < S}
    let continuousOnCylinder (I : Set ℝ) (A : Set E) (w : ℝ → E → ℝ) : Prop :=
      ContinuousOn (Function.uncurry w) (I ×ˢ A)
    let spatialC1 (I : Set ℝ) (w : ℝ → E → ℝ) : Prop :=
      (∀ t ∈ I, DifferentiableOn ℝ (w t) Ω) ∧
      ∀ i : Fin d, continuousOnCylinder I Ω (fun t => dx i (w t))
    let regular (S : WithTop ℝ) (w : ℝ → E → ℝ) : Prop :=
      continuousOnCylinder (times S) (closure Ω) w ∧
      spatialC1 (positiveTimes S) w ∧
      continuousOnCylinder (positiveTimes S) Ω
        (fun t x => deriv (fun s => w s x) t)
    let solves (S : WithTop ℝ) (U M V N : ℝ → E → ℝ) : Prop :=
      regular S U ∧ regular S M ∧ regular S V ∧ regular S N ∧
      (∀ i : Fin d,
        spatialC1 (positiveTimes S) (fun t => dx i (M t)) ∧
        spatialC1 (positiveTimes S) (fun t => flux (U t) (V t) (N t) i)) ∧
      (∀ x ∈ Ω, U 0 x = u₀ x ∧ M 0 x = m₀ x ∧ V 0 x = v₀ x ∧ N 0 x = n₀ x) ∧
      (∀ t ∈ times S, ∀ x ∈ Ω, 0 ≤ U t x ∧ 0 ≤ M t x ∧
        0 ≤ V t x ∧ 0 ≤ N t x) ∧
      ∀ t ∈ positiveTimes S, noFlux (U t) (M t) (V t) (N t) ∧ ∀ x ∈ Ω,
        HasDerivAt (fun s => U s x)
          ((∑ i, dx i (flux (U t) (V t) (N t) i) x) +
            N t x / (1 + N t x) * U t x * (1 - U t x - V t x - N t x)) t ∧
        HasDerivAt (fun s => M s x)
          ((∑ i, dx i (dx i (M t)) x) + δ * U t x / (1 + U t x) - lam * M t x) t ∧
        HasDerivAt (fun s => V s x) (-β₁ * M t x * V t x) t ∧
        HasDerivAt (fun s => N s x) (β₂ * M t x * V t x - γ * N t x) t
    let agrees (w W : ℝ → E → ℝ) : Prop :=
      ∀ t ∈ times T, EqOn (w t) (W t) (closure Ω)
    ∀ (_hSmooth : ∀ b ∈ frontier Ω, ∃ r : E → ℝ, definesAt b r)
      (_hA1 : tensorRegular ∧ elliptic)
      (_hSobolev : wOne u₀ ∧ wTwo m₀ ∧ wTwo v₀ ∧ wTwo n₀)
      (_hCompatible : noFlux u₀ m₀ v₀ n₀)
      (_hSol : solves T u m v n)
      (_hMaximal : ∀ S : WithTop ℝ, T < S →
        ¬ ∃ U M V N : ℝ → E → ℝ, solves S U M V N ∧
          agrees u U ∧ agrees m M ∧ agrees v V ∧ agrees n N),
      (∀ t ∈ times T, ∀ x ∈ Ω,
        ‖m t x‖ ≤ sSup ((fun y => ‖m₀ y‖) '' Ω) + δ / lam) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ t ∈ times T, ∀ x ∈ Ω,
        ‖fderiv ℝ (m t) x‖ ≤ C * (sSup ((fun y => ‖fderiv ℝ m₀ y‖) '' Ω) + 1)

end WantedExt.Biology.BuruliUlcerMycolactoneBoundsWanted
