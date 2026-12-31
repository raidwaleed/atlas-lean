/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib
public import MathlibExt.Analysis.Calculus.Jacobian
public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient
public import MathlibExt.Analysis.FiniteTimeSingularity

@[expose] public section

namespace WantedExt.Physics.LagrangianDisplacementWanted

open Set
open scoped ContDiff
open MetaMathlibExt (jacobianMatrix)
open MathlibExt.Probability.FokkerPlanck (pderiv)
open MathlibExt.Analysis.FiniteTimeSingularityWanted.FiniteTimeSingularity
  (directionalDeriv div timeDeriv)

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- **Linear perturbations from a Lagrangian displacement.** Let the parameter, label and time
domains be open sets $I\subseteq\mathbb R$, $A\subseteq\mathbb R^3$ and $T\subseteq\mathbb R$,
with $0\in I$. Let $x_\epsilon(a,t)$ be jointly smooth on $I\times A\times T$, with each label
map a diffeomorphism onto its open image. Write $F_\epsilon=D_a x_\epsilon$ and suppose
$J_\epsilon=\det(F_\epsilon)>0$. At $x_\epsilon(a,t)$ suppose that
$s_\epsilon=s_*(a)$, $\rho_\epsilon=\rho_*(a)/J_\epsilon$,
$B_\epsilon=(F_\epsilon B_*(a))/J_\epsilon$ and $u_\epsilon=\partial_t x_\epsilon(a,t)$,
where $\rho_*>0$ and $B_*$ is differentiable with $\nabla\cdot B_*=0$ on $A$.
Use the same smooth positive pressure law $p=P(\rho,s)$ at every parameter value.

Write unindexed fields for their values at $\epsilon=0$ and define the displacement by
$\xi(x(a,t),t)=\left.\partial_\epsilon x_\epsilon(a,t)\right|_{\epsilon=0}$.
At fixed time, let $\Delta$ differentiate at zero with the label fixed and let $\delta$
differentiate at zero with the spatial position fixed. Put $D_t=\partial_t+u\cdot\nabla$
and $\Gamma_1=\left(\partial\log p/\partial\log\rho\right)_s$.
At every $a\in A$ and $t\in T$, the variations at $x(a,t)$ satisfy
$\Delta s=0$, $\Delta u=D_t\xi$, $\Delta\rho=-\rho\,(\nabla\cdot\xi)$,
$\Delta p=-\Gamma_1 p\,(\nabla\cdot\xi)$ and
$\Delta B=(B\cdot\nabla)\xi-(\nabla\cdot\xi)B$.
For any field with values in a real normed vector space, jointly smooth in parameter and
position at $(0,x(a,t))$ at this fixed time, $\delta q=\Delta q-(\xi\cdot\nabla)q$.

Source: G. I. Ogilvie, *Astrophysical fluid dynamics*, Journal of Plasma Physics 82 (2016),
205820301. -/
public theorem_wanted linear_perturbations_from_lagrangian_displacement
    {V : Type*} [_instV : NormedAddCommGroup V] [_instR : NormedSpace ℝ V]
    (I T : Set ℝ) (A : Set ℝ³)
    (_hI : IsOpen I) (_hT : IsOpen T) (_hA : IsOpen A) (_h0 : (0 : ℝ) ∈ I)
    (X : ℝ → ℝ³ → ℝ → ℝ³)
    (_hX : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ³ × ℝ => X z.1 z.2.1 z.2.2)
      (I ×ˢ (A ×ˢ T)))
    (_hinv : ∀ ε ∈ I, ∀ τ ∈ T,
      let f := fun b : ℝ³ => X ε b τ
      IsOpen (f '' A) ∧ ∃ g : ℝ³ → ℝ³,
        ContDiffOn ℝ ∞ g (f '' A) ∧ ∀ b ∈ A, g (f b) = b)
    (sStar ρStar : ℝ³ → ℝ) (BStar : ℝ³ → ℝ³)
    (_hρStar : ∀ b ∈ A, 0 < ρStar b)
    (_hBStar : ∀ b ∈ A, DifferentiableAt ℝ BStar b ∧ div BStar b = 0)
    (s ρ : ℝ → ℝ³ → ℝ → ℝ) (B u : ℝ → ℝ³ → ℝ → ℝ³)
    (P : ℝ → ℝ → ℝ)
    (_hP : ContDiffOn ℝ ∞ (Function.uncurry P)
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)))
    (_hPpos : ∀ r : ℝ, 0 < r → ∀ σ : ℝ, 0 < P r σ)
    (ξ : ℝ³ → ℝ → ℝ³)
    (_hξ : ∀ b ∈ A, ∀ τ ∈ T,
      HasDerivAt (fun ε => X ε b τ) (ξ (X 0 b τ) τ) 0)
    (a : ℝ³) (_ha : a ∈ A) (t : ℝ) (_ht : t ∈ T) :
    let F (ε : ℝ) (b : ℝ³) (τ : ℝ) :=
      jacobianMatrix
        (fun c : Fin 3 → ℝ => fun i : Fin 3 => X ε (WithLp.toLp 2 c) τ i)
        (fun i => b i)
    let J (ε : ℝ) (b : ℝ³) (τ : ℝ) := LinearMap.det (Matrix.mulVecLin (F ε b τ))
    ∀ (_hJ : ∀ ε ∈ I, ∀ b ∈ A, ∀ τ ∈ T, 0 < J ε b τ)
      (_htransport : ∀ ε ∈ I, ∀ b ∈ A, ∀ τ ∈ T,
        let y := X ε b τ
        s ε y τ = sStar b ∧
        ρ ε y τ = ρStar b / J ε b τ ∧
        (∀ i : Fin 3,
          B ε y τ i = (F ε b τ).mulVec (fun j => BStar b j) i / J ε b τ) ∧
        u ε y τ = timeDeriv (X ε) b τ),
      let path := fun ε => X ε a t
      let x := path 0
      let ρ₀ := ρ 0 x t
      let s₀ := s 0 x t
      let p₀ := P ρ₀ s₀
      let θ := div (fun z => ξ z t) x
      let Γ₁ := pderiv (0 : Fin 2)
        (fun w => Real.log (P (Real.exp (w 0)) (w 1))) ![Real.log ρ₀, s₀]
      HasDerivAt (fun ε => s ε (path ε) t) 0 0 ∧
      HasDerivAt (fun ε => u ε (path ε) t)
        (timeDeriv ξ x t + directionalDeriv ξ (u 0) x t) 0 ∧
      HasDerivAt (fun ε => ρ ε (path ε) t) (-(ρ₀ * θ)) 0 ∧
      HasDerivAt (fun ε => P (ρ ε (path ε) t) (s ε (path ε) t))
        (-(Γ₁ * p₀ * θ)) 0 ∧
      HasDerivAt (fun ε => B ε (path ε) t)
        (directionalDeriv ξ (B 0) x t - θ • B 0 x t) 0 ∧
      ∀ (q : ℝ → ℝ³ → V) (_hq : ContDiffAt ℝ ∞ (Function.uncurry q) (0, x)),
        HasDerivAt (fun ε => q ε x)
          (deriv (fun ε => q ε (path ε)) 0 - fderiv ℝ (q 0) x (ξ x t)) 0

end WantedExt.Physics.LagrangianDisplacementWanted
