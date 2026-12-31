/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.ReebField
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# The Seiberg-Witten equations of a contact form in local frames

Let `(λ, dλ)` be a contact form on a manifold of dimension three with Reeb field `R`. A contact
frame on an open set is a pair of smooth vector fields `X₁, X₂` in `ker λ` with `dλ(X₁, X₂) = 2`;
together with `R` it is orthonormal for a metric with `|λ| = 1` and `dλ = 2 ⋆ λ`. Two frames of
one metric differ by a rotation.

A spin^c structure on such a manifold has spinor bundle `E ⊕ E ⊗ K⁻¹` for a Hermitian line bundle
`E`, with `K⁻¹ = ker λ`. In local unitary trivializations a connection on `E` is a one-form `a`,
and a spinor is a pair of complex functions `(u, w)`. This file writes the Seiberg-Witten equations
with parameter `r` in these terms.

## Chapters 1 to 4 of the proof

This module opens the proof of the Weinstein conjecture in dimension three. The map of the whole
proof is at the top of `MathlibExt.Geometry.WeinsteinConjecture3D`, the module of the theorem. Its
first four chapters need nothing from the later ones:

* Chapter 1, from here to `ToGlobal` and `Propagation`: on a closed manifold and for large `r`, the
  maximum principle bounds the spinor of a solution and its covariant derivatives in terms of a
  bound for the coefficients (`GlobalSystem.mul_sq_w_le`, `GlobalSystem.n1_sq_add_le`,
  `GlobalSystem.n1_w_sq_le`).
* Chapter 2, up to `Periodic`: suppose that there are solutions with `r` tending to infinity, with
  one bound for their coefficients and one for their energies, each with a point where
  `|u|² ≤ 1 - δ` for one `δ > 0`. Then the Reeb flow of a closed contact three-manifold has a
  periodic point (`exists_periodic_of_uniform_swSolutions`). The atlas of contact frames that this
  uses exists (`exists_contactFrameAtlas`), and connected manifolds suffice for the theorem
  (`hasClosedReebOrbit_of_connected`).
* Chapter 3, up to `CircleTwoSided`: a min-max argument in finite dimensions, for functions with a
  circle symmetry. If the maxima on the families are bounded below and the min-max value is strictly
  above the values on the boundary, then under conditions of smoothness and compactness it is
  attained at a critical point whose index is bounded from above and which is not on a nondegenerate
  circle of critical points of low index (`exists_critical_setValue_two_sided`).
* Chapter 4, up to `SelectedIndex`: the same for the truncated action, a function on
  finite-dimensional spaces, when its parameters are in an admissible range (`IsAdmissibleRange`,
  `exists_selected_two_sided`).

Chapters 5 to 18 show for a closed connected contact three-manifold that suitable truncated actions
have the properties that chapter 4 assumes, and that their critical points lead to the solutions
that chapter 2 needs.
-/

@[expose] public section

open Bundle Filter Module Set VectorField MeasureTheory
open scoped Manifold ContDiff Topology Bundle

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

open MathlibExt.Geometry.WeinsteinConjecture3DWanted.Geometry.WeinsteinConjecture3DProblem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/- The derivative of a vector-valued function along a vector field. -/
noncomputable def along {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : ∀ x : M, TangentSpace I x) (f : M → F) (x : M) : F :=
  mvfderiv I f x (X x)

variable [IsManifold I ∞ M]

/- A contact frame on an open set `W`: smooth vector fields `X₁, X₂` that lie in the kernel of
the contact form on `W` and satisfy `dλ(X₁, X₂) = 2` there. -/
structure IsContactFrameOn (lam : OneForm I (M := M)) (dlam : TwoForm I (M := M)) (W : Set M)
    (X₁ X₂ : SmoothVectorField I (M := M)) : Prop where
  /- The set `W` is open. -/
  isOpen : IsOpen W
  /- On `W` the field `X₁` lies in the kernel of the contact form. -/
  ker₁ : ∀ x ∈ W, lam x (X₁ x) = 0
  /- On `W` the field `X₂` lies in the kernel of the contact form. -/
  ker₂ : ∀ x ∈ W, lam x (X₂ x) = 0
  /- On `W` the value of `dλ` on the pair `X₁, X₂` is `2`. -/
  apply_eq_two : ∀ x ∈ W, dlam x (X₁ x) (X₂ x) = 2

/- A finite atlas of contact frames of one metric on `ker λ`, with a metric connection on
`ker λ`: on overlaps two frames differ by the rotation `rot`, a unit complex number, and the
connection forms `κ`, for which `∇ X₁ = κ X₂` and `∇ X₂ = -κ X₁`, differ by its logarithmic
derivative. -/
structure ContactFrameAtlas (lam : OneForm I (M := M)) (dlam : TwoForm I (M := M)) where
  /- The index type of the frames. -/
  ι : Type
  /- There are finitely many frames. -/
  [fintype : Fintype ι]
  /- The domains of the frames. -/
  W : ι → Set M
  /- The first field of each frame. -/
  X₁ : ι → SmoothVectorField I (M := M)
  /- The second field of each frame. -/
  X₂ : ι → SmoothVectorField I (M := M)
  /- Each pair `X₁ i, X₂ i` is a contact frame on `W i`. -/
  frame : ∀ i, IsContactFrameOn lam dlam (W i) (X₁ i) (X₂ i)
  /- The domains of the frames cover the manifold. -/
  cover : ∀ x, ∃ i, x ∈ W i
  /- Smooth complex functions that give unit rotations on the corresponding overlaps. -/
  rot : ι → ι → C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯
  /- The rotations have absolute value one on overlaps. -/
  norm_rot : ∀ i j, ∀ x ∈ W i ∩ W j, ‖rot i j x‖ = 1
  /- The first field of the frame `j`, as the rotation `rot i j` of the frame `i`. -/
  rot₁ : ∀ i j, ∀ x ∈ W i ∩ W j,
    X₁ j x = (rot i j x).re • X₁ i x + (rot i j x).im • X₂ i x
  /- The second field of the frame `j`, as the rotation `rot i j` of the frame `i`. -/
  rot₂ : ∀ i j, ∀ x ∈ W i ∩ W j,
    X₂ j x = -(rot i j x).im • X₁ i x + (rot i j x).re • X₂ i x
  /- The connection forms of a metric connection on `ker λ` in the frames. -/
  κ : ι → OneForm I (M := M)
  /- On overlaps, the logarithmic derivative of `rot i j` is `κ j - κ i` times the imaginary
  unit. -/
  trans_κ : ∀ i j, ∀ x ∈ W i ∩ W j, ∀ v : TangentSpace I x,
    mvfderiv I (rot i j) x v = Complex.I * ((κ j x v - κ i x v : ℝ) : ℂ) * rot i j x

/- The covariant derivative along `X` of a section of a Hermitian line bundle, in a local unitary
trivialization in which the connection is `d + i a`. -/
noncomputable def cov (a : OneForm I (M := M)) (X : ∀ x : M, TangentSpace I x) (f : M → ℂ)
    (x : M) : ℂ :=
  along X f x + Complex.I * (a x (X x) : ℝ) * f x

/- The bracket formula for `da(X, Y)`. On smooth vector fields this is the real curvature component
for the connection `d + i a`. -/
noncomputable def curv (a : OneForm I (M := M)) (X Y : ∀ x : M, TangentSpace I x) (x : M) : ℝ :=
  along X (fun y ↦ a y (Y y)) x - along Y (fun y ↦ a y (X y)) x - a x (mlieBracket I X Y x)

/- Two smooth complex coefficients for the Dirac equations and three smooth real perturbations for
the curvature equations in one frame. -/
structure SWCoefficients (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] where
  /- Zeroth-order coefficient of the first Dirac equation. -/
  c₁ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯
  /- Zeroth-order coefficient of the second Dirac equation. -/
  c₂ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯
  /- The perturbation on the frame plane. -/
  h₁₂ : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯
  /- The perturbation on the Reeb direction and the first frame vector. -/
  h₀₁ : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯
  /- The perturbation on the Reeb direction and the second frame vector. -/
  h₀₂ : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯

/- **The Seiberg-Witten equations in one local trivialization.** On the set `V`, with Reeb field
`R`, contact frame `X₁, X₂`, connection form `a` and spinor `(u, w)`: the two components of the
Dirac equation, and the three components of the curvature equation with parameter `r`. -/
structure IsLocalSWSolution (R : ∀ x : M, TangentSpace I x) (X₁ X₂ : SmoothVectorField I (M := M))
    (k : SWCoefficients I M) (r : ℝ) (V : Set M) (a : OneForm I (M := M))
    (u w : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) : Prop where
  /- The first component of the Dirac equation. -/
  dirac₁ : ∀ x ∈ V, Complex.I * cov a R u x =
    cov a X₁ w x - Complex.I * cov a X₂ w x + k.c₁ x * w x
  /- The second component of the Dirac equation. -/
  dirac₂ : ∀ x ∈ V, cov a X₁ u x + Complex.I * cov a X₂ u x =
    Complex.I * cov a R w x + k.c₂ x * w x
  /- The curvature equation on the pair `X₁, X₂`. -/
  curv₁₂ : ∀ x ∈ V, curv a X₁ X₂ x = -r * (1 - ‖u x‖ ^ 2 + ‖w x‖ ^ 2) + k.h₁₂ x
  /- The curvature equation on the pair `R, X₁`. -/
  curv₀₁ : ∀ x ∈ V, curv a R X₁ x = 2 * r * (starRingEnd ℂ (u x) * w x).re + k.h₀₁ x
  /- The curvature equation on the pair `R, X₂`. -/
  curv₀₂ : ∀ x ∈ V, curv a R X₂ x = 2 * r * (starRingEnd ℂ (u x) * w x).im + k.h₀₂ x

/- **A solution of the Seiberg-Witten equations** with parameter `r` on a contact three-manifold,
as local data over an open cover `V` by subsets of the domains of contact frames: connection forms
`a`, the two components `u` and `w` of a spinor, and functions `g`, of absolute value one on
overlaps, that describe how `u`, `w` and `a` change from one set of the cover to another. The
conditions `g p p = 1` and `g q s * g p q = g p s`, under which the functions `g` are the transition
functions of a Hermitian line bundle, are not required here, because the estimates do not use them.
The line bundles from which solutions are constructed satisfy them (`LineBundleData`). -/
structure SWSolution {lam : OneForm I (M := M)} {dlam : TwoForm I (M := M)}
    (R : ∀ x : M, TangentSpace I x) (𝓕 : ContactFrameAtlas lam dlam)
    (k : 𝓕.ι → SWCoefficients I M) (r : ℝ) where
  /- The index type of the trivializing cover. -/
  κ : Type
  /- The trivializing cover. -/
  V : κ → Set M
  /- A frame domain containing each trivializing open set. -/
  i : κ → 𝓕.ι
  /- The sets `V p` are open. -/
  isOpen : ∀ p, IsOpen (V p)
  /- The sets `V p` cover the manifold. -/
  cover : ∀ x, ∃ p, x ∈ V p
  /- Each set `V p` lies in the domain of the frame `i p`. -/
  subset : ∀ p, V p ⊆ 𝓕.W (i p)
  /- The connection forms. -/
  a : κ → OneForm I (M := M)
  /- The first component of the spinor. -/
  u : κ → C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯
  /- The second component of the spinor. -/
  w : κ → C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯
  /- The factors by which the first component changes on overlaps. -/
  g : κ → κ → C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯
  /- The transition functions have absolute value one on overlaps. -/
  norm_g : ∀ p q, ∀ x ∈ V p ∩ V q, ‖g p q x‖ = 1
  /- The first component of the spinor changes by the transition functions. -/
  trans_u : ∀ p q, ∀ x ∈ V p ∩ V q, u q x = g p q x * u p x
  /- The second component changes by the transition functions times the conjugates of the rotations
  between the frames. -/
  trans_w : ∀ p q, ∀ x ∈ V p ∩ V q,
    w q x = g p q x * (starRingEnd ℂ (𝓕.rot (i p) (i q) x) * w p x)
  /- On overlaps, the logarithmic derivative of `g p q` is `a p - a q` times the imaginary unit. -/
  trans_a : ∀ p q, ∀ x ∈ V p ∩ V q, ∀ v : TangentSpace I x,
    mvfderiv I (g p q) x v = Complex.I * ((a p x v - a q x v : ℝ) : ℂ) * g p q x
  /- The equations hold in every trivialization. -/
  eqs : ∀ p, IsLocalSWSolution R (𝓕.X₁ (i p)) (𝓕.X₂ (i p)) (k (i p)) r (V p) (a p) (u p) (w p)

/- Near each point, the measure in the chart dominates an additive Haar measure on the model space
when tested on open sets intersected with that chart neighborhood. -/
def HasPositiveDensity [MeasurableSpace M] (I : ModelWithCorners ℝ E H) (vol : Measure M) :
    Prop :=
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  ∀ x : M, ∃ (ν : Measure E) (_ : ν.IsAddHaarMeasure), ∃ U ∈ 𝓝 x, U ⊆ (extChartAt I x).source ∧
    ∀ A : Set E, IsOpen A → ν (A ∩ extChartAt I x '' U) ≤ vol (U ∩ extChartAt I x ⁻¹' A)

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
