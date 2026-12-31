/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from `LeanEval.Geometry.WeinsteinConjecture3D` in
leanprover/lean-eval at commit 38361be884302c7edce1908c4aef8296eb2cb27e (problem
`weinstein_conjecture_dim3`, submitted by Kim Morrison).
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0),
distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
implied. lean-eval ships no `NOTICE` file. Changes: the evaluation markers are removed, the
definitions are placed in the namespace below and have new docstrings; the definitions themselves
are unchanged.
-/

module

public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
# Contact forms on three-manifolds and closed Reeb orbits: definitions

The definitions used by the statement of the Weinstein conjecture in dimension three
(`MathlibExt.Geometry.WeinsteinConjecture3D`): smooth one-forms, two-forms and vector fields, the
exterior derivative of a one-form, contact forms, Reeb vector fields and closed orbits.

The exterior derivative `dα` of a one-form is characterised by the coordinate-free identity
`dα(X, Y) = X(α(Y)) - Y(α(X)) - α([X, Y])` for all smooth vector fields `X`, `Y`, which determines
it. In dimension three, `α` is a contact form when it vanishes nowhere and `dα` is nondegenerate on
its kernel; equivalently, `α ∧ dα` vanishes nowhere.
-/

@[expose] public section

set_option linter.dupNamespace false

namespace MathlibExt.Geometry.WeinsteinConjecture3DWanted
namespace Geometry
namespace WeinsteinConjecture3DProblem

open Set
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M]
variable (I : ModelWithCorners ℝ E H)
variable [IsManifold I ∞ M]

/-- **Smooth one-forms.** Let $M$ be a smooth manifold (possibly with boundary or corners).
A smooth one-form on $M$ is a smooth section of the cotangent bundle of $M$: a smooth choice of
a linear map $\alpha_x : T_xM \to \mathbb{R}$ at each point $x \in M$. -/
abbrev OneForm :=
  Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M => TangentSpace I x →L[ℝ] ℝ⟯

/-- **Two-forms as fields of bilinear forms.** Let $M$ be a smooth manifold (possibly with
boundary or corners). A two-form on $M$ is here a smooth section of the bundle whose fiber at
$x \in M$ is the space of bilinear maps $T_xM \times T_xM \to \mathbb{R}$; antisymmetry is not
required. -/
abbrev TwoForm :=
  Cₛ^∞⟮I; E →L[ℝ] E →L[ℝ] ℝ,
    fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ⟯

/-- **Smooth vector fields.** Let $M$ be a smooth manifold (possibly with boundary or
corners). A smooth vector field on $M$ is a smooth section of the tangent bundle of $M$: a smooth
choice of a tangent vector $X_x \in T_xM$ at each point $x \in M$. -/
abbrev SmoothVectorField :=
  Cₛ^∞⟮I; E, fun x : M => TangentSpace I x⟯

/-- **Exterior derivative of a one-form.** A two-form $d\alpha$ on $M$ is the exterior derivative
of a one-form $\alpha$ on $M$ when, for all smooth vector fields $X, Y$ on $M$ and every point
$x \in M$,
$$
d\alpha_x(X_x, Y_x) = X_x\big(\alpha(Y)\big) - Y_x\big(\alpha(X)\big) - \alpha_x\big([X, Y]_x\big),
$$
where $\alpha(Y)$ is the function $y \mapsto \alpha_y(Y_y)$, $X_x(f)$ is the derivative of a
function $f$ at $x$ in the direction $X_x$, and $[X, Y]$ is the Lie bracket of $X$ and $Y$.

This coordinate-free identity determines $d\alpha$ uniquely. -/
def IsExteriorDerivative (α : OneForm I (M := M)) (dα : TwoForm I (M := M)) : Prop :=
  ∀ (X Y : SmoothVectorField I (M := M)) (x : M),
    let dXαY : ℝ := mfderiv I 𝓘(ℝ, ℝ) (fun y => α y (Y y)) x (X x)
    let dYαX : ℝ := mfderiv I 𝓘(ℝ, ℝ) (fun y => α y (X y)) x (Y x)
    dα x (X x) (Y x) = dXαY - dYαX - α x (VectorField.mlieBracket I (⇑X) (⇑Y) x)

/-- **Contact condition for a one-form.** Let $\alpha$ be a one-form and $d\alpha$ a two-form on
$M$. The pair satisfies the contact condition when $d\alpha$ is the exterior derivative of
$\alpha$ and, at every point $x \in M$, the covector $\alpha_x$ is nonzero and there are tangent
vectors $u, v \in T_xM$ with $\alpha_x(u) = \alpha_x(v) = 0$ and $d\alpha_x(u, v) \ne 0$.

When $M$ has dimension $3$, this says that $\alpha$ vanishes nowhere and $d\alpha$ is
nondegenerate on the plane $\ker \alpha_x$, which is equivalent to $\alpha \wedge d\alpha$
vanishing nowhere. -/
def IsContactForm3 (α : OneForm I (M := M)) (dα : TwoForm I (M := M)) : Prop :=
  IsExteriorDerivative I α dα ∧
    ∀ x : M, α x ≠ 0 ∧ ∃ u v : TangentSpace I x,
      α x u = 0 ∧ α x v = 0 ∧ dα x u v ≠ 0

/-- **Reeb vector fields.** Let $\alpha$ be a one-form and $d\alpha$ a two-form on $M$. An
assignment $R$ of a tangent vector $R(x) \in T_xM$ to each point $x \in M$ is a Reeb vector field
for $(\alpha, d\alpha)$ when, at every point $x \in M$, $\alpha_x(R(x)) = 1$ and
$d\alpha_x(R(x), v) = 0$ for all $v \in T_xM$. -/
def IsReebVectorField (α : OneForm I (M := M)) (dα : TwoForm I (M := M))
    (R : ∀ x : M, TangentSpace I x) : Prop :=
  ∀ x : M, α x (R x) = 1 ∧ ∀ v : TangentSpace I x, dα x (R x) v = 0

/-- **Integral curves.** Let $M$ be a smooth manifold (possibly with boundary or corners) and let
$R$ assign to each point $x \in M$ a tangent vector $R(x) \in T_xM$. A curve
$\gamma : \mathbb{R} \to M$ is an integral curve of $R$ when $\gamma$ is smooth and
$\gamma'(t) = R(\gamma(t))$ for every $t \in \mathbb{R}$. -/
def IsIntegralCurve (R : ∀ x : M, TangentSpace I x) (γ : ℝ → M) : Prop :=
  ContMDiff 𝓘(ℝ) I ∞ γ ∧
    ∀ t : ℝ, mfderiv 𝓘(ℝ) I γ t (1 : TangentSpace 𝓘(ℝ) t) = R (γ t)

/-- **Vector fields with a closed orbit.** Let $M$ be a smooth manifold (possibly with boundary or
corners) and let $R$ assign to each point $x \in M$ a tangent vector $R(x) \in T_xM$. We say that
$R$ has a closed orbit when there are a curve $\gamma : \mathbb{R} \to M$ and a real number
$T > 0$ such that $\gamma$ is $T$-periodic, $\gamma$ is a smooth integral curve of $R$, and
$\gamma$ is not constant.

The main theorem applies this to a Reeb vector field, whence the name closed Reeb orbit. -/
def HasClosedReebOrbit (R : ∀ x : M, TangentSpace I x) : Prop :=
  ∃ γ : ℝ → M, ∃ T : ℝ,
    0 < T ∧ Function.Periodic γ T ∧ IsIntegralCurve I R γ ∧ ∃ s t : ℝ, γ s ≠ γ t

end WeinsteinConjecture3DProblem
end Geometry
end MathlibExt.Geometry.WeinsteinConjecture3DWanted
