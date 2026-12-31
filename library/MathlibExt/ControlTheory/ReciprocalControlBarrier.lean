/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ControlTheory.ControlLyapunovFunction
public import MathlibExt.Physics.InputToStateStability
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Filter.Extr

/-!
# Reciprocal control barrier functions and the CLF–RCBF quadratic program

This module defines reciprocal control barrier functions for a control-affine system, and the set
of minimizers of the quadratic program that combines an exponentially stabilizing control Lyapunov
function with a reciprocal control barrier function.

## Main definitions

* `ControlTheory.IsReciprocalCBF`: reciprocal control barrier functions.
* `ControlTheory.clfRcbfQPMinimizers`: the minimizers of the CLF–RCBF quadratic program at a
  state.

## References

* [A. D. Ames, X. Xu, J. W. Grizzle, and P. Tabuada, *Control Barrier Function Based Quadratic
  Programs for Safety Critical Systems* (Theorem 3 and Definition 4, with constraints (33)–(34);
  numbering of the authors' revised manuscript, arXiv:1609.06408)][ames2017control] (not read;
  unverified)
* [A. D. Ames, S. Coogan, M. Egerstedt, G. Notomista, K. Sreenath, and P. Tabuada, *Control
  Barrier Functions: Theory and Applications* (CLF–CBF–QP controllers)][ames2019control] (not
  read; unverified)
-/

@[expose] public section

namespace ControlTheory

open WantedExt.Physics
open scoped Matrix

variable {n m : ℕ}

local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "U" => EuclideanSpace ℝ (Fin m)

/-- **Reciprocal control barrier function.** Let $D \subseteq \mathbb R^n$ be open, let
$f : D \to \mathbb R^n$ and $g : D \to \mathbb R^{n \times m}$ define $\dot x = f(x) + g(x) u$ with
$u \in \mathbb R^m$, and let $C = \{x \in D : h(x) \ge 0\}$ for a continuously differentiable
$h : D \to \mathbb R$. A function $B : \operatorname{Int}(C) \to \mathbb R$ is a reciprocal control
barrier function for $C$ if $B$ is continuously differentiable and there are class-$\mathcal K$
functions $\alpha_1, \alpha_2, \alpha_3$ with

$$
\frac{1}{\alpha_1(h(x))} \le B(x) \le \frac{1}{\alpha_2(h(x))}, \qquad
\inf_{u} \bigl[L_f B(x) + L_g B(x) u - \alpha_3(h(x))\bigr] \le 0
$$

for all $x \in \operatorname{Int}(C)$.

Here $\mathbb R^n$ and $\mathbb R^m$ are Euclidean spaces and $g(x)$ is a continuous linear map.
The maps $f$, $g$, $h$ and $B$ are defined on all of $\mathbb R^n$; their values outside $D$, and
those of $B$ outside $\operatorname{Int}(C)$, play no role. $L_f B(x) + L_g B(x) u$ is the
derivative of $B$ at $x$ applied to $f(x) + g(x) u$. Class $\mathcal K$ is main's
`WantedExt.Physics.IsClassK`, and the infimum is taken in the extended reals, as in main's
`ControlTheory.IsExpStabilizingCLF`. The hypotheses that $D$ is open and that $h$ is continuously
differentiable on $D$ are kept because the page states them; the formula does not use them. The
definition also asks that $h(x) > 0$ at every interior point, so that the denominators
$\alpha_1(h(x))$ and $\alpha_2(h(x))$ of the reciprocal bounds are positive.

Source: as defined on the repository page `graph/roadmap/Physics/classical-mechanics/`
`robot-dynamics-and-control/feasibility-regularity-and-safety-of-clf-cbf-qp.md`, which credits
[A. D. Ames, X. Xu, J. W. Grizzle, and P. Tabuada, *Control Barrier Function Based Quadratic
Programs for Safety Critical Systems* (Theorem 3 and Definition 4, with constraints (33)–(34);
numbering of the authors' revised manuscript, arXiv:1609.06408)][ames2017control] (not read;
unverified) and [A. D. Ames, S. Coogan, M. Egerstedt, G. Notomista, K. Sreenath, and P. Tabuada,
*Control Barrier Functions: Theory and Applications* (CLF–CBF–QP controllers)][ames2019control]
(not read; unverified). -/
def IsReciprocalCBF {D : Set X} (_hD : IsOpen D) (f : X → X) (g : X → U →L[ℝ] X) {h : X → ℝ}
    (_hh : ContDiffOn ℝ 1 h D) (B : X → ℝ) : Prop :=
  ∃ α₁ α₂ α₃ : ℝ → ℝ, IsClassK α₁ ∧ IsClassK α₂ ∧ IsClassK α₃ ∧
    ContDiffOn ℝ 1 B (interior {x ∈ D | 0 ≤ h x}) ∧
    ∀ x ∈ interior {x ∈ D | 0 ≤ h x}, 0 < h x ∧
      1 / α₁ (h x) ≤ B x ∧ B x ≤ 1 / α₂ (h x) ∧
        (⨅ u : U, ((fderiv ℝ B x (f x + g x u) - α₃ (h x) : ℝ) : EReal)) ≤ 0

/-- **Minimizers of the CLF–RCBF quadratic program.** In the setting of `IsReciprocalCBF`, let
$B$ be a reciprocal control barrier function for $C$, let $V$ be an exponentially stabilizing
control Lyapunov function, let $c_3 > 0$, let $\alpha$ be a class-$\mathcal K$ function, and let
$H(x) \in \mathbb R^{(m+1) \times (m+1)}$ be positive definite and $F(x) \in \mathbb R^{m+1}$. At a
state $x \in \operatorname{Int}(C)$, these are the minimizers over
$\bar u = (u, \delta) \in \mathbb R^m \times \mathbb R$ of
$\frac{1}{2} \bar u^\top H(x) \bar u + F(x)^\top \bar u$ subject to

$$
L_f V(x) + L_g V(x) u + c_3 V(x) - \delta \le 0, \qquad
L_f B(x) + L_g B(x) u - \alpha(h(x)) \le 0.
$$

Here $\bar u$ is a vector of $\mathbb R^{m+1}$ (`Fin (m + 1) → ℝ`): its first $m$ entries
(`Fin.init`) are the control $u$ and its last entry is the slack $\delta$. $V$ is main's
`ControlTheory.IsExpStabilizingCLF` with constants $c_1, c_2, c_3$; as on the control Lyapunov
function page, $c_3$ is its decay rate. Lie derivatives are derivatives applied to
$f(x) + g(x) u$. The hypotheses on $V$, $B$, $c_3$, $\alpha$, $H(x)$ and
$x \in \operatorname{Int}(C)$ are kept because the page states them; the formula does not use them.
The set is empty when no feasible point attains the minimum. Main's
`ControlTheory.clfCbfQuadraticProgram` is the corresponding program for a zeroing control barrier
function.

Source: as defined on the repository page `graph/roadmap/Physics/classical-mechanics/`
`robot-dynamics-and-control/feasibility-regularity-and-safety-of-clf-cbf-qp.md`, which credits
[A. D. Ames, X. Xu, J. W. Grizzle, and P. Tabuada, *Control Barrier Function Based Quadratic
Programs for Safety Critical Systems* (Theorem 3 and Definition 4, with constraints (33)–(34);
numbering of the authors' revised manuscript, arXiv:1609.06408)][ames2017control] (not read;
unverified) and [A. D. Ames, S. Coogan, M. Egerstedt, G. Notomista, K. Sreenath, and P. Tabuada,
*Control Barrier Functions: Theory and Applications* (CLF–CBF–QP controllers)][ames2019control]
(not read; unverified). -/
def clfRcbfQPMinimizers {D : Set X} (hD : IsOpen D) {f : X → X} {g : X → U →L[ℝ] X}
    {c₁ c₂ c₃ : ℝ} {V : X → ℝ} (_hV : IsExpStabilizingCLF D f g c₁ c₂ c₃ V) {h : X → ℝ}
    (hh : ContDiffOn ℝ 1 h D) {B : X → ℝ} (_hB : IsReciprocalCBF hD f g hh B) (_hc₃ : 0 < c₃)
    {α : ℝ → ℝ} (_hα : IsClassK α) (H : X → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (F : X → Fin (m + 1) → ℝ) (x : X) (_hx : x ∈ interior {y ∈ D | 0 ≤ h y})
    (_hH : (H x).PosDef) : Set (Fin (m + 1) → ℝ) :=
  let K : Set (Fin (m + 1) → ℝ) :=
    {w | fderiv ℝ V x (f x + g x (WithLp.toLp 2 (Fin.init w))) + c₃ * V x - w (Fin.last m) ≤ 0 ∧
      fderiv ℝ B x (f x + g x (WithLp.toLp 2 (Fin.init w))) - α (h x) ≤ 0}
  {w ∈ K | IsMinOn (fun v => (v ⬝ᵥ (H x *ᵥ v)) / 2 + F x ⬝ᵥ v) K w}

end ControlTheory
