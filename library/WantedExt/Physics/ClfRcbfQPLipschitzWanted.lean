/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.ControlTheory.ReciprocalControlBarrier
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Local Lipschitz continuity of the CLF–RCBF quadratic program

This module states, as a wanted theorem, conditions under which the minimizer of the quadratic
program that combines an exponentially stabilizing control Lyapunov function with a reciprocal
control barrier function is locally Lipschitz on the interior of the safe set. The definitions it
uses are in `MathlibExt.ControlTheory.ReciprocalControlBarrier`.

## Main statements

* `clf_rcbf_qp_locally_lipschitz`: local Lipschitz continuity of the minimizer.

## References

* [A. D. Ames, X. Xu, J. W. Grizzle, and P. Tabuada, *Control Barrier Function Based Quadratic
  Programs for Safety Critical Systems* (Theorem 3 and Definition 4, with constraints (33)–(34);
  numbering of the authors' revised manuscript, arXiv:1609.06408)][ames2017control] (not read;
  unverified)
* [A. D. Ames, S. Coogan, M. Egerstedt, G. Notomista, K. Sreenath, and P. Tabuada, *Control
  Barrier Functions: Theory and Applications* (CLF–CBF–QP controllers)][ames2019control] (not
  read; unverified)
-/

public section

namespace WantedExt.Physics.ClfRcbfQPLipschitzWanted

open ControlTheory WantedExt.Physics
open scoped Matrix

variable {n m : ℕ}

local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "U" => EuclideanSpace ℝ (Fin m)

/-- **The CLF–RCBF quadratic program has a locally Lipschitz minimizer on the interior of the safe
set.** Let $D \subseteq \mathbb R^n$ be open, let $f : D \to \mathbb R^n$ and
$g : D \to \mathbb R^{n \times m}$ define $\dot x = f(x) + g(x) u$ with $u \in \mathbb R^m$, and let
$C = \{x \in D : h(x) \ge 0\}$ for a continuously differentiable $h : D \to \mathbb R$. Let
$B : \operatorname{Int}(C) \to \mathbb R$ be a reciprocal control barrier function for $C$, let $V$
be an exponentially stabilizing control Lyapunov function, let $c_3 > 0$, let $\alpha$ be a
class-$\mathcal K$ function, and let $H(x) \in \mathbb R^{(m+1) \times (m+1)}$ be positive definite
and $F(x) \in \mathbb R^{m+1}$. Let $u^\ast(x)$ be the minimizer over
$\bar u = (u, \delta) \in \mathbb R^m \times \mathbb R$ of
$\frac{1}{2} \bar u^\top H(x) \bar u + F(x)^\top \bar u$ subject to

$$
L_f V(x) + L_g V(x) u + c_3 V(x) - \delta \le 0, \qquad
L_f B(x) + L_g B(x) u - \alpha(h(x)) \le 0.
$$

Suppose that $f$, $g$, the gradients of $B$ and $V$, $H$ and $F$, and $\alpha$ on $[0, \infty)$
are locally Lipschitz, and that $L_g B(x) \ne 0$ for all $x \in \operatorname{Int}(C)$. Then
$u^\ast(x)$ is locally Lipschitz continuous on $\operatorname{Int}(C)$.

Here the reciprocal control barrier function is `ControlTheory.IsReciprocalCBF`, $V$ is main's
`ControlTheory.IsExpStabilizingCLF` with decay rate $c_3$, and the minimizers are
`ControlTheory.clfRcbfQPMinimizers`. The minimizer $u^\ast(x)$ is read as follows: at each
$x \in \operatorname{Int}(C)$ the minimizer set is the single point $u^\ast(x)$. $H(x)$ is
positive definite for $x \in \operatorname{Int}(C)$. $f$, $g$ and the gradient of $V$ are locally
Lipschitz on $D$; the gradient of $B$, $H$ and $F$ are locally Lipschitz on
$\operatorname{Int}(C)$, the matrix $H(x)$ with its entrywise distance, and $\alpha$ on its domain
$[0, \infty)$ as a class-$\mathcal K$ function. $L_g B(x)$ is the derivative of $B$ at $x$
composed with $g(x)$. The page's further remark that
$u^\ast$ has a closed-form expression gives no formula and is not stated.

Source: as stated on the repository page `graph/roadmap/Physics/classical-mechanics/`
`robot-dynamics-and-control/feasibility-regularity-and-safety-of-clf-cbf-qp.md`, which credits
[A. D. Ames, X. Xu, J. W. Grizzle, and P. Tabuada, *Control Barrier Function Based Quadratic
Programs for Safety Critical Systems* (Theorem 3 and Definition 4, with constraints (33)–(34);
numbering of the authors' revised manuscript, arXiv:1609.06408)][ames2017control] (not read;
unverified) and [A. D. Ames, S. Coogan, M. Egerstedt, G. Notomista, K. Sreenath, and P. Tabuada,
*Control Barrier Functions: Theory and Applications* (CLF–CBF–QP controllers)][ames2019control]
(not read; unverified). -/
public theorem_wanted clf_rcbf_qp_locally_lipschitz {D : Set X} (hD : IsOpen D) {f : X → X}
    {g : X → U →L[ℝ] X} {c₁ c₂ c₃ : ℝ} {V : X → ℝ} (hV : IsExpStabilizingCLF D f g c₁ c₂ c₃ V)
    {h : X → ℝ} (hh : ContDiffOn ℝ 1 h D) {B : X → ℝ} (hB : IsReciprocalCBF hD f g hh B)
    (hc₃ : 0 < c₃) {α : ℝ → ℝ} (hα : IsClassK α) (hαL : LocallyLipschitzOn (Set.Ici 0) α)
    (H : X → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hH : ∀ x ∈ interior {y ∈ D | 0 ≤ h y}, (H x).PosDef) (F : X → Fin (m + 1) → ℝ)
    (hf : LocallyLipschitzOn D f) (hg : LocallyLipschitzOn D g)
    (hDB : LocallyLipschitzOn (interior {y ∈ D | 0 ≤ h y}) (fderiv ℝ B))
    (hDV : LocallyLipschitzOn D (fderiv ℝ V))
    (hHL : LocallyLipschitzOn (interior {y ∈ D | 0 ≤ h y}) fun x i j => H x i j)
    (hFL : LocallyLipschitzOn (interior {y ∈ D | 0 ≤ h y}) F)
    (hLgB : ∀ x ∈ interior {y ∈ D | 0 ≤ h y}, (fderiv ℝ B x).comp (g x) ≠ 0) :
    ∃ uStar : X → Fin (m + 1) → ℝ,
      (∀ x (hx : x ∈ interior {y ∈ D | 0 ≤ h y}),
        clfRcbfQPMinimizers hD hV hh hB hc₃ hα H F x hx (hH x hx) = {uStar x}) ∧
      LocallyLipschitzOn (interior {y ∈ D | 0 ≤ h y}) uStar

end WantedExt.Physics.ClfRcbfQPLipschitzWanted
