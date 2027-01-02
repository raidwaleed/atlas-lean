/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Weinstein conjecture in dimension three (Taubes 2007)

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Geometry.WeinsteinConjecture3D` — weinstein_conjecture_dim3 (manifest `manifests/problems/weinstein_conjecture_dim3.toml`, rev 1, submitter Kim Morrison, status active) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.Geometry.WeinsteinConjecture3DWanted` namespace. Mathematical
statements are unchanged. Source: C.H. Taubes, 'The Seiberg–Witten equations and the Weinstein conjecture', Geom. Topol. 11 (2007) 2117–2202; arXiv:math/0611007. Conjecture: A. Weinstein, 'On the hypotheses of Rabinowitz' periodic orbit theorems', J. Differential Equations 33 (1979) 353–358. §141 in O. Knill, *Some Fundamental Theorems in Mathematics* (https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf).
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.WeinsteinConjecture3DDefs

@[expose] public section

namespace MathlibExt.Geometry.WeinsteinConjecture3DWanted
namespace Geometry
namespace WeinsteinConjecture3DProblem

/-!
# Weinstein conjecture in dimension three (Taubes 2007)

On a closed contact 3-manifold, every Reeb vector field of a contact
form has a closed periodic orbit. Cliff Taubes (2007), via Seiberg–
Witten Floer homology / embedded contact homology. §141 in Knill's
*Some Fundamental Theorems in Mathematics*.

mathlib has smooth manifolds, tangent spaces, manifold derivatives
(`mfderiv`), and Lie brackets (`VectorField.mlieBracket`), but no
contact-geometry API and only an exterior derivative on normed spaces
(`extDeriv`), not on manifolds. The encoding in
`MathlibExt.Geometry.WeinsteinConjecture3DDefs` pins the
exterior derivative `dα` by the intrinsic, coordinate-free identity
`dα(X, Y) = X(α(Y)) − Y(α(X)) − α([X, Y])` for all smooth vector fields
`X, Y`, which uniquely determines `dα`. The pointwise contact condition
in dimension 3 — `α` nowhere zero, `dα` nondegenerate on `ker α` — is
equivalent to `α ∧ dα` nowhere zero.

`[I.Boundaryless]` is essential: on the cube `[0,1]³` with `α = dz +
x·dy`, Reeb field `R = ∂/∂z`, every integral curve has affine
`z`-component with `|z'| = 1`, hence escapes the cube and there is no
closed orbit.
-/

open Set
open scoped Manifold ContDiff

/- **Weinstein conjecture in dimension three** (Taubes 2007). Every
Reeb vector field of a contact form on a closed smooth 3-manifold has
a closed periodic orbit. -/
/-- **Weinstein conjecture in dimension three (Taubes).** Let $M$ be a nonempty compact Hausdorff
smooth manifold without boundary, modelled on a real vector space of dimension $3$. Let $\alpha$
be a smooth one-form and $d\alpha$ a smooth two-form on $M$ satisfying the contact condition:
$d\alpha$ is the exterior derivative of $\alpha$ and, at every point $x$, $\alpha_x \ne 0$ and
$d\alpha_x(u, v) \ne 0$ for some $u, v \in \ker \alpha_x$. Let $R$ be a Reeb vector field for
$(\alpha, d\alpha)$. Then $R$ has a closed orbit: a nonconstant smooth integral curve of $R$
that is periodic with some positive period.

Source: C.H. Taubes, 'The Seiberg–Witten equations and the Weinstein conjecture', Geom. Topol. 11
(2007) 2117–2202; arXiv:math/0611007. Conjecture: A. Weinstein, 'On the hypotheses of Rabinowitz'
periodic orbit theorems', J. Differential Equations 33 (1979) 353–358. §141 in O. Knill, *Some
Fundamental Theorems in Mathematics*
(https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf). Via
leanprover/lean-eval@38361be, problem `weinstein_conjecture_dim3`. -/
public theorem_wanted weinstein_conjecture_dim_three
    (E' : Type*) [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E']
    (H' : Type*) [TopologicalSpace H']
    (I' : ModelWithCorners ℝ E' H')
    (M' : Type*) [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    [T2Space M'] [CompactSpace M'] [Nonempty M'] [Fact (Module.finrank ℝ E' = 3)]
    [I'.Boundaryless]
    (α : OneForm I' (M := M')) (dα : TwoForm I' (M := M'))
    (R : ∀ x : M', TangentSpace I' x)
    (_hcontact : IsContactForm3 I' α dα)
    (_hReeb : IsReebVectorField I' α dα R) :
    HasClosedReebOrbit I' R

end WeinsteinConjecture3DProblem
end Geometry

end MathlibExt.Geometry.WeinsteinConjecture3DWanted
