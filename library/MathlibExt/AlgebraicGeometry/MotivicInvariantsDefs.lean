/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Motivic invariants of birational maps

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
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.AlgebraicGeometry.MotivicInvariants` — annals_motivic_invariants (manifest `manifests/problems/annals_motivic_invariants.toml`, rev 1, submitter Justus Springer, status active) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted` namespace.
Birational maps, their group and the maps over a base are Mathlib's instead of local copies.
Mathematical statements are unchanged. Source: H.-Y. Lin and E. Shinder, `Motivic invariants of birational maps`, Annals of Math, 199 (1) 2024. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2024-199-1-MotivicInvariants.lean
-/
module

public import Mathlib.AlgebraicGeometry.Birational.BirationalMap
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.NumberField.Basic

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted
/-!
# Definitions for motivic invariants of birational maps

These definitions are used in the statements of H.-Y. Lin and E. Shinder,
`Motivic invariants of birational maps`, Annals of Math, 199 (1) 2024.
-/

set_option autoImplicit false

universe u

noncomputable section

end

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted

universe u

namespace MotivicInvariants

open CategoryTheory _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

/-- For an irreducible scheme `X` with a morphism `s` to `S`, every member of `birationalAutOver s`
is a birational self-map of `X` over `S`. -/
instance {X S : Scheme.{u}} [IrreducibleSpace X] (s : X ⟶ S) (f : birationalAutOver s) :
    (f : X.BirationalMap X).IsOver s s := f.2

variable (𝕜 𝔽 : Type) [Field 𝕜] [Field 𝔽]

/-- **Variety over a field.** Let $k$ be a field. A variety over $k$ is a scheme $X$ together with a
morphism $X \to \operatorname{Spec} k$ such that $X$ is integral (irreducible and reduced) and the
morphism is separated and of finite type (locally of finite type and quasi-compact). -/
class Variety (X : Scheme) where
  /-- The scheme has a structure morphism to the spectrum of `𝕜`. -/
  [over : X.Over (Spec (.of 𝕜))]
  /-- The underlying scheme is integral. -/
  [isIntegral : IsIntegral X]
  /-- The structure morphism is separated. -/
  [isSeparated : IsSeparated (X ↘ Spec (.of 𝕜))]
  /-- The structure morphism is locally of finite type. -/
  [locallyOfFiniteType: LocallyOfFiniteType (X ↘ Spec (.of 𝕜))]
  /-- The structure morphism is quasi-compact. -/
  [quasicompact : QuasiCompact (X ↘ Spec (.of 𝕜))]

attribute [instance_reducible] Variety.over

attribute [instance] Variety.over Variety.isIntegral

/-- Affine `n`-space over a field `𝕜` is a variety over `𝕜`. -/
noncomputable instance (n : ℕ) : Variety 𝕜 𝔸(Fin n; Spec (.of 𝕜)) where

/-- **Pseudo-isomorphism.** Let $X$ and $Y$ be schemes. A partial isomorphism from $X$ to $Y$,
that is, an isomorphism $U \cong V$ between dense open subschemes $U \subseteq X$ and
$V \subseteq Y$, is a pseudo-isomorphism if it is an isomorphism in codimension one: every
point of $X$ outside $U$ and every point of $Y$ outside $V$ has coheight at least $2$ in the
specialization order of points. -/
structure IsPseudoIso
    {X Y : Scheme.{u}} (i : PartialIso X Y) : Prop where
  /-- Outside the source of the partial isomorphism every point has coheight at least two. -/
  codim_source : ∀ x ∉ i.source, 2 ≤ Order.coheight x
  /-- Outside its target every point has coheight at least two. -/
  codim_target : ∀ y ∉ i.target, 2 ≤ Order.coheight y

/-- **Pseudo-regularization of a birational automorphism.** Let $X$ be a variety over a field
$k$ and let $\varphi$ be a birational automorphism of $X$. A pseudo-regularization of $\varphi$
consists of a variety $X'$ over $k$, a birational map $\alpha \colon X \dashrightarrow X'$ over
$k$, and a partial isomorphism $\gamma$ from $X'$ to itself over $k$ that is a
pseudo-isomorphism, such that $\varphi = \alpha^{-1} \circ \gamma \circ \alpha$, where $\gamma$
is viewed as a birational map. -/
structure PseudoRegularization {X : Scheme} [Variety 𝕜 X] (φ : BirationalMap X X) where
  /-- An irreducible scheme birational to `X`. -/
  X' : Scheme
  /-- The scheme is a variety. -/
  [variety : Variety 𝕜 X']
  /-- The birational map `α : X ⤏ X'`. -/
  α : BirationalMap X X'
  /-- The birational map `α` is over the spectrum of `𝕜`. -/
  [isOver_α : α.IsOver (X ↘ Spec (.of 𝕜)) (X' ↘ Spec (.of 𝕜))]
  /-- The pseudo-automorphism of `X'`, namely an isomorphism in codimension one. -/
  γ : PartialIso X' X'
  /-- The partial isomorphism `γ` respects the structure morphism to the spectrum of `𝕜`. -/
  [isOver_γ : γ.IsOver (X' ↘ (Spec (.of 𝕜))) (X' ↘ (Spec (.of 𝕜)))]
  /-- The partial isomorphism `γ` is a pseudo-isomorphism. -/
  isPseudoIso : IsPseudoIso γ
  /-- The map `φ` is `α` followed by the birational map of `γ` and then by the inverse of `α`. -/
  cond : φ = (α.trans γ.toBirationalMap).trans α.symm

/-- **Pseudo-regularizable birational automorphism.** Let $X$ be a variety over a field $k$. A
birational automorphism $\varphi$ of $X$ is pseudo-regularizable if there exist a variety $X'$
over $k$, a birational map $\alpha \colon X \dashrightarrow X'$ over $k$, and a partial
isomorphism $\gamma$ from $X'$ to itself over $k$ that is a pseudo-isomorphism (an isomorphism
in codimension one), such that $\varphi = \alpha^{-1} \circ \gamma \circ \alpha$, where $\gamma$
is viewed as a birational map. The variety $X'$ need not be smooth or projective.

Source: H.-Y. Lin and E. Shinder, Motivic invariants of birational maps, Definition 4.1. -/
abbrev IsPseudoRegularizable
    {X : Scheme} [Variety 𝕜 X] (φ : BirationalMap X X) : Prop :=
  Nonempty (PseudoRegularization 𝕜 φ)

/-- **Cremona group.** For a field $k$ and $n \in \mathbb{N}$, the Cremona group
$\mathrm{Cr}_n(k)$ is the group of birational automorphisms of affine $n$-space
$\mathbb{A}^n_k$ over $\operatorname{Spec} k$. -/
abbrev Cr (n : ℕ) : Type := birationalAutOver (𝔸(Fin n; Spec (.of 𝕜)) ↘ Spec (.of 𝕜))

/-- **Cremona group generated by pseudo-regularizable elements.** For a field $k$ and
$n \in \mathbb{N}$, this is the proposition that the Cremona group $\mathrm{Cr}_n(k)$ is
generated, as a group, by its pseudo-regularizable elements. -/
abbrev GenByPseudoRegularizable (n : ℕ) : Prop :=
  Subgroup.closure { f : Cr 𝕜 n | IsPseudoRegularizable 𝕜 f.1 } = ⊤

end MotivicInvariants

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted
