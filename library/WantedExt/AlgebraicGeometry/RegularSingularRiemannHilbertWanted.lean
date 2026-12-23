/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.AnalyticConnectionDeRhamData

/-!
# Regular singular Riemann--Hilbert on the punctured projective line

Let `S` be a finite set containing all finite poles of the rational matrix. The remaining request
is to construct a quasi-isomorphism from the solution sheaf in degree zero to the analytic de Rham
complex. It does not assume regular singularity at infinity. Neither does the local system theorem,
which is proved in `MathlibExt.AlgebraicGeometry.RegularSingularSolutions`: the solutions form a
local system of the expected rank on `ℂ \ S`.

Algebraic full faithfulness and essential surjectivity are proved in
`MathlibExt.AlgebraicGeometry.RegularSingularFullFaithful` and
`MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective`. They concern connections
regular singular at the finite points and at infinity. Full faithfulness assumes this for both
connections; essential surjectivity gives such a connection realizing the given rank-`r` complex
local system.

Source: Deligne, *Équations différentielles à points singuliers réguliers*,
Lecture Notes in Mathematics 163 (1970), Chapter II §5.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.RegularSingularRiemannHilbertWanted

open CategoryTheory
open MathlibExt.AlgebraicGeometry.RegularSingularConnections
open MathlibExt.AlgebraicGeometry.ConstructibleComplexes

/-- Let $S \subset \mathbb{C}$ be finite and $A$ an $r \times r$ matrix of rational functions with
poles in $S$ (`hA`). Then there is a quasi-isomorphism $\eta$ from the sheaf of holomorphic
solutions of $f' = Af$ on $\mathbb{C} \setminus S$ (`solutionSheaf`), placed in degree $0$, to the
analytic de Rham complex $\mathcal{O}^r \to \Omega^r$, $f \mapsto f' - Af$, of the de Rham data
`analytic_connection_deRham_data` (unshifted, in degrees $0$ and $1$; its shift by $[1]$ is the
perverse normalization on a curve), such that in degree $0$, $\eta$ sends every solution on an
open $U$ to the same function, viewed as a holomorphic vector function on $U$. -/
public def_wanted analytic_deRham_comparison (S : Finset ℂ) (r : ℕ)
    (A : Matrix (Fin r) (Fin r) RationalFunctions) (hA : PolesWithin S A) :
    {η : (HomologicalComplex.single _ (ComplexShape.up ℕ) 0).obj
        (solutionSheaf S A hA) ⟶
          analyticDeRhamComplex (analytic_connection_deRham_data S r A hA) //
      QuasiIso η ∧
        ∀ (U : TopologicalSpace.Opens (puncturedLine S)) (v : solutionSections S A hA U)
          (z : ℂ), z ∈ ambientOpen S U → ∀ i : Fin r,
          ((analytic_connection_deRham_data S r A hA).functionSections U
            (((HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0
              (solutionSheaf S A hA)).inv ≫ η.f 0).hom.app (.op U)
                ((solutionUnit S A hA).app (.op U) v))).1 z i = v.1 z i}


end WantedExt.AlgebraicGeometry.RegularSingularRiemannHilbertWanted
