/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.BrauerSourceCorestriction.Field

/-!
# Corestriction on Brauer classes

For a finite extension `L/K` and a `K`-embedding `σ : L → Kˢᵉᵖ`, use the supplied `FiniteFieldPair`
to transport cocycles to the fixing subgroup and apply the homogeneous transfer. Each left
transversal gives a representative with exactly its `transferValue`. The cohomology class, not
necessarily that representative, is independent of the transversal.

## References

* [K. S. Brown, *Cohomology of Groups* (III, §9)][brown1982cohomology] (not read; unverified).
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.BrauerInteroperabilityWanted

open _root_.AlgebraicGeometry BrauerCoefficients BrauerCorestriction
open CategoryTheory ContinuousCohomology VertexTransfer HomologicalComplex

/-- For a finite extension $L/K$ of fields, with absolute Galois groups $G_L$ and $G_K$, a
$K$-embedding $\sigma : L \to K^{\mathrm{sep}}$ and Galois data $P$ for $\sigma$
(`FiniteFieldPair`): a corestriction $\mathrm{cor} : \mathrm{Br}(L) \to \mathrm{Br}(K)$ given on
cocycles by the transfer formula (`NormalizedCorestriction`), that is, an additive map such that,
for every left transversal $t$ of the subgroup of $G_K$ fixing $\sigma(L)$ and every continuous
two-cocycle $c$ of $G_L$ with values in $(L^{\mathrm{sep}})^\times$, $\mathrm{cor}$ sends the class
of $c$ to the class of a two-cocycle of $G_K$ whose inhomogeneous values are those of the transfer
of $c$ along $t$ (`transferValue`). -/
@[nolint defsWithUnderscore]
public def source_corestriction (K L : Type) [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (σ : L →ₐ[K] SeparableClosure K)
    (P : FiniteFieldPair K L σ) : NormalizedCorestriction K L σ P := by
  let U := fixingSubgroup K L σ
  letI finiteCosets : Finite (Field.absoluteGaloisGroup K ⧸ U) := P.finite_cosets
  letI cosets : Fintype (Field.absoluteGaloisGroup K ⧸ U) := Fintype.ofFinite _
  let s : Section U := ⟨Quotient.out, Quotient.out_eq⟩
  have ho : IsOpen (U : Set (Field.absoluteGaloisGroup K)) := by
    let e := (separableClosure K (AlgebraicClosure K)).val.comp σ
    let finiteImage : FiniteDimensional K e.fieldRange := e.toLinearMap.finiteDimensional_range
    exact e.fieldRange.fixingSubgroup_isOpen
  let T := cochains (unitsRep K) s ho s
  let f := subgroupCochains P
  refine ⟨(homologyMap f 2 ≫ homologyMap T 2).hom.toLinearMap.toAddMonoidHom, ?_⟩
  intro t ht c
  let u : Section U := ⟨t, ht⟩
  let b := cyclesMap f 2 c
  let Tu := cochains (unitsRep K) u ho u
  refine ⟨cyclesMap Tu 2 b, transfer_values P u c, ?_⟩
  change homologyMap T 2 (homologyMap f 2 (π (unitsRep L) 2 c)) = π (unitsRep K) 2 _
  calc
    _ = homologyMap T 2 (π _ 2 b) := congrArg _
      (ConcreteCategory.congr_hom (homologyπ_naturality f 2) c)
    _ = π _ 2 (cyclesMap T 2 b) := ConcreteCategory.congr_hom (homologyπ_naturality T 2) b
    _ = π _ 2 (cyclesMap (cochains (unitsRep K) s ho u) 2 b) :=
      class_eq _ s ho u s (unitsRepContinuousSMul K).continuous_smul b
    _ = _ := by rw [cochains_outer (unitsRep K) s u ho u]

end WantedExt.AlgebraicGeometry.BrauerInteroperabilityWanted
