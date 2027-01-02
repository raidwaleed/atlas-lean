/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.BrauerSourceCorestriction

/-!
# Tests for corestriction on continuous Brauer classes

For a finite extension `L/K` with a `K`-embedding `σ : L → Kˢᵉᵖ` and a supplied `FiniteFieldPair`,
each representative realizes its transversal's `transferValue`, while its cohomology class is
independent of the transversal. We compare two sections after adding a continuous coboundary.
When the target absolute Galois group is locally compact, the transfer values are locally constant.
For `ℚ/ℚ`, the identity section recovers the original cocycle values.
-/

noncomputable section

namespace MathlibExtTest.BrauerSourceCorestriction

open AlgebraicGeometry.BrauerCoefficients AlgebraicGeometry.BrauerCorestriction
open WantedExt.AlgebraicGeometry.BrauerInteroperabilityWanted
open ContinuousCohomology.VertexTransfer CategoryTheory

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  (σ : L →ₐ[K] SeparableClosure K) (P : FiniteFieldPair K L σ)

example (s t : Section (fixingSubgroup K L σ)) (c : TwoCocycles L)
    (e : (TopRep.homogeneousCochains (unitsRep L)).X 1) :
    let b := (TopRep.homogeneousCochains (unitsRep L)).toCycles 1 2 e
    ∃ d d' : TwoCocycles K, cocycleClass K d = cocycleClass K d' ∧
      (∀ g h, inhomogeneousValue K d g h = transferValue K L σ P s.val s.property c g h) ∧
      ∀ g h, inhomogeneousValue K d' g h = transferValue K L σ P t.val t.property (c + b) g h := by
  intro b
  let cor := source_corestriction K L σ P
  obtain ⟨d, hd, hc⟩ := cor.property s.val s.property c
  obtain ⟨d', hd', hc'⟩ := cor.property t.val t.property (c + b)
  have hb : cocycleClass L b = 0 := ConcreteCategory.congr_hom
    ((TopRep.homogeneousCochains (unitsRep L)).toCycles_comp_homologyπ 1 2) e
  exact ⟨d, d', by rw [← hc, ← hc', map_add, hb, add_zero], hd, hd'⟩

example [LocallyCompactSpace (Field.absoluteGaloisGroup K)]
    (t : Section (fixingSubgroup K L σ)) (c : TwoCocycles L) :
    IsLocallyConstant (fun p : Field.absoluteGaloisGroup K × Field.absoluteGaloisGroup K =>
      transferValue K L σ P t.val t.property c p.1 p.2) := by
  obtain ⟨d, hd, _⟩ := (source_corestriction K L σ P).property t.val t.property c
  convert (locallyConstantValues K d).isLocallyConstant using 1
  exact funext fun p => (hd p.1 p.2).symm

private abbrev rationalEmbedding := Algebra.ofId ℚ (SeparableClosure ℚ)

private abbrev rationalFixers := fixingSubgroup ℚ ℚ rationalEmbedding

private def rationalPair : FiniteFieldPair ℚ ℚ rationalEmbedding where
  closure := RingEquiv.refl _
  closure_base _ := rfl
  galois :=
    { toFun g := ⟨g, IntermediateField.fixingSubgroup_bot.ge (Subgroup.mem_top g)⟩
      invFun := Subtype.val
      left_inv _ := rfl
      right_inv _ := rfl
      map_mul' _ _ := rfl
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtype_val }
  equivariant _ _ := rfl
  finite_cosets := by
    change Finite (_ ⧸ rationalFixers)
    rw [show rationalFixers = ⊤ from IntermediateField.fixingSubgroup_bot]
    infer_instance
  open_subgroup := by
    change IsOpen (rationalFixers : Set (Field.absoluteGaloisGroup ℚ))
    rw [show rationalFixers = ⊤ from IntermediateField.fixingSubgroup_bot]
    exact isOpen_univ

private def identitySection : Section rationalFixers :=
  ⟨fun _ => 1, fun q =>
    (QuotientGroup.subsingleton_iff.mpr IntermediateField.fixingSubgroup_bot).elim _ q⟩

private theorem identity_values (c : TwoCocycles ℚ) (g h : Field.absoluteGaloisGroup ℚ) :
    transferValue ℚ ℚ rationalEmbedding rationalPair identitySection.val identitySection.property
      c g h = inhomogeneousValue ℚ c g h := by
  let singleCoset : Subsingleton (Field.absoluteGaloisGroup ℚ ⧸ rationalFixers) :=
    QuotientGroup.subsingleton_iff.mpr IntermediateField.fixingSubgroup_bot
  let uniqueCoset : Unique (Field.absoluteGaloisGroup ℚ ⧸ rationalFixers) :=
    uniqueOfSubsingleton (QuotientGroup.mk 1)
  simp only [transferValue, Fintype.sum_unique, identitySection, transversalWord, inv_one,
    one_mul, mul_one]
  rfl

example (c : TwoCocycles ℚ) :
    ∃ c' : TwoCocycles ℚ,
      (source_corestriction ℚ ℚ rationalEmbedding rationalPair).val (cocycleClass ℚ c) =
        cocycleClass ℚ c' ∧
      ∀ g h, inhomogeneousValue ℚ c' g h = inhomogeneousValue ℚ c g h := by
  obtain ⟨c', hvalues, hclass⟩ := (source_corestriction ℚ ℚ rationalEmbedding rationalPair).property
    identitySection.val identitySection.property c
  exact ⟨c', hclass, fun g h => (hvalues g h).trans (identity_values c g h)⟩

end MathlibExtTest.BrauerSourceCorestriction
