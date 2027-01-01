/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_AlgebraicGeometry_SmoothOfRelativeDimension_topologicalKrullDim_le.lean` and
`P2M/Sol/S_AlgebraicGeometry_SmoothOfRelativeDimension_topologicalKrullDim_le.lean`, and
`Theorems/Thm_AlgebraicGeometry_SmoothOfRelativeDimension_le_topologicalKrullDim.lean`
and
`P2M/Sol/S_AlgebraicGeometry_SmoothOfRelativeDimension_le_topologicalKrullDim.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Smooth.Kaehler
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Topology.KrullDimension
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.Algebra.Module.SpanRankOperations
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Defs.Induced
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.Smooth.Local

/-!
# Krull dimension bounds for smooth morphisms

A scheme smooth of relative dimension `n` over a field has topological
Krull dimension at most `n`; if it is nonempty, its dimension equals `n`.
A standard smooth algebra of relative dimension `n` over a field is étale
over a polynomial ring in `n` variables. The upper bound uses that distinct
comparable primes of an étale algebra have distinct contractions, and
globalizes over an affine open cover. The lower bound contracts a maximal
ideal to the polynomial ring, where every maximal ideal has height `n`,
and uses going-down. Going-down also gives that a ring has Krull dimension
at most that of any faithfully flat algebra over it.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

/-- Krull dimension does not increase along faithfully flat ring maps. -/
theorem ringKrullDim_le_of_faithfullyFlat (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] : ringKrullDim R ≤ ringKrullDim S := by
  change (⨆ p : LTSeries (PrimeSpectrum R), (p.length : WithBot ℕ∞)) ≤ _
  refine iSup_le fun l => ?_
  obtain ⟨P, hP, hPo⟩ :=
    Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := S) l.last.asIdeal
  obtain ⟨L', hlen, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingDown (S := S) l P
  calc ((l.length : WithBot ℕ∞)) = L'.length := by rw [hlen]
    _ ≤ Order.krullDim (PrimeSpectrum S) := Order.LTSeries.length_le_krullDim L'

/-- A standard smooth algebra of relative dimension `n` has Krull dimension
at most `n`. -/
theorem ringKrullDim_le_of_isStandardSmoothOfRelativeDimension
    {K : Type*} [Field K] {B : Type*} [CommRing B] [Algebra K B] (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n K B] : ringKrullDim B ≤ n := by
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial n K B
  algebraize [g.toRingHom]
  have : Algebra.QuasiFinite (MvPolynomial (Fin n) K) B :=
    ⟨fun _ _ ↦ Algebra.FormallyUnramified.finite_of_free _ _⟩
  have hdim : ringKrullDim (MvPolynomial (Fin n) K) = n := by simp
  rw [← hdim]
  exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap _ B)) fun P Q h ↦
    lt_of_le_of_ne (Ideal.comap_mono h.le) fun e ↦ h.ne <| PrimeSpectrum.ext <|
      Algebra.QuasiFinite.eq_of_le_of_under_eq (R := MvPolynomial (Fin n) K) _ _ h.le
        congr(($e).asIdeal)

namespace SmoothKrullDimAux

/-- A standard smooth algebra map from a field has Krull dimension at most
the relative dimension. -/
theorem ringKrullDim_le_of_ringHom {R S : Type*} [CommRing R] [CommRing S] (hR : IsField R)
    (φ : R →+* S) (n : ℕ) (hφ : φ.IsStandardSmoothOfRelativeDimension n) :
    ringKrullDim S ≤ n := by
  let _ := hR.toField
  let _ := φ.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension n R S := hφ
  exact ringKrullDim_le_of_isStandardSmoothOfRelativeDimension (K := R) n

open CategoryTheory AlgebraicGeometry Topology

attribute [local instance] specializationOrder

private theorem topologicalKrullDim_le_of_forall_exists_isOpenEmbedding
    {X : Type u} [TopologicalSpace X] [QuasiSober X] [T0Space X] (n : WithBot ℕ∞)
    (h : ∀ x : X, ∃ (U : Type u) (_ : TopologicalSpace U) (g : U → X),
      IsOpenEmbedding g ∧ x ∈ Set.range g ∧ topologicalKrullDim U ≤ n) :
    topologicalKrullDim X ≤ n := by
  rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)),
    Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun x => ?_
  obtain ⟨U, _, g, hg, ⟨y, rfl⟩, hU⟩ := h x
  have : QuasiSober U := hg.quasiSober
  have : T0Space U := hg.isEmbedding.t0Space
  rw [hg.coheight_eq (x := y)]
  calc (↑(Order.coheight y) : WithBot ℕ∞) ≤ Order.krullDim U := Order.coheight_le_krullDim _
    _ = topologicalKrullDim U :=
        (Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := U))).symm
    _ ≤ n := hU

/-- Let `K` be a field and `f : X ⟶ Spec K` be smooth of relative dimension `n`. Then every
`x : X` has an affine open neighbourhood `V` for which the induced map `Γ(Spec K, ⊤) → Γ(X, V)`
is standard smooth of relative dimension `n`, and `Γ(Spec K, ⊤)` is a field. -/
private theorem exists_standardSmooth_affine_chart {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of K)) (n : ℕ) [SmoothOfRelativeDimension n f] (x : X) :
    IsField Γ(Spec (CommRingCat.of K), ⊤) ∧
      ∃ (V : X.Opens) (_ : IsAffineOpen V) (_ : x ∈ V) (e : V ≤ f ⁻¹ᵁ ⊤),
        (f.appLE ⊤ V e).hom.IsStandardSmoothOfRelativeDimension n := by
  obtain ⟨U, hU, V, hV, hxV, e, hf⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n) (f := f) x
  have hU' : U = ⊤ := by
    have : Subsingleton (Spec (CommRingCat.of K)) :=
      inferInstanceAs (Subsingleton (PrimeSpectrum K))
    apply TopologicalSpace.Opens.coe_inj.mp
    rw [TopologicalSpace.Opens.coe_top]
    exact (show ((U : Set _).Nonempty) from ⟨f.base x, e hxV⟩).eq_univ
  subst hU'
  have hK : IsField Γ(Spec (CommRingCat.of K), ⊤) :=
    MulEquiv.isField (Field.toIsField K)
      (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.toMulEquiv
  exact ⟨hK, V, hV, hxV, e, hf⟩

/-- An affine open `V` of a scheme `X` has topological Krull dimension equal to the Krull
dimension of its ring of sections `Γ(X, V)`. -/
private theorem topologicalKrullDim_eq_ringKrullDim_of_isAffineOpen {X : Scheme.{u}}
    {V : X.Opens} (hV : IsAffineOpen V) : topologicalKrullDim ↥V = ringKrullDim Γ(X, V) :=
  (IsHomeomorph.topologicalKrullDim_eq _ hV.isoSpec.hom.homeomorph.isHomeomorph).trans
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(X, V))

end SmoothKrullDimAux

/-- A scheme smooth of relative dimension `n` over a field has topological
Krull dimension at most `n`. -/
theorem AlgebraicGeometry.SmoothOfRelativeDimension.topologicalKrullDim_le
    {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K)) (n : ℕ)
    [SmoothOfRelativeDimension n f] : topologicalKrullDim X ≤ n := by
  refine SmoothKrullDimAux.topologicalKrullDim_le_of_forall_exists_isOpenEmbedding
    (X := X) n fun x => ?_
  obtain ⟨hK, V, hV, hxV, e, hf⟩ := SmoothKrullDimAux.exists_standardSmooth_affine_chart f n x
  refine ⟨↥V, inferInstance, Subtype.val, V.2.isOpenEmbedding_subtypeVal, ⟨⟨x, hxV⟩, rfl⟩, ?_⟩
  rw [SmoothKrullDimAux.topologicalKrullDim_eq_ringKrullDim_of_isAffineOpen hV]
  exact SmoothKrullDimAux.ringKrullDim_le_of_ringHom hK _ n hf

namespace SmoothKrullDimLowerAux

open TopologicalSpace

private theorem height_eq_of_isMaximal_mvPolynomial (L : Type u) [Field L] :
    ∀ (n : ℕ) (𝔭 : Ideal (MvPolynomial (Fin n) L)), 𝔭.IsMaximal → 𝔭.height = n := by
  intro n
  induction n with
  | zero =>
    intro 𝔭 h𝔭
    simpa using Ideal.height_le_ringKrullDim_of_ne_top h𝔭.ne_top
  | succ n ih =>
    intro 𝔭 h𝔭
    let e : MvPolynomial (Fin (n + 1)) L ≃+* Polynomial (MvPolynomial (Fin n) L) :=
      (MvPolynomial.finSuccEquiv L n).toRingEquiv
    let 𝔮 : Ideal (Polynomial (MvPolynomial (Fin n) L)) :=
      𝔭.map (e : MvPolynomial (Fin (n + 1)) L →+* Polynomial (MvPolynomial (Fin n) L))
    have : 𝔮.IsMaximal := Ideal.map_isMaximal_of_equiv e
    let p : Ideal (MvPolynomial (Fin n) L) := 𝔮.under (MvPolynomial (Fin n) L)
    have hp : p.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing 𝔮
    rw [← RingEquiv.height_map e 𝔭]
    change 𝔮.height = _
    rw [Polynomial.height_eq_height_add_one p, ih p hp]
    norm_cast

private theorem le_ringKrullDim_of_isStandardSmoothOfRelativeDimension {L R : Type u}
    [CommRing L] (hL : IsField L) [CommRing R] [Nontrivial R] (φ : L →+* R) (n : ℕ)
    (hφ : φ.IsStandardSmoothOfRelativeDimension n) :
    (n : WithBot ℕ∞) ≤ ringKrullDim R := by
  let _ : Field L := hL.toField
  obtain ⟨g, -, hg⟩ := hφ.exists_etale_mvPolynomial
  algebraize [g]
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal R
  have h𝔭 : (𝔪.under (MvPolynomial (Fin n) L)).IsMaximal := by
    let _ : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
    have : Algebra.FiniteType (MvPolynomial (Fin n) L) (R ⧸ 𝔪) :=
      Algebra.FiniteType.trans (S := R) inferInstance inferInstance
    have := finite_of_finite_type_of_isJacobsonRing (MvPolynomial (Fin n) L) (R ⧸ 𝔪)
    have : (⊥ : Ideal (R ⧸ 𝔪)).LiesOver 𝔪 := ⟨by
      rw [Ideal.under_def, Ideal.Quotient.algebraMap_eq, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]⟩
    rw [Ideal.LiesOver.over (P := (⊥ : Ideal (R ⧸ 𝔪))) (p := 𝔪), Ideal.under_under]
    exact Ideal.isMaximal_under_of_isIntegral_of_isMaximal _
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing (MvPolynomial (Fin n) L) R
  refine le_trans ?_ (Ideal.height_le_ringKrullDim_of_ne_top h𝔪.ne_top)
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (𝔪.under (MvPolynomial (Fin n) L)) 𝔪,
    height_eq_of_isMaximal_mvPolynomial L n _ h𝔭]
  exact_mod_cast le_self_add

end SmoothKrullDimLowerAux

/-- A nonempty scheme smooth of relative dimension `n` over a field has
topological Krull dimension at least `n`. -/
theorem AlgebraicGeometry.SmoothOfRelativeDimension.le_topologicalKrullDim
    {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K)) (n : ℕ)
    [SmoothOfRelativeDimension n f] [Nonempty X] :
    (n : WithBot ℕ∞) ≤ topologicalKrullDim X := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨hK, V, hV, hxV, e, hf⟩ := SmoothKrullDimAux.exists_standardSmooth_affine_chart f n x
  have hne : Nonempty (PrimeSpectrum Γ(X, V)) :=
    ⟨(hV.isoSpec.hom.base ⟨x, hxV⟩ : PrimeSpectrum Γ(X, V))⟩
  haveI : Nontrivial Γ(X, V) := PrimeSpectrum.nonempty_iff_nontrivial.mp hne
  have hring : (n : WithBot ℕ∞) ≤ ringKrullDim Γ(X, V) :=
    SmoothKrullDimLowerAux.le_ringKrullDim_of_isStandardSmoothOfRelativeDimension hK _ n hf
  rw [← SmoothKrullDimAux.topologicalKrullDim_eq_ringKrullDim_of_isAffineOpen hV] at hring
  exact hring.trans (topologicalKrullDim_subspace_le X (V : Set X))
