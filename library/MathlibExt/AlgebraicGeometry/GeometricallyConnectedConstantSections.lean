/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Flat.FaithfullyFlat.Descent

/-!
# Global functions on a proper, geometrically reduced and geometrically connected scheme

Let `X` be a scheme which is proper, geometrically reduced and geometrically connected over a field
`k`. Then the global functions on `X` are the constants: `H⁰(X, 𝒪_X) = k`.

* `HasConstantGlobalSections.of_isReduced_of_connectedSpace`: the case of an algebraically closed
  field, for a scheme which is connected, reduced and universally closed over the field.
* `HasConstantGlobalSections.of_geometricallyReduced_of_geometricallyConnected`: the statement over
  any field.

## Proof

Let first `k` be algebraically closed, and `X` connected and reduced. The ring of global functions
is reduced and integral over `k`, and its only idempotents are zero and one, since `X` is connected.
So it is a field: for an element `b` there are a number `r` and an element `c` with
`b ^ r = b ^ (r + 1) * c`; then `b = b ^ 2 * c`, since the ring is reduced, and `b * c` is
idempotent. A field which is integral over an algebraically closed field `k` is `k` itself.

In general, let `K` be an algebraic closure of `k`. The base change of `X` to `K` is connected,
reduced and proper over `K`, so its global functions are the elements of `K`. Since `X` is
quasi-compact, the global functions on `X`, tensored with `K` over `k`, embed in those on the base
change. So this tensor product is `K`, and by faithfully flat descent the global functions on `X`
are the elements of `k`.

## References

* [The Stacks project authors, *The Stacks Project* (Tag 0BUG, Lemma 33.9.3)][stacks-project]
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

-- A nonzero reduced ring which is integral over a field and whose only idempotents are zero and one
-- is a field.
private theorem isField_of_isIntegral {K B : Type*} [Field K] [CommRing B] [Nontrivial B]
    [IsReduced B] [Algebra K B] [Algebra.IsIntegral K B]
    (h : ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1) : IsField B := by
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {b} hb ↦ ?_⟩
  obtain ⟨p, hp, hpb⟩ := Algebra.IsIntegral.isIntegral (R := K) b
  obtain ⟨g, hg, hg₀⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp.ne_zero 0
  rw [map_zero, sub_zero] at hg hg₀
  set r := p.rootMultiplicity 0
  have ha : g.coeff 0 ≠ 0 := fun h ↦ hg₀ (Polynomial.X_dvd_iff.2 h)
  -- `b ^ r` is a multiple of `b ^ (r + 1)`
  obtain ⟨c, hc⟩ : ∃ c : B, b ^ r = b ^ (r + 1) * c := by
    have h₁ : b ^ r * Polynomial.aeval b g = 0 := by
      have h₂ : Polynomial.aeval b p = 0 := hpb
      rw [hg] at h₂
      simpa using h₂
    have h₃ : Polynomial.aeval b g =
        b * Polynomial.aeval b g.divX + algebraMap K B (g.coeff 0) := by
      conv_lhs => rw [← Polynomial.X_mul_divX_add g]
      rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
    refine ⟨-(algebraMap K B (g.coeff 0)⁻¹ * Polynomial.aeval b g.divX), ?_⟩
    have h₄ : algebraMap K B (g.coeff 0)⁻¹ * algebraMap K B (g.coeff 0) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ ha, map_one]
    rw [h₃] at h₁
    linear_combination algebraMap K B (g.coeff 0)⁻¹ * h₁ - b ^ r * h₄
  -- so `b = b ^ 2 * c`, and `b * c` is idempotent
  have hbc : b * (1 - b * c) = 0 := by
    refine IsReduced.eq_zero _ ⟨r + 1, ?_⟩
    have h₁ : b ^ r * (1 - b * c) = 0 := by linear_combination hc
    rw [mul_pow, pow_succ, pow_succ]
    linear_combination b * (1 - b * c) ^ r * h₁
  have he : IsIdempotentElem (b * c) := by
    change b * c * (b * c) = b * c
    linear_combination -c * hbc
  obtain h₀ | h₁ := h _ he
  · exact absurd (by simpa [h₀] using hbc) hb
  · exact ⟨c, h₁⟩

-- The only idempotent global functions on a connected scheme are zero and one.
private theorem eq_zero_or_one_of_isIdempotentElem {Y : Scheme.{u}} [PreconnectedSpace Y]
    {e : Γ(Y, ⊤)} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  -- the open subsets on which `e` and `1 - e` are invertible are complementary
  have h₁ : ((Y.basicOpen e : Set Y))ᶜ = Y.basicOpen (1 - e) := by
    ext y
    have hy : y ∈ (⊤ : Y.Opens) := trivial
    let g := Y.presheaf.germ ⊤ y hy
    have hg : g (1 - e) = 1 - g e := by rw [map_sub, map_one]
    have h₀ : g e * g (1 - e) = 0 := by
      rw [← map_mul, mul_sub, mul_one, he, sub_self, map_zero]
    rw [Set.mem_compl_iff, SetLike.mem_coe, SetLike.mem_coe, Y.mem_basicOpen _ _ hy,
      Y.mem_basicOpen _ _ hy]
    constructor
    · intro h
      exact hg ▸ (IsLocalRing.isUnit_or_isUnit_one_sub_self (g e)).resolve_left h
    · intro h h'
      exact (h'.mul h).ne_zero h₀
  have h₂ : IsClopen (Y.basicOpen e : Set Y) :=
    ⟨⟨h₁ ▸ (Y.basicOpen (1 - e)).isOpen⟩, (Y.basicOpen e).isOpen⟩
  have h₃ : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  obtain h | h := isClopen_iff.1 h₂
  · refine .inl ((IsUnit.mul_left_eq_zero (Y.toRingedSpace.isUnit_of_isUnit_germ ⊤ (1 - e)
      fun y hy ↦ (Y.mem_basicOpen _ _ hy).1 ?_)).1 h₃)
    have h₄ : y ∈ ((Y.basicOpen e : Set Y))ᶜ := by rw [h]; exact fun h ↦ h
    rwa [h₁] at h₄
  · refine .inr (sub_eq_zero.1 ((IsUnit.mul_right_eq_zero
      (Y.toRingedSpace.isUnit_of_isUnit_germ ⊤ e fun y hy ↦ (Y.mem_basicOpen _ _ hy).1 ?_)).1
        h₃)).symm
    exact h.ge (Set.mem_univ y)

/-- **Global functions on a connected reduced scheme over an algebraically closed field.** Let `K`
be an algebraically closed field and `Y` a connected and reduced scheme which is universally closed
(for example proper) over `K`. Then the structure map `K → H⁰(Y, 𝒪_Y)` is bijective.

This generalizes `HasConstantGlobalSections.of_isIntegral`, the case of an integral scheme: here `Y`
may be reducible. -/
theorem HasConstantGlobalSections.of_isReduced_of_connectedSpace {K : Type u} [Field K]
    [IsAlgClosed K] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of K)) [UniversallyClosed g] [IsReduced Y]
    [ConnectedSpace Y] : HasConstantGlobalSections g := by
  let : Algebra K Γ(Y, ⊤) := (globalScalarMap g).toAlgebra
  have : Algebra.IsIntegral K Γ(Y, ⊤) := by
    constructor
    change (globalScalarMap g).IsIntegral
    apply RingHom.isIntegral_respectsIso.2
      (e := (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv)
    exact isIntegral_appTop_of_universallyClosed g
  have hB : IsField Γ(Y, ⊤) := isField_of_isIntegral (K := K) fun e he ↦
    eq_zero_or_one_of_isIdempotentElem he
  let := hB.toField
  exact ⟨IsAlgClosed.algebraMap_bijective_of_isIntegral⟩

-- Let `K` be an extension of the field `k`, and `X` a quasi-compact scheme over `k`. If the global
-- functions on the base change of `X` to `K` are the elements of `K`, then those on `X` are the
-- elements of `k`.
private theorem bijective_of_baseChange {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [CompactSpace X]
    (h : Function.Bijective (globalScalarMap
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K)))))) :
    Function.Bijective (globalScalarMap f) := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have H : IsPullback (pullback.fst f g) (pullback.snd f g) f g := .of_hasPullback f g
  have happ {A B : Scheme.{u}} (a : A ⟶ B) : a.appLE ⊤ ⊤ le_top = a.appTop :=
    Scheme.Hom.appLE_eq_app a
  let φ := f.appLE ⊤ ⊤ le_top
  let ψ := g.appLE ⊤ ⊤ le_top
  let σ := pushoutSection H (US := ⊤) (UT := ⊤) (UX := ⊤) (UY := ⊤) le_top le_top (by simp)
  have hσ : Function.Injective σ.hom := by
    have : Mono σ := mono_pushoutSection_of_isCompact_of_flat_right H (US := ⊤) (UT := ⊤)
      (UX := ⊤) (UY := ⊤) le_top le_top (by simp) (isAffineOpen_top _) (isAffineOpen_top _)
      isCompact_univ
    exact (ConcreteCategory.mono_iff_injective_of_preservesPullback σ).1 this
  -- the base change of the structure map of `X` is bijective
  have h₁ : Function.Bijective ((pullback.snd f g).appLE ⊤ ⊤ le_top).hom := by
    rw [happ]
    refine (Function.Bijective.of_comp_iff _ (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (.of K)).inv)).1 h
  have h₂ : pushout.inr φ ψ ≫ σ = (pullback.snd f g).appLE ⊤ ⊤ le_top := pushout.inr_desc _ _ _
  have h₃ : Function.Bijective (pushout.inr φ ψ).hom := by
    rw [← h₂] at h₁
    refine ⟨Function.Injective.of_comp (f := σ.hom) h₁.1, fun p ↦ ?_⟩
    obtain ⟨c, hc⟩ := h₁.2 (σ.hom p)
    exact ⟨c, hσ hc⟩
  -- faithfully flat descent
  have h₄ : ψ.hom.FaithfullyFlat := by
    have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
    have : Nonempty (Spec (.of K)) := inferInstanceAs (Nonempty (PrimeSpectrum K))
    have : Surjective g := ⟨fun y ↦ ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
    have h : g.appTop.hom.FaithfullyFlat :=
      (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine g).1 ⟨inferInstance, this⟩
    rwa [← happ] at h
  have h₅ : Function.Bijective φ.hom := by
    let P : CommRingCat.{u} := pushout φ ψ
    let α : Γ(X, ⊤) ⟶ P := pushout.inl φ ψ
    let β : Γ(Spec (.of K), ⊤) ⟶ P := pushout.inr φ ψ
    have hP : IsPushout φ ψ α β := .of_hasPushout φ ψ
    let : Algebra Γ(Spec (.of k), ⊤) Γ(X, ⊤) := φ.hom.toAlgebra
    let : Algebra Γ(Spec (.of k), ⊤) Γ(Spec (.of K), ⊤) := ψ.hom.toAlgebra
    let : Algebra Γ(X, ⊤) P := α.hom.toAlgebra
    let : Algebra Γ(Spec (.of K), ⊤) P := β.hom.toAlgebra
    let : Algebra Γ(Spec (.of k), ⊤) P := (φ ≫ α).hom.toAlgebra
    have : IsScalarTower Γ(Spec (.of k), ⊤) Γ(X, ⊤) P := .of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower Γ(Spec (.of k), ⊤) Γ(Spec (.of K), ⊤) P := .of_algebraMap_eq fun r ↦
      congrArg (fun θ : Γ(Spec (.of k), ⊤) ⟶ P ↦ θ.hom r) hP.w
    have : Algebra.IsPushout Γ(Spec (.of k), ⊤) Γ(X, ⊤) Γ(Spec (.of K), ⊤) P :=
      CommRingCat.isPushout_iff_isPushout.1 hP
    exact RingHom.FaithfullyFlat.codescendsAlong_bijective h₄ h₃
  have h₆ : Function.Bijective f.appTop.hom := by
    rw [← happ]
    exact h₅
  exact h₆.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv)

/-- **Global functions on a proper, geometrically reduced and geometrically connected scheme.** Let
`k` be a field and `X` a scheme which is proper, geometrically reduced and geometrically connected
over `k`. Then the structure map `k → H⁰(X, 𝒪_X)` is bijective, that is, `H⁰(X, 𝒪_X) = k`.

This generalizes `HasConstantGlobalSections.of_geometricallyIntegral`, the case of a geometrically
integral scheme: here `X` may be reducible.

Source: [The Stacks project authors, *The Stacks Project* (Tag 0BUG, Lemma 33.9.3, seventh
item)][stacks-project]. -/
theorem HasConstantGlobalSections.of_geometricallyReduced_of_geometricallyConnected {k : Type u}
    [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] [GeometricallyReduced f]
    [GeometricallyConnected f] : HasConstantGlobalSections f := by
  have : CompactSpace X := (quasiCompact_iff_compactSpace f).1 inferInstance
  let g := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
  have : IsReduced (pullback f g) :=
    GeometricallyReduced.geometrically_isReduced _ _ _ (.of_hasPullback f g)
  have : ConnectedSpace (pullback f g :) :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _ (.of_hasPullback f g)
  exact ⟨bijective_of_baseChange f
    (HasConstantGlobalSections.of_isReduced_of_connectedSpace (pullback.snd f g)).bijective⟩

end MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
