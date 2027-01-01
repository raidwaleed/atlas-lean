/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import MathlibExt.RingTheory.RingHom.IntegralAlgClosed
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.RingTheory.Ideal.GoingUp

/-!
# The closed fibres of a finite cover

Let `k` be an algebraically closed field and `π : A → A'` an integral homomorphism of `k`-algebras.
A homomorphism `τ : A → k` of `k`-algebras is a point of `Spec A` with residue field `k`. The points
`τ' : A' → k` of `Spec A'` over it are those with `τ' ∘ π = τ`.

* `AlgHom.exists_comp_eq_of_isIntegral`: if `π` is injective, there is a point `τ'` over every `τ`.
* `AlgebraicGeometry.exists_isFinite_fiber_map_and_jointly_surjective`: let `ν : Z' ⟶ Z` be a finite
  surjective morphism over `Spec A' ⟶ Spec A`. For every `τ`, the fibres of `Z'` over the points
  `τ'` over `τ` have finite morphisms to the fibre of `Z` over `τ`, and their images cover it.

Both rest on one fact: a prime ideal `p` of `A'` whose inverse image in `A` is the kernel of `τ` is
the kernel of a homomorphism `τ'` with `τ' ∘ π = τ`
(`RingHom.exists_comp_algebraMap_eq_and_ker_eq_of_isIntegral_of_isAlgClosed`). For the second
statement, a point of the fibre of `Z` over `τ` lifts to a point of `Z'`, and `p` is the image of
this point in `Spec A'`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {A A' : Type u} [CommRing A] [CommRing A']
  [Algebra k A] [Algebra k A'] {π : A →ₐ[k] A'} (hπ : π.toRingHom.IsIntegral) (τ : A →ₐ[k] k)

include hπ

-- A prime ideal of `A'` over the kernel of `τ` is the kernel of a homomorphism of `k`-algebras over
-- `τ`.
private theorem exists_algHom_ker_eq (p : Ideal A') [p.IsPrime]
    (hp : p.comap π.toRingHom = RingHom.ker τ.toRingHom) :
    ∃ τ' : A' →ₐ[k] k, τ'.comp π = τ ∧ RingHom.ker τ'.toRingHom = p := by
  let : Algebra A A' := π.toRingHom.toAlgebra
  have : Algebra.IsIntegral A A' := ⟨hπ⟩
  obtain ⟨χ, hχ, hker⟩ :=
    RingHom.exists_comp_algebraMap_eq_and_ker_eq_of_isIntegral_of_isAlgClosed τ.toRingHom p hp
  refine ⟨{ χ with commutes' := fun r ↦ ?_ }, AlgHom.ext (RingHom.congr_fun hχ), hker⟩
  exact (congrArg χ (π.commutes r).symm).trans
    ((RingHom.congr_fun hχ (algebraMap k A r)).trans (τ.commutes r))

/-- **Points of an integral extension over an algebraically closed field.** Let `k` be an
algebraically closed field and `π : A → A'` an integral and injective homomorphism of `k`-algebras.
Then every homomorphism `τ : A → k` of `k`-algebras is the composite of `π` with a homomorphism
`τ' : A' → k` of `k`-algebras. -/
theorem AlgHom.exists_comp_eq_of_isIntegral (hinj : Function.Injective π) :
    ∃ τ' : A' →ₐ[k] k, τ'.comp π = τ := by
  let : Algebra A A' := π.toRingHom.toAlgebra
  have : Algebra.IsIntegral A A' := ⟨hπ⟩
  have : (RingHom.ker τ.toRingHom).IsMaximal := RingHom.ker_isMaximal_of_surjective τ.toRingHom
    fun x ↦ ⟨algebraMap k A x, τ.commutes x⟩
  obtain ⟨p, hp, hpτ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := A')
    (RingHom.ker τ.toRingHom)
    (by
      rw [(RingHom.injective_iff_ker_eq_bot (algebraMap A A')).1 hinj]
      exact bot_le)
  obtain ⟨τ', hτ', -⟩ := exists_algHom_ker_eq hπ τ p hpτ
  exact ⟨τ', hτ'⟩

namespace AlgebraicGeometry

variable {Z Z' : Scheme.{u}} {q : Z ⟶ Spec (.of A)} {q' : Z' ⟶ Spec (.of A')} (ν : Z' ⟶ Z)
  [IsFinite ν] [Surjective ν]
  (hν : q' ≫ Spec.map (CommRingCat.ofHom π.toRingHom) = ν ≫ q)

include hν

/-- **The closed fibres of a finite cover.** Let `k` be an algebraically closed field, `π : A → A'`
an integral homomorphism of `k`-algebras, `q : Z ⟶ Spec A` and `q' : Z' ⟶ Spec A'` morphisms of
schemes, and `ν : Z' ⟶ Z` a finite and surjective morphism with `q' ≫ Spec π = ν ≫ q`. Let
`τ : A → k` be a homomorphism of `k`-algebras. The fibre of `q` over `τ` is the fibre product of `Z`
and `Spec k` over `Spec A`, and the fibre of `q'` over a homomorphism `τ' : A' → k` of `k`-algebras
is the fibre product of `Z'` and `Spec k` over `Spec A'`.

Then there is, for every `τ'` with `τ' ∘ π = τ`, a finite morphism `g τ'` from the fibre of `q'`
over `τ'` to the fibre of `q` over `τ`, compatible with `ν` and with the projections to `Spec k`,
such that every point of the fibre of `q` over `τ` lies in the image of one of the `g τ'`. -/
theorem exists_isFinite_fiber_map_and_jointly_surjective :
    ∃ g : ∀ τ' : {τ' : A' →ₐ[k] k // τ'.comp π = τ},
      pullback q' (Spec.map (CommRingCat.ofHom τ'.1.toRingHom)) ⟶
        pullback q (Spec.map (CommRingCat.ofHom τ.toRingHom)),
      (∀ τ', IsFinite (g τ')) ∧
      (∀ τ', g τ' ≫ pullback.fst _ _ = pullback.fst _ _ ≫ ν) ∧
      (∀ τ', g τ' ≫ pullback.snd _ _ = pullback.snd _ _) ∧ ∀ x, ∃ τ' y, g τ' y = x := by
  have hcl (B : Type u) [CommRing B] [Algebra k B] (σ : B →ₐ[k] k) :
      IsClosedImmersion (Spec.map (CommRingCat.ofHom σ.toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ fun x ↦ ⟨algebraMap k B x, σ.commutes x⟩
  have := hcl A τ
  have := hcl A'
  have hcomp (τ' : {τ' : A' →ₐ[k] k // τ'.comp π = τ}) :
      Spec.map (CommRingCat.ofHom τ'.1.toRingHom) ≫ Spec.map (CommRingCat.ofHom π.toRingHom) =
        Spec.map (CommRingCat.ofHom τ.toRingHom) := by
    rw [← Spec.map_comp]
    exact congrArg (fun σ : A →ₐ[k] k ↦ Spec.map (CommRingCat.ofHom σ.toRingHom)) τ'.2
  let g (τ' : {τ' : A' →ₐ[k] k // τ'.comp π = τ}) :
      pullback q' (Spec.map (CommRingCat.ofHom τ'.1.toRingHom)) ⟶
        pullback q (Spec.map (CommRingCat.ofHom τ.toRingHom)) :=
    pullback.lift (pullback.fst _ _ ≫ ν) (pullback.snd _ _) (by
      rw [Category.assoc, ← hν, pullback.condition_assoc, hcomp])
  have h₁ (τ') : g τ' ≫ pullback.fst _ _ = pullback.fst _ _ ≫ ν := pullback.lift_fst _ _ _
  refine ⟨g, fun τ' ↦ ?_, h₁, fun τ' ↦ pullback.lift_snd _ _ _, fun x ↦ ?_⟩
  · have : IsFinite (g τ' ≫ pullback.fst _ _) := by
      rw [h₁]
      infer_instance
    exact IsFinite.of_comp _ (pullback.fst q _)
  · -- a point of `Z'` over the point of `Z`, and the prime ideal of `A'` below it
    obtain ⟨z', hz'⟩ := ν.surjective (pullback.fst q _ x)
    have hker (B : Type u) [CommRing B] [Algebra k B] (σ : B →ₐ[k] k) (y : Spec (.of k)) :
        (Spec.map (CommRingCat.ofHom σ.toRingHom) y).asIdeal = RingHom.ker σ.toRingHom :=
      congrArg (Ideal.comap σ.toRingHom) (Ideal.eq_bot_of_prime (h := y.isPrime) y.asIdeal)
    have hp : (q' z').asIdeal.comap π.toRingHom = RingHom.ker τ.toRingHom := by
      have h₂ : (q' ≫ Spec.map (CommRingCat.ofHom π.toRingHom)) z' =
          Spec.map (CommRingCat.ofHom τ.toRingHom) (pullback.snd q _ x) := by
        rw [hν, Scheme.Hom.comp_apply, hz', ← Scheme.Hom.comp_apply, pullback.condition,
          Scheme.Hom.comp_apply]
      rw [← hker A τ (pullback.snd q _ x), ← h₂]
      rfl
    have := (q' z').isPrime
    obtain ⟨τ', hτ', hτ''⟩ := exists_algHom_ker_eq hπ τ (q' z').asIdeal hp
    obtain ⟨y, hy⟩ : z' ∈ Set.range (pullback.fst q'
        (Spec.map (CommRingCat.ofHom τ'.toRingHom))) := by
      rw [Scheme.Pullback.range_fst]
      exact ⟨IsLocalRing.closedPoint k, PrimeSpectrum.ext ((hker A' τ' _).trans hτ'')⟩
    refine ⟨⟨τ', hτ'⟩, y, (pullback.fst q _).isClosedEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, h₁, Scheme.Hom.comp_apply, hy, hz']

end AlgebraicGeometry
