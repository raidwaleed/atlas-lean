/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Flat.Basic
import MathlibExt.RingTheory.Flat.FGSubalgebraTensorProduct
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.Finiteness.FinitePresentationLocal
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import Mathlib.Tactic

/-!
# Equalizers of flat algebras, tested on geometric fibres

Let `R` be a commutative ring, `X` and `Y` flat `R`-algebras of finite presentation, and `ρ₁` and
`ρ₂` two homomorphisms of `R`-algebras from `X` to `Y`. Suppose that, for every algebraically closed
field `Ω` over `R`, the equalizer of the two homomorphisms from `Ω ⊗ X` to `Ω ⊗ Y` is `Ω`. Then the
equalizer of `ρ₁` and `ρ₂` is `R` (`Module.Flat.bijective_algebraMap_equalizer`). For a Noetherian
ring `R` and arbitrary flat modules, there are the statements of `ExactOfFibers` and
`GeometricFibreExactness`. Here `R` is arbitrary.

## Proof

The algebra `X` is faithfully flat over `R`, because its fibres are not zero. So we may replace `R`
by `X`, and we may assume that there is a homomorphism of `R`-algebras `r : X ⟶ R`. Then it suffices
to show that an element `h` of `X` is zero if `ρ₁ h = ρ₂ h` and `r h = 0`.

Suppose that `h` is not zero. Let `𝔭` be a prime of `R` which is minimal over the annihilator of
`h`. We replace `R` by its localization at `𝔭`. Now `R` is a local ring, and every element of its
maximal ideal has a power which annihilates `h`. The algebras `X` and `Y`, the homomorphisms and the
element `h` are defined over a Noetherian local subring `S` of `R` whose maximal ideal is contained
in the maximal ideal of `R`: there are flat `S`-algebras `X'` and `Y'` with `X = R ⊗ X'` and
`Y = R ⊗ Y'` (`Module.Flat.exists_fg_subalgebra_flat_tensorProduct`). So `h` is an element of `X'`
which is annihilated by a power of every element of the maximal ideal of `S`. Since `S` is
Noetherian, the elements of `X'` on which `ρ₁ = ρ₂` and `r = 0` then contain a nonzero element `y`
which is annihilated by the maximal ideal of `S`.

Let `L` be the set of the elements of `S` which are annihilated by the maximal ideal of `S`. This is
a vector space over the residue field. Since `X'` is flat, `y` is the image of an element `w` of
`L ⊗ X'`. Since `Y'` is flat, the images of `w` under `L ⊗ ρ₁` and `L ⊗ ρ₂` are equal, and
`(L ⊗ r) w = 0`. By the assumption on the geometric fibre over the closed point, `w` is of the form
`l ⊗ 1` for an element `l` of `L`. So `l = (L ⊗ r) w = 0`, and `y = 0`. This is a contradiction.
-/

@[expose] public section

open TensorProduct IsLocalRing

universe u

namespace Module.Flat

-- Let `S` be a local ring whose maximal ideal is finitely generated, `X` and `Y` flat modules,
-- `d : X ⟶ Y` linear, `e : X` and `r : X ⟶ S` linear with `r e = 1`. Suppose that the kernel of `d`
-- after the base change to a field over the residue field is spanned by `e`. Then an element of the
-- kernels of `d` and `r` which is killed by the maximal ideal is zero.
private theorem eq_zero_of_smul_eq_zero {S X Y K : Type*} [CommRing S] [IsLocalRing S] [Field K]
    [Algebra S K] [IsLocalHom (algebraMap S K)] [AddCommGroup X] [Module S X] [AddCommGroup Y]
    [Module S Y] [Module.Flat S X] [Module.Flat S Y] (hS : (maximalIdeal S).FG)
    (d : X →ₗ[S] Y) (r : X →ₗ[S] S) (e : X) (he : r e = 1)
    (hK : ∀ z : K ⊗[S] X, d.lTensor K z = 0 → ∃ c : K, z = c ⊗ₜ e)
    {h : X} (h₁ : d h = 0) (h₂ : r h = 0) (h₃ : ∀ a ∈ maximalIdeal S, a • h = 0) : h = 0 := by
  classical
  obtain ⟨n, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hS
  -- the socle of `S`
  let φ : S →ₗ[S] (Fin n → S) := LinearMap.pi fun i ↦ LinearMap.mulLeft S (g i)
  let L := LinearMap.ker φ
  have hL (a : S) (ha : a ∈ maximalIdeal S) (l : L) : a • l = 0 := by
    have h₄ : maximalIdeal S ≤ (Submodule.span S {(l : S)}).annihilator := by
      rw [← hg, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_annihilator_span_singleton]
      exact congrFun l.2 i
    exact Subtype.ext ((Submodule.mem_annihilator_span_singleton _ _).1 (h₄ ha))
  -- `h` comes from the socle
  obtain ⟨w, hw⟩ : ∃ w : L ⊗[S] X, L.subtype.rTensor X w = 1 ⊗ₜ h := by
    refine (Module.Flat.rTensor_exact X (LinearMap.exact_subtype_ker_map φ) _).1 ?_
    have h₄ : φ 1 = ∑ i, g i • Pi.single i (1 : S) := by
      funext j
      simp [φ, Finset.sum_apply, Pi.single_apply]
    rw [LinearMap.rTensor_tmul, h₄, TensorProduct.sum_tmul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [TensorProduct.smul_tmul, h₃ _ (hg ▸ Submodule.subset_span ⟨i, rfl⟩),
      TensorProduct.tmul_zero]
  have hwd : d.lTensor L w = 0 := by
    refine Module.Flat.rTensor_preserves_injective_linearMap (M := Y) L.subtype
      L.injective_subtype ?_
    rw [map_zero, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, hw, LinearMap.lTensor_tmul, h₁,
      TensorProduct.tmul_zero]
  have hwr : r.lTensor L w = 0 := by
    refine Module.Flat.rTensor_preserves_injective_linearMap (M := S) L.subtype
      L.injective_subtype ?_
    rw [map_zero, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, hw, LinearMap.lTensor_tmul, h₂,
      TensorProduct.tmul_zero]
  -- the image of `w` under every linear map from the socle to `K` is zero
  have key (l : L →ₗ[S] K) : l.rTensor X w = 0 := by
    obtain ⟨c, hc⟩ := hK (l.rTensor X w) (by
      rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
        LinearMap.comp_apply, hwd, map_zero])
    have h₄ : r.lTensor K (l.rTensor X w) = 0 := by
      rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
        LinearMap.comp_apply, hwr, map_zero]
    rw [hc, LinearMap.lTensor_tmul, he] at h₄
    have h₅ := congrArg (TensorProduct.rid S K) h₄
    rw [TensorProduct.rid_tmul, one_smul, map_zero] at h₅
    rw [hc, h₅, TensorProduct.zero_tmul]
  -- the socle is a vector space over the residue field, which is a subfield of `K`
  let ψ : ResidueField S →ₗ[S] K :=
    { toFun := ResidueField.lift (algebraMap S K)
      map_add' := map_add _
      map_smul' a x := by
        rw [Algebra.smul_def, map_mul, RingHom.id_apply, Algebra.smul_def]
        rfl }
  have hψ : Function.Injective ψ := (ResidueField.lift (algebraMap S K)).injective
  have htor : Module.IsTorsionBySet S L (maximalIdeal S) := fun l a ↦ hL a a.2 l
  let _ : Module (ResidueField S) L := htor.module
  have : IsScalarTower S (ResidueField S) L := htor.isScalarTower
  let b := Module.Basis.ofVectorSpace (ResidueField S) L
  let ε : L ≃ₗ[S] (Module.Basis.ofVectorSpaceIndex (ResidueField S) L →₀ ResidueField S) :=
    b.repr.restrictScalars S
  have hw₀ : w = 0 := by
    refine (ε.rTensor X).injective
      ((TensorProduct.finsuppLeft S S (ResidueField S) X _).injective ?_)
    rw [map_zero, map_zero]
    refine Finsupp.ext fun i ↦ ?_
    rw [TensorProduct.finsuppLeft_apply, Finsupp.zero_apply]
    refine Module.Flat.rTensor_preserves_injective_linearMap (M := X) ψ hψ ?_
    have h₄ := key (ψ ∘ₗ Finsupp.lapply i ∘ₗ ε.toLinearMap)
    rw [LinearMap.rTensor_comp, LinearMap.rTensor_comp] at h₄
    exact h₄.trans (map_zero _).symm
  have h₄ := congrArg (TensorProduct.lid S X) hw
  rwa [hw₀, map_zero, map_zero, TensorProduct.lid_tmul, one_smul, eq_comm] at h₄

-- The same for a Noetherian ring and an element which is killed by a power of every element of the
-- maximal ideal.
private theorem eq_zero_of_pow_smul_eq_zero {S X Y K : Type*} [CommRing S] [IsLocalRing S]
    [IsNoetherianRing S] [Field K]
    [Algebra S K] [IsLocalHom (algebraMap S K)] [AddCommGroup X] [Module S X] [AddCommGroup Y]
    [Module S Y] [Module.Flat S X] [Module.Flat S Y]
    (d : X →ₗ[S] Y) (r : X →ₗ[S] S) (e : X) (he : r e = 1)
    (hK : ∀ z : K ⊗[S] X, d.lTensor K z = 0 → ∃ c : K, z = c ⊗ₜ e)
    {h : X} (h₁ : d h = 0) (h₂ : r h = 0) (h₃ : ∀ a ∈ maximalIdeal S, ∃ n : ℕ, a ^ n • h = 0) :
    h = 0 := by
  by_contra h₀
  let H : Submodule S X := LinearMap.ker d ⊓ LinearMap.ker r
  let x : H := ⟨h, h₁, h₂⟩
  obtain ⟨P, hP, hxP⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing S x
    fun h₄ ↦ h₀ (congrArg Subtype.val h₄)
  obtain ⟨hP, y, rfl⟩ := isAssociatedPrime_iff.1 hP
  have h₄ : (y : X) = 0 := by
    refine eq_zero_of_smul_eq_zero (IsNoetherian.noetherian _) d r e he hK y.2.1 y.2.2 fun a ha ↦ ?_
    obtain ⟨n, hn⟩ := h₃ a ha
    have h₅ : a ∈ (⊥ : Submodule S H).colon {y} := hP.mem_of_pow_mem n (hxP (by
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
      exact Subtype.ext hn))
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot] at h₅
    exact congrArg Subtype.val h₅
  refine hP.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot, one_smul]
  exact Subtype.ext h₄

-- A flat module over a subring embeds into its base change.
private theorem injective_of_isBaseChange {T A M M' : Type*} [CommRing T] [CommRing A] [Algebra T A]
    (hT : Function.Injective (algebraMap T A)) [AddCommGroup M] [Module A M] [Module T M]
    [IsScalarTower T A M] [AddCommGroup M'] [Module T M'] [Module.Flat T M'] {f : M' →ₗ[T] M}
    (hf : IsBaseChange A f) : Function.Injective f := by
  have h₁ := Module.Flat.rTensor_preserves_injective_linearMap (M := M') (Algebra.linearMap T A) hT
  have h₂ : ⇑f = hf.equiv ∘ (Algebra.linearMap T A).rTensor M' ∘ (TensorProduct.lid T M').symm := by
    funext m
    rw [Function.comp_apply, Function.comp_apply, TensorProduct.lid_symm_apply,
      LinearMap.rTensor_tmul, IsBaseChange.equiv_tmul, Algebra.linearMap_apply, map_one, one_smul]
  rw [h₂]
  exact hf.equiv.injective.comp (h₁.comp (LinearEquiv.injective _))

private theorem exists_comp_eq {S M N P : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] [AddCommGroup P] [Module S P] (j : N →ₗ[S] P)
    (hj : Function.Injective j) (f : M →ₗ[S] P) (h : ∀ x, f x ∈ LinearMap.range j) :
    ∃ g : M →ₗ[S] N, ∀ x, j (g x) = f x :=
  ⟨(LinearEquiv.ofInjective j hj).symm.toLinearMap ∘ₗ f.codRestrict _ h, fun x ↦
    congrArg Subtype.val ((LinearEquiv.ofInjective j hj).apply_symm_apply ⟨f x, h x⟩)⟩

-- Descent to a Noetherian local ring `T`.
private theorem eq_zero_of_isBaseChange {T A X Y X' Y' K : Type*} [CommRing T] [IsLocalRing T]
    [IsNoetherianRing T] [CommRing A] [IsLocalRing A] [Algebra T A]
    [IsLocalHom (algebraMap T A)] (hT : Function.Injective (algebraMap T A)) [Field K]
    [Algebra A K] [IsLocalHom (algebraMap A K)] [AddCommGroup X] [Module A X] [Module T X]
    [IsScalarTower T A X] [AddCommGroup Y] [Module A Y] [Module T Y] [IsScalarTower T A Y]
    [AddCommGroup X'] [Module T X'] [Module.Flat T X'] [AddCommGroup Y'] [Module T Y']
    [Module.Flat T Y'] {i : X' →ₗ[T] X} (hi : IsBaseChange A i) {j : Y' →ₗ[T] Y}
    (hj : IsBaseChange A j) (d : X →ₗ[A] Y) (r : X →ₗ[A] A) (e : X) (he : r e = 1)
    (hd : ∀ x, d (i x) ∈ LinearMap.range j) (hr : ∀ x, r (i x) ∈ Set.range (algebraMap T A))
    (he' : e ∈ LinearMap.range i)
    (hK : ∀ z : K ⊗[A] X, d.lTensor K z = 0 → ∃ c : K, z = c ⊗ₜ e)
    {h : X} (hh : h ∈ LinearMap.range i) (h₁ : d h = 0) (h₂ : r h = 0)
    (h₃ : ∀ a ∈ maximalIdeal A, ∃ n : ℕ, a ^ n • h = 0) : h = 0 := by
  have hi' := injective_of_isBaseChange hT hi
  have hj' := injective_of_isBaseChange hT hj
  obtain ⟨h', rfl⟩ := hh
  obtain ⟨e', rfl⟩ := he'
  obtain ⟨d', hd'⟩ := exists_comp_eq j hj' (d.restrictScalars T ∘ₗ i) hd
  obtain ⟨r', hr'⟩ := exists_comp_eq (Algebra.linearMap T A) hT (r.restrictScalars T ∘ₗ i) hr
  let _ : Algebra T K := ((algebraMap A K).comp (algebraMap T A)).toAlgebra
  have : IsScalarTower T A K := .of_algebraMap_eq' rfl
  have : IsLocalHom (algebraMap T K) :=
    inferInstanceAs (IsLocalHom ((algebraMap A K).comp (algebraMap T A)))
  have hX : IsBaseChange K (((TensorProduct.mk A K X) 1).restrictScalars T ∘ₗ i) :=
    hi.comp (TensorProduct.isBaseChange A X K)
  have hY : IsBaseChange K (((TensorProduct.mk A K Y) 1).restrictScalars T ∘ₗ j) :=
    hj.comp (TensorProduct.isBaseChange A Y K)
  have hX' (c : K) (x : X') : hX.equiv (c ⊗ₜ x) = c ⊗ₜ i x := by
    rw [IsBaseChange.equiv_tmul, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      TensorProduct.mk_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hY' (c : K) (y : Y') : hY.equiv (c ⊗ₜ y) = c ⊗ₜ j y := by
    rw [IsBaseChange.equiv_tmul, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      TensorProduct.mk_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hdd (z : K ⊗[T] X') : d.lTensor K (hX.equiv z) = hY.equiv (d'.lTensor K z) := by
    induction z with
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | tmul c x =>
      rw [hX', LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, hY', hd']
      rfl
  refine (congrArg i (eq_zero_of_pow_smul_eq_zero (K := K) d' r' e' (hT ?_) (fun z hz ↦ ?_)
    (hj' ?_) (hT ?_) fun a ha ↦ ?_)).trans (map_zero i)
  · rw [map_one]
    exact (hr' e').trans he
  · obtain ⟨c, hc⟩ := hK (hX.equiv z) (by rw [hdd, hz, map_zero])
    exact ⟨c, hX.equiv.injective (hc.trans (hX' c e').symm)⟩
  · rw [hd', map_zero]
    exact h₁
  · rw [map_zero]
    exact (hr' h').trans h₂
  · obtain ⟨n, hn⟩ := h₃ (algebraMap T A a) ((mem_maximalIdeal _).2 fun hu ↦
      (mem_maximalIdeal _).1 ha (isUnit_of_map_unit (algebraMap T A) a hu))
    refine ⟨n, hi' ?_⟩
    rw [map_smul, map_zero, ← hn, ← map_pow, algebraMap_smul]

private theorem flat_tensorProduct {S T T' M : Type*} [CommRing S] [CommRing T] [CommRing T']
    [Algebra S T] [Algebra S T'] [Algebra T T'] [IsScalarTower S T T'] [AddCommGroup M]
    [Module S M] [Module.Flat T (T ⊗[S] M)] : Module.Flat T' (T' ⊗[S] M) :=
  Module.Flat.of_linearEquiv (AlgebraTensorModule.cancelBaseChange S T T' T' M).symm

section Descent

variable {S A X₀ : Type*} [CommRing S] [CommRing A] [Algebra S A] [CommRing X₀] [Algebra S X₀]

-- The base change from `T` to `A` of the algebra `X₀`.
private noncomputable abbrev bc (T A X₀ : Type*) [CommRing T] [CommRing A] [CommRing X₀]
    [Algebra S T] [Algebra S A] [Algebra T A] [IsScalarTower S T A] [Algebra S X₀] :
    T ⊗[S] X₀ →ₐ[T] A ⊗[S] X₀ :=
  Algebra.TensorProduct.map (Algebra.ofId T A) (AlgHom.id S X₀)

-- Every element of `A ⊗ X₀` comes from `T ⊗ X₀` if `T` contains finitely many elements of `A`.
private theorem exists_finset_coeff (y : A ⊗[S] X₀) : ∃ s : Finset A, ∀ (T : Type _) [CommRing T]
    [Algebra S T] [Algebra T A] [IsScalarTower S T A], (s : Set A) ⊆ Set.range (algebraMap T A) →
      y ∈ (bc (S := S) T A X₀).range := by
  classical
  induction y with
  | tmul a x =>
    refine ⟨{a}, fun T _ _ _ _ hs ↦ ?_⟩
    obtain ⟨t, rfl⟩ := hs (Finset.mem_coe.2 (Finset.mem_singleton_self a))
    exact ⟨t ⊗ₜ x, rfl⟩
  | add x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    refine ⟨s ∪ t, fun T _ _ _ _ h ↦ add_mem (hs T fun a ha ↦ h ?_) (ht T fun a ha ↦ h ?_)⟩
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ ha)
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ ha)

private theorem isBaseChange_bc {T : Type*} [CommRing T] [Algebra S T] [Algebra T A]
    [IsScalarTower S T A] : IsBaseChange A (bc (S := S) T A X₀).toLinearMap := by
  refine IsBaseChange.of_comp (TensorProduct.isBaseChange S X₀ T) ?_
  convert TensorProduct.isBaseChange S X₀ A using 1
  ext x
  change algebraMap T A 1 ⊗ₜ x = 1 ⊗ₜ x
  rw [map_one]

-- An algebra map from `A ⊗ X₀` maps `T ⊗ X₀` to a given subalgebra if this holds for the
-- generators of `X₀`.
private theorem map_bc_mem {T B : Type*} [CommRing T] [Algebra S T] [Algebra T A]
    [IsScalarTower S T A] [CommRing B] [Algebra S B] [Algebra T B] [Algebra A B]
    [IsScalarTower T A B]
    [IsScalarTower S T B] {G : Set X₀}
    (hG : Algebra.adjoin S G = ⊤) (φ : A ⊗[S] X₀ →ₐ[A] B) (U : Subalgebra T B)
    (hU : ∀ g ∈ G, φ (1 ⊗ₜ g) ∈ U) (x : T ⊗[S] X₀) : φ (bc T A X₀ x) ∈ U := by
  let θ : T ⊗[S] X₀ →ₐ[T] B := (φ.restrictScalars T).comp (bc T A X₀)
  have h₁ : (⊤ : Subalgebra S X₀) ≤ ((U.comap θ).restrictScalars S).comap
      (Algebra.TensorProduct.includeRight : X₀ →ₐ[S] T ⊗[S] X₀) := by
    rw [← hG, Algebra.adjoin_le_iff]
    intro g hg
    change φ (algebraMap T A 1 ⊗ₜ g) ∈ U
    rw [map_one]
    exact hU g hg
  change x ∈ U.comap θ
  induction x with
  | add x y hx hy => exact add_mem hx hy
  | tmul t x =>
    have h₂ : (1 : T) ⊗ₜ[S] x ∈ U.comap θ := h₁ (Algebra.mem_top (x := x))
    have h₃ := (U.comap θ).smul_mem h₂ t
    rwa [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h₃

end Descent

section Local

private theorem eq_zero_of_tensorProduct {S A X₀ Y₀ K : Type u} [CommRing S] [IsNoetherianRing S]
    [CommRing A] [IsLocalRing A] [Algebra S A] [CommRing X₀] [Algebra S X₀]
    [Algebra.FinitePresentation S X₀] [CommRing Y₀] [Algebra S Y₀]
    [Algebra.FinitePresentation S Y₀] [Field K] [Algebra A K] [IsLocalHom (algebraMap A K)]
    [Module.Flat A (A ⊗[S] X₀)] [Module.Flat A (A ⊗[S] Y₀)]
    (ρ₁ ρ₂ : A ⊗[S] X₀ →ₐ[A] A ⊗[S] Y₀) (r : A ⊗[S] X₀ →ₐ[A] A)
    (hK : ∀ z : K ⊗[A] (A ⊗[S] X₀), (ρ₁.toLinearMap - ρ₂.toLinearMap).lTensor K z = 0 →
      ∃ c : K, z = c ⊗ₜ 1)
    {h : A ⊗[S] X₀} (h₁ : ρ₁ h = ρ₂ h) (h₂ : r h = 0)
    (h₃ : ∀ a ∈ maximalIdeal A, ∃ n : ℕ, a ^ n • h = 0) : h = 0 := by
  classical
  obtain ⟨G, hG⟩ : (⊤ : Subalgebra S X₀).FG := Algebra.FiniteType.out
  choose cX hcX using exists_finset_coeff.{u, u, u, u} (S := S) (A := A) (X₀ := X₀)
  choose cY hcY using exists_finset_coeff.{u, u, u, u} (S := S) (A := A) (X₀ := Y₀)
  let s : Finset A := cX h ∪
    G.biUnion fun g ↦ cY (ρ₁ (1 ⊗ₜ g)) ∪ cY (ρ₂ (1 ⊗ₜ g)) ∪ {r (1 ⊗ₜ g)}
  obtain ⟨S₁, ⟨t, rfl⟩, -, hS₁⟩ :=
    Module.Flat.exists_fg_subalgebra_flat_tensorProduct (R₀ := S) (R := A) (B₀ := X₀) ∅
  obtain ⟨S₂, hS₂, hs, hS₂'⟩ :=
    Module.Flat.exists_fg_subalgebra_flat_tensorProduct (R₀ := S) (R := A) (B₀ := Y₀) (s ∪ t)
  have hle : Algebra.adjoin S (t : Set A) ≤ S₂ :=
    Algebra.adjoin_le fun a ha ↦ hs (Finset.mem_coe.2 (Finset.mem_union_right _ ha))
  have : IsNoetherianRing S₂ := isNoetherianRing_of_fg hS₂
  let _ : Algebra (Algebra.adjoin S (t : Set A)) S₂ := (Subalgebra.inclusion hle).toAlgebra
  have : IsScalarTower S (Algebra.adjoin S (t : Set A)) S₂ := .of_algebraMap_eq fun _ ↦ rfl
  have hflat : Module.Flat S₂ (S₂ ⊗[S] X₀) :=
    flat_tensorProduct (T := Algebra.adjoin S (t : Set A))
  -- the localization of `S₂` at the prime under the maximal ideal
  let P := (maximalIdeal A).comap (algebraMap S₂ A)
  have hP : P.IsPrime := inferInstance
  have hu (y : P.primeCompl) : IsUnit (algebraMap S₂ A y) := by
    by_contra h₄
    exact y.2 ((mem_maximalIdeal _).2 h₄)
  let T := Localization.AtPrime P
  let τ : T →+* A := IsLocalization.lift (M := P.primeCompl) (g := algebraMap S₂ A) hu
  let _ : Algebra T A := τ.toAlgebra
  have : IsScalarTower S₂ T A :=
    .of_algebraMap_eq fun x ↦ (IsLocalization.lift_eq (M := P.primeCompl) (S := T) hu x).symm
  have : IsScalarTower S T A := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply S S₂ A, IsScalarTower.algebraMap_apply S₂ T A,
      ← IsScalarTower.algebraMap_apply S S₂ T]
  have hT : Function.Injective (algebraMap T A) := by
    refine (IsLocalization.lift_injective_iff (M := P.primeCompl) (S := T) hu).2 fun x y ↦
      ⟨fun h₄ ↦ ?_, fun h₄ ↦ congrArg (algebraMap S₂ T) (Subtype.ext h₄)⟩
    rw [IsScalarTower.algebraMap_apply S₂ T A x, h₄, ← IsScalarTower.algebraMap_apply]
  have : IsLocalHom (algebraMap T A) := ⟨fun z hz ↦ by
    obtain ⟨x, y, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl z
    refine (IsLocalization.AtPrime.isUnit_mk'_iff T P x y).2 fun hx ↦ ?_
    refine (mem_maximalIdeal _).1 hx ?_
    rw [IsScalarTower.algebraMap_apply S₂ T A, ← IsLocalization.mk'_spec T x y, map_mul,
      ← IsScalarTower.algebraMap_apply]
    exact hz.mul (hu y)⟩
  have : IsNoetherianRing T := IsLocalization.isNoetherianRing P.primeCompl T inferInstance
  have : Module.Flat T (T ⊗[S] X₀) := flat_tensorProduct (T := S₂)
  have : Module.Flat T (T ⊗[S] Y₀) := flat_tensorProduct (T := S₂)
  have hsT {s' : Finset A} (hs' : s' ⊆ s) : (s' : Set A) ⊆ Set.range (algebraMap T A) :=
    fun a ha ↦ by
      have h₄ : a ∈ S₂ := hs (Finset.mem_coe.2 (Finset.mem_union_left _ (hs' ha)))
      exact ⟨algebraMap S₂ T ⟨a, h₄⟩, (IsScalarTower.algebraMap_apply S₂ T A ⟨a, h₄⟩).symm⟩
  have hsG {g : X₀} (hg : g ∈ G) :
      cY (ρ₁ (1 ⊗ₜ g)) ∪ cY (ρ₂ (1 ⊗ₜ g)) ∪ {r (1 ⊗ₜ g)} ⊆ s :=
    (Finset.subset_biUnion_of_mem (fun g ↦ cY (ρ₁ (1 ⊗ₜ g)) ∪ cY (ρ₂ (1 ⊗ₜ g)) ∪ {r (1 ⊗ₜ g)})
      hg).trans Finset.subset_union_right
  refine eq_zero_of_isBaseChange (K := K) hT (isBaseChange_bc (S := S) (T := T) (X₀ := X₀))
    (isBaseChange_bc (S := S) (T := T) (X₀ := Y₀)) (ρ₁.toLinearMap - ρ₂.toLinearMap)
    r.toLinearMap 1 (map_one r) (fun x ↦ ?_) (fun x ↦ ?_) ⟨1, map_one (bc (S := S) T A X₀)⟩ hK ?_
    (sub_eq_zero.2 h₁) h₂ h₃
  · exact sub_mem (H := (bc (S := S) T A Y₀).range)
      (map_bc_mem hG ρ₁ _ (fun g hg ↦ hcY _ T (hsT ((Finset.subset_union_left.trans
        Finset.subset_union_left).trans (hsG hg)))) x)
      (map_bc_mem hG ρ₂ _ (fun g hg ↦ hcY _ T (hsT ((Finset.subset_union_right.trans
        Finset.subset_union_left).trans (hsG hg)))) x)
  · exact map_bc_mem hG r (Algebra.ofId T A).range (fun g hg ↦ hsT (s' := {r (1 ⊗ₜ g)})
      (Finset.subset_union_right.trans (hsG hg)) (by simp)) x
  · exact hcX h T (hsT Finset.subset_union_left)

-- The same for algebras over `A` which are isomorphic to `A ⊗ X₀` and `A ⊗ Y₀`.
private theorem eq_zero_of_algEquiv {S A X₀ Y₀ X Y K : Type u} [CommRing S] [IsNoetherianRing S]
    [CommRing A] [IsLocalRing A] [Algebra S A] [CommRing X₀] [Algebra S X₀]
    [Algebra.FinitePresentation S X₀] [CommRing Y₀] [Algebra S Y₀]
    [Algebra.FinitePresentation S Y₀] [CommRing X] [Algebra A X] [Module.Flat A X] [CommRing Y]
    [Algebra A Y] [Module.Flat A Y] [Field K] [Algebra A K] [IsLocalHom (algebraMap A K)]
    (eX : A ⊗[S] X₀ ≃ₐ[A] X) (eY : A ⊗[S] Y₀ ≃ₐ[A] Y) (ρ₁ ρ₂ : X →ₐ[A] Y) (r : X →ₐ[A] A)
    (hK : ∀ z : K ⊗[A] X, (ρ₁.toLinearMap - ρ₂.toLinearMap).lTensor K z = 0 → ∃ c : K, z = c ⊗ₜ 1)
    {h : X} (h₁ : ρ₁ h = ρ₂ h) (h₂ : r h = 0)
    (h₃ : ∀ a ∈ maximalIdeal A, ∃ n : ℕ, a ^ n • h = 0) : h = 0 := by
  have : Module.Flat A (A ⊗[S] X₀) := .of_linearEquiv eX.toLinearEquiv
  have : Module.Flat A (A ⊗[S] Y₀) := .of_linearEquiv eY.toLinearEquiv
  let σ (ρ : X →ₐ[A] Y) : A ⊗[S] X₀ →ₐ[A] A ⊗[S] Y₀ := (eY.symm.toAlgHom.comp ρ).comp eX.toAlgHom
  have hσ : eY.toLinearMap ∘ₗ ((σ ρ₁).toLinearMap - (σ ρ₂).toLinearMap) =
      (ρ₁.toLinearMap - ρ₂.toLinearMap) ∘ₗ eX.toLinearMap := by
    refine LinearMap.ext fun x ↦ ?_
    change eY (eY.symm (ρ₁ (eX x)) - eY.symm (ρ₂ (eX x))) = ρ₁ (eX x) - ρ₂ (eX x)
    rw [map_sub, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  have h₄ : eX.symm h = 0 := by
    refine eq_zero_of_tensorProduct (K := K) (σ ρ₁) (σ ρ₂) (r.comp eX.toAlgHom) (fun z hz ↦ ?_)
      ?_ ?_ fun a ha ↦ ?_
    · obtain ⟨c, hc⟩ := hK (eX.toLinearMap.lTensor K z) (by
        rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, ← hσ, LinearMap.lTensor_comp,
          LinearMap.comp_apply, hz, map_zero])
      refine ⟨c, (eX.toLinearEquiv.lTensor K).injective (hc.trans ?_)⟩
      change c ⊗ₜ 1 = c ⊗ₜ eX 1
      rw [map_one]
    · change eY.symm (ρ₁ (eX (eX.symm h))) = eY.symm (ρ₂ (eX (eX.symm h)))
      rw [AlgEquiv.apply_symm_apply, h₁]
    · change r (eX (eX.symm h)) = 0
      rw [AlgEquiv.apply_symm_apply, h₂]
    · obtain ⟨n, hn⟩ := h₃ a ha
      exact ⟨n, by rw [← map_smul, hn, map_zero]⟩
  exact (map_eq_zero_iff eX.symm eX.symm.injective).1 h₄

-- The same for algebras of finite presentation over `A`.
private theorem eq_zero_of_isLocalRing {A X Y K : Type u} [CommRing A] [IsLocalRing A] [CommRing X]
    [Algebra A X] [Algebra.FinitePresentation A X] [Module.Flat A X] [CommRing Y] [Algebra A Y]
    [Algebra.FinitePresentation A Y] [Module.Flat A Y] [Field K] [Algebra A K]
    [IsLocalHom (algebraMap A K)] (ρ₁ ρ₂ : X →ₐ[A] Y) (r : X →ₐ[A] A)
    (hK : ∀ z : K ⊗[A] X, (ρ₁.toLinearMap - ρ₂.toLinearMap).lTensor K z = 0 → ∃ c : K, z = c ⊗ₜ 1)
    {h : X} (h₁ : ρ₁ h = ρ₂ h) (h₂ : r h = 0)
    (h₃ : ∀ a ∈ maximalIdeal A, ∃ n : ℕ, a ^ n • h = 0) : h = 0 := by
  let PX := Algebra.Presentation.ofFinitePresentation A X
  let PY := Algebra.Presentation.ofFinitePresentation A Y
  let S : Subalgebra ℤ A := PX.core ⊔ PY.core
  have hS : S.FG := Subalgebra.FG.sup
    ⟨PX.finite_coeffs.toFinset, by rw [Set.Finite.coe_toFinset]; rfl⟩
    ⟨PY.finite_coeffs.toFinset, by rw [Set.Finite.coe_toFinset]; rfl⟩
  have : IsNoetherianRing S := isNoetherianRing_of_fg hS
  have : PX.HasCoeffs S := ⟨fun a ha ↦
    ⟨⟨a, (le_sup_left : PX.core ≤ S) (PX.coeffs_subset_core ha)⟩, rfl⟩⟩
  have : PY.HasCoeffs S := ⟨fun a ha ↦
    ⟨⟨a, (le_sup_right : PY.core ≤ S) (PY.coeffs_subset_core ha)⟩, rfl⟩⟩
  exact eq_zero_of_algEquiv (S := S) (PX.tensorModelOfHasCoeffsEquiv S)
    (PY.tensorModelOfHasCoeffsEquiv S) ρ₁ ρ₂ r hK h₁ h₂ h₃

private theorem exists_eq_tmul_of_cancel {R R' Ω X Y : Type*} [CommRing R] [CommRing R'] [Field Ω]
    [Algebra R R'] [Algebra R' Ω] [Algebra R Ω] [IsScalarTower R R' Ω] [CommRing X] [Algebra R X]
    [CommRing Y] [Algebra R Y] (ρ₁ ρ₂ : X →ₐ[R] Y)
    (hΩ : ∀ z : Ω ⊗[R] X, (ρ₁.toLinearMap - ρ₂.toLinearMap).lTensor Ω z = 0 → ∃ c : Ω, z = c ⊗ₜ 1)
    (z : Ω ⊗[R'] (R' ⊗[R] X))
    (hz : ((Algebra.TensorProduct.map (AlgHom.id R' R') ρ₁).toLinearMap -
      (Algebra.TensorProduct.map (AlgHom.id R' R') ρ₂).toLinearMap).lTensor Ω z = 0) :
    ∃ c : Ω, z = c ⊗ₜ 1 := by
  let eX := AlgebraTensorModule.cancelBaseChange R R' Ω Ω X
  let eY := AlgebraTensorModule.cancelBaseChange R R' Ω Ω Y
  have h₁ (z : Ω ⊗[R'] (R' ⊗[R] X)) : (ρ₁.toLinearMap - ρ₂.toLinearMap).lTensor Ω (eX z) =
      eY (((Algebra.TensorProduct.map (AlgHom.id R' R') ρ₁).toLinearMap -
        (Algebra.TensorProduct.map (AlgHom.id R' R') ρ₂).toLinearMap).lTensor Ω z) := by
    induction z with
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | tmul c y =>
      induction y with
      | add y₁ y₂ h₁ h₂ => rw [TensorProduct.tmul_add, map_add, map_add, h₁, h₂, map_add, map_add]
      | tmul a x =>
        change (ρ₁.toLinearMap - ρ₂.toLinearMap).lTensor Ω ((a • c) ⊗ₜ x) =
          eY (c ⊗ₜ (a ⊗ₜ ρ₁ x - a ⊗ₜ ρ₂ x))
        rw [← TensorProduct.tmul_sub]
        rfl
  obtain ⟨c, hc⟩ := hΩ (eX z) (by rw [h₁, hz, map_zero])
  refine ⟨c, eX.injective (hc.trans ?_)⟩
  change c ⊗ₜ[R] (1 : X) = ((1 : R') • c) ⊗ₜ (1 : X)
  rw [one_smul]

variable {R X Y : Type u} [CommRing R] [CommRing X] [Algebra R X] [Algebra.FinitePresentation R X]
  [Module.Flat R X] [CommRing Y] [Algebra R Y] [Algebra.FinitePresentation R Y] [Module.Flat R Y]
  (ρ₁ ρ₂ : X →ₐ[R] Y)

private theorem eq_zero_of_retraction (r : X →ₐ[R] R)
    (hΩ : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra R Ω] (z : Ω ⊗[R] X),
      (ρ₁.toLinearMap - ρ₂.toLinearMap).lTensor Ω z = 0 → ∃ c : Ω, z = c ⊗ₜ 1)
    {h : X} (h₁ : ρ₁ h = ρ₂ h) (h₂ : r h = 0) : h = 0 := by
  by_contra h₀
  let I := (Submodule.span R {h}).annihilator
  have hI (a : R) : a ∈ I ↔ a • h = 0 := Submodule.mem_annihilator_span_singleton _ _
  obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes (I := I) fun h₃ ↦ h₀ (by
    have h₄ := (hI 1).1 (h₃ ▸ Submodule.mem_top)
    rwa [one_smul] at h₄)
  have : p.IsPrime := hp.1.1
  let A := Localization.AtPrime p
  let K := AlgebraicClosure (ResidueField A)
  have : IsLocalHom (algebraMap A K) :=
    inferInstanceAs (IsLocalHom ((algebraMap (ResidueField A) K).comp (residue A)))
  have h₃ : (1 : A) ⊗ₜ[R] h = 0 := by
    refine eq_zero_of_isLocalRing (K := K) (Algebra.TensorProduct.map (AlgHom.id A A) ρ₁)
      (Algebra.TensorProduct.map (AlgHom.id A A) ρ₂)
      ((Algebra.TensorProduct.rid R A A).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id A A) r))
      (fun z hz ↦ exists_eq_tmul_of_cancel ρ₁ ρ₂ (hΩ K) z hz) ?_ ?_ fun a ha ↦ ?_
    · rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, h₁]
    · change Algebra.TensorProduct.rid R A A (1 ⊗ₜ r h) = 0
      rw [h₂, TensorProduct.tmul_zero, map_zero]
    · have h₄ : a ∈ (I.map (algebraMap R A)).radical := by
        rw [IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (A := A) p I hp,
          Localization.AtPrime.map_eq_maximalIdeal]
        exact ha
      obtain ⟨n, hn⟩ := h₄
      have h₅ : I.map (algebraMap R A) ≤ (Submodule.span A {(1 : A) ⊗ₜ[R] h}).annihilator := by
        refine Ideal.map_le_iff_le_comap.2 fun b hb ↦ ?_
        rw [Ideal.mem_comap, Submodule.mem_annihilator_span_singleton, algebraMap_smul,
          TensorProduct.smul_tmul', TensorProduct.smul_tmul, (hI b).1 hb, TensorProduct.tmul_zero]
      exact ⟨n, (Submodule.mem_annihilator_span_singleton _ _).1 (h₅ hn)⟩
  obtain ⟨⟨s, hs⟩, hs'⟩ :=
    (IsLocalizedModule.eq_zero_iff p.primeCompl (TensorProduct.mk R A X 1)).1 h₃
  exact hs (hp.1.2 ((hI s).2 hs'))

/-- Equalizers of flat algebras on geometric fibres, in terms of the difference of the two
homomorphisms. Let `R` be a commutative ring, `X` and `Y` flat `R`-algebras of finite presentation,
and `ρ₁` and `ρ₂` two homomorphisms of `R`-algebras from `X` to `Y`. Suppose that, for every
algebraically closed field `Ω` over `R`, the ring `Ω ⊗ X` is not zero and every element of the
kernel of `Ω ⊗ (ρ₁ - ρ₂)` comes from `Ω`. Then `R ⟶ X` is injective, and every element of `X` at
which `ρ₁` and `ρ₂` agree comes from `R`. -/
theorem Internal.injective_and_mem_range
    (hΩ : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra R Ω], Nontrivial (Ω ⊗[R] X) ∧
      ∀ z : Ω ⊗[R] X, (ρ₁.toLinearMap - ρ₂.toLinearMap).lTensor Ω z = 0 → ∃ c : Ω, z = c ⊗ₜ 1) :
    Function.Injective (algebraMap R X) ∧
      ∀ x, ρ₁ x = ρ₂ x → x ∈ Set.range (algebraMap R X) := by
  have hff : Module.FaithfullyFlat R X := .of_comap_surjective fun p ↦ by
    rw [← Set.mem_range, ← PrimeSpectrum.nontrivial_iff_mem_rangeComap]
    have h₁ := (hΩ (AlgebraicClosure p.asIdeal.ResidueField)).1
    exact (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R p.asIdeal.ResidueField
      (AlgebraicClosure p.asIdeal.ResidueField)) (AlgHom.id R X)).toRingHom.domain_nontrivial
  refine ⟨FaithfulSMul.algebraMap_injective R X, fun x hx ↦ ?_⟩
  have h₁ : (1 : X) ⊗ₜ[R] x - x ⊗ₜ 1 = 0 := by
    refine eq_zero_of_retraction (Algebra.TensorProduct.map (AlgHom.id X X) ρ₁)
      (Algebra.TensorProduct.map (AlgHom.id X X) ρ₂) (Algebra.TensorProduct.lmul'' R)
      (fun Ω _ _ _ z hz ↦ ?_) ?_ ?_
    · let _ : Algebra R Ω := ((algebraMap X Ω).comp (algebraMap R X)).toAlgebra
      have : IsScalarTower R X Ω := .of_algebraMap_eq' rfl
      exact exists_eq_tmul_of_cancel ρ₁ ρ₂ (hΩ Ω).2 z hz
    · rw [map_sub, map_sub, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, hx, map_one, map_one,
        map_one]
    · rw [map_sub]
      change 1 * x - x * 1 = 0
      rw [one_mul, mul_one, sub_self]
  refine (Algebra.IsEffective.of_faithfullyFlat (R := R) (S := X) x).1 ?_
  rw [Algebra.TensorProduct.includeLeftSubRight_apply, ← neg_sub, h₁, neg_zero]

/-- **Equalizers of flat algebras on geometric fibres.** Let `R` be a commutative ring, `X` and `Y`
flat `R`-algebras of finite presentation, and `ρ₁` and `ρ₂` two homomorphisms of `R`-algebras from
`X` to `Y`. Suppose that, for every algebraically closed field `Ω` over `R`, the equalizer of the
two homomorphisms `Ω ⊗ ρ₁` and `Ω ⊗ ρ₂` from `Ω ⊗ X` to `Ω ⊗ Y` is `Ω`: every element at which they
agree is the image of exactly one element of `Ω`. Then the equalizer of `ρ₁` and `ρ₂` is `R`: every
element of `X` at which they agree is the image of exactly one element of `R`. The ring `R` need not
be Noetherian. -/
theorem bijective_algebraMap_equalizer
    (hΩ : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra R Ω], Function.Bijective
      (algebraMap Ω (AlgHom.equalizer (Algebra.TensorProduct.map (AlgHom.id Ω Ω) ρ₁)
        (Algebra.TensorProduct.map (AlgHom.id Ω Ω) ρ₂)))) :
    Function.Bijective (algebraMap R (AlgHom.equalizer ρ₁ ρ₂)) := by
  obtain ⟨h₁, h₂⟩ := Internal.injective_and_mem_range ρ₁ ρ₂ fun Ω _ _ _ ↦ by
    refine ⟨(Subtype.val_injective.comp (hΩ Ω).1).nontrivial, fun z hz ↦ ?_⟩
    have h₃ (ρ : X →ₐ[R] Y) (z : Ω ⊗[R] X) :
        Algebra.TensorProduct.map (AlgHom.id Ω Ω) ρ z = ρ.toLinearMap.lTensor Ω z := by
      induction z with
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | tmul c x => rfl
    rw [LinearMap.lTensor_sub, LinearMap.sub_apply, sub_eq_zero, ← h₃, ← h₃] at hz
    obtain ⟨c, hc⟩ := (hΩ Ω).2 ⟨z, hz⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  refine ⟨fun a b hab ↦ h₁ (congrArg Subtype.val hab), fun x ↦ ?_⟩
  obtain ⟨a, ha⟩ := h₂ x x.2
  exact ⟨a, Subtype.ext ha⟩

end Local

end Module.Flat
