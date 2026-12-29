/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.GeneralStableMapFamilies
public import MathlibExt.AlgebraicGeometry.StableLineMaps

import Mathlib.GroupTheory.CosetCover
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Jacobson.Artinian
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import MathlibExt.AlgebraicGeometry.CurveCohomologyCalculus
import MathlibExt.AlgebraicGeometry.GenericSectionMaps
import MathlibExt.AlgebraicGeometry.HitchinFamilyMap.LocalFrame
import MathlibExt.AlgebraicGeometry.LineBundlePullback
import MathlibExt.AlgebraicGeometry.Modules.FlasqueAcyclic
import MathlibExt.AlgebraicGeometry.Modules.SectionsVanishingAtAllOrders
import MathlibExt.AlgebraicGeometry.SchemeModulesEpi
import MathlibExt.AlgebraicGeometry.SchemeModulesIsFrameOn
import MathlibExt.CategoryTheory.Abelian.LeftDerived.LongExact
import MathlibExt.CategoryTheory.Abelian.RightDerived.DegreeOne
import MathlibExt.CategoryTheory.Abelian.RightDerived.OpDuality

/-!
# Base change for the direct image of degree-one stable maps

Let `(π : C ⟶ T, f)` be a family of one-pointed genus-zero stable maps of degree one to projective
space over a Noetherian complex scheme. The direct image `π_* f^* 𝒪(1)` commutes with base change
along every morphism from a Noetherian complex scheme.

The proof exhibits, locally on the base, two homogeneous coordinates that freely generate the
direct image of both families, so that the base-change map carries a frame to a frame.

* On a geometric fibre the space of sections of `f^* 𝒪(1)` has dimension two. A combination `s` of
  the coordinates is a nonzerodivisor on finitely many affine charts of the fibre, so the cokernel
  of `s : 𝒪 ⟶ f^* 𝒪(1)` is a flasque sheaf with a finite-dimensional space of sections. Since the
  `Module.finrank` of `H¹(𝒪)` is zero, so is that of `H¹(f^* 𝒪(1))`, and the degree gives the
  dimension of `H⁰`. Two of the coordinates then generate `f^* 𝒪(1)` on the fibre, and, `π` being
  closed, over an open neighbourhood of the point of the base.
* A complex `0 → P → M → M'` of flat modules over a Noetherian ring that becomes exact after
  tensoring with a field through every prime is exact. For the Čech sequence of a finite affine
  cover of `C` over an affine open of `T`, this turns bases of sections on the geometric fibres into
  a basis of the direct image. The same argument applies to the family over the new base.

## Main results

* `WantedExt.AlgebraicGeometry.StableLineMapComparisonWanted.quotient_base_change`: the canonical
  base-change map of the degree-one direct image is an isomorphism.

## References

* Fulton--Pandharipande, *Notes on stable maps and quantum cohomology*,
  https://arxiv.org/abs/alg-geom/9608011, §§1--3.
-/

namespace WantedExt.AlgebraicGeometry.StableLineMapComparisonWanted

section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.Function _root_.TensorProduct
open _root_.AlgebraicGeometry.Scheme.Modules _root_.AlgebraicGeometry.LineSectionBaseChange
open MathlibExt.AlgebraicGeometry.AlgebraicBundleGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.CurveCohomologyCalculus (degree_eq_of_iso)
open MathlibExt.AlgebraicGeometry.GenericSectionMaps (topSectionHom homSection_sectionHom)
open MathlibExt.AlgebraicGeometry.MarkedCurveStabilization
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections (localPullbackOn)
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.StableLineMaps

/-! ### Flat sequences and geometric fibres -/

section

/-- A map of flat modules over a Noetherian ring that stays injective after tensoring with a field
through every prime stays injective after tensoring with every finite module. -/
private theorem lTensor_injective_of_fields {A P Q : Type} [CommRing A] [IsNoetherianRing A]
    [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q] [Module.Flat A P] [Module.Flat A Q]
    (φ : P →ₗ[A] Q)
    (h : ∀ p : Ideal A, p.IsPrime → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra A Ω),
      RingHom.ker (algebraMap A Ω) = p ∧ Injective (φ.lTensor Ω))
    (N : Type) [AddCommGroup N] [Module A N] [Module.Finite A N] : Injective (φ.lTensor N) := by
  induction ‹Module.Finite A N› using
    IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime A with
  | subsingleton N =>
    exact injective_of_subsingleton _
  | quotient N p e =>
    obtain ⟨Ω, _, _, hk, hφ⟩ := h p.1 p.2
    let i₀ : (A ⧸ p.1) →ₐ[A] Ω := Ideal.Quotient.liftₐ p.1 (Algebra.ofId A Ω)
      fun a ha ↦ by rwa [← hk] at ha
    have hi₀ : Injective i₀ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [Ideal.Quotient.eq_zero_iff_mem, ← hk]
      exact hx
    let i : N →ₗ[A] Ω := i₀.toLinearMap ∘ₗ e.toLinearMap
    have hi : Injective i := hi₀.comp e.injective
    have hP : Injective (i.rTensor P) := Module.Flat.rTensor_preserves_injective_linearMap i hi
    have w : i.rTensor Q ∘ₗ φ.lTensor N = φ.lTensor Ω ∘ₗ i.rTensor P := by
      rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
    have : Injective (i.rTensor Q ∘ₗ φ.lTensor N) := by
      rw [w]
      exact hφ.comp hP
    exact Injective.of_comp this
  | exact N₁ N₂ N₃ f g hf hg hfg h₁ h₃ =>
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx₃ : g.rTensor P x = 0 := h₃ <| by
      rw [map_zero, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
        ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, hx, map_zero]
    obtain ⟨y, rfl⟩ := (rTensor_exact P hfg hg x).mp hx₃
    have hy : f.rTensor Q (φ.lTensor N₁ y) = 0 := by
      rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
        ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, hx]
    have hy' : φ.lTensor N₁ y = 0 := Module.Flat.rTensor_preserves_injective_linearMap f hf <| by
      rw [hy, map_zero]
    rw [h₁ (hy'.trans (map_zero _).symm), map_zero]

/-- The cokernel of a universally injective map into a flat module is flat. -/
private theorem flat_quotient_range {A P M : Type} [CommRing A]
    [AddCommGroup P] [Module A P] [AddCommGroup M] [Module A M] [Module.Flat A M]
    (ψ : P →ₗ[A] M)
    (h : ∀ (N : Type) [AddCommGroup N] [Module A N] [Module.Finite A N], Injective (ψ.lTensor N)) :
    Module.Flat A (M ⧸ LinearMap.range ψ) := by
  refine ⟨fun R _ _ _ I _ ↦ ?_⟩
  let _ : AddCommGroup R := Module.addCommMonoidToAddCommGroup A
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨m, rfl⟩ := LinearMap.lTensor_surjective I (LinearMap.range ψ).mkQ_surjective x
  have hψ : Exact ψ (LinearMap.range ψ).mkQ := by
    rw [LinearMap.exact_iff, Submodule.ker_mkQ]
  have h₁ : (LinearMap.range ψ).mkQ.lTensor R (I.subtype.rTensor M m) = 0 := by
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor]
    exact hx
  obtain ⟨v, hv⟩ := (lTensor_exact R hψ (LinearMap.range ψ).mkQ_surjective _).mp h₁
  have hI : Exact I.subtype I.mkQ := by
    rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_subtype]
  have h₂ : I.mkQ.rTensor P v = 0 := h (R ⧸ I) <| by
    rw [map_zero, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, hv, ← LinearMap.comp_apply,
      ← LinearMap.rTensor_comp, hI.linearMap_comp_eq_zero, LinearMap.rTensor_zero,
      LinearMap.zero_apply]
  obtain ⟨w, rfl⟩ := (rTensor_exact P hI I.mkQ_surjective v).mp h₂
  have h₃ : m = ψ.lTensor I w := by
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := M) I.subtype I.injective_subtype
    rw [← hv, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply]
  rw [h₃, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hψ.linearMap_comp_eq_zero,
    LinearMap.lTensor_zero, LinearMap.zero_apply]

/-- **Exactness from geometric fibres.** Let `ψ : P → M` and `d : M → M'` be maps of flat modules
over a Noetherian ring with `d ∘ ψ = 0`. If `0 → P → M → M'` becomes exact after tensoring with a
field through every prime, then it is exact. -/
private theorem exact_of_fields {A P M M' : Type} [CommRing A] [IsNoetherianRing A]
    [AddCommGroup P] [Module A P] [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
    [Module.Flat A P] [Module.Flat A M] [Module.Flat A M']
    (ψ : P →ₗ[A] M) (d : M →ₗ[A] M') (hd : d ∘ₗ ψ = 0)
    (h : ∀ p : Ideal A, p.IsPrime → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra A Ω),
      RingHom.ker (algebraMap A Ω) = p ∧ Injective (ψ.lTensor Ω) ∧
        ∀ m, d.lTensor Ω m = 0 → m ∈ LinearMap.range (ψ.lTensor Ω)) :
    Injective ψ ∧ ∀ m, d m = 0 → m ∈ LinearMap.range ψ := by
  have hψ (N : Type) [AddCommGroup N] [Module A N] [Module.Finite A N] : Injective (ψ.lTensor N) :=
    lTensor_injective_of_fields ψ (fun p hp ↦ by
      obtain ⟨Ω, i₁, i₂, hk, hi, -⟩ := h p hp
      exact ⟨Ω, i₁, i₂, hk, hi⟩) N
  have := flat_quotient_range ψ hψ
  have hex : Exact ψ (LinearMap.range ψ).mkQ := by
    rw [LinearMap.exact_iff, Submodule.ker_mkQ]
  let δ : (M ⧸ LinearMap.range ψ) →ₗ[A] M' := (LinearMap.range ψ).liftQ d <| by
    rintro _ ⟨x, rfl⟩
    exact LinearMap.congr_fun hd x
  have hδ : δ ∘ₗ (LinearMap.range ψ).mkQ = d := Submodule.liftQ_mkQ _ _ _
  have hδ' := lTensor_injective_of_fields δ (fun p hp ↦ by
    obtain ⟨Ω, i₁, i₂, hk, -, hr⟩ := h p hp
    refine ⟨Ω, i₁, i₂, hk, (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_⟩
    obtain ⟨m, rfl⟩ := LinearMap.lTensor_surjective Ω (LinearMap.range ψ).mkQ_surjective x
    obtain ⟨v, rfl⟩ := hr m (by rw [← hδ, LinearMap.lTensor_comp, LinearMap.comp_apply, hx])
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hex.linearMap_comp_eq_zero,
      LinearMap.lTensor_zero, LinearMap.zero_apply]) A
  have toBase {U W : Type} [AddCommGroup U] [Module A U] [AddCommGroup W] [Module A W]
      (φ : U →ₗ[A] W) (hφ : Injective (φ.lTensor A)) : Injective φ := fun x y hxy ↦
    (TensorProduct.lid A U).symm.injective <| hφ <| by
      simp [hxy]
  refine ⟨toBase ψ (hψ A), fun m hm ↦ ?_⟩
  rw [← Submodule.Quotient.mk_eq_zero]
  apply toBase δ hδ'
  rw [map_zero]
  exact hm

end

/-! ### Compatible families of elements of flat modules -/

section

/-- **Sections of a glued module are determined on geometric fibres.** Let `A` be a Noetherian ring,
`M k` and `M' k l` flat modules with restriction maps `r k l : M k → M' k l` and
`r' k l : M l → M' k l`, and let `y 0, y 1` be compatible families of elements of the `M k`. If,
after tensoring with a field through every prime of `A`, every compatible family is a unique
combination of `y 0` and `y 1`, then the same holds over `A`. -/
private theorem existsUnique_combination_of_fields {A : Type} [CommRing A] [IsNoetherianRing A]
    {K : Type} [Finite K] (M : K → Type) (M' : K → K → Type)
    [∀ k, AddCommGroup (M k)] [∀ k, Module A (M k)] [∀ k l, AddCommGroup (M' k l)]
    [∀ k l, Module A (M' k l)] [∀ k, Module.Flat A (M k)] [∀ k l, Module.Flat A (M' k l)]
    (r : ∀ k l, M k →ₗ[A] M' k l) (r' : ∀ k l, M l →ₗ[A] M' k l)
    (y : Fin 2 → ∀ k, M k) (hy : ∀ i k l, r k l (y i k) = r' k l (y i l))
    (h : ∀ p : Ideal A, p.IsPrime → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra A Ω),
      RingHom.ker (algebraMap A Ω) = p ∧ ∀ m : ∀ k, Ω ⊗[A] M k,
        (∀ k l, (r k l).lTensor Ω (m k) = (r' k l).lTensor Ω (m l)) →
          ∃! c : Fin 2 → Ω, ∀ k, m k = ∑ i, c i ⊗ₜ[A] y i k)
    (m : ∀ k, M k) (hm : ∀ k l, r k l (m k) = r' k l (m l)) :
    ∃! c : Fin 2 → A, ∀ k, m k = ∑ i, c i • y i k := by
  classical
  have := Fintype.ofFinite K
  have flat_pi {ι : Type} [Finite ι] (N : ι → Type) [∀ i, AddCommGroup (N i)]
      [∀ i, Module A (N i)] [∀ i, Module.Flat A (N i)] : Module.Flat A (∀ i, N i) := by
    have := Fintype.ofFinite ι
    exact Module.Flat.of_linearEquiv (DirectSum.linearEquivFunOnFintype A ι N).symm
  have := flat_pi M
  have := flat_pi fun x : K × K ↦ M' x.1 x.2
  let ψ : (Fin 2 → A) →ₗ[A] ∀ k, M k := Fintype.linearCombination A y
  have hψ (c : Fin 2 → A) (k : K) : ψ c k = ∑ i, c i • y i k := by
    simp [ψ, Fintype.linearCombination_apply]
  let d : (∀ k, M k) →ₗ[A] ∀ x : K × K, M' x.1 x.2 :=
    LinearMap.pi fun x ↦ r x.1 x.2 ∘ₗ LinearMap.proj x.1 - r' x.1 x.2 ∘ₗ LinearMap.proj x.2
  have hd (n : ∀ k, M k) : d n = 0 ↔ ∀ k l, r k l (n k) = r' k l (n l) := by
    rw [funext_iff, Prod.forall]
    simp [d, sub_eq_zero]
  -- the components of an element of `Ω ⊗ ∏ M k`
  have hcomp (Ω : Type) [Field Ω] [Algebra A Ω] {ι : Type} [Finite ι] (N : ι → Type)
      [∀ i, AddCommGroup (N i)] [∀ i, Module A (N i)] (z z' : Ω ⊗[A] ∀ i, N i)
      (hz : ∀ i, (LinearMap.proj i : (∀ i, N i) →ₗ[A] N i).lTensor Ω z =
        (LinearMap.proj i : (∀ i, N i) →ₗ[A] N i).lTensor Ω z') : z = z' := by
    have := Fintype.ofFinite ι
    apply (TensorProduct.piRight A A Ω N).injective
    have key (w : Ω ⊗[A] ∀ i, N i) (i : ι) : TensorProduct.piRight A A Ω N w i =
        (LinearMap.proj i : (∀ i, N i) →ₗ[A] N i).lTensor Ω w := by
      induction w with
      | add a b ha hb => rw [map_add, map_add, Pi.add_apply, ha, hb]
      | tmul a b => simp
    funext i
    rw [key, key, hz]
  -- every element of `Ω ⊗ A²` is given by two scalars
  have hvec (Ω : Type) [Field Ω] [Algebra A Ω] (x : Ω ⊗[A] (Fin 2 → A)) :
      ∃ c : Fin 2 → Ω, x = ∑ i, c i ⊗ₜ[A] (Pi.single i 1 : Fin 2 → A) := by
    refine ⟨TensorProduct.piScalarRight A A Ω (Fin 2) x, ?_⟩
    apply (TensorProduct.piScalarRight A A Ω (Fin 2)).injective
    funext j
    fin_cases j <;> simp [Pi.single_apply]
  have hψΩ (Ω : Type) [Field Ω] [Algebra A Ω] (c : Fin 2 → Ω) (k : K) :
      (LinearMap.proj k : (∀ k, M k) →ₗ[A] M k).lTensor Ω
        (ψ.lTensor Ω (∑ i, c i ⊗ₜ[A] (Pi.single i 1 : Fin 2 → A))) = ∑ i, c i ⊗ₜ[A] y i k := by
    simp [hψ, Pi.single_apply]
  obtain ⟨hinj, hran⟩ := exact_of_fields ψ d (LinearMap.ext fun c ↦ by
      rw [LinearMap.comp_apply, LinearMap.zero_apply, hd]
      intro k l
      simp only [hψ, map_sum, _root_.map_smul, hy]) fun p hp ↦ by
    obtain ⟨Ω, i₁, i₂, hk, hu⟩ := h p hp
    refine ⟨Ω, i₁, i₂, hk, ?_, fun n hn ↦ ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨c, rfl⟩ := hvec Ω x
      have h₀ := (hu (fun _ ↦ 0) (by simp)).unique (y₁ := c) (y₂ := 0)
        (fun k ↦ by rw [← hψΩ, hx, map_zero]) (by simp)
      simp [h₀]
    · obtain ⟨c, hc, -⟩ := hu (fun k ↦ (LinearMap.proj k : (∀ k, M k) →ₗ[A] M k).lTensor Ω n)
        (fun k l ↦ by
          have h₁ := congrArg ((LinearMap.proj (k, l) :
            (∀ x : K × K, M' x.1 x.2) →ₗ[A] M' k l).lTensor Ω) hn
          rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp] at h₁
          have h₂ : (LinearMap.proj (k, l) : (∀ x : K × K, M' x.1 x.2) →ₗ[A] M' k l) ∘ₗ d =
              r k l ∘ₗ LinearMap.proj k - r' k l ∘ₗ LinearMap.proj l := rfl
          rw [h₂, LinearMap.lTensor_sub, LinearMap.sub_apply, sub_eq_zero,
            LinearMap.lTensor_comp, LinearMap.lTensor_comp] at h₁
          exact h₁)
      refine ⟨∑ i, c i ⊗ₜ[A] (Pi.single i 1 : Fin 2 → A), hcomp Ω M _ _ fun k ↦ ?_⟩
      rw [hψΩ, hc]
  obtain ⟨c, hc⟩ := hran m ((hd m).mpr hm)
  refine ⟨c, fun k ↦ by rw [← hc, hψ], fun c' hc' ↦ hinj ?_⟩
  rw [hc]
  funext k
  rw [hψ]
  exact (hc' k).symm

/-- Base change of a free module of rank one with a prescribed generator. -/
private theorem injective_of_isPushout {A B Ω D M N : Type} [CommRing A] [CommRing B] [CommRing Ω]
    [CommRing D] [Algebra A Ω] (a : A →+* B) (b : B →+* D) (w : Ω →+* D)
    (h : CategoryTheory.IsPushout (CommRingCat.ofHom (algebraMap A Ω)) (CommRingCat.ofHom a)
      (CommRingCat.ofHom w) (CommRingCat.ofHom b))
    [AddCommGroup M] [Module B M] [Module A M] (hA : ∀ (x : A) (m : M), x • m = a x • m)
    [AddCommGroup N] [Module D N] (f : M →+ N) (lin : ∀ x m, f (x • m) = b x • f m)
    (e : M) (he : Bijective fun x : B ↦ x • e) (hf : Injective fun x : D ↦ x • f e)
    (ρ : Ω ⊗[A] M →+ N) (hρ : ∀ ω m, ρ (ω ⊗ₜ m) = w ω • f m) : Injective ρ := by
  let _ := a.toAlgebra
  let _ := b.toAlgebra
  let _ := w.toAlgebra
  let _ := (b.comp a).toAlgebra
  have : IsScalarTower A B D := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A Ω D := IsScalarTower.of_algebraMap_eq' <|
    (congrArg CommRingCat.Hom.hom h.w).symm
  have hp : Algebra.IsPushout A Ω B D := CommRingCat.isPushout_iff_isPushout.mp h
  let E : B ≃ₗ[A] M := LinearEquiv.ofBijective
    { toFun x := x • e
      map_add' x y := add_smul x y e
      map_smul' x y := by
        rw [RingHom.id_apply, hA, Algebra.smul_def, mul_smul]
        rfl } he
  have key (z : Ω ⊗[A] B) :
      ρ (E.toLinearMap.lTensor Ω z) = Algebra.IsPushout.equiv A Ω B D z • f e := by
    induction z with
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, add_smul]
    | tmul ω x =>
      rw [LinearMap.lTensor_tmul, hρ, Algebra.IsPushout.equiv_tmul, mul_smul]
      exact congrArg (w ω • ·) (lin x e)
  have hE : Surjective (E.toLinearMap.lTensor Ω) := LinearMap.lTensor_surjective Ω E.surjective
  intro x y hxy
  obtain ⟨x, rfl⟩ := hE x
  obtain ⟨y, rfl⟩ := hE y
  rw [key, key] at hxy
  rw [(Algebra.IsPushout.equiv A Ω B D).injective (hf hxy)]

end

/-! ### Frames of line bundles -/

section

variable {X Y : Scheme.{0}}

/-- Restriction of a section to a smaller open. -/
private noncomputable abbrev res (M : X.Modules) {U V : X.Opens} (h : V ≤ U) (s : Γ(M, U))
    : Γ(M, V) :=
  M.presheaf.map (homOfLE h).op s

private theorem res_smul (M : X.Modules) {U V : X.Opens} (h : V ≤ U) (a : Γ(X, U)) (s : Γ(M, U)) :
    res M h (a • s) = X.presheaf.map (homOfLE h).op a • res M h s :=
  M.map_smul _ a s

private theorem res_res (M : X.Modules) {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ V) (s : Γ(M, U)) :
    res M h' (res M h s) = res M (h'.trans h) s := by
  change (M.presheaf.map (homOfLE h).op ≫ M.presheaf.map (homOfLE h').op) s = _
  rw [← M.presheaf.map_comp]
  rfl

private theorem res_self (M : X.Modules) {U : X.Opens} (h : U ≤ U) (s : Γ(M, U))
    : res M h s = s := by
  change M.presheaf.map (𝟙 (op U)) s = s
  rw [M.presheaf.map_id]
  rfl

private theorem generates_of_isFrameOn {M : X.Modules} {U : X.Opens} {s : Γ(M, U)}
    (h : IsFrameOn s U) :
    Generates s := by
  have := h.bijective le_rfl le_rfl
  have e : M.presheaf.map (homOfLE (le_refl U)).op s = s := res_self M le_rfl s
  rw [e] at this
  exact this

/-- A generator of a trivial module pulls back to a generator. -/
private theorem generates_pull (f : Y ⟶ X) {M : X.Modules} {U : X.Opens} {s : Γ(M, U)}
    (hs : Generates s) (hM : Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ structureModule U))
    (V : Y.Opens) (h : V ≤ f ⁻¹ᵁ U) : Generates (localPullbackOn f M U V h s) := by
  obtain ⟨e⟩ := hM
  obtain ⟨t, ht, hpull⟩ := exists_simultaneous_generator f M U e
  obtain ⟨a, ha⟩ := ht.surjective s
  obtain ⟨b, hb⟩ := hs.surjective t
  dsimp only at ha hb
  have hab : a * b = 1 := hs.injective <| by
    rw [mul_smul, hb, ha, one_smul]
  have hu : IsUnit (f.appLE U V h a) := (IsUnit.of_mul_eq_one b hab).map _
  have e' : localPullbackOn f M U V h s = f.appLE U V h a • localPullbackOn f M U V h t := by
    rw [← pull_smul, ha]
  have : (fun c : Γ(Y, V) ↦ c • localPullbackOn f M U V h s) =
      (fun c : Γ(Y, V) ↦ c • localPullbackOn f M U V h t) ∘ (fun c ↦ c * f.appLE U V h a) := by
    funext c
    change c • localPullbackOn f M U V h s = (c * f.appLE U V h a) • localPullbackOn f M U V h t
    rw [e', mul_smul]
  change Bijective (fun c : Γ(Y, V) ↦ c • localPullbackOn f M U V h s)
  rw [this]
  exact (hpull V h).comp (IsUnit.isUnit_iff_mulRight_bijective.mp hu)

private theorem generates_res {M : X.Modules} {U : X.Opens} {s : Γ(M, U)}
    (hs : Generates s) (hM : Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ structureModule U))
    (V : X.Opens) (h : V ≤ U) : Generates (res M h s) := by
  have hle : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ U := by
    rintro ⟨x, hx⟩ -
    exact h hx
  have h₁ := generates_pull V.ι hs hM ⊤ hle
  have h₂ : localPullbackOn V.ι M U ⊤ hle s =
      localPullbackOn V.ι M V ⊤ (by simp) (res M h s) := by
    rw [← pull_res V.ι M h le_rfl hle (by simp) s]
    exact (res_self _ le_rfl _).symm
  rw [h₂] at h₁
  have hj := bijective_open M V
  have hr : Bijective (V.ι.appLE V ⊤ (by simp)) := by
    rw [Scheme.Opens.ι_appLE]
    exact ConcreteCategory.bijective_of_isIso (X.presheaf.map (eqToHom V.ι_image_top).op)
  refine (hj.of_comp_iff' (fun a : Γ(X, V) ↦ a • res M h s)).mp ?_
  have : localPullbackOn V.ι M V ⊤ (by simp) ∘ (fun a : Γ(X, V) ↦ a • res M h s) =
      (fun a : Γ(V, ⊤) ↦ a • localPullbackOn V.ι M V ⊤ (by simp) (res M h s)) ∘
        V.ι.appLE V ⊤ (by simp) := funext fun a ↦ pull_smul _ _ _ a _
  rw [this]
  exact h₁.comp hr

private theorem isFrameOn_of_generates {M : X.Modules} {U : X.Opens} {s : Γ(M, U)}
    (hs : Generates s) (hM : Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ structureModule U)) :
    IsFrameOn s U := fun W hW _ ↦ generates_res hs hM W hW

/-- A line bundle has a frame around every point. -/
private theorem exists_isFrameOn {L : X.Modules} (hL : IsLineBundle L) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (e : Γ(L, U)), IsFrameOn e U := by
  obtain ⟨U, hx, ⟨e⟩⟩ := hL x
  obtain ⟨s, hs, -⟩ := exists_simultaneous_generator (𝟙 X) L U e
  exact ⟨U, hx, s, isFrameOn_of_generates hs ⟨e⟩⟩

/-- A frame pulls back to a generator on every open above it. -/
private theorem generates_pull_of_isFrameOn (f : Y ⟶ X) {M : X.Modules} {U : X.Opens} {s : Γ(M, U)}
    (hs : IsFrameOn s U) (V : Y.Opens) (h : V ≤ f ⁻¹ᵁ U) :
    Generates (localPullbackOn f M U V h s) :=
  generates_pull f (generates_of_isFrameOn hs) (hs.nonempty_pullback_iso_unit U le_rfl le_rfl) V h

private theorem res_pullOn (f : Y ⟶ X) (M : X.Modules) {U U' : X.Opens} {V V' : Y.Opens}
    (a : U' ≤ U) (b : V' ≤ V) (h : V ≤ f ⁻¹ᵁ U) (h' : V' ≤ f ⁻¹ᵁ U') (s : Γ(M, U)) :
    res _ b (localPullbackOn f M U V h s) = localPullbackOn f M U' V' h' (res M a s) :=
  pull_res f M a b h h' s

private theorem le_preimage_top (f : Y ⟶ X) (V : Y.Opens) : V ≤ f ⁻¹ᵁ ⊤ := fun _ _ ↦ trivial

/-- The pullback of a global section. -/
private noncomputable abbrev pullTop (f : Y ⟶ X) (M : X.Modules) (s : Γ(M, ⊤)) :
    Γ((Scheme.Modules.pullback f).obj M, ⊤) :=
  localPullbackOn f M ⊤ ⊤ (le_preimage_top f ⊤) s

private theorem res_pullTop (f : Y ⟶ X) (M : X.Modules) {U : X.Opens} {V : Y.Opens}
    (h : V ≤ f ⁻¹ᵁ U)
    (s : Γ(M, ⊤)) :
    res _ le_top (pullTop f M s) = localPullbackOn f M U V h (res M le_top s) :=
  res_pullOn f M le_top le_top _ h s

/-! ### Points where a global section is a frame -/

/-- The global section `s` is a frame of `M` near `x`. -/
private def FrameAt {M : X.Modules} (s : Γ(M, ⊤)) (x : X) : Prop :=
  ∃ U : X.Opens, x ∈ U ∧ IsFrameOn (res M (le_top : U ≤ ⊤) s) U

private theorem frameAt_smul_iff {M : X.Modules} {U : X.Opens} {e : Γ(M, U)} (he : IsFrameOn e U)
    {s : Γ(M, ⊤)} {a : Γ(X, U)} (ha : a • e = res M le_top s) {x : X} (hx : x ∈ U) :
    FrameAt s x ↔ x ∈ X.basicOpen a := by
  constructor
  · rintro ⟨V, hxV, hV⟩
    -- compare on the intersection
    let W := U ⊓ V
    have hxW : x ∈ W := ⟨hx, hxV⟩
    have h₁ := hV.bijective (W := W) inf_le_right inf_le_right
    obtain ⟨b, hb⟩ := h₁.surjective (res M inf_le_left e)
    dsimp only at hb
    have e₁ : M.presheaf.map (homOfLE (inf_le_right : W ≤ V)).op (res M (le_top : V ≤ ⊤) s) =
        X.presheaf.map (homOfLE (inf_le_left : W ≤ U)).op a • res M inf_le_left e := by
      rw [← res_smul, ha, res_res]
      exact res_res M _ _ s
    rw [e₁, ← mul_smul] at hb
    have h₂ := (he.bijective (W := W) inf_le_left inf_le_left).injective
      (hb.trans (one_smul _ (res M inf_le_left e)).symm)
    have hu : IsUnit (X.presheaf.map (homOfLE (inf_le_left : W ≤ U)).op a) :=
      IsUnit.of_mul_eq_one_right b h₂
    have h₃ : x ∈ X.basicOpen (X.presheaf.map (homOfLE (inf_le_left : W ≤ U)).op a) := by
      rw [X.basicOpen_of_isUnit hu]
      exact hxW
    rw [Scheme.basicOpen_res] at h₃
    exact h₃.2
  · intro hxa
    refine ⟨X.basicOpen a, hxa, ?_⟩
    have hle : X.basicOpen a ≤ U := X.basicOpen_le a
    intro W hW _
    have hu : IsUnit (X.presheaf.map (homOfLE (hW.trans hle)).op a) := by
      have h₁ : IsUnit (X.presheaf.map (homOfLE hle).op a) := X.toRingedSpace.isUnit_res_basicOpen a
      have h₂ := h₁.map (X.presheaf.map (homOfLE hW).op).hom
      change IsUnit ((X.presheaf.map (homOfLE hle).op ≫ X.presheaf.map (homOfLE hW).op) a) at h₂
      rwa [← X.presheaf.map_comp] at h₂
    have e₁ : M.presheaf.map (homOfLE hW).op (res M (le_top : X.basicOpen a ≤ ⊤) s) =
        X.presheaf.map (homOfLE (hW.trans hle)).op a • res M (hW.trans hle) e := by
      rw [← res_smul, ha, res_res]
      exact res_res M _ _ s
    rw [e₁]
    simp only [← mul_smul]
    exact (he.bijective (hW.trans hle) (hW.trans hle)).comp
      (IsUnit.isUnit_iff_mulRight_bijective.mp hu)

/-- The points where a global section of a line bundle is a frame are stable under pullback, in
both directions. -/
private theorem frameAt_pull_iff (f : Y ⟶ X) {L : X.Modules} (hL : IsLineBundle L) (s : Γ(L, ⊤))
    (y : Y) :
    FrameAt (pullTop f L s) y ↔ FrameAt s (f y) := by
  obtain ⟨U, hx, e, he⟩ := exists_isFrameOn hL (f y)
  obtain ⟨a, ha⟩ := (generates_of_isFrameOn he).surjective (res L le_top s)
  dsimp only at ha
  have he' : IsFrameOn (localPullbackOn f L U (f ⁻¹ᵁ U) le_rfl e) (f ⁻¹ᵁ U) := by
    intro W hW _
    have := generates_pull_of_isFrameOn f he W hW
    have e₁ := res_pullOn f L (le_refl U) hW le_rfl hW e
    rw [res_self] at e₁
    change Bijective fun g ↦ g • res _ hW _
    rw [e₁]
    exact this
  rw [frameAt_smul_iff he ha hx, frameAt_smul_iff he' (a := f.app U a) ?_ hx]
  · rw [← Scheme.preimage_basicOpen]
    rfl
  · rw [res_pullTop f L (le_refl (f ⁻¹ᵁ U)), ← ha, pull_smul,
      Scheme.Hom.app_eq_appLE]

private theorem isOpen_frameAt {M : X.Modules} (s : Γ(M, ⊤)) : IsOpen {x | FrameAt s x} := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨U, hx, hU⟩
  exact ⟨U, fun y hy ↦ ⟨U, hy, hU⟩, U.isOpen, hx⟩

end

/-! ### Sections and morphisms of module sheaves -/

section

variable {X C T : Scheme.{0}}

private theorem res_eq_of_cover {X : Scheme.{0}} (M : X.Modules) {K : Type} (U : K → X.Opens)
    {V : X.Opens} (hU : ∀ k, U k ≤ V) (hV : V ≤ iSup U) {s t : Γ(M, V)}
    (h : ∀ k, res M (hU k) s = res M (hU k) t) : s = t :=
  TopCat.Sheaf.eq_of_locally_eq' ⟨M.presheaf, M.isSheaf⟩ U V (fun k ↦ homOfLE (hU k)) hV s t h

/-- Sections that agree near every point are equal. -/
private theorem eq_of_locally (M : X.Modules) {V : X.Opens} {s t : Γ(M, V)}
    (h : ∀ x ∈ V, ∃ (U : X.Opens) (hU : U ≤ V), x ∈ U ∧ res M hU s = res M hU t) : s = t := by
  choose U hU hx he using h
  exact res_eq_of_cover M (fun x : V ↦ U x.1 x.2) (fun x ↦ hU _ _)
    (fun x hxV ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hxV⟩, hx x hxV⟩) fun x ↦ he _ _

private theorem res_sum (M : X.Modules) {U V : X.Opens} (h : V ≤ U) {ι : Type}
    (t : Finset ι) (s : ι → Γ(M, U)) : res M h (∑ i ∈ t, s i) = ∑ i ∈ t, res M h (s i) :=
  map_sum (M.presheaf.map (homOfLE h).op).hom _ _

private theorem exists_glue (M : X.Modules) {K : Type} (U : K → X.Opens)
    {V : X.Opens} (hU : ∀ k, U k ≤ V) (hV : V ≤ iSup U) (s : ∀ k, Γ(M, U k))
    (h : ∀ k l, res M (inf_le_left : U k ⊓ U l ≤ U k) (s k) =
      res M (inf_le_right : U k ⊓ U l ≤ U l) (s l)) :
    ∃ t : Γ(M, V), ∀ k, res M (hU k) t = s k :=
  (TopCat.Sheaf.existsUnique_gluing' ⟨M.presheaf, M.isSheaf⟩ U V (fun k ↦ homOfLE (hU k)) hV s
    h).exists

private theorem app_res {M N : X.Modules} (φ : M ⟶ N) {U V : X.Opens} (h : V ≤ U) (s : Γ(M, U)) :
    φ.app V (res M h s) = res N h (φ.app U s) :=
  ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE h).op) s

/-- A morphism of module sheaves that is bijective on arbitrarily small neighbourhoods of every
point is an isomorphism. -/
private theorem isIso_of_small {M N : X.Modules} (φ : M ⟶ N)
    (h : ∀ (x : X) (O : X.Opens), x ∈ O → ∃ W ≤ O, x ∈ W ∧ Bijective (φ.app W)) : IsIso φ := by
  let ι := {W : X.Opens // Bijective (φ.app W)}
  let B : ι → X.Opens := Subtype.val
  have hB : TopologicalSpace.Opens.IsBasis (Set.range B) := by
    rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
    intro O x hx
    obtain ⟨W, hW, hxW, hb⟩ := h x O hx
    exact ⟨W, ⟨⟨W, hb⟩, rfl⟩, hxW, hW⟩
  let ψ : (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf Ab X) ⟶ ⟨N.presheaf, N.isSheaf⟩ := ⟨φ.mapPresheaf⟩
  have : IsIso ψ := TopCat.Sheaf.isIso_iff_isIso_basis hB fun i ↦ by
    change IsIso (φ.app (B i))
    exact (ConcreteCategory.isIso_iff_bijective _).mpr i.2
  rw [Hom.isIso_iff_isIso_app]
  intro U
  have : IsIso ((TopCat.Sheaf.forget Ab X).map ψ) := inferInstance
  exact inferInstanceAs (IsIso (((TopCat.Sheaf.forget Ab X).map ψ).app (op U)))

/-- A morphism from the structure sheaf is multiplication by its value at one. -/
private theorem app_structureModule {M : X.Modules} (φ : structureModule X ⟶ M) (U : X.Opens)
    (a : Γ(X, U)) : φ.app U a = a • res M le_top (φ.app ⊤ (1 : Γ(X, ⊤))) := by
  have h₁ : res (structureModule X) (le_top : U ≤ ⊤) (1 : Γ(X, ⊤)) = (1 : Γ(X, U)) :=
    (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.map_one
  have h₂ := app_res φ (le_top : U ≤ ⊤) (1 : Γ(X, ⊤))
  have h₃ := Hom.app_smul φ a (1 : Γ(X, U))
  rw [← h₂, h₁]
  exact (congrArg _ (mul_one a).symm).trans h₃

private theorem topSectionHom_app (M : X.Modules) (s : Γ(M, ⊤)) (U : X.Opens) (a : Γ(X, U)) :
    (topSectionHom X M s).app U a = a • res M le_top s := by
  rw [app_structureModule]
  congr 2
  exact homSection_sectionHom (Over.mk X.toSpecΓ) M s

private theorem hom_ext_one {M : X.Modules} {φ ψ : structureModule X ⟶ M}
    (h : φ.app ⊤ (1 : Γ(X, ⊤)) = ψ.app ⊤ (1 : Γ(X, ⊤))) : φ = ψ := by
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
  ext a
  exact (app_structureModule φ U a).trans <| by
    rw [h]
    exact (app_structureModule ψ U a).symm

/-- A global section that is a frame near every point trivializes the module. -/
private theorem isIso_topSectionHom {M : X.Modules} (s : Γ(M, ⊤)) (h : ∀ x, FrameAt s x) :
    IsIso (topSectionHom X M s) := by
  refine isIso_of_small _ fun x O hx ↦ ?_
  obtain ⟨U, hxU, hU⟩ := h x
  refine ⟨U ⊓ O, inf_le_right, ⟨hxU, hx⟩, ?_⟩
  have := hU.bijective (W := U ⊓ O) inf_le_left inf_le_left
  have e : ⇑((topSectionHom X M s).app (U ⊓ O)) =
      fun a : Γ(X, U ⊓ O) ↦ a • res M inf_le_left (res M (le_top : U ≤ ⊤) s) :=
    funext fun a ↦ (topSectionHom_app M s _ a).trans (by rw [res_res])
  rw [e]
  exact this

/-- If a multiple of a section is a frame near a point, so is the section. -/
private theorem frameAt_of_smul {L : X.Modules} (hL : IsLineBundle L) {s : Γ(L, ⊤)} {a : Γ(X, ⊤)}
    {x : X}
    (h : FrameAt (a • s) x) : FrameAt s x := by
  obtain ⟨U, hx, e, he⟩ := exists_isFrameOn hL x
  obtain ⟨b, hb⟩ := (generates_of_isFrameOn he).surjective (res L le_top s)
  dsimp only at hb
  have h₁ := (frameAt_smul_iff he (a := X.presheaf.map (homOfLE le_top).op a * b)
    (by rw [mul_smul, hb, res_smul]) hx).mp h
  rw [Scheme.basicOpen_mul] at h₁
  exact (frameAt_smul_iff he hb hx).mpr h₁.2

/-- If a sum of sections is a frame near a point, so is one of the summands. -/
private theorem frameAt_of_add {L : X.Modules} (hL : IsLineBundle L) {s t : Γ(L, ⊤)} {x : X}
    (h : FrameAt (s + t) x) : FrameAt s x ∨ FrameAt t x := by
  obtain ⟨U, hx, e, he⟩ := exists_isFrameOn hL x
  obtain ⟨b, hb⟩ := (generates_of_isFrameOn he).surjective (res L le_top s)
  obtain ⟨c, hc⟩ := (generates_of_isFrameOn he).surjective (res L le_top t)
  dsimp only at hb hc
  have h₁ := (frameAt_smul_iff he (a := b + c)
    (by rw [add_smul, hb, hc]; exact (map_add _ _ _).symm) hx).mp h
  exact (X.basicOpen_add_le b c h₁).imp (frameAt_smul_iff he hb hx).mpr
    (frameAt_smul_iff he hc hx).mpr

private theorem not_frameAt_zero {L : X.Modules} (hL : IsLineBundle L) (x : X) :
    ¬ FrameAt (0 : Γ(L, ⊤)) x := by
  intro h
  obtain ⟨U, hx, e, he⟩ := exists_isFrameOn hL x
  have h₁ := (frameAt_smul_iff he (a := 0) (by rw [zero_smul]; exact (map_zero _).symm) hx).mp h
  rw [Scheme.basicOpen_zero] at h₁
  exact h₁

private theorem exists_frame_cover (π : C ⟶ T) [QuasiCompact π] {L : C.Modules}
    (hL : IsLineBundle L)
    {V : T.Opens} (hV : IsAffineOpen V) :
    ∃ (K : Type) (_ : Finite K) (U : K → C.Opens), (∀ k, IsAffineOpen (U k)) ∧
      (∀ k, U k ≤ π ⁻¹ᵁ V) ∧ π ⁻¹ᵁ V ≤ iSup U ∧ ∀ k, ∃ e : Γ(L, U k), IsFrameOn e (U k) := by
  have local_chart (x : (π ⁻¹ᵁ V : C.Opens)) : ∃ U : C.Opens, x.1 ∈ U ∧ IsAffineOpen U ∧
      U ≤ π ⁻¹ᵁ V ∧ ∃ e : Γ(L, U), IsFrameOn e U := by
    obtain ⟨W, hxW, e, he⟩ := exists_isFrameOn hL x.1
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUW⟩ := C.isBasis_affineOpens.exists_subset_of_mem_open
      (show x.1 ∈ W ⊓ π ⁻¹ᵁ V from ⟨hxW, x.2⟩) (W ⊓ π ⁻¹ᵁ V).isOpen
    have hle : U ≤ W := fun z hz ↦ (hUW hz).1
    exact ⟨U, hxU, hU, fun z hz ↦ (hUW hz).2, res L hle e,
      (he.map (homOfLE hle)).mono hle⟩
  choose U hx ha hle he using local_chart
  have hc : IsCompact (π ⁻¹ᵁ V : Set C) := π.isCompact_preimage hV.isCompact
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun x ↦ (U x : Set C)) (fun x ↦ (U x).isOpen)
    fun x hxV ↦ Set.mem_iUnion.mpr ⟨⟨x, hxV⟩, hx ⟨x, hxV⟩⟩
  refine ⟨t, inferInstance, fun k ↦ U k, fun k ↦ ha _, fun k ↦ hle _, fun x hxV ↦ ?_,
    fun k ↦ he _⟩
  obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp (ht hxV)
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨k, hk⟩, hxk⟩

end

/-! ### The direct image over an affine open -/

section

variable {C T : Scheme.{0}}

/-- The combination of two global sections of `L` with coefficients on the base. -/
private noncomputable def combination (π : C ⟶ T) (L : C.Modules) (y : Fin 2 → Γ(L, ⊤))
    (V : T.Opens)
    (c : Fin 2 → Γ(T, V)) : Γ(L, π ⁻¹ᵁ V) :=
  ∑ i, π.app V (c i) • res L le_top (y i)

/-- The two sections form a basis of the global sections of `L` on the fibre over `p`. -/
private def FibreBasis (π : C ⟶ T) (L : C.Modules) (y : Fin 2 → Γ(L, ⊤)) {Ω : Type} [Field Ω]
    (p : Spec (.of Ω) ⟶ T) : Prop :=
  ∀ s : Γ((Scheme.Modules.pullback (pullback.fst π p)).obj L, ⊤), ∃! c : Fin 2 → Ω,
    s = ∑ i, globalScalarMap (pullback.snd π p) (c i) •
      pullTop (pullback.fst π p) L (y i)

private theorem appLE_fromSpec {V : T.Opens} (hV : IsAffineOpen V) {Ω : Type} [Field Ω]
    (φ : Γ(T, V) ⟶ .of Ω) (h : ⊤ ≤ (Spec.map φ ≫ hV.fromSpec) ⁻¹ᵁ V) :
    (Spec.map φ ≫ hV.fromSpec).appLE V ⊤ h ≫ (Scheme.ΓSpecIso (.of Ω)).hom = φ := by
  have h₁ : hV.fromSpec.appLE V ⊤ hV.fromSpec_preimage_self.ge = (Scheme.ΓSpecIso _).inv := by
    rw [Scheme.Hom.appLE, hV.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    exact Category.comp_id _
  have h₂ : (Spec.map φ).appLE ⊤ ⊤ (le_preimage_top _ _) = (Spec.map φ).appTop :=
    Scheme.Hom.appLE_eq_app _
  rw [← Scheme.Hom.appLE_comp_appLE (Spec.map φ) hV.fromSpec V ⊤ ⊤ hV.fromSpec_preimage_self.ge
    (le_preimage_top _ _), h₁, h₂, Category.assoc, Scheme.ΓSpecIso_naturality,
    Iso.inv_hom_id_assoc]

/-- The map from constants on the fibre over `p` to functions on an open of the fibre. -/
private noncomputable def constantsOn (π : C ⟶ T) {Ω : Type} [Field Ω] (p : Spec (.of Ω) ⟶ T)
    (W : (pullback π p).Opens) : Ω →+* Γ(pullback π p, W) :=
  ((Scheme.ΓSpecIso (.of Ω)).inv ≫ (pullback.snd π p).appLE ⊤ W (le_preimage_top _ W)).hom

private theorem constantsOn_top (π : C ⟶ T) {Ω : Type} [Field Ω] (p : Spec (.of Ω) ⟶ T) :
    constantsOn π p ⊤ = globalScalarMap (pullback.snd π p) := by
  rw [constantsOn, globalScalarMap, Scheme.Hom.appTop, ← Scheme.Hom.appLE_eq_app]
  rfl

private theorem constantsOn_res (π : C ⟶ T) {Ω : Type} [Field Ω] (p : Spec (.of Ω) ⟶ T)
    {W W' : (pullback π p).Opens} (h : W' ≤ W) (ω : Ω) :
    (pullback π p).presheaf.map (homOfLE h).op (constantsOn π p W ω) = constantsOn π p W' ω := by
  change ((Scheme.ΓSpecIso (.of Ω)).inv ≫ (pullback.snd π p).appLE ⊤ W (le_preimage_top _ W) ≫
    (pullback π p).presheaf.map (homOfLE h).op) ω = _
  rw [Scheme.Hom.appLE_map]
  rfl

private theorem constantsOn_algebraMap (π : C ⟶ T) {Ω : Type} [Field Ω] (p : Spec (.of Ω) ⟶ T)
    {V : T.Opens} (hp : ⊤ ≤ p ⁻¹ᵁ V)
    {U : C.Opens} (hU : U ≤ π ⁻¹ᵁ V)
    {W : (pullback π p).Opens} (hW : W ≤ pullback.fst π p ⁻¹ᵁ U) (a : Γ(T, V)) :
    constantsOn π p W ((p.appLE V ⊤ hp ≫ (Scheme.ΓSpecIso (.of Ω)).hom) a) =
      (pullback.fst π p).appLE U W hW (π.appLE V U hU a) := by
  change (((p.appLE V ⊤ hp ≫ (Scheme.ΓSpecIso (.of Ω)).hom) ≫ (Scheme.ΓSpecIso (.of Ω)).inv) ≫
    (pullback.snd π p).appLE ⊤ W (le_preimage_top _ W)) a =
      (π.appLE V U hU ≫ (pullback.fst π p).appLE U W hW) a
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, Scheme.Hom.appLE_comp_appLE,
    Scheme.Hom.appLE_comp_appLE]
  simp only [pullback.condition]

/-- Evaluation of `Ω ⊗ Γ(L, U)` on the fibre over `p`. -/
private theorem exists_fibreMap (π : C ⟶ T) (L : C.Modules) {Ω : Type} [Field Ω]
    (p : Spec (.of Ω) ⟶ T)
    {V : T.Opens} (hp : ⊤ ≤ p ⁻¹ᵁ V) [Algebra Γ(T, V) Ω]
    (hΩ : algebraMap Γ(T, V) Ω = (p.appLE V ⊤ hp ≫ (Scheme.ΓSpecIso (.of Ω)).hom).hom)
    {U : C.Opens} (hU : U ≤ π ⁻¹ᵁ V) [Module Γ(T, V) Γ(L, U)]
    (hmod : ∀ (a : Γ(T, V)) (s : Γ(L, U)), a • s = π.appLE V U hU a • s)
    {W : (pullback π p).Opens} (hW : W ≤ pullback.fst π p ⁻¹ᵁ U) :
    ∃ ρ : Ω ⊗[Γ(T, V)] Γ(L, U) →+ Γ((Scheme.Modules.pullback (pullback.fst π p)).obj L, W),
      ∀ ω s, ρ (ω ⊗ₜ s) = constantsOn π p W ω • localPullbackOn (pullback.fst π p) L U W hW s := by
  let P := pullAddHom (pullback.fst π p) L U W hW
  refine ⟨TensorProduct.liftAddHom
    { toFun ω := (DistribSMul.toAddMonoidHom _ (constantsOn π p W ω)).comp P
      map_zero' := by
        ext s
        simp
      map_add' ω ω' := by
        ext s
        simp [add_smul] } fun a ω s ↦ ?_, fun ω s ↦ rfl⟩
  change constantsOn π p W (a • ω) • P s = constantsOn π p W ω • P (a • s)
  rw [hmod]
  change _ = constantsOn π p W ω • localPullbackOn (pullback.fst π p) L U W hW _
  rw [pull_smul, Algebra.smul_def, hΩ, map_mul, ← constantsOn_algebraMap π p hp hU hW,
    ← mul_smul, mul_comm]
  rfl

private theorem fibreMap_injective (π : C ⟶ T) (L : C.Modules) {Ω : Type} [Field Ω]
    (p : Spec (.of Ω) ⟶ T)
    {V : T.Opens} (hV : IsAffineOpen V) (hp : ⊤ ≤ p ⁻¹ᵁ V) [Algebra Γ(T, V) Ω]
    (hΩ : algebraMap Γ(T, V) Ω = (p.appLE V ⊤ hp ≫ (Scheme.ΓSpecIso (.of Ω)).hom).hom)
    {U : C.Opens} (hU : U ≤ π ⁻¹ᵁ V) (hUa : IsAffineOpen U) [Module Γ(T, V) Γ(L, U)]
    (hmod : ∀ (a : Γ(T, V)) (s : Γ(L, U)), a • s = π.appLE V U hU a • s)
    (e : Γ(L, U)) (he : IsFrameOn e U)
    (ρ : Ω ⊗[Γ(T, V)] Γ(L, U) →+
      Γ((Scheme.Modules.pullback (pullback.fst π p)).obj L, pullback.fst π p ⁻¹ᵁ U))
    (hρ : ∀ ω s, ρ (ω ⊗ₜ s) = constantsOn π p (pullback.fst π p ⁻¹ᵁ U) ω •
      localPullbackOn (pullback.fst π p) L U _ le_rfl s) : Injective ρ := by
  have H := IsPullback.of_hasPullback π p
  have hUY : pullback.fst π p ⁻¹ᵁ U = pullback.fst π p ⁻¹ᵁ U ⊓ pullback.snd π p ⁻¹ᵁ ⊤ := by simp
  have h₁ := (isIso_pushoutSection_iff H (US := V) (UT := ⊤) (UX := U) hp hU hUY).mp
    (isIso_pushoutSection_of_isAffineOpen H hp hU hUY hV (isAffineOpen_top _) hUa)
  refine injective_of_isPushout (π.appLE V U hU).hom
    ((pullback.fst π p).appLE U _ le_rfl).hom (constantsOn π p (pullback.fst π p ⁻¹ᵁ U)) ?_ hmod
    (pullAddHom (pullback.fst π p) L U _ le_rfl) (fun x m ↦ pull_smul _ _ _ x m) e
    (generates_of_isFrameOn he) (generates_pull_of_isFrameOn _ he _ le_rfl).injective ρ hρ
  refine h₁.flip.of_iso (.refl _) (Scheme.ΓSpecIso (.of Ω)) (.refl _) (.refl _) ?_ ?_ ?_ ?_
  · rw [hΩ]
    simp
  · simp
  · change _ = (Scheme.ΓSpecIso (.of Ω)).hom ≫ (Scheme.ΓSpecIso (.of Ω)).inv ≫ _
    simp
  · simp

/-- Compatible families of sections on the fibre over `p` are combinations of the two sections. -/
private theorem fibre_combination (π : C ⟶ T) (L : C.Modules) (y : Fin 2 → Γ(L, ⊤))
    {V : T.Opens} (hV : IsAffineOpen V) {Ω : Type} [Field Ω] (p : Spec (.of Ω) ⟶ T)
    (hp : ⊤ ≤ p ⁻¹ᵁ V) (hB : FibreBasis π L y p) [Algebra Γ(T, V) Ω]
    (hΩ : algebraMap Γ(T, V) Ω = (p.appLE V ⊤ hp ≫ (Scheme.ΓSpecIso (.of Ω)).hom).hom)
    {K : Type} (U : K → C.Opens) (hU : ∀ k, U k ≤ π ⁻¹ᵁ V) (hUa : ∀ k, IsAffineOpen (U k))
    (hcov : π ⁻¹ᵁ V ≤ iSup U) (e : ∀ k, Γ(L, U k)) (he : ∀ k, IsFrameOn (e k) (U k))
    [∀ k, Module Γ(T, V) Γ(L, U k)] [∀ k l, Module Γ(T, V) Γ(L, U k ⊓ U l)]
    (hmod : ∀ k (a : Γ(T, V)) (s : Γ(L, U k)), a • s = π.appLE V (U k) (hU k) a • s)
    (hmod' : ∀ k l (a : Γ(T, V)) (s : Γ(L, U k ⊓ U l)),
      a • s = π.appLE V (U k ⊓ U l) (inf_le_left.trans (hU k)) a • s)
    (r : ∀ k l, Γ(L, U k) →ₗ[Γ(T, V)] Γ(L, U k ⊓ U l)) (hr : ∀ k l s, r k l s = res L inf_le_left s)
    (r' : ∀ k l, Γ(L, U l) →ₗ[Γ(T, V)] Γ(L, U k ⊓ U l))
    (hr' : ∀ k l s, r' k l s = res L inf_le_right s)
    (m : ∀ k, Ω ⊗[Γ(T, V)] Γ(L, U k))
    (hm : ∀ k l, (r k l).lTensor Ω (m k) = (r' k l).lTensor Ω (m l)) :
    ∃! c : Fin 2 → Ω, ∀ k, m k = ∑ i, c i ⊗ₜ[Γ(T, V)] res L (le_top : U k ≤ ⊤) (y i) := by
  let g := pullback.fst π p
  let L' := (Scheme.Modules.pullback g).obj L
  choose ρ hρ using fun k ↦ exists_fibreMap π L p hp hΩ (hU k) (hmod k) (le_refl (g ⁻¹ᵁ U k))
  have hinj (k : K) : Injective (ρ k) :=
    fibreMap_injective π L p hV hp hΩ (hU k) (hUa k) (hmod k) (e k) (he k) (ρ k) (hρ k)
  choose ρ' hρ' using fun k l ↦ exists_fibreMap π L p hp hΩ (inf_le_left.trans (hU k))
    (hmod' k l) (le_refl (g ⁻¹ᵁ (U k ⊓ U l)))
  have hcomm (k l : K) (z : Ω ⊗[Γ(T, V)] Γ(L, U k)) :
      res L' (g.preimage_mono inf_le_left) (ρ k z) = ρ' k l ((r k l).lTensor Ω z) := by
    induction z with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul ω s =>
      rw [hρ, LinearMap.lTensor_tmul, hρ', res_smul, constantsOn_res, hr,
        res_pullOn g L inf_le_left _ _ le_rfl]
  have hcomm' (k l : K) (z : Ω ⊗[Γ(T, V)] Γ(L, U l)) :
      res L' (g.preimage_mono inf_le_right) (ρ l z) = ρ' k l ((r' k l).lTensor Ω z) := by
    induction z with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul ω s =>
      rw [hρ, LinearMap.lTensor_tmul, hρ', res_smul, constantsOn_res, hr',
        res_pullOn g L inf_le_right _ _ le_rfl]
  have hcov' : (⊤ : (pullback π p).Opens) ≤ ⨆ k, g ⁻¹ᵁ U k := by
    intro x _
    have hx : g x ∈ π ⁻¹ᵁ V := by
      change π (g x) ∈ V
      rw [← Scheme.Hom.comp_apply, pullback.condition]
      exact hp trivial
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcov hx)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨k, hk⟩
  have hcomb (c : Fin 2 → Ω) (k : K) :
      res L' (le_top : g ⁻¹ᵁ U k ≤ ⊤) (∑ i, globalScalarMap (pullback.snd π p) (c i) •
        pullTop g L (y i)) =
      ρ k (∑ i, c i ⊗ₜ[Γ(T, V)] res L (le_top : U k ≤ ⊤) (y i)) := by
    rw [res_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hρ, res_smul, ← constantsOn_top, constantsOn_res, res_pullTop g L le_rfl]
  obtain ⟨s, hs⟩ := exists_glue L' (fun k ↦ g ⁻¹ᵁ U k) (fun _ ↦ le_top) hcov' (fun k ↦ ρ k (m k))
    fun k l ↦ (hcomm k l (m k)).trans <| by
      rw [hm]
      exact (hcomm' k l (m l)).symm
  obtain ⟨c, hc, hu⟩ := hB s
  refine ⟨c, fun k ↦ hinj k ?_, fun c' hc' ↦ hu c' ?_⟩
  · rw [← hs, ← hcomb, hc]
  · refine res_eq_of_cover L' (fun k ↦ g ⁻¹ᵁ U k) (fun _ ↦ le_top) hcov' fun k ↦ ?_
    rw [hs, hcomb, hc']

/-- **Two sections freely generate the direct image of a line bundle.** Let `π : C ⟶ T` be a flat
separated quasi-compact morphism to a locally Noetherian scheme, `L` a line bundle on `C`, and
`y 0, y 1` global sections of `L` that form a basis of the sections of `L` on every geometric fibre
over an affine open `V`. Then over `V` they form a basis of the direct image of `L`. -/
private theorem existsUnique_combination (π : C ⟶ T) [QuasiCompact π] [IsSeparated π] [Flat π]
    [IsLocallyNoetherian T] {L : C.Modules} (hL : IsLineBundle L) (y : Fin 2 → Γ(L, ⊤))
    {V : T.Opens} (hV : IsAffineOpen V)
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (p : Spec (.of Ω) ⟶ T), (∀ x, p x ∈ V) →
      FibreBasis π L y p) (m : Γ(L, π ⁻¹ᵁ V)) :
    ∃! c : Fin 2 → Γ(T, V), m = combination π L y V c := by
  obtain ⟨K, _, U, hUa, hUV, hcov, hfr⟩ := exists_frame_cover π hL hV
  choose e he using hfr
  have hWV (k l : K) : U k ⊓ U l ≤ π ⁻¹ᵁ V := inf_le_left.trans (hUV k)
  have hWa (k l : K) : IsAffineOpen (U k ⊓ U l) :=
    isAffineHom_diagonal_iff.mp inferInstance V hV _ (hUV k) _ (hUV l) (hUa k) (hUa l)
  let A := Γ(T, V)
  have : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  -- sections over an open of the family as modules over the functions on the base
  let modA (W : C.Opens) (hW : W ≤ π ⁻¹ᵁ V) : Module A Γ(L, W) :=
    Module.compHom _ (π.appLE V W hW).hom
  have flat (W : C.Opens) (hW : W ≤ π ⁻¹ᵁ V) (hWa : IsAffineOpen W) (e : Γ(L, W))
      (he : Generates e) : @Module.Flat A Γ(L, W) _ _ (modA W hW) := by
    let _ := modA W hW
    let _ := (π.appLE V W hW).hom.toAlgebra
    have : Module.Flat A Γ(C, W) := π.flat_appLE hV hWa hW
    let E : Γ(C, W) ≃ₗ[A] Γ(L, W) := LinearEquiv.ofBijective
      { toFun x := x • e
        map_add' x y := add_smul x y e
        map_smul' x y := by
          rw [RingHom.id_apply, Algebra.smul_def, mul_smul]
          rfl } he
    exact Module.Flat.of_linearEquiv E.symm
  let i₁ (k : K) : Module A Γ(L, U k) := modA (U k) (hUV k)
  let i₂ (k l : K) : Module A Γ(L, U k ⊓ U l) := modA (U k ⊓ U l) (hWV k l)
  have f₁ (k : K) : Module.Flat A Γ(L, U k) :=
    flat _ (hUV k) (hUa k) (e k) (generates_of_isFrameOn (he k))
  have f₂ (k l : K) : Module.Flat A Γ(L, U k ⊓ U l) :=
    flat _ (hWV k l) (hWa k l) (res L inf_le_left (e k))
      ((he k).bijective inf_le_left inf_le_left)
  have res_lin {W W' : C.Opens} (hW : W ≤ π ⁻¹ᵁ V) (hW' : W' ≤ π ⁻¹ᵁ V) (hWW : W' ≤ W) (a : A)
      (s : Γ(L, W)) : res L hWW (π.appLE V W hW a • s) = π.appLE V W' hW' a • res L hWW s := by
    rw [res_smul, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  let r (k l : K) : Γ(L, U k) →ₗ[A] Γ(L, U k ⊓ U l) :=
    { toFun := res L inf_le_left
      map_add' := map_add _
      map_smul' := res_lin (hUV k) (hWV k l) inf_le_left }
  let r' (k l : K) : Γ(L, U l) →ₗ[A] Γ(L, U k ⊓ U l) :=
    { toFun := res L inf_le_right
      map_add' := map_add _
      map_smul' := res_lin (hUV l) (hWV k l) inf_le_right }
  have main := existsUnique_combination_of_fields (fun k ↦ Γ(L, U k)) (fun k l ↦ Γ(L, U k ⊓ U l))
    r r' (fun i k ↦ res L le_top (y i))
    (fun i k l ↦ (res_res L _ _ _).trans (res_res L _ _ _).symm) ?_
    (fun k ↦ res L (hUV k) m) (fun k l ↦ (res_res L _ _ _).trans (res_res L _ _ _).symm)
  · have comb (c : Fin 2 → A) (k : K) : res L (hUV k) (combination π L y V c) =
        ∑ i, c i • res L (le_top : U k ≤ ⊤) (y i) := by
      rw [combination, res_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have := res_lin le_rfl (hUV k) (hUV k) (c i) (res L le_top (y i))
      rw [Scheme.Hom.appLE_eq_app, res_res] at this
      exact this
    obtain ⟨c, hc, hu⟩ := main
    refine ⟨c, res_eq_of_cover L U hUV hcov fun k ↦ (hc k).trans (comb c k).symm, fun c' hc' ↦ ?_⟩
    refine hu c' fun k ↦ ?_
    rw [hc']
    exact comb c' k
  · intro 𝔭 h𝔭
    let Ω := AlgebraicClosure (FractionRing (A ⧸ 𝔭))
    let φ₀ : A →+* Ω := (algebraMap (A ⧸ 𝔭) Ω).comp (Ideal.Quotient.mk 𝔭)
    let _alg : Algebra A Ω := φ₀.toAlgebra
    refine ⟨Ω, inferInstance, _alg, ?_, ?_⟩
    · ext a
      change algebraMap (A ⧸ 𝔭) Ω (Ideal.Quotient.mk 𝔭 a) = 0 ↔ _
      rw [IsScalarTower.algebraMap_apply (A ⧸ 𝔭) (FractionRing (A ⧸ 𝔭)) Ω, map_eq_zero,
        IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
    let φ : Γ(T, V) ⟶ .of Ω := CommRingCat.ofHom φ₀
    let p : Spec (.of Ω) ⟶ T := Spec.map φ ≫ hV.fromSpec
    have hp : ⊤ ≤ p ⁻¹ᵁ V := by
      rw [Scheme.Hom.comp_preimage, hV.fromSpec_preimage_self]
      exact le_preimage_top _ _
    have hφ : p.appLE V ⊤ hp ≫ (Scheme.ΓSpecIso (.of Ω)).hom = φ := appLE_fromSpec hV φ hp
    exact fibre_combination π L y hV p hp (h Ω p fun x ↦ hp trivial)
      (congrArg CommRingCat.Hom.hom hφ.symm) U hUV hUa hcov e he (fun _ _ _ ↦ rfl)
      (fun _ _ _ _ ↦ rfl) r (fun _ _ _ ↦ rfl) r' (fun _ _ _ ↦ rfl)

end

/-! ### Nonzerodivisors on the charts of a curve -/

section

variable {X : Scheme.{0}} {k : Type} [Field k] (f : X ⟶ Spec (.of k))

/-- The constants on an open of a scheme over a field. -/
private noncomputable def chartConstants (U : X.Opens) : k →+* Γ(X, U) :=
  (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp (globalScalarMap f)

private theorem chartConstants_eq (U : X.Opens) :
    chartConstants f U =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U (le_preimage_top f U)).hom := by
  rw [Scheme.Hom.appLE, ← Category.assoc]
  rfl

private theorem finiteType_chartConstants [LocallyOfFiniteType f] {U : X.Opens}
    (hU : IsAffineOpen U) :
    (chartConstants f U).FiniteType := by
  rw [chartConstants_eq, CommRingCat.hom_comp]
  exact (f.finiteType_appLE (isAffineOpen_top _) hU _).comp
    (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).surjective)

private theorem mem_basicOpen_fromSpec {U : X.Opens} (hU : IsAffineOpen U) (g : Γ(X, U))
    (P : PrimeSpectrum Γ(X, U)) : hU.fromSpec P ∈ X.basicOpen g ↔ g ∉ P.asIdeal := by
  change P ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen g ↔ _
  rw [hU.fromSpec_preimage_basicOpen]
  rfl

private theorem exists_fromSpec_eq {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) :
    ∃ P : PrimeSpectrum Γ(X, U), hU.fromSpec P = x := by
  have : x ∈ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    exact hx
  exact this

/-- On a locally Noetherian scheme over an infinite field, some combination with constant
coefficients of finitely many sections without common zeros is a nonzerodivisor in all of finitely
many affine charts with frames. -/
private theorem exists_regular_combination [Infinite k] [IsLocallyNoetherian X]
    (f : X ⟶ Spec (.of k)) {L : X.Modules} {ι : Type} [Finite ι]
    (ξ : ι → Γ(L, ⊤)) (hξ : ∀ x, ∃ i, FrameAt (ξ i) x) {K : Type} [Finite K] (U : K → X.Opens)
    (hU : ∀ j, IsAffineOpen (U j)) (e : ∀ j, Γ(L, U j)) (he : ∀ j, IsFrameOn (e j) (U j)) :
    ∃ s : Γ(L, ⊤), ∀ j, ∃ g : Γ(X, U j), g • e j = res L le_top s ∧ g ∈ nonZeroDivisors _ := by
  classical
  have := Fintype.ofFinite ι
  choose G hG using fun i j ↦ (generates_of_isFrameOn (he j)).surjective (res L le_top (ξ i))
  dsimp only at hG
  have (j : K) : IsNoetherianRing Γ(X, U j) :=
    IsLocallyNoetherian.component_noetherian ⟨U j, hU j⟩
  let alg (j : K) : Algebra k Γ(X, U j) := (chartConstants f (U j)).toAlgebra
  let ℓ (j : K) : (ι → k) →ₗ[k] Γ(X, U j) := Fintype.linearCombination k (fun i ↦ G i j)
  let I := Σ j : K, associatedPrimes Γ(X, U j) Γ(X, U j)
  have : ∀ j, Finite (associatedPrimes Γ(X, U j) Γ(X, U j)) := fun j ↦
    (associatedPrimes.finite Γ(X, U j) Γ(X, U j)).to_subtype
  let p (a : I) : Subspace k (ι → k) := (a.2.1.restrictScalars k).comap (ℓ a.1)
  have hp : ⋃ a, (p a : Set (ι → k)) ≠ Set.univ := by
    intro h
    obtain ⟨⟨j, P⟩, hP⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ h
    have hprime : P.1.IsPrime := P.2.isPrime
    let x : X := (hU j).fromSpec ⟨P.1, hprime⟩
    have hx : x ∈ U j := by
      have : x ∈ Set.range (hU j).fromSpec := ⟨_, rfl⟩
      rwa [(hU j).range_fromSpec] at this
    obtain ⟨i, hi⟩ := hξ x
    have h₁ := (mem_basicOpen_fromSpec (hU j) (G i j) ⟨P.1, hprime⟩).mp
      ((frameAt_smul_iff (he j) (hG i j) hx).mp hi)
    apply h₁
    have h₂ : (Pi.single i 1 : ι → k) ∈ p ⟨j, P⟩ := by
      rw [hP]
      trivial
    simpa [p, ℓ, Fintype.linearCombination_apply, Pi.single_apply, ite_smul] using h₂
  obtain ⟨c, hc⟩ := (Set.ne_univ_iff_exists_notMem _).mp hp
  refine ⟨∑ i, globalScalarMap f (c i) • ξ i, fun j ↦ ⟨ℓ j c, ?_, ?_⟩⟩
  · rw [res_sum, Fintype.linearCombination_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [res_smul, ← hG, ← mul_smul]
    rfl
  · by_contra h
    have h₁ : ℓ j c ∈ ((nonZeroDivisors Γ(X, U j) : Set Γ(X, U j)))ᶜ := h
    have h₂ := biUnion_associatedPrimes_eq_compl_nonZeroDivisors Γ(X, U j)
    rw [← h₂] at h₁
    obtain ⟨P, hP, hPc⟩ := Set.mem_iUnion₂.mp h₁
    exact hc (Set.mem_iUnion.mpr ⟨⟨j, ⟨P, hP⟩⟩, hPc⟩)

/-- A nonzerodivisor on an affine chart of a curve has a finite-dimensional quotient. -/
private theorem finite_quotient_chart [IsProperCurve f] {U : X.Opens} (hU : IsAffineOpen U)
    {g : Γ(X, U)}
    (hg : g ∈ nonZeroDivisors _) :
    ((Ideal.Quotient.mk (Ideal.span {g})).comp (chartConstants f U)).Finite := by
  let _ := (chartConstants f U).toAlgebra
  have : Algebra.FiniteType k Γ(X, U) := finiteType_chartConstants f hU
  have hdim : ringKrullDim Γ(X, U) ≤ 1 := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
      ← IsProperCurve.topologicalKrullDim_eq_one (f := f)]
    exact hU.fromSpec.isOpenEmbedding.isInducing.topologicalKrullDim_le
  have h₁ := (ringKrullDim_quotient_succ_le_of_nonZeroDivisor hg).trans hdim
  have h₂ : ringKrullDim (Γ(X, U) ⧸ Ideal.span {g}) ≤ 0 := by
    rw [← ENat.WithBot.add_le_add_one_right_iff, zero_add]
    exact h₁
  have h₃ : Ring.KrullDimLE 0 (Γ(X, U) ⧸ Ideal.span {g}) := by
    rw [Ring.KrullDimLE, Order.krullDimLE_iff]
    exact h₂
  have : Algebra.FiniteType k (Γ(X, U) ⧸ Ideal.span {g}) :=
    .of_surjective (Ideal.Quotient.mkₐ k (Ideal.span {g})) Ideal.Quotient.mk_surjective
  exact (Module.finite_iff_krullDimLE_zero k (Γ(X, U) ⧸ Ideal.span {g})).mpr h₃

/-- The zeros of a nonzerodivisor on an affine chart of a curve are finitely many closed points. -/
private theorem zeros_chart [IsProperCurve f] {U : X.Opens} (hU : IsAffineOpen U) {g : Γ(X, U)}
    (hg : g ∈ nonZeroDivisors _) :
    {x | x ∈ U ∧ x ∉ X.basicOpen g}.Finite ∧
      ∀ x ∈ U, x ∉ X.basicOpen g → ∀ w ∈ U, x ⤳ w → x = w := by
  let R := Γ(X, U) ⧸ Ideal.span {g}
  let _ : Algebra k R := ((Ideal.Quotient.mk (Ideal.span {g})).comp (chartConstants f U)).toAlgebra
  have : Module.Finite k R := finite_quotient_chart f hU hg
  have : IsArtinianRing R := .of_finite k R
  let c : PrimeSpectrum R → X := fun Q ↦
    hU.fromSpec (PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span {g})) Q)
  have hc (P : PrimeSpectrum Γ(X, U)) (hP : hU.fromSpec P ∉ X.basicOpen g) :
      ∃ Q, PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span {g})) Q = P := by
    rw [mem_basicOpen_fromSpec, not_not] at hP
    have : P ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span {g}))) := by
      rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
      simpa [PrimeSpectrum.mem_zeroLocus] using hP
    exact this
  constructor
  · refine (Set.finite_range c).subset ?_
    rintro x ⟨hx, hxg⟩
    obtain ⟨P, rfl⟩ := exists_fromSpec_eq hU hx
    obtain ⟨Q, rfl⟩ := hc P hxg
    exact ⟨Q, rfl⟩
  · intro x hx hxg w hw hxw
    obtain ⟨P, rfl⟩ := exists_fromSpec_eq hU hx
    obtain ⟨P', rfl⟩ := exists_fromSpec_eq hU hw
    have h₁ : P ⤳ P' := hU.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp hxw
    rw [← PrimeSpectrum.le_iff_specializes] at h₁
    obtain ⟨Q, rfl⟩ := hc P hxg
    have hmax : (PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span {g})) Q).asIdeal.IsMaximal :=
      Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    congr 1
    exact PrimeSpectrum.ext (hmax.eq_of_le P'.isPrime.ne_top h₁)

end

/-! ### The cokernel of a regular section -/

section

variable {X : Scheme.{0}} {k : Type} [Field k] (f : X ⟶ Spec (.of k)) {L : X.Modules}

/-- A cover by affine charts with frames, in each of which the coordinate of the section `s` is a
nonzerodivisor. -/
private structure Regular (s : Γ(L, ⊤)) (K : Type) where
  U : K → X.Opens
  affine : ∀ j, IsAffineOpen (U j)
  cover : ∀ x, ∃ j, x ∈ U j
  e : ∀ j, Γ(L, U j)
  frame : ∀ j, IsFrameOn (e j) (U j)
  g : ∀ j, Γ(X, U j)
  eq : ∀ j, g j • e j = res L le_top s
  regular : ∀ j, g j ∈ nonZeroDivisors Γ(X, U j)

variable {s : Γ(L, ⊤)} {K : Type} (D : Regular s K)

include D

private theorem Regular.frameAt_iff {x : X} {j : K} (hx : x ∈ D.U j) :
    FrameAt s x ↔ x ∈ X.basicOpen (D.g j) := frameAt_smul_iff (D.frame j) (D.eq j) hx

private theorem Regular.mono : Mono (topSectionHom X L s) := by
  have hinj (W : X.Opens) (a : Γ(X, W)) (ha : a • res L (le_top : W ≤ ⊤) s = 0) : a = 0 := by
    refine eq_of_locally (structureModule X) (V := W) (s := a) (t := (0 : Γ(X, W))) fun x hx ↦ ?_
    obtain ⟨j, hj⟩ := D.cover x
    obtain ⟨b, hb, hxb⟩ := (D.affine j).exists_basicOpen_le ⟨x, hx⟩ hj
    have hbU : X.basicOpen b ≤ D.U j := X.basicOpen_le b
    refine ⟨X.basicOpen b, hb, hxb, ?_⟩
    have h₁ : X.presheaf.map (homOfLE hb).op a • res L hbU (res L le_top s) = 0 := by
      have := congrArg (res L hb) ha
      rw [res_smul, res_res] at this
      rw [res_res, this]
      exact map_zero _
    rw [← D.eq j, res_smul, ← mul_smul] at h₁
    have h₂ := ((D.frame j).smul_eq_zero_iff hbU hbU _).mp h₁
    let _ : Algebra Γ(X, D.U j) Γ(X, X.basicOpen b) :=
      (X.presheaf.map (homOfLE hbU).op).hom.toAlgebra
    have : IsLocalization.Away b Γ(X, X.basicOpen b) := (D.affine j).isLocalization_basicOpen b
    have h₃ : X.presheaf.map (homOfLE hbU).op (D.g j) ∈ nonZeroDivisors Γ(X, X.basicOpen b) :=
      IsLocalization.map_nonZeroDivisors_le (.powers b) _
        (Submonoid.mem_map.mpr ⟨D.g j, D.regular j, rfl⟩)
    have h₄ : X.presheaf.map (homOfLE hb).op a = 0 :=
      (mul_right_mem_nonZeroDivisors_eq_zero_iff h₃).mp h₂
    exact h₄.trans (map_zero (X.presheaf.map (homOfLE hb).op).hom).symm
  refine Preadditive.mono_of_cancel_zero _ fun {M} t ht ↦ Scheme.Modules.hom_ext _ _ fun W ↦ ?_
  ext m
  exact hinj W (t.app W m) <| (topSectionHom_app L s W _).symm.trans <|
    ConcreteCategory.congr_hom (congrArg (fun h ↦ Hom.app h W) ht) m

private theorem Regular.finite_zeros [Finite K] [IsProperCurve f] : {x | ¬ FrameAt s x}.Finite := by
  refine (Set.finite_iUnion fun j ↦ (zeros_chart f (D.affine j) (D.regular j)).1).subset ?_
  intro x hx
  obtain ⟨j, hj⟩ := D.cover x
  exact Set.mem_iUnion.mpr ⟨j, hj, fun h ↦ hx ((D.frameAt_iff hj).mpr h)⟩

private theorem Regular.isClosed [Finite K] [IsProperCurve f] {S : Set X}
    (hS : S ⊆ {x | ¬ FrameAt s x}) :
    IsClosed S := by
  have hfin := (D.finite_zeros f).subset hS
  rw [← Set.biUnion_of_singleton S]
  refine hfin.isClosed_biUnion fun x hx ↦ ?_
  rw [← closure_subset_iff_isClosed]
  intro w hw
  have hxw : x ⤳ w := specializes_iff_mem_closure.mpr hw
  obtain ⟨j, hj⟩ := D.cover w
  have hj' : x ∈ D.U j := hxw.mem_open (D.U j).isOpen hj
  exact ((zeros_chart f (D.affine j) (D.regular j)).2 x hj'
    (fun h ↦ hS hx ((D.frameAt_iff hj').mpr h)) w hj hxw).symm

omit D in
private theorem exists_local_lift {M N : X.Modules} (π : M ⟶ N) [Epi π] {W : X.Opens} (q : Γ(N, W))
    {x : X}
    (hx : x ∈ W) {O : X.Opens} (hO : x ∈ O) :
    ∃ (V : X.Opens) (hV : V ≤ W) (_ : V ≤ O) (l : Γ(M, V)), x ∈ V ∧ π.app V l = res N hV q := by
  obtain ⟨V, hV, hxV, l, hl⟩ := (Hom.epi_iff_locallySurjective π).mp inferInstance W q x hx
  refine ⟨V ⊓ O, inf_le_left.trans hV, inf_le_right, res M inf_le_left l, ⟨hxV, hO⟩, ?_⟩
  rw [app_res, hl]
  exact res_res _ _ _ _

omit D in
private theorem cokernel_app_smul (s : Γ(L, ⊤)) (W : X.Opens) (a : Γ(X, W)) :
    (cokernel.π (topSectionHom X L s)).app W (a • res L le_top s) = 0 := by
  rw [← topSectionHom_app]
  exact ConcreteCategory.congr_hom (congrArg (fun h ↦ Hom.app h W)
    (cokernel.condition (topSectionHom X L s))) a

omit D in
/-- The cokernel of a section vanishes where the section is a frame. -/
private theorem cokernel_eq_zero (s : Γ(L, ⊤)) {W : X.Opens} (hW : ∀ x ∈ W, FrameAt s x)
    (q : Γ(cokernel (topSectionHom X L s), W)) : q = 0 := by
  refine eq_of_locally _ fun x hx ↦ ?_
  obtain ⟨O, hxO, hO⟩ := hW x hx
  obtain ⟨V, hVW, hVO, l, hxV, hl⟩ :=
    exists_local_lift (cokernel.π (topSectionHom X L s)) q hx hxO
  refine ⟨V, hVW, hxV, ?_⟩
  obtain ⟨a, ha⟩ := (hO.bijective hVO hVO).surjective l
  dsimp only at ha
  rw [← hl, ← ha]
  have h₁ := cokernel_app_smul s V a
  rw [← res_res L (le_top : O ≤ ⊤) hVO] at h₁
  exact h₁.trans (map_zero _).symm

/-- The cokernel of a regular section is flasque. -/
private theorem Regular.flasque [Finite K] [IsProperCurve f] ⦃U V : X.Opens⦄ (h : U ≤ V) :
    Surjective ((cokernel (topSectionHom X L s)).presheaf.map (homOfLE h).op) := by
  intro t
  let Q := cokernel (topSectionHom X L s)
  let Z : Set X := {x | x ∈ U ∧ ¬ FrameAt s x}
  have hZ : IsClosed Z := D.isClosed f fun x hx ↦ hx.2
  let O : X.Opens := V ⊓ ⟨Zᶜ, hZ.isOpen_compl⟩
  let W : Bool → X.Opens := fun b ↦ if b then U else O
  have hzero (A : X.Opens) (hA : A ≤ U ⊓ O) (q q' : Γ(Q, A)) : q = q' := by
    have h₁ : ∀ x ∈ A, FrameAt s x := fun x hx ↦ by
      by_contra hn
      exact (hA hx).2.2 ⟨(hA hx).1, hn⟩
    rw [cokernel_eq_zero s h₁ q, cokernel_eq_zero s h₁ q']
  obtain ⟨q, hq⟩ := exists_glue Q W (V := V) (by rintro (_ | _); exacts [inf_le_left, h])
    (fun x hx ↦ by
      by_cases hxZ : x ∈ Z
      · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨true, hxZ.1⟩
      · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨false, hx, hxZ⟩)
    (fun b ↦ match b with
      | true => t
      | false => (0 : Γ(Q, O)))
    (by
      rintro (_ | _) (_ | _)
      · rfl
      · exact hzero _ (le_of_eq (inf_comm _ _)) _ _
      · exact hzero _ le_rfl _ _
      · rfl)
  exact ⟨q, hq true⟩

end

/-! ### Vanishing of the `Module.finrank` of the first cohomology -/

section

/-- In an Artinian quotient the inverse of a localized element is represented by a global one. -/
private theorem exists_inverse_mod {B B' : Type} [CommRing B] [CommRing B'] [Algebra B B'] {b g : B}
    (hb : IsUnit (algebraMap B B' b)) [IsArtinianRing (B ⧸ Ideal.span {g})] :
    ∃ u : B, 1 - algebraMap B B' (b * u) ∈ Ideal.span {algebraMap B B' g} := by
  obtain ⟨n, y, hy⟩ := IsArtinian.exists_pow_succ_smul_dvd
    (Ideal.Quotient.mk (Ideal.span {g}) b) (1 : B ⧸ Ideal.span {g})
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨u, ?_⟩
  have h₁ : b ^ n - b ^ n.succ * u ∈ Ideal.span {g} := by
    rw [← Ideal.Quotient.eq]
    simpa using hy.symm
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp h₁
  have h₂ : algebraMap B B' b ^ n * (1 - algebraMap B B' (b * u)) ∈
      Ideal.span {algebraMap B B' g} := by
    refine Ideal.mem_span_singleton'.mpr ⟨algebraMap B B' v, ?_⟩
    rw [← map_mul, hv]
    simp only [map_sub, map_mul, map_pow, Nat.succ_eq_add_one, pow_succ]
    ring
  exact (Ideal.unit_mul_mem_iff_mem _ (hb.pow n)).mp h₂

/-- Every element of a localization is congruent to a global one modulo an element with Artinian
quotient. -/
private theorem exists_congr_mod {B B' : Type} [CommRing B] [CommRing B'] [Algebra B B'] {b g : B}
    [IsLocalization.Away b B'] [IsArtinianRing (B ⧸ Ideal.span {g})] (a : B') :
    ∃ (c : B) (v : B'), a = algebraMap B B' c + v * algebraMap B B' g := by
  have hb : IsUnit (algebraMap B B' b) := IsLocalization.Away.algebraMap_isUnit b
  obtain ⟨u, hu⟩ := exists_inverse_mod (B' := B') (g := g) hb
  obtain ⟨n, c, hc⟩ := IsLocalization.Away.surj b a
  refine ⟨c * u ^ n, ?_⟩
  let q := Ideal.Quotient.mk (Ideal.span {algebraMap B B' g})
  have h₁ : q (algebraMap B B' b) * q (algebraMap B B' u) = 1 := by
    rw [← map_mul, ← map_mul, ← map_one q]
    exact (Ideal.Quotient.eq.mpr hu).symm
  have h₂ : q a = q (algebraMap B B' (c * u ^ n)) := by
    rw [map_mul, ← hc, map_mul, map_mul, map_pow, map_pow, map_pow, mul_assoc, ← mul_pow, h₁,
      one_pow, mul_one]
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp h₂)
  exact ⟨v, by rw [hv]; ring⟩

variable {X : Scheme.{0}} {k : Type} [Field k] (f : X ⟶ Spec (.of k)) {L : X.Modules}

/-- The constants in the local ring at a point. -/
private noncomputable def stalkConstants (x : X) : k →+* X.presheaf.stalk x :=
  (X.presheaf.germ ⊤ x trivial).hom.comp (globalScalarMap f)

private theorem germ_chartConstants {U : X.Opens} {x : X} (hx : x ∈ U) (c : k) :
    X.presheaf.germ U x hx (chartConstants f U c) = stalkConstants f x c :=
  X.presheaf.germ_res_apply (homOfLE le_top) x hx (globalScalarMap f c)

variable {s : Γ(L, ⊤)} {K : Type} (D : Regular s K)

include D

/-- The stalks of the cokernel of a regular section are finite-dimensional. -/
private theorem Regular.finite_stalk [IsProperCurve f] (x : X) :
    let _ := Module.compHom ((cokernel (topSectionHom X L s)).presheaf.stalk x) (stalkConstants f x)
    Module.Finite k ((cokernel (topSectionHom X L s)).presheaf.stalk x) := by
  intro _mod
  let Q := cokernel (topSectionHom X L s)
  let π : L ⟶ Q := cokernel.π (topSectionHom X L s)
  obtain ⟨j, hj⟩ := D.cover x
  let B := Γ(X, D.U j)
  let _ : Algebra k B := (chartConstants f (D.U j)).toAlgebra
  have hfin : Module.Finite k (B ⧸ Ideal.span {D.g j}) :=
    finite_quotient_chart f (D.affine j) (D.regular j)
  have : IsArtinianRing (B ⧸ Ideal.span {D.g j}) := .of_finite k _
  let γ : B →+ Q.presheaf.stalk x :=
    { toFun b := Q.presheaf.germ (D.U j) x hj (π.app (D.U j) (b • D.e j))
      map_zero' := by rw [zero_smul, map_zero, map_zero]
      map_add' b b' := by rw [add_smul, map_add, map_add] }
  have hγ (b b' : B) : γ (b * b') = X.presheaf.germ (D.U j) x hj b • γ b' := by
    change Q.presheaf.germ (D.U j) x hj (π.app (D.U j) ((b * b') • D.e j)) = _
    rw [mul_smul, Hom.app_smul, germ_smul]
    rfl
  let ℓ : B →ₗ[k] Q.presheaf.stalk x :=
    { toFun := γ
      map_add' := map_add γ
      map_smul' c b := by
        rw [Algebra.smul_def, hγ]
        exact congrArg (· • γ b) (germ_chartConstants f hj c) }
  have hℓ : (Ideal.span {D.g j}).restrictScalars k ≤ LinearMap.ker ℓ := by
    intro b hb
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hb
    rw [LinearMap.mem_ker]
    change Q.presheaf.germ (D.U j) x hj (π.app (D.U j) ((a * D.g j) • D.e j)) = 0
    rw [mul_smul, D.eq, cokernel_app_smul, map_zero]
  have hfin' : Module.Finite k (B ⧸ (Ideal.span {D.g j}).restrictScalars k) := hfin
  refine Module.Finite.of_surjective (((Ideal.span {D.g j}).restrictScalars k).liftQ ℓ hℓ) ?_
  intro t
  obtain ⟨W, hxW, q, rfl⟩ := Q.presheaf.exists_germ_eq t
  obtain ⟨V, hVW, hVU, l, hxV, hl⟩ := exists_local_lift π q hxW hj
  obtain ⟨b, hb, hxb⟩ := (D.affine j).exists_basicOpen_le ⟨x, hxV⟩ hj
  have hbU : X.basicOpen b ≤ D.U j := X.basicOpen_le b
  let _ : Algebra B Γ(X, X.basicOpen b) := (X.presheaf.map (homOfLE hbU).op).hom.toAlgebra
  have : IsLocalization.Away b Γ(X, X.basicOpen b) := (D.affine j).isLocalization_basicOpen b
  obtain ⟨a, ha⟩ := ((D.frame j).bijective hbU hbU).surjective (res L hb l)
  dsimp only at ha
  obtain ⟨c, v, hv⟩ := exists_congr_mod (B := B) (b := b) (g := D.g j) a
  refine ⟨Submodule.Quotient.mk c, ?_⟩
  change Q.presheaf.germ (D.U j) x hj (π.app (D.U j) (c • D.e j)) = Q.presheaf.germ W x hxW q
  have h₁ : π.app (X.basicOpen b) (res L hb l) =
      res Q hbU (π.app (D.U j) (c • D.e j)) := by
    have h₂ : (v * algebraMap B Γ(X, X.basicOpen b) (D.g j)) • res L hbU (D.e j) =
        v • res L le_top s := by
      rw [mul_smul]
      congr 1
      exact (res_smul L hbU (D.g j) (D.e j)).symm.trans (by rw [D.eq, res_res])
    rw [← ha, hv, add_smul, map_add]
    erw [h₂, cokernel_app_smul]
    rw [add_zero, ← app_res, res_smul]
    rfl
  rw [app_res, hl, res_res] at h₁
  have h₃ := congrArg (Q.presheaf.germ (X.basicOpen b) x hxb) h₁
  rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply] at h₃
  exact h₃.symm

/-- The global sections of the cokernel of a regular section are finite-dimensional. -/
private theorem Regular.finite_sections [Finite K] [IsProperCurve f] :
    Module.Finite k ((sectionsFunctor f).obj (cokernel (topSectionHom X L s))) := by
  let Q := cokernel (topSectionHom X L s)
  let Z := {x // ¬ FrameAt s x}
  have : Finite Z := (D.finite_zeros f).to_subtype
  let modS (x : X) : Module k (Q.presheaf.stalk x) :=
    Module.compHom (Q.presheaf.stalk x) (stalkConstants f x)
  have : ∀ x : Z, Module.Finite k (Q.presheaf.stalk x.1) := fun x ↦ D.finite_stalk f x.1
  let ℓ : (sectionsFunctor f).obj Q →ₗ[k] ∀ x : Z, Q.presheaf.stalk x.1 :=
    { toFun q x := Q.presheaf.germ ⊤ x.1 trivial (show Γ(Q, ⊤) from q)
      map_add' q q' := funext fun x ↦ map_add (Q.presheaf.germ ⊤ x.1 trivial).hom q q'
      map_smul' c q := funext fun x ↦ germ_smul Q x.1 ⊤ trivial (globalScalarMap f c) q }
  have key (q : Γ(Q, ⊤)) (hq : ∀ x : Z, Q.presheaf.germ ⊤ x.1 trivial q = 0) : q = 0 := by
    refine TopCat.Presheaf.section_ext (⟨Q.presheaf, Q.isSheaf⟩ : TopCat.Sheaf Ab X) ⊤
      q 0 fun x hx ↦ ?_
    by_cases hs : FrameAt s x
    · obtain ⟨U, hxU, hU⟩ := hs
      have h₁ := cokernel_eq_zero s (W := U) (fun y hy ↦ ⟨U, hy, hU⟩) (res Q le_top q)
      have h₂ := congrArg (Q.presheaf.germ U x hxU) h₁
      rw [TopCat.Presheaf.germ_res_apply, map_zero] at h₂
      exact h₂.trans (map_zero _).symm
    · exact (hq ⟨x, hs⟩).trans (map_zero _).symm
  exact Module.Finite.of_injective ℓ
    ((injective_iff_map_eq_zero ℓ).mpr fun q hq ↦ key q fun x ↦ congrFun hq x)

omit D in
/-- The first right derived functor of an additive functor is exact in the middle of a short exact
sequence. -/
private theorem exists_exact_middle {A B : Type*} [Category* A] [Abelian A] [EnoughInjectives A]
    [Category* B] [Abelian B] (F : A ⥤ B) [F.Additive] (S : ShortComplex A) (hS : S.ShortExact) :
    ∃ w : (F.rightDerived 1).map S.f ≫ (F.rightDerived 1).map S.g = 0,
      (ShortComplex.mk _ _ w).Exact := by
  obtain ⟨w, h⟩ := LeftDerivedDelta.LDexact_B F.op 1 S.op hS.op
  let e := F.rightDerivedOpIso 1
  have z : (F.rightDerived 1).map S.f ≫ (F.rightDerived 1).map S.g = 0 := by
    have c₁ : (F.rightDerived 1).map S.f ≫ e.hom.app S.X₂ =
        e.hom.app S.X₁ ≫ ((F.op.leftDerived 1).map S.f.op).unop := e.hom.naturality S.f
    have c₂ : (F.rightDerived 1).map S.g ≫ e.hom.app S.X₃ =
        e.hom.app S.X₂ ≫ ((F.op.leftDerived 1).map S.g.op).unop := e.hom.naturality S.g
    have z : ((F.op.leftDerived 1).map S.f.op).unop ≫ ((F.op.leftDerived 1).map S.g.op).unop = 0 :=
      congrArg Quiver.Hom.unop w
    rw [← cancel_mono (e.hom.app S.X₃), Category.assoc, c₂, reassoc_of% c₁, z, comp_zero,
      zero_comp]
  refine ⟨z, ShortComplex.exact_of_iso (ShortComplex.isoMk (e.app S.X₁).symm (e.app S.X₂).symm
    (e.app S.X₃).symm ?_ ?_) h.unop⟩
  · change e.inv.app S.X₁ ≫ (F.rightDerived 1).map S.f = _ ≫ e.inv.app S.X₂
    exact (e.inv.naturality S.f).symm
  · change e.inv.app S.X₂ ≫ (F.rightDerived 1).map S.g = _ ≫ e.inv.app S.X₃
    exact (e.inv.naturality S.g).symm

omit D in
/-- A surjection with finite-dimensional kernel preserves vanishing of `finrank`. -/
private theorem finrank_eq_zero_of_surjective {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (a : V →ₗ[k] W) (ha : Surjective a)
    (hker : Module.Finite k (LinearMap.ker a)) (hV : Module.finrank k V = 0) :
    Module.finrank k W = 0 := by
  by_cases hW : Module.Finite k W
  · have : Module.Finite k (V ⧸ LinearMap.ker a) :=
      Module.Finite.equiv (a.quotKerEquivOfSurjective ha).symm
    have : Module.Finite k V := Module.Finite.of_submodule_quotient (LinearMap.ker a)
    have : Subsingleton V := Module.finrank_zero_iff.mp hV
    have : Subsingleton W := ha.subsingleton
    exact Module.finrank_zero_of_subsingleton
  · exact Module.finrank_of_not_finite hW

/-- **Vanishing of `h¹`.** Let `s` be a regular section of a module `L` on a proper curve, with
finitely many charts. If the `Module.finrank` of `H¹(𝒪)` is `0`, so is that of `H¹(L)`. -/
private theorem Regular.finrank_cohomology_one [Finite K] [IsProperCurve f]
    (h : Module.finrank k (cohomology f (structureModule X) 1) = 0) :
    Module.finrank k (cohomology f L 1) = 0 := by
  have := D.mono
  let S : ShortComplex X.Modules := ShortComplex.mk (topSectionHom X L s)
    (cokernel.π (topSectionHom X L s)) (cokernel.condition _)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
  let G := sectionsFunctor f
  obtain ⟨d, w₁, w₂, -, h₂⟩ := G.exists_connecting_rightDerived S hS
  obtain ⟨w₃, h₃⟩ := exists_exact_middle G S hS
  have hQ : IsZero ((G.rightDerived 1).obj S.X₃) :=
    isZero_rightDerived_one_of_flasque f _ (D.flasque f)
  have hepi : Epi ((G.rightDerived 1).map S.f) := h₃.epi_f (hQ.eq_zero_of_tgt _)
  have hfin : Module.Finite k ((G.rightDerived 0).obj S.X₃) :=
    have := D.finite_sections f
    Module.Finite.equiv (G.rightDerivedZeroIsoSelf.app S.X₃).toLinearEquiv.symm
  refine finrank_eq_zero_of_surjective ((G.rightDerived 1).map S.f).hom
    ((ModuleCat.epi_iff_surjective _).mp hepi) ?_ h
  have hker : LinearMap.range d.hom = LinearMap.ker ((G.rightDerived 1).map S.f).hom :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp h₂
  rw [← hker]
  infer_instance

end

/-! ### Sections of a line bundle of degree one -/

section

variable {X : Scheme.{0}} {k : Type} [Field k] (f : X ⟶ Spec (.of k)) [IsProperCurve f]
  {L : X.Modules} (hL : IsLineBundle L) (hd : degree f L hL = 1)

include hd

/-- A line bundle of degree one has no section that is a frame everywhere. -/
private theorem exists_not_frameAt (s : Γ(L, ⊤)) : ∃ x, ¬ FrameAt s x := by
  by_contra! h
  have := isIso_topSectionHom s h
  have h₁ := degree_eq_of_iso f (asIso (topSectionHom X L s)) (isLineBundle_structureModule X) hL
  rw [degree_structureModule, hd] at h₁
  exact zero_ne_one h₁

variable [HasConstantGlobalSections f] (hg : genus f = 0)

include hg

/-- **Two sections.** On a proper curve of genus zero over an infinite field, whose only global
functions are the constants, a line bundle of degree one that is generated by finitely many global
sections has a two-dimensional space of global sections. -/
private theorem finrank_sections [Infinite k] {ι : Type} [Finite ι] (ξ : ι → Γ(L, ⊤))
    (hξ : ∀ x, ∃ i, FrameAt (ξ i) x) : Module.finrank k ((sectionsFunctor f).obj L) = 2 := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨K, _, U, hUa, -, hcov, hfr⟩ := exists_frame_cover f hL (isAffineOpen_top (Spec (.of k)))
  choose e he using hfr
  obtain ⟨s, hs⟩ := exists_regular_combination f ξ hξ U hUa e he
  choose g hg₁ hg₂ using hs
  let D : Regular s K := ⟨U, hUa, fun x ↦ TopologicalSpace.Opens.mem_iSup.mp
    (hcov (le_preimage_top f ⊤ trivial)), e, he, g, hg₁, hg₂⟩
  have h₁ := D.finrank_cohomology_one f hg
  have h₂ := hd
  unfold degree at h₂
  rw [h₁, finrank_cohomology_zero_structureModule, show Module.finrank k
    (cohomology f (structureModule X) 1) = 0 from hg] at h₂
  rw [← ((sectionsFunctor f).rightDerivedZeroIsoSelf.app L).toLinearEquiv.finrank_eq]
  change Module.finrank k (cohomology f L 0) = 2
  omega

omit [IsProperCurve f] [HasConstantGlobalSections f] hd hg in
/-- A global section as an element of the space of sections over the field. -/
private def toSections (s : Γ(L, ⊤)) : (sectionsFunctor f).obj L := s

omit [IsProperCurve f] [HasConstantGlobalSections f] hd hg in
private theorem combination_eq (y : Fin 2 → Γ(L, ⊤)) (c : Fin 2 → k) :
    ∑ i, c i • toSections f (y i) = toSections f (∑ i, globalScalarMap f (c i) • y i) := rfl

omit [HasConstantGlobalSections f] hg in
/-- Two sections without common zeros of a line bundle of degree one are independent. -/
private theorem linearIndependent_sections (y : Fin 2 → Γ(L, ⊤))
    (hy : ∀ x, FrameAt (y 0) x ∨ FrameAt (y 1) x) :
    LinearIndependent k ![toSections f (y 0), toSections f (y 1)] := by
  -- a multiple of a section has a zero whenever the section has one
  have key (s t : Γ(L, ⊤)) (h : ∀ x, FrameAt s x ∨ FrameAt t x) (a : Γ(X, ⊤))
      (hst : t = a • s) : False := by
    obtain ⟨x, hx⟩ := exists_not_frameAt f hL hd s
    refine hx ((h x).elim id fun ht ↦ ?_)
    rw [hst] at ht
    exact frameAt_of_smul hL ht
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have hab' : globalScalarMap f a • y 0 + globalScalarMap f b • y 1 = 0 := hab
  have hsolve (a b : k) (s t : Γ(L, ⊤)) (hb : b ≠ 0)
      (h : globalScalarMap f a • s + globalScalarMap f b • t = 0) :
      t = globalScalarMap f (-(b⁻¹ * a)) • s := by
    have h₁ := congrArg (globalScalarMap f b⁻¹ • ·) h
    rw [smul_add, smul_zero, ← mul_smul, ← mul_smul, ← map_mul, ← map_mul, inv_mul_cancel₀ hb,
      map_one, one_smul] at h₁
    rw [map_neg, neg_smul]
    exact eq_neg_of_add_eq_zero_right h₁
  constructor
  · by_contra ha
    exact key (y 1) (y 0) (fun x ↦ (hy x).symm) _
      (hsolve b a _ _ ha (by rw [add_comm]; exact hab'))
  · by_contra hb
    exact key (y 0) (y 1) hy _ (hsolve a b _ _ hb hab')

omit [IsProperCurve f] [HasConstantGlobalSections f] hd hg in
/-- Two independent sections form a basis of a two-dimensional space of sections. -/
private theorem existsUnique_of_independent (h₂ : Module.finrank k ((sectionsFunctor f).obj L) = 2)
    (y : Fin 2 → Γ(L, ⊤))
    (hy : LinearIndependent k ![toSections f (y 0), toSections f (y 1)])
    (s : Γ(L, ⊤)) :
    ∃! c : Fin 2 → k, s = ∑ i, globalScalarMap f (c i) • y i := by
  let b := basisOfLinearIndependentOfCardEqFinrank hy (by simp [h₂])
  have hb (i : Fin 2) : b i = toSections f (y i) := by
    fin_cases i <;> simp [b]
  have h₃ (c : Fin 2 → k) :
      ∑ i, c i • b i = toSections f (∑ i, globalScalarMap f (c i) • y i) := by
    simp only [hb]
    exact combination_eq f y c
  refine ⟨b.repr (toSections f s), ?_, fun c hc ↦ ?_⟩
  · exact (b.sum_repr _).symm.trans (h₃ _)
  · have h₄ : toSections f s = ∑ i, c i • b i := (congrArg (toSections f) hc).trans (h₃ c).symm
    rw [h₄]
    exact (b.repr_sum_self c).symm

/-- **A basis of sections on a fibre.** On a proper curve of genus zero over an infinite field,
whose only global functions are the constants, two sections without common zeros of a line bundle of
degree one form a basis of its space of sections. -/
private theorem existsUnique_of_generating [Infinite k] (y : Fin 2 → Γ(L, ⊤))
    (hy : ∀ x, FrameAt (y 0) x ∨ FrameAt (y 1) x) (s : Γ(L, ⊤)) :
    ∃! c : Fin 2 → k, s = ∑ i, globalScalarMap f (c i) • y i :=
  existsUnique_of_independent f (finrank_sections f hL hd hg y fun x ↦
    (hy x).elim (fun h ↦ ⟨0, h⟩) fun h ↦ ⟨1, h⟩) y (linearIndependent_sections f hL hd y hy) s

/-- Among finitely many sections without common zeros of a line bundle of degree one on a proper
curve of genus zero over an infinite field, whose only global functions are the constants, two
already have no common zeros. -/
private theorem exists_generating_pair [Infinite k] {ι : Type} [Finite ι] (ξ : ι → Γ(L, ⊤))
    (hξ : ∀ x, ∃ i, FrameAt (ξ i) x) :
    ∃ i j, ∀ x, FrameAt (ξ i) x ∨ FrameAt (ξ j) x := by
  have h₂ := finrank_sections f hL hd hg ξ hξ
  obtain ⟨x₀, -⟩ := exists_not_frameAt f hL hd 0
  obtain ⟨i, hi⟩ := hξ x₀
  have hi₀ : ξ i ≠ 0 := by
    intro h
    rw [h] at hi
    exact not_frameAt_zero hL x₀ hi
  have hj : ∃ j, ∀ a : k, globalScalarMap f a • ξ i ≠ ξ j := by
    by_contra! h
    obtain ⟨x, hx⟩ := exists_not_frameAt f hL hd (ξ i)
    obtain ⟨j, hj⟩ := hξ x
    obtain ⟨a, ha⟩ := h j
    rw [← ha] at hj
    exact hx (frameAt_of_smul hL hj)
  obtain ⟨j, hj⟩ := hj
  have hind : LinearIndependent k
      ![toSections f (![ξ i, ξ j] 0), toSections f (![ξ i, ξ j] 1)] := by
    have hi₁ : toSections f (ξ i) ≠ 0 := hi₀
    exact (LinearIndependent.pair_iff' hi₁).mpr hj
  refine ⟨i, j, fun x ↦ ?_⟩
  obtain ⟨l, hl⟩ := hξ x
  obtain ⟨c, hc, -⟩ := existsUnique_of_independent f h₂ _ hind (ξ l)
  rw [hc, Fin.sum_univ_two] at hl
  exact (frameAt_of_add hL hl).imp (frameAt_of_smul hL) (frameAt_of_smul hL)

end

/-! ### Morphisms that are isomorphisms locally -/

section

variable {T T' : Scheme.{0}}

/-- A morphism that is bijective on the affine opens of an open restricts to an isomorphism. -/
private theorem isIso_pullback_ι {G H : T.Modules} (φ : G ⟶ H) (V : T.Opens)
    (h : ∀ W ≤ V, IsAffineOpen W → Bijective (φ.app W)) :
    IsIso ((Scheme.Modules.pullback V.ι).map φ) := by
  have h₁ : IsIso ((restrictFunctor V.ι).map φ) := by
    refine isIso_of_small _ fun x O hx ↦ ?_
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWO⟩ :=
      V.toScheme.isBasis_affineOpens.exists_subset_of_mem_open hx O.isOpen
    refine ⟨W, hWO, hxW, ?_⟩
    change Bijective (φ.app (V.ι ''ᵁ W))
    exact h _ (V.ι_image_le W) (hW.image_of_isOpenImmersion V.ι)
  exact (NatIso.isIso_map_iff (restrictFunctorIsoPullback V.ι) φ).mp h₁

/-- An isomorphism over an open pulls back to an isomorphism over every open above it. -/
private theorem isIso_pullback_pullback (h : T' ⟶ T) {G H : T.Modules} (φ : G ⟶ H) (V : T.Opens)
    (V' : T'.Opens) (hV : V' ≤ h ⁻¹ᵁ V) (hφ : IsIso ((Scheme.Modules.pullback V.ι).map φ)) :
    IsIso ((Scheme.Modules.pullback V'.ι).map ((Scheme.Modules.pullback h).map φ)) := by
  have w : V'.ι ≫ h = h.resLE V V' hV ≫ V.ι := (h.resLE_comp_ι hV).symm
  have h₁ : IsIso ((Scheme.Modules.pullback (h.resLE V V' hV)).map
      ((Scheme.Modules.pullback V.ι).map φ)) := inferInstance
  have h₂ := (NatIso.isIso_map_iff (pullbackComp (h.resLE V V' hV) V.ι) φ).mp h₁
  have h₃ := (NatIso.isIso_map_iff (pullbackCongr w) φ).mpr h₂
  exact (NatIso.isIso_map_iff (pullbackComp V'.ι h) φ).mpr h₃

/-- A morphism that is an isomorphism over a neighbourhood of every point is an isomorphism. -/
private theorem isIso_of_pullback_ι {G H : T.Modules} (φ : G ⟶ H)
    (h : ∀ t : T, ∃ V : T.Opens, t ∈ V ∧ IsIso ((Scheme.Modules.pullback V.ι).map φ)) :
    IsIso φ := by
  refine isIso_of_small _ fun t O ht ↦ ?_
  obtain ⟨V, htV, hV⟩ := h t
  have h₁ : IsIso ((restrictFunctor V.ι).map φ) :=
    (NatIso.isIso_map_iff (restrictFunctorIsoPullback V.ι) φ).mpr hV
  have h₂ : IsIso (((restrictFunctor V.ι).map φ).app (V.ι ⁻¹ᵁ O)) := inferInstance
  refine ⟨V.ι ''ᵁ (V.ι ⁻¹ᵁ O), ?_, ?_, (ConcreteCategory.isIso_iff_bijective _).mp h₂⟩
  · rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_le_right
  · rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact ⟨htV, ht⟩

/-- The morphism from the free module on two generators given by two global sections. -/
private noncomputable def pairMap (G : T.Modules) (s : Fin 2 → Γ(G, ⊤)) :
    structureModule T ⊞ structureModule T ⟶ G :=
  biprod.desc (topSectionHom T G (s 0)) (topSectionHom T G (s 1))

/-- If every section over `W` is a unique combination of `s 0` and `s 1`, then `pairMap G s` is
bijective over `W`. -/
private theorem bijective_pairMap (G : T.Modules) (s : Fin 2 → Γ(G, ⊤)) (W : T.Opens)
    (h : ∀ m : Γ(G, W), ∃! c : Fin 2 → Γ(T, W), m = ∑ i, c i • res G le_top (s i)) :
    Bijective ((pairMap G s).app W) := by
  let E := structureModule T ⊞ structureModule T
  let a : Γ(E, W) → Γ(T, W) := fun z ↦ (biprod.fst : E ⟶ _).app W z
  let b : Γ(E, W) → Γ(T, W) := fun z ↦ (biprod.snd : E ⟶ _).app W z
  let mk : Γ(T, W) → Γ(T, W) → Γ(E, W) := fun u v ↦
    (biprod.inl : _ ⟶ E).app W u + (biprod.inr : _ ⟶ E).app W v
  have total (z : Γ(E, W)) : mk (a z) (b z) = z :=
    ConcreteCategory.congr_hom (congrArg (fun φ ↦ Hom.app φ W)
      (biprod.total (X := structureModule T) (Y := structureModule T))) z
  have hinl (u : Γ(T, W)) : (pairMap G s).app W ((biprod.inl : _ ⟶ E).app W u) =
      u • res G le_top (s 0) :=
    (ConcreteCategory.congr_hom (congrArg (fun φ ↦ Hom.app φ W)
      (biprod.inl_desc (topSectionHom T G (s 0)) (topSectionHom T G (s 1)))) u).trans
        (topSectionHom_app G (s 0) W u)
  have hinr (u : Γ(T, W)) : (pairMap G s).app W ((biprod.inr : _ ⟶ E).app W u) =
      u • res G le_top (s 1) :=
    (ConcreteCategory.congr_hom (congrArg (fun φ ↦ Hom.app φ W)
      (biprod.inr_desc (topSectionHom T G (s 0)) (topSectionHom T G (s 1)))) u).trans
        (topSectionHom_app G (s 1) W u)
  have happ (u v : Γ(T, W)) : (pairMap G s).app W (mk u v) =
      ∑ i, (![u, v] : Fin 2 → Γ(T, W)) i • res G le_top (s i) := by
    rw [Fin.sum_univ_two]
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) (hinl u) (hinr v))
  constructor
  · intro z z' hz
    rw [← total z, ← total z', happ, happ] at hz
    have h₁ := (h _).unique (y₁ := ![a z, b z]) (y₂ := ![a z', b z']) rfl hz
    rw [← total z, ← total z']
    exact congrArg₂ mk (congrFun h₁ 0) (congrFun h₁ 1)
  · intro m
    obtain ⟨c, hc, -⟩ := h m
    refine ⟨mk (c 0) (c 1), (happ _ _).trans (hc.trans ?_).symm⟩
    simp [Fin.sum_univ_two]

/-- A morphism from a pullback that sends the pullbacks of a local basis to a local basis is an
isomorphism locally. -/
private theorem isIso_of_pair (h : T' ⟶ T) (G : T.Modules) (G' : T'.Modules)
    (β : (Scheme.Modules.pullback h).obj G ⟶ G') (s : Fin 2 → Γ(G, ⊤)) (s' : Fin 2 → Γ(G', ⊤))
    (hβ : ∀ i, β.app ⊤ (pullTop h G (s i)) = s' i) (V : T.Opens) (V' : T'.Opens)
    (hV : V' ≤ h ⁻¹ᵁ V)
    (hs : ∀ W ≤ V, IsAffineOpen W → ∀ m : Γ(G, W),
      ∃! c : Fin 2 → Γ(T, W), m = ∑ i, c i • res G le_top (s i))
    (hs' : ∀ W ≤ V', IsAffineOpen W → ∀ m : Γ(G', W),
      ∃! c : Fin 2 → Γ(T', W), m = ∑ i, c i • res G' le_top (s' i)) :
    IsIso ((Scheme.Modules.pullback V'.ι).map β) := by
  let u : structureModule T' ≅ (Scheme.Modules.pullback h).obj (structureModule T) :=
    letI : (SheafOfModules.pushforward h.toRingCatSheafHom).IsRightAdjoint :=
      inferInstanceAs (Scheme.Modules.pushforward h).IsRightAdjoint
    (asIso (SheafOfModules.pullbackObjUnitToUnit h.toRingCatSheafHom)).symm
  have hu {M : T.Modules} (a : structureModule T ⟶ M) :
      u.hom ≫ (Scheme.Modules.pullback h).map a =
        MathlibExt.AlgebraicGeometry.LineBundleTaskContracts.pullbackSection h a := rfl
  have comp (i : Fin 2) : u.hom ≫ (Scheme.Modules.pullback h).map (topSectionHom T G (s i)) ≫ β =
      topSectionHom T' G' (s' i) := by
    rw [← Category.assoc, hu]
    refine hom_ext_one ?_
    have h₁ := pull_section h (topSectionHom T G (s i)) ⊤ ⊤ (le_preimage_top h ⊤)
    have h₂ (M : T.Modules) (s : Γ(M, ⊤)) :
        (topSectionHom T M s).app ⊤ (1 : Γ(T, ⊤)) = s := by
      rw [topSectionHom_app, one_smul]
      exact res_self M _ s
    have h₃ : (topSectionHom T' G' (s' i)).app ⊤ (1 : Γ(T', ⊤)) = s' i := by
      rw [topSectionHom_app, one_smul]
      exact res_self G' _ _
    rw [h₂] at h₁
    exact (congrArg (β.app ⊤) h₁.symm).trans ((hβ i).trans h₃.symm)
  let F := Scheme.Modules.pullback h
  let γ : structureModule T' ⊞ structureModule T' ≅
      F.obj (structureModule T ⊞ structureModule T) :=
    { hom := biprod.desc (u.hom ≫ F.map biprod.inl) (u.hom ≫ F.map biprod.inr)
      inv := biprod.lift (F.map biprod.fst ≫ u.inv) (F.map biprod.snd ≫ u.inv)
      hom_inv_id := by
        refine biprod.hom_ext' _ _ (biprod.hom_ext _ _ ?_ ?_) (biprod.hom_ext _ _ ?_ ?_) <;>
          simp [← Functor.map_comp_assoc]
      inv_hom_id := by
        rw [biprod.lift_desc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
          Iso.inv_hom_id_assoc, ← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id] }
  have fac : γ.hom ≫ F.map (pairMap G s) ≫ β = pairMap G' s' := by
    refine biprod.hom_ext' _ _ ?_ ?_
    · rw [pairMap, pairMap, biprod.inl_desc, ← comp 0, biprod.inl_desc_assoc, Category.assoc,
        ← F.map_comp_assoc, biprod.inl_desc]
    · rw [pairMap, pairMap, biprod.inr_desc, ← comp 1, biprod.inr_desc_assoc, Category.assoc,
        ← F.map_comp_assoc, biprod.inr_desc]
  have h₁ := isIso_pullback_pullback h (pairMap G s) V V' hV
    (isIso_pullback_ι _ V fun W hW hWa ↦ bijective_pairMap G s W (hs W hW hWa))
  have h₂ := isIso_pullback_ι (pairMap G' s') V' fun W hW hWa ↦
    bijective_pairMap G' s' W (hs' W hW hWa)
  rw [← fac, Functor.map_comp, Functor.map_comp] at h₂
  have hγ : IsIso γ.hom := γ.isIso_hom
  have hγ' : IsIso ((Scheme.Modules.pullback V'.ι).map γ.hom) := Functor.map_isIso _ _
  have h₃ := IsIso.of_isIso_comp_left ((Scheme.Modules.pullback V'.ι).map γ.hom)
    ((Scheme.Modules.pullback V'.ι).map ((Scheme.Modules.pullback h).map (pairMap G s)) ≫
      (Scheme.Modules.pullback V'.ι).map β)
  exact IsIso.of_isIso_comp_left
    ((Scheme.Modules.pullback V'.ι).map ((Scheme.Modules.pullback h).map (pairMap G s))) _

end

/-! ### Pullbacks of sections and the homogeneous coordinates -/

section

section Mates

variable {C T C' T' : Scheme.{0}}

private theorem pullTop_eq (f : C ⟶ T) (M : T.Modules) (s : Γ(M, ⊤)) :
    pullTop f M s = ((pullbackPushforwardAdjunction f).unit.app M).app ⊤ s :=
  res_self _ _ _

private theorem pullbackComp_inv_pullTop (g : C' ⟶ C) (f : C ⟶ T) (M : T.Modules) (s : Γ(M, ⊤)) :
    ((pullbackComp g f).inv.app M).app ⊤ (pullTop (g ≫ f) M s) = pullTop g _ (pullTop f M s) :=
  pull_comp f g M (le_preimage_top f ⊤) (le_preimage_top g ⊤) s

private theorem pullbackComp_hom_pullTop (g : C' ⟶ C) (f : C ⟶ T) (M : T.Modules) (s : Γ(M, ⊤)) :
    ((pullbackComp g f).hom.app M).app ⊤ (pullTop g _ (pullTop f M s)) = pullTop (g ≫ f) M s := by
  rw [← pullbackComp_inv_pullTop]
  exact ConcreteCategory.congr_hom (congrArg (fun φ ↦ Hom.app φ ⊤)
    ((pullbackComp g f).inv_hom_id_app M)) _

private theorem pullbackCongr_hom_pullTop {f g : C ⟶ T} (h : f = g) (M : T.Modules) (s : Γ(M, ⊤)) :
    ((pullbackCongr h).hom.app M).app ⊤ (pullTop f M s) = pullTop g M s := by
  subst h
  have : (pullbackCongr (rfl : f = f)).hom.app M = 𝟙 _ := by
    simp [pullbackCongr]
  rw [this]
  rfl

private theorem pullback_map_pullTop (f : C ⟶ T) {M N : T.Modules} (φ : M ⟶ N) (s : Γ(M, ⊤)) :
    ((Scheme.Modules.pullback f).map φ).app ⊤ (pullTop f M s) = pullTop f N (φ.app ⊤ s) := by
  rw [pullTop_eq, pullTop_eq]
  exact (ConcreteCategory.congr_hom (congrArg (fun ψ ↦ Hom.app ψ ⊤)
    ((pullbackPushforwardAdjunction f).unit.naturality φ)) s).symm

private theorem counit_pullTop (π : C ⟶ T) (L : C.Modules) (s : Γ((pushforward π).obj L, ⊤)) :
    ((pullbackPushforwardAdjunction π).counit.app L).app ⊤ (pullTop π _ s) = s := by
  rw [pullTop_eq]
  exact ConcreteCategory.congr_hom (congrArg (fun ψ ↦ Hom.app ψ ⊤)
    ((pullbackPushforwardAdjunction π).right_triangle_components L)) s

private theorem homEquiv_pullTop (π : C ⟶ T) {M : T.Modules} {L : C.Modules}
    (φ : (Scheme.Modules.pullback π).obj M ⟶ L) (s : Γ(M, ⊤)) :
    ((pullbackPushforwardAdjunction π).homEquiv M L φ).app ⊤ s = φ.app ⊤ (pullTop π M s) := by
  rw [Adjunction.homEquiv_unit, pullTop_eq]
  rfl

end Mates

variable {r : ℕ} {X : ProjectiveBundle Point 0 r (targetGenerators r)}

/-- The coordinate sections of the tautological quotient. -/
private noncomputable def coordinate (X : ProjectiveBundle Point 0 r (targetGenerators r))
    (i : Fin (r + 1)) : Γ(X.tautological, ⊤) :=
  (targetCoordinate (r := r) (X := X) i).app ⊤ (1 : Γ(X.total.left, ⊤))

/-- A morphism from the pullback of a free module that vanishes on the generators is zero. -/
private theorem eq_zero_of_pullback_free {P S : Scheme.{0}} (p : P ⟶ S) {I : Type} {N : P.Modules}
    (w : (Scheme.Modules.pullback p).obj (SheafOfModules.free (R := S.ringCatSheaf) I) ⟶ N)
    (h : ∀ i, (Scheme.Modules.pullback p).map (SheafOfModules.ιFree i) ≫ w = 0) : w = 0 := by
  let adj := pullbackPushforwardAdjunction p
  have hzero (M : S.Modules) : adj.homEquiv M N 0 = 0 := by
    rw [Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
  apply (adj.homEquiv _ _).injective
  refine Eq.trans ?_ (hzero _).symm
  refine Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan I) _ _ fun i ↦ ?_
  refine ((adj.homEquiv_naturality_left (SheafOfModules.ιFree i) w).symm.trans
    ((congrArg (adj.homEquiv _ _) (h i)).trans (hzero _))).trans ?_
  exact comp_zero.symm

/-- The homogeneous coordinates have no common zeros on projective space. -/
private theorem exists_frameAt_coordinate (z : X.total.left) : ∃ i, FrameAt (coordinate X i) z := by
  let P := X.total.left
  let O := structureModule P
  have : HasFiniteBiproducts P.Modules := Abelian.hasFiniteBiproducts
  let Φ : (⨁ fun _ : Fin (r + 1) ↦ O) ⟶ X.tautological :=
    biproduct.desc fun i ↦ targetCoordinate (r := r) (X := X) i
  have hΦ : Epi Φ := by
    refine Preadditive.epi_of_cancel_zero _ fun {N} w hw ↦ ?_
    have h₁ (i : Fin (r + 1)) : targetCoordinate (r := r) (X := X) i ≫ w = 0 := by
      rw [← biproduct.ι_desc (fun i ↦ targetCoordinate (r := r) (X := X) i) i, Category.assoc]
      exact (congrArg (biproduct.ι (fun _ : Fin (r + 1) ↦ O) i ≫ ·) hw).trans comp_zero
    have h₂ (i : Fin (r + 1)) : (Scheme.Modules.pullback X.projection.left).map
        (SheafOfModules.ιFree i) ≫ X.quotient ≫ w = 0 := by
      have h₃ := h₁ i
      rw [targetCoordinate, Category.assoc, Category.assoc] at h₃
      exact ((Iso.inv_comp_eq _).mp h₃).trans comp_zero
    have h₃ : X.quotient ≫ w = 0 := eq_zero_of_pullback_free X.projection.left _ h₂
    exact (cancel_epi X.quotient).mp (h₃.trans comp_zero.symm)
  obtain ⟨U, hz, e, he⟩ := exists_isFrameOn X.isLine z
  obtain ⟨V, hV, hzV, l, hl⟩ := (Hom.epi_iff_locallySurjective Φ).mp hΦ U e z hz
  choose g hg using fun i ↦ (generates_of_isFrameOn he).surjective
    (res X.tautological le_top (coordinate X i))
  dsimp only at hg
  let a : Fin (r + 1) → Γ(P, V) := fun i ↦
    (biproduct.π (fun _ : Fin (r + 1) ↦ O) i).app V l
  have h₁ : Φ.app V l = ∑ i, a i • res X.tautological le_top (coordinate X i) := by
    have h₂ : Φ = ∑ i, biproduct.π (fun _ : Fin (r + 1) ↦ O) i ≫
        targetCoordinate (r := r) (X := X) i := biproduct.desc_eq
    have h₃ (t : Finset (Fin (r + 1)))
        (φ : Fin (r + 1) → ((⨁ fun _ : Fin (r + 1) ↦ O) ⟶ X.tautological)) :
        (∑ i ∈ t, φ i).app V l = ∑ i ∈ t, (φ i).app V l :=
      map_sum ({ toFun := fun φ ↦ φ.app V l, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
        ((⨁ fun _ : Fin (r + 1) ↦ O) ⟶ X.tautological) →+ Γ(X.tautological, V)) φ t
    rw [h₂, h₃]
    exact Finset.sum_congr rfl fun i _ ↦
      app_structureModule (targetCoordinate (r := r) (X := X) i) V (a i)
  have h₂ : ∑ i, a i * P.presheaf.map (homOfLE hV).op (g i) = 1 := by
    apply (he.bijective hV hV).injective
    dsimp only
    rw [one_smul, Finset.sum_smul]
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (h₁.symm.trans hl)
    rw [mul_smul, ← res_smul, hg, res_res]
  -- one of the coordinates is a unit at the point
  have h₃ : IsUnit (∑ i, P.presheaf.germ V z hzV (a i * P.presheaf.map (homOfLE hV).op (g i))) := by
    rw [← map_sum, h₂, map_one]
    exact isUnit_one
  obtain ⟨i, hi⟩ : ∃ i, IsUnit (P.presheaf.germ V z hzV
      (a i * P.presheaf.map (homOfLE hV).op (g i))) := by
    by_contra! h
    exact (IsLocalRing.mem_maximalIdeal _).mp (Ideal.sum_mem _ fun i _ ↦
      (IsLocalRing.mem_maximalIdeal _).mpr (h i)) h₃
  refine ⟨i, (frameAt_smul_iff he (hg i) hz).mpr ?_⟩
  rw [map_mul, TopCat.Presheaf.germ_res_apply] at hi
  exact (P.mem_basicOpen (g i) z hz).mpr (isUnit_of_mul_isUnit_right hi)

end

/-! ### Coordinate sections of a family -/

section

variable {r : ℕ} {X : ProjectiveBundle Point 0 r (targetGenerators r)}

/-- The coordinate sections of the pullback of the tautological quotient along `F.map`. -/
private noncomputable def familySection {T : ComplexScheme} (F : StableLineFamily r X T)
    (i : Fin (r + 1)) : Γ(curveLine F, ⊤) := pullTop F.map X.tautological (coordinate X i)

variable {T : ComplexScheme} (F : StableLineFamily r X T)

private theorem frameAt_familySection_iff (i : Fin (r + 1)) (c : F.curve.X) :
    FrameAt (familySection F i) c ↔ FrameAt (coordinate X i) (F.map c) :=
  frameAt_pull_iff F.map X.isLine _ c

/-- The coordinates `i` and `j` have no common zeros over an open of the base. -/
private def GeneratingOver (i j : Fin (r + 1)) (V : T.left.Opens) : Prop :=
  ∀ c : F.curve.X, F.curve.π c ∈ V →
    FrameAt (coordinate X i) (F.map c) ∨ FrameAt (coordinate X j) (F.map c)

section Fibre

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] (p : Spec (.of Ω) ⟶ T.left)

/-- The coordinate sections on a geometric fibre. -/
private noncomputable def fibreSection (i : Fin (r + 1)) :
    Γ((Scheme.Modules.pullback (pullback.fst F.curve.π p ≫ F.map)).obj X.tautological, ⊤) :=
  pullTop _ X.tautological (coordinate X i)

omit [IsAlgClosed Ω] in
private theorem frameAt_fibreSection_iff (i : Fin (r + 1)) (x : ↥(pullback F.curve.π p)) :
    FrameAt (fibreSection F p i) x ↔
      FrameAt (coordinate X i) (F.map (pullback.fst F.curve.π p x)) := by
  rw [fibreSection, frameAt_pull_iff _ X.isLine, Scheme.Hom.comp_apply]

private theorem fibre_genus : ∃ (_ : IsProperCurve (pullback.snd F.curve.π p))
    (_ : HasConstantGlobalSections (pullback.snd F.curve.π p)),
      genus (pullback.snd F.curve.π p) = 0 := (F.curve.fibers Ω p).2.2

private theorem fibre_degree : ∃ (_ : IsProperCurve (pullback.snd F.curve.π p))
    (hL : IsLineBundle ((Scheme.Modules.pullback
      (pullback.fst F.curve.π p ≫ F.map)).obj X.tautological)),
      degree (pullback.snd F.curve.π p) _ hL = 1 := F.degree Ω p

/-- Two coordinates without common zeros over a point form a basis of sections on the fibre. -/
private theorem fibreBasis_of_generating {i j : Fin (r + 1)} {V : T.left.Opens}
    (h : GeneratingOver F i j V) (hp : ∀ x, p x ∈ V) :
    FibreBasis F.curve.π (curveLine F) ![familySection F i, familySection F j] p := by
  obtain ⟨_, _, hg⟩ := fibre_genus F p
  obtain ⟨_, hL, hd⟩ := fibre_degree F p
  let g := pullback.fst F.curve.π p
  let q := pullback.snd F.curve.π p
  have hgen (x : ↥(pullback F.curve.π p)) :
      FrameAt (![fibreSection F p i, fibreSection F p j] 0) x ∨
        FrameAt (![fibreSection F p i, fibreSection F p j] 1) x := by
    have hx : F.curve.π (g x) ∈ V := by
      rw [← Scheme.Hom.comp_apply, pullback.condition]
      exact hp _
    exact (h _ hx).imp (frameAt_fibreSection_iff F p i x).mpr (frameAt_fibreSection_iff F p j x).mpr
  have key := existsUnique_of_generating q hL hd hg _ hgen
  -- compare the pullback along the composite with the iterated pullback
  let c := (pullbackComp g F.map).app X.tautological
  have hc (l : Fin 2) : c.hom.app ⊤ (pullTop g (curveLine F)
      (![familySection F i, familySection F j] l)) =
        ![fibreSection F p i, fibreSection F p j] l := by
    fin_cases l
    · exact pullbackComp_hom_pullTop g F.map X.tautological (coordinate X i)
    · exact pullbackComp_hom_pullTop g F.map X.tautological (coordinate X j)
  have hinj : Injective (c.hom.app ⊤) :=
    (ConcreteCategory.bijective_of_isIso (c.hom.app ⊤)).injective
  have hlin (a : Fin 2 → Ω) : c.hom.app ⊤ (∑ l, globalScalarMap q (a l) •
      pullTop g (curveLine F) (![familySection F i, familySection F j] l)) =
        ∑ l, globalScalarMap q (a l) • ![fibreSection F p i, fibreSection F p j] l := by
    refine (map_sum (c.hom.app ⊤).hom _ _).trans (Finset.sum_congr rfl fun l _ ↦ ?_)
    exact (Hom.app_smul c.hom _ _).trans (congrArg _ (hc l))
  intro s
  obtain ⟨a, ha, hu⟩ := key (c.hom.app ⊤ s)
  refine ⟨a, hinj (ha.trans (hlin a).symm), fun a' ha' ↦ hu a' ?_⟩
  dsimp only
  rw [← hlin a']
  exact congrArg _ ha'

end Fibre

/-- Around every point of the base some two coordinates have no common zeros. -/
private theorem exists_generatingOver (t : T.left) :
    ∃ (i j : Fin (r + 1)) (V : T.left.Opens), t ∈ V ∧ GeneratingOver F i j V := by
  let Ω := AlgebraicClosure (T.left.residueField t)
  let p : Spec (.of Ω) ⟶ T.left :=
    Spec.map (CommRingCat.ofHom (algebraMap (T.left.residueField t) Ω)) ≫
      T.left.fromSpecResidueField t
  have hp (x) : p x = t := by
    rw [Scheme.Hom.comp_apply]
    exact T.left.fromSpecResidueField_apply t _
  obtain ⟨_, _, hg⟩ := fibre_genus F p
  obtain ⟨_, hL, hd⟩ := fibre_degree F p
  obtain ⟨i, j, hij⟩ := exists_generating_pair (pullback.snd F.curve.π p) hL hd hg
    (fibreSection F p) fun x ↦ by
      obtain ⟨i, hi⟩ := exists_frameAt_coordinate (F.map (pullback.fst F.curve.π p x))
      exact ⟨i, (frameAt_fibreSection_iff F p i x).mpr hi⟩
  let N : Set F.curve.X := {c | FrameAt (familySection F i) c} ∪ {c | FrameAt (familySection F j) c}
  have hN : IsOpen N := (isOpen_frameAt _).union (isOpen_frameAt _)
  have := F.curve.proper
  have hZ : IsClosed (F.curve.π '' Nᶜ) := F.curve.π.isClosedMap _ hN.isClosed_compl
  refine ⟨i, j, ⟨(F.curve.π '' Nᶜ)ᶜ, hZ.isOpen_compl⟩, ?_, fun c hc ↦ ?_⟩
  · rintro ⟨c, hcN, hc⟩
    let x₀ : Spec (.of Ω) := IsLocalRing.closedPoint Ω
    obtain ⟨x, hx, -⟩ := Scheme.Pullback.exists_preimage_pullback c x₀ (hc.trans (hp x₀).symm)
    refine hcN ((hij x).imp (fun h ↦ ?_) fun h ↦ ?_)
    · change FrameAt (familySection F i) c
      rw [frameAt_familySection_iff, ← hx]
      exact (frameAt_fibreSection_iff F p i x).mp h
    · change FrameAt (familySection F j) c
      rw [frameAt_familySection_iff, ← hx]
      exact (frameAt_fibreSection_iff F p j x).mp h
  · have h₁ : c ∈ N := by
      by_contra h
      exact hc ⟨c, h, rfl⟩
    exact h₁.imp (frameAt_familySection_iff F i c).mp (frameAt_familySection_iff F j c).mp

/-- The coordinate sections of the direct image. -/
private noncomputable def directSection (i : Fin (r + 1))
    : Γ(quotientModule F, ⊤) := familySection F i

/-- Two coordinates without common zeros over an open form a local basis of the direct image. -/
private theorem existsUnique_of_generatingOver [IsLocallyNoetherian T.left] {i j : Fin (r + 1)}
    {V : T.left.Opens} (h : GeneratingOver F i j V) {W : T.left.Opens} (hW : W ≤ V)
    (hWa : IsAffineOpen W) (m : Γ(quotientModule F, W)) :
    ∃! c : Fin 2 → Γ(T.left, W), m = ∑ l, c l • res (quotientModule F) le_top
      (![directSection F i, directSection F j] l) := by
  have := F.curve.proper
  have := F.curve.flat
  exact existsUnique_combination F.curve.π (X.isLine.pullback F.map)
    ![familySection F i, familySection F j] hWa
    (fun Ω _ _ p hp ↦ fibreBasis_of_generating F p h fun x ↦ hW (hp x)) m

/-- The base-change map sends the coordinate sections to the coordinate sections. -/
private theorem quotientBaseChange_directSection {T' : ComplexScheme} {h : T' ⟶ T}
    {F' : StableLineFamily r X T'} (b : FamilyBaseChange F h F') (i : Fin (r + 1)) :
    (quotientBaseChange F b).app ⊤ (pullTop h.left (quotientModule F) (directSection F i)) =
      directSection F' i := by
  rw [quotientBaseChange, homEquiv_pullTop]
  simp only [Hom.comp_app, ConcreteCategory.comp_apply]
  rw [pullbackComp_hom_pullTop, pullbackCongr_hom_pullTop, pullbackComp_inv_pullTop,
    pullback_map_pullTop, counit_pullTop]
  exact (congrArg _ (pullbackComp_hom_pullTop b.curveMap F.map X.tautological
    (coordinate X i))).trans (pullbackCongr_hom_pullTop b.map X.tautological (coordinate X i))

end

end

@[expose] public noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.AlgebraicBundleGeometry
open MathlibExt.AlgebraicGeometry.StableLineMaps

variable (r : ℕ)
    (X : ProjectiveBundle Point 0 r (targetGenerators r))
    (T : ComplexScheme)

/-- Base change for the degree-one direct image: for $r > 0$, the projective space
$\mathbb{P}^r_{\mathbb{C}}$ given as the projective bundle `X` of the free module of rank $r + 1$
over a point, a family $(\pi : C \to T, f)$ of one-pointed genus-zero stable maps of degree one to
$\mathbb{P}^r$ over a Noetherian complex scheme $T$, a morphism $h : T' \to T$ from a Noetherian
complex scheme and a family $(\pi', f')$ over $T'$ identified with the pullback of the first
(`FamilyBaseChange`), the canonical base-change map
$h^* \pi_* f^* \mathcal{O}(1) \to \pi'_* f'^* \mathcal{O}(1)$ (adjoint to the pulled-back counit) is
an isomorphism. -/
public theorem quotient_base_change (_positive : 0 < r) [IsNoetherian T.left]
    (F : StableLineFamily r X T)
    (T' : ComplexScheme) [IsNoetherian T'.left] (h : T' ⟶ T)
    (F' : StableLineFamily r X T') (b : FamilyBaseChange F h F') :
    IsIso (quotientBaseChange F b) := by
  refine isIso_of_pullback_ι _ fun t' ↦ ?_
  obtain ⟨i, j, V, ht, hV⟩ := exists_generatingOver F (h.left t')
  have hV' : GeneratingOver F' i j (h.left ⁻¹ᵁ V) := by
    intro c hc
    have h₁ : F.curve.π (b.curveMap c) ∈ V := by
      rw [← Scheme.Hom.comp_apply, b.square.w]
      exact hc
    have h₂ := hV _ h₁
    rwa [← Scheme.Hom.comp_apply, b.map] at h₂
  refine ⟨h.left ⁻¹ᵁ V, ht, isIso_of_pair h.left (quotientModule F) (quotientModule F') _
    ![directSection F i, directSection F j] ![directSection F' i, directSection F' j]
    (fun l ↦ ?_) V _ le_rfl (fun W hW hWa ↦ existsUnique_of_generatingOver F hV hW hWa)
    fun W hW hWa ↦ existsUnique_of_generatingOver F' hV' hW hWa⟩
  fin_cases l
  · exact quotientBaseChange_directSection F b i
  · exact quotientBaseChange_directSection F b j

end

end WantedExt.AlgebraicGeometry.StableLineMapComparisonWanted
