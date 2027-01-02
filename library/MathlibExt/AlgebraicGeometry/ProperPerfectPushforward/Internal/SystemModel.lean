/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.RingTheory.FinitePresentation
public import MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.BoundedFamily
public import MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.ProductCriterion
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Flat.Stability
import MathlibExt.RingTheory.Flat.FGSubalgebraTensorProduct

/-!
# Models of systems of complexes

Under finiteness conditions, a diagram of perfect complexes has a model by bounded complexes of
finite projective modules.

## Main declarations

* `SubringLattice.exists_lattice_projective`: lattices in finite projective modules over flat
  algebras of finite presentation.
* `SystemModel.exists_model`: if only finitely many arrows end at each object, a complex of systems
  that is perfect at every object, with one bound for the degrees, has a model by finite projective
  modules.
-/

@[expose] public section

/-! ## Lattices in modules over flat algebras of finite presentation

Let `C` be a flat algebra of finite presentation over a commutative ring `A`. Then `C`, and every
finite projective `C`-module, has a lattice over `A` whose bounded families are the families that
lie in the span of finitely many elements over a finitely generated subring of `C`. -/

open scoped TensorProduct

namespace MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.SubringLattice

open BoundedFamily

universe v w

variable {A : Type v} [CommRing A]

/- The image of a flat module under a map that is a base change to `A` is a form. -/
private theorem isForm_of_isBaseChange {s : Subring A} {X L₀ : Type*} [AddCommGroup X] [Module A X]
    [AddCommGroup L₀] [Module s L₀] [Module.Flat s L₀] (g : L₀ →ₗ[s] X) (hg : IsBaseChange A g)
    (L : Submodule s X) (hL : ∀ x, x ∈ L ↔ ∃ z, g z = x) : IsForm s L := by
  have hinj : Function.Injective g := by
    let j : s →ₗ[s] A := { toFun := Subtype.val, map_add' := fun _ _ => rfl,
                            map_smul' := fun _ _ => rfl }
    have hj : Function.Injective (j.rTensor L₀) :=
      Module.Flat.rTensor_preserves_injective_linearMap j Subtype.val_injective
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    have h1 : j.rTensor L₀ ((1 : s) ⊗ₜ[s] x) = 0 := hg.equiv.injective (by
      rw [LinearMap.rTensor_tmul, IsBaseChange.equiv_tmul, hx, smul_zero, map_zero])
    have h2 : (1 : s) ⊗ₜ[s] x = 0 := hj (h1.trans (map_zero _).symm)
    simpa using congrArg (TensorProduct.lid s L₀) h2
  let e : L₀ ≃ₗ[s] L := LinearEquiv.ofBijective (g.codRestrict L fun x => (hL _).mpr ⟨x, rfl⟩)
    ⟨fun x y h => hinj (congrArg Subtype.val h), fun x => by
      obtain ⟨z, hz⟩ := (hL _).mp x.2
      exact ⟨z, Subtype.ext hz⟩⟩
  have h : (L.subtype : L →ₗ[s] X) = g ∘ₗ e.symm.toLinearMap := LinearMap.ext fun x => by
    obtain ⟨z, rfl⟩ := e.surjective x
    change ((e z : L) : X) = g (e.symm (e z))
    rw [LinearEquiv.symm_apply_apply]; rfl
  exact ⟨Module.Flat.of_linearEquiv e.symm, h ▸ IsBaseChange.comp_equiv e.symm g hg⟩

attribute [-instance] Subalgebra.moduleLeft in
/- A flat module over a subalgebra with a map that is a base change to `A` gives a form. -/
private theorem isForm_of_subalgebra {s₁ : Subring A} (R₁ : Subalgebra s₁ A) {X L₀ : Type*}
    [AddCommGroup X] [Module A X] [AddCommGroup L₀] [Module R₁ L₀] [Module.Flat R₁ L₀]
    (ε : A ⊗[R₁] L₀ ≃ₗ[A] X) (L : Submodule R₁.toSubring X)
    (hL : ∀ x, x ∈ L ↔ ∃ z : L₀, ε (1 ⊗ₜ z) = x) : IsForm R₁.toSubring L := by
  let ρ : R₁.toSubring →+* R₁ :=
    { toFun := fun x => ⟨x.1, x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let _ : Module R₁.toSubring L₀ := Module.compHom L₀ ρ
  let _ : Algebra R₁.toSubring R₁ := ρ.toAlgebra
  have : IsScalarTower R₁.toSubring R₁ L₀ := ⟨fun a b x => mul_smul (ρ a) b x⟩
  have : IsScalarTower R₁.toSubring R₁ A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e : R₁ ≃ₗ[R₁.toSubring] R₁.toSubring :=
    { toFun := fun x : R₁ => (⟨x.1, x.2⟩ : R₁.toSubring)
      invFun := fun x : R₁.toSubring => (⟨x.1, x.2⟩ : R₁)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : Module.Flat R₁.toSubring R₁ := Module.Flat.of_linearEquiv e
  have hflat : Module.Flat R₁.toSubring L₀ := Module.Flat.trans R₁.toSubring R₁ L₀
  have hid : IsBaseChange R₁ (LinearMap.id : L₀ →ₗ[R₁.toSubring] L₀) := by
    let l := (LinearMap.id : L₀ →ₗ[R₁.toSubring] L₀).liftBaseChange R₁
    have hl : ∀ c x, l (c ⊗ₜ[R₁.toSubring] x) = c • x := fun c x =>
      LinearMap.liftBaseChange_tmul _ _ _ _
    have hz : ∀ z, z = 1 ⊗ₜ[R₁.toSubring] l z := fun z => by
      induction z with
      | add z z' h h' => conv_lhs => rw [h, h']
                         rw [map_add, TensorProduct.tmul_add]
      | tmul c x =>
        rw [hl]
        have h1 : c ⊗ₜ[R₁.toSubring] x = ((e c) • (1 : R₁)) ⊗ₜ[R₁.toSubring] x := by
          congr 1; exact (mul_one c).symm
        rw [h1, TensorProduct.smul_tmul]; rfl
    exact IsBaseChange.of_equiv (LinearEquiv.ofBijective l ⟨fun z z' h => by
      rw [hz z, hz z', h], fun x => ⟨1 ⊗ₜ x, (hl 1 x).trans (one_smul _ _)⟩⟩)
        fun x => (hl 1 x).trans (one_smul _ _)
  have h1 := hid.comp (TensorProduct.isBaseChange R₁ L₀ A)
  let g : L₀ →ₗ[R₁.toSubring] X := (ε.toLinearMap.restrictScalars R₁.toSubring) ∘ₗ
    ((TensorProduct.mk R₁ A L₀ 1).restrictScalars R₁.toSubring)
  have hg : IsBaseChange A g := IsBaseChange.of_equiv (h1.equiv.trans ε) fun x => by
    rw [LinearEquiv.trans_apply, IsBaseChange.equiv_tmul, one_smul]; rfl
  exact isForm_of_isBaseChange g hg L hL

private theorem toSubring_adjoin (F₁ F₂ : Finset A) :
    (Algebra.adjoin (Subring.closure (F₁ : Set A)) (F₂ : Set A)).toSubring =
      Subring.closure ((F₁ : Set A) ∪ F₂) := by
  refine le_antisymm (fun x hx => ?_) (Subring.closure_le.mpr fun x hx => ?_)
  · have hx' : x ∈ Algebra.adjoin (Subring.closure (F₁ : Set A)) (F₂ : Set A) := hx
    clear hx
    induction hx' using Algebra.adjoin_induction with
    | mem x hx => exact Subring.subset_closure (Or.inr hx)
    | algebraMap r => exact Subring.closure_mono Set.subset_union_left r.2
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  · rcases hx with hx | hx
    · exact (Algebra.adjoin (Subring.closure (F₁ : Set A)) (F₂ : Set A)).algebraMap_mem
        ⟨x, Subring.subset_closure hx⟩
    · exact Algebra.subset_adjoin hx

section Model

variable {s₁ : Subring A} {C : Type w} [CommRing C] [Algebra A C] [Algebra s₁ C]
  [IsScalarTower s₁ A C] {C₁ : Type*} [CommRing C₁] [Algebra s₁ C₁] (e : A ⊗[s₁] C₁ ≃ₐ[A] C)
  (R₁ : Subalgebra s₁ A)

/- The map from a model over a subalgebra. -/
private noncomputable def modelMap : R₁ ⊗[s₁] C₁ →ₐ[R₁] C :=
  Algebra.TensorProduct.lift (Algebra.ofId R₁ C)
    ((e.restrictScalars s₁).toAlgHom.comp Algebra.TensorProduct.includeRight)
      fun _ _ => Commute.all _ _

private theorem modelMap_tmul (r : R₁) (c : C₁) :
    modelMap e R₁ (r ⊗ₜ[s₁] c) = algebraMap A C r * e (1 ⊗ₜ c) :=
  Algebra.TensorProduct.lift_tmul _ _ (fun _ _ => Commute.all _ _) _ _

private theorem isBaseChange_modelMap : IsBaseChange A (modelMap e R₁).toLinearMap := by
  let f₁ : C₁ →ₗ[s₁] C := (e.toLinearEquiv.toLinearMap.restrictScalars s₁) ∘ₗ
    TensorProduct.mk s₁ A C₁ 1
  have hf₁ : IsBaseChange A f₁ := IsBaseChange.of_equiv e.toLinearEquiv fun _ => rfl
  refine IsBaseChange.of_comp (TensorProduct.isBaseChange s₁ C₁ R₁) ?_
  have h : ((modelMap e R₁).toLinearMap.restrictScalars s₁) ∘ₗ
      TensorProduct.mk s₁ R₁ C₁ 1 = f₁ := by
    refine LinearMap.ext fun c => ?_
    change modelMap e R₁ (1 ⊗ₜ[s₁] c) = e (1 ⊗ₜ c)
    rw [modelMap_tmul]
    exact (congrArg (· * e (1 ⊗ₜ c)) (map_one (algebraMap A C))).trans (one_mul _)
  rw [h]
  exact hf₁

/- The image of the model. -/
private noncomputable def modelForm : Submodule R₁.toSubring C where
  carrier := Set.range (modelMap e R₁)
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add _ a b⟩
  zero_mem' := ⟨0, map_zero _⟩
  smul_mem' := by rintro c _ ⟨a, rfl⟩; exact ⟨(⟨c.1, c.2⟩ : R₁) • a, map_smul (modelMap e R₁) _ a⟩

private theorem isForm_modelForm [Module.Flat R₁ (R₁ ⊗[s₁] C₁)] :
    IsForm R₁.toSubring (modelForm e R₁) := by
  refine isForm_of_subalgebra (L₀ := R₁ ⊗[s₁] C₁) R₁ (isBaseChange_modelMap e R₁).equiv _
    fun x => ?_
  have h : ∀ z, (isBaseChange_modelMap e R₁).equiv (1 ⊗ₜ z) = modelMap e R₁ z := fun z =>
    (IsBaseChange.equiv_tmul _ _ _).trans (one_smul _ _)
  simp only [h]
  exact Iff.rfl

private theorem mem_of_mem_modelForm {K : Subring C} (h₁ : ∀ r ∈ R₁, algebraMap A C r ∈ K)
    (h₂ : ∀ c, e (1 ⊗ₜ c) ∈ K) {x : C} (hx : x ∈ modelForm e R₁) : x ∈ K := by
  obtain ⟨z, rfl⟩ := hx
  induction z with
  | add z z' h h' => rw [map_add]; exact add_mem h h'
  | tmul r c => rw [modelMap_tmul]; exact mul_mem (h₁ r r.2) (h₂ c)

end Model

/- Let a flat `A`-algebra `C` have a finitely presented model over a finitely generated subring of
`A`, and let the image of the model lie in a finitely generated subring of `C`. Then `C` has a form,
over a finitely generated subring of `A`, that is a subring and lies in a finitely generated
subring. -/
private theorem exists_form_of_model {C : Type w} [CommRing C] [Algebra A C] [Module.Flat A C]
    {s₁ : Subring A} (F₁ : Finset A) (hs₁ : s₁ = Subring.closure (F₁ : Set A)) [Algebra s₁ C]
    [IsScalarTower s₁ A C] {C₁ : Type*} [CommRing C₁] [Algebra s₁ C₁]
    [Algebra.FinitePresentation s₁ C₁] (e : A ⊗[s₁] C₁ ≃ₐ[A] C) (G₁ : Finset C)
    (hG₁ : ∀ c : C₁, e (1 ⊗ₜ c) ∈ Subring.closure ((algebraMap A C '' F₁) ∪ G₁)) :
    ∃ (s : Subring A) (L : Submodule s C) (G : Finset C), Fg s ∧ IsForm s L ∧ (1 : C) ∈ L ∧
      (∀ a ∈ L, ∀ b ∈ L, a * b ∈ L) ∧ ∀ a ∈ L, a ∈ Subring.closure (G : Set C) := by
  classical
  have : Module.Flat A (A ⊗[s₁] C₁) := Module.Flat.of_linearEquiv e.toLinearEquiv
  obtain ⟨R₁, ⟨F₂, hF₂⟩, -, hflat⟩ :=
    Module.Flat.exists_fg_subalgebra_flat_tensorProduct (R₀ := s₁) (R := A) (B₀ := C₁) ∅
  have hR₁ : R₁.toSubring = Subring.closure ((F₁ : Set A) ∪ F₂) := by
    subst hs₁ hF₂; exact toSubring_adjoin F₁ F₂
  let G : Finset C := (F₁ ∪ F₂).image (algebraMap A C) ∪ G₁
  have hG : (G : Set C) = algebraMap A C '' ((F₁ : Set A) ∪ F₂) ∪ G₁ := by simp [G]
  refine ⟨R₁.toSubring, modelForm e R₁, G, ⟨F₁ ∪ F₂, by rw [hR₁, Finset.coe_union]⟩,
    isForm_modelForm e R₁, ⟨1, map_one _⟩, ?_, fun x hx => ?_⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a * b, map_mul _ a b⟩
  · rw [hG]
    refine mem_of_mem_modelForm e R₁ (fun r hr => ?_) (fun c => ?_) hx
    · have h1 : Subring.closure ((F₁ : Set A) ∪ F₂) ≤ (Subring.closure
          (algebraMap A C '' ((F₁ : Set A) ∪ F₂) ∪ G₁)).comap (algebraMap A C) :=
        Subring.closure_le.mpr fun a ha => Subring.subset_closure (Or.inl ⟨a, ha, rfl⟩)
      have hr' : r ∈ R₁.toSubring := hr
      rw [hR₁] at hr'
      exact h1 hr'
    · exact Subring.closure_mono (Set.union_subset_union_left _
        (Set.image_mono Set.subset_union_left)) (hG₁ c)

/- A flat algebra of finite presentation has a form, over a finitely generated subring of `A`, that
is a subring and lies in a subring generated by finitely many elements. -/
private theorem exists_form_algebra (C : Type w) [CommRing C] [Algebra A C]
    [Algebra.FinitePresentation A C] [Module.Flat A C] :
    ∃ (s : Subring A) (L : Submodule s C) (G : Finset C), Fg s ∧ IsForm s L ∧ (1 : C) ∈ L ∧
      (∀ a ∈ L, ∀ b ∈ L, a * b ∈ L) ∧ ∀ a ∈ L, a ∈ Subring.closure (G : Set C) := by
  classical
  let P := Algebra.Presentation.ofFinitePresentation A C
  obtain ⟨F₁, hF₁⟩ : ∃ F : Finset A, (F : Set A) = P.coeffs :=
    ⟨P.finite_coeffs.toFinset, P.finite_coeffs.coe_toFinset⟩
  let _ : Algebra (Subring.closure (F₁ : Set A)) C :=
    ((algebraMap A C).comp (Subring.closure (F₁ : Set A)).subtype).toAlgebra
  have : IsScalarTower (Subring.closure (F₁ : Set A)) A C :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : P.HasCoeffs (Subring.closure (F₁ : Set A)) := ⟨by
    rw [← hF₁]
    exact fun a ha => ⟨⟨a, Subring.subset_closure ha⟩, rfl⟩⟩
  refine exists_form_of_model F₁ rfl (P.tensorModelOfHasCoeffsEquiv (Subring.closure (F₁ : Set A)))
    (Finset.univ.image P.val) fun c => ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective c
  have h1 : P.tensorModelOfHasCoeffsEquiv (Subring.closure (F₁ : Set A))
      (1 ⊗ₜ Ideal.Quotient.mk _ y) = MvPolynomial.aeval P.val y := by
    rw [Algebra.Presentation.tensorModelOfHasCoeffsEquiv_tmul, map_one, one_mul]
  rw [h1]
  clear h1
  induction y using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C]
    have h2 : Subring.closure (F₁ : Set A) ≤ (Subring.closure (algebraMap A C '' F₁ ∪
        (Finset.univ.image P.val : Finset C))).comap (algebraMap A C) :=
      Subring.closure_le.mpr fun a ha => Subring.subset_closure (Or.inl ⟨a, ha, rfl⟩)
    exact h2 a.2
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp =>
    rw [map_mul, MvPolynomial.aeval_X]
    exact mul_mem hp (Subring.subset_closure (Or.inr (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ (Finset.mem_univ j)))))

/- **Lattices in flat algebras of finite presentation.** -/
private theorem exists_lattice_algebra (C : Type w) [CommRing C] [Algebra A C]
    [Algebra.FinitePresentation A C] [Module.Flat A C] :
    ∃ Λ : Lattice A C, ∀ {I : Type*} (x : I → C), Λ.BddFam x ↔ Bdd (⊤ : Subring C) x := by
  classical
  obtain ⟨s₀, L, G₀, hfg, hform, h1L, hLmul, hLG⟩ := exists_form_algebra (A := A) C
  let Λ : Lattice A C := ⟨s₀, hfg, L, hform⟩
  refine ⟨Λ, fun {I} x => ⟨?_, ?_⟩⟩
  · rintro ⟨s', ⟨F', hF'⟩, -, hx⟩
    let G : Finset C := F'.image (algebraMap A C) ∪ G₀
    let K : Subring C := Subring.closure (G : Set C)
    have hK : ∀ r ∈ s', algebraMap A C r ∈ K := fun r hr => by
      rw [hF'] at hr
      have h1 : Subring.closure (F' : Set A) ≤ K.comap (algebraMap A C) :=
        Subring.closure_le.mpr fun a ha => Subring.subset_closure (Finset.mem_coe.mpr
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_coe.mp ha))))
      exact h1 hr
    refine ⟨G, {1}, fun _ _ => trivial, fun i => ?_⟩
    have hxK : ∀ y ∈ ext s' L, y ∈ K := fun y h1 => by
      induction h1 using Submodule.span_induction with
      | mem c hc => exact Subring.closure_mono (by simp [G]) (hLG c hc)
      | zero => exact zero_mem _
      | add a b _ _ ha hb => exact add_mem ha hb
      | smul c a _ ha =>
        rw [show c • a = algebraMap A C c * a from Algebra.smul_def (c : A) a]
        exact mul_mem (hK c c.2) ha
    have h2 := Submodule.smul_mem (Submodule.span K (({1} : Finset C) : Set C))
      (⟨x i, hxK _ (hx i)⟩ : K) (Submodule.subset_span (by simp) : (1 : C) ∈ _)
    rwa [show (⟨x i, hxK _ (hx i)⟩ : K) • (1 : C) = x i from mul_one _] at h2
  · rintro ⟨F', t, -, hx⟩
    obtain ⟨s', hs', hle, hsub⟩ := Λ.form.exists_subset_ext Λ.fg (F' ∪ t)
    have hmul : ∀ a ∈ ext s' L, ∀ b ∈ ext s' L, a * b ∈ ext s' L := by
      intro a ha b hb
      induction ha using Submodule.span_induction with
      | mem a ha =>
        induction hb using Submodule.span_induction with
        | mem b hb => exact le_ext _ (hLmul a ha b hb)
        | zero => rw [mul_zero]; exact zero_mem _
        | add b c _ _ hb hc => rw [mul_add]; exact add_mem hb hc
        | smul c b _ hb =>
          rw [show a * c • b = c • (a * b) from mul_smul_comm (c : A) a b]
          exact Submodule.smul_mem _ c hb
      | zero => rw [zero_mul]; exact zero_mem _
      | add a c _ _ ha hc => rw [add_mul]; exact add_mem ha hc
      | smul c a _ ha =>
        rw [show c • a * b = c • (a * b) from smul_mul_assoc (c : A) a b]
        exact Submodule.smul_mem _ c ha
    let K : Subring C :=
      { carrier := ext s' L
        mul_mem' := fun ha hb => hmul _ ha _ hb
        one_mem' := le_ext _ h1L
        add_mem' := fun ha hb => add_mem ha hb
        zero_mem' := zero_mem _
        neg_mem' := fun ha => neg_mem ha }
    have hF'K : Subring.closure (F' : Set C) ≤ K := Subring.closure_le.mpr fun a ha =>
      hsub (by simp only [Finset.coe_union]; exact Or.inl ha)
    have key : ∀ y ∈ Submodule.span (Subring.closure (F' : Set C)) (t : Set C), y ∈ ext s' L := by
      intro y h1
      induction h1 using Submodule.span_induction with
      | mem c hc => exact hsub (by simp only [Finset.coe_union]; exact Or.inr hc)
      | zero => exact zero_mem _
      | add a b _ _ ha hb => exact add_mem ha hb
      | smul c a _ ha => exact hmul _ (hF'K c.2) _ ha
    exact ⟨s', hs', hle, fun i => key _ (hx i)⟩

/- **Lattices in finite products.** A finite product of modules with lattices has a lattice for
which a family is bounded if and only if all its components are. -/
theorem exists_lattice_pi {ι : Type} [Finite ι] {X : ι → Type w} [∀ j, AddCommGroup (X j)]
    [∀ j, Module A (X j)] (Λ : ∀ j, Lattice A (X j)) :
    ∃ Λ' : Lattice A (∀ j, X j), ∀ {I : Type*} (x : I → ∀ j, X j),
      Λ'.BddFam x ↔ ∀ j, (Λ j).BddFam fun i => x i j := by
  classical
  have := Fintype.ofFinite ι
  -- a common subring
  have hcommon : ∀ r : ι → Subring A, (∀ j, Fg (r j)) → ∃ s, Fg s ∧ ∀ j, r j ≤ s := fun r hr => by
    choose F hF using hr
    refine ⟨Subring.closure ((Finset.univ.biUnion F : Finset A) : Set A), ⟨_, rfl⟩, fun j => ?_⟩
    rw [hF j]
    exact Subring.closure_mono (Finset.coe_subset.mpr
      (Finset.subset_biUnion_of_mem F (Finset.mem_univ j)))
  obtain ⟨s, hs, hle⟩ := hcommon (fun j => (Λ j).s) fun j => (Λ j).fg
  let L : ∀ j, Submodule s (X j) := fun j => ext s (Λ j).L
  have hL : ∀ j, IsForm s (L j) := fun j => (Λ j).form.ext (hle j)
  let L' : Submodule s (∀ j, X j) := Submodule.pi Set.univ L
  have hL' : ∀ v, v ∈ L' ↔ ∀ j, v j ∈ L j := fun v => by simp [L']
  let e : L' ≃ₗ[s] (∀ j, L j) :=
    { toFun := fun v j => ⟨v.1 j, (hL' _).mp v.2 j⟩
      invFun := fun v => ⟨fun j => v j, (hL' _).mpr fun j => (v j).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hform : IsForm s L' := by
    have := fun j => (hL j).flat
    have hflat : Module.Flat s (∀ j, L j) :=
      Module.Flat.of_linearEquiv (DirectSum.linearEquivFunOnFintype s ι fun j => L j).symm
    let f : (∀ j, L j) →ₗ[s] (∀ j, X j) := LinearMap.pi fun j => (L j).subtype ∘ₗ LinearMap.proj j
    have hf : IsBaseChange A f := IsBaseChange.pi (fun j => (L j).subtype) fun j => (hL j).base
    have h : L'.subtype = f ∘ₗ e.toLinearMap := LinearMap.ext fun v => funext fun j => rfl
    exact ⟨Module.Flat.of_linearEquiv e, h ▸ IsBaseChange.comp_equiv e f hf⟩
  refine ⟨⟨s, hs, L', hform⟩, fun {I} x => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨s', hs', h, hx⟩ j
    refine ⟨s', hs', (hle j).trans h, fun i => ?_⟩
    have key : ∀ v ∈ ext s' L', v j ∈ ext s' (Λ j).L := fun v hv => by
      induction hv using Submodule.span_induction with
      | mem v hv => exact mem_ext_of_le h ((hL' v).mp hv j)
      | zero => exact zero_mem _
      | add v w _ _ hv hw => exact add_mem hv hw
      | smul c v _ hv => exact Submodule.smul_mem _ c hv
    exact key _ (hx i)
  · choose r hr hΛr hx using h
    obtain ⟨s', hs', hrs⟩ := hcommon r hr
    refine ⟨s ⊔ s', hs.sup hs', le_sup_left, fun i => ?_⟩
    have key : ∀ j, ∀ v ∈ ext (s ⊔ s') (Λ j).L, Pi.single j v ∈ ext (s ⊔ s') L' := fun j v hv => by
      induction hv using Submodule.span_induction with
      | mem v hv =>
        refine le_ext _ ((hL' _).mpr fun l => ?_)
        rcases eq_or_ne l j with rfl | hne
        · rw [Pi.single_eq_same]; exact le_ext _ hv
        · rw [Pi.single_eq_of_ne hne]; exact zero_mem _
      | zero => rw [Pi.single_zero]; exact zero_mem _
      | add v w _ _ hv hw => rw [Pi.single_add]; exact add_mem hv hw
      | smul c v _ hv => rw [Pi.single_smul]; exact Submodule.smul_mem _ c hv
    rw [← Finset.univ_sum_single (x i)]
    exact sum_mem fun j _ => key j _ (mem_ext_of_le ((hrs j).trans le_sup_right) (hx j i))

/- **Lattices in finite projective modules.** Let `C` be a flat algebra of finite presentation over
`A`. A finite projective `C`-module has a lattice over `A` for which a family is bounded if and only
if it is bounded over `C`. -/
theorem exists_lattice_projective (C : Type v) [CommRing C] [Algebra A C]
    [Algebra.FinitePresentation A C] [Module.Flat A C] (K : Type v) [AddCommGroup K] [Module C K]
    [Module A K] [IsScalarTower A C K] [Module.Finite C K] [Module.Projective C K] :
    ∃ Λ : Lattice A K, ∀ {I : Type v} (x : I → K), Λ.BddFam x ↔ Bdd (⊤ : Subring C) x := by
  obtain ⟨m, a, b, -, -, hab⟩ := Module.Finite.exists_comp_eq_id_of_projective C K
  obtain ⟨Λ₀, h₀⟩ := exists_lattice_algebra.{v, v, v} (A := A) C
  obtain ⟨Λ₁, h₁⟩ := exists_lattice_pi.{v, v, v} fun _ : Fin m => Λ₀
  have key : ∀ {I : Type v} (x : I → Fin m → C), Λ₁.BddFam x ↔ Bdd (⊤ : Subring C) x := fun x => by
    rw [h₁, bdd_pi_iff]
    exact forall_congr' fun j => h₀ _
  have hab' : ∀ n, a (b n) = n := fun n => LinearMap.congr_fun hab n
  obtain ⟨Λ, h⟩ := Λ₁.exists_retract.{v, v, v, v} (a.restrictScalars A) (b.restrictScalars A) hab'
    (by
    refine (key _).mpr (Bdd.map (φ := RingHom.id C) (fun _ h => h) (b ∘ₗ a) ((key _).mp ?_))
    exact ⟨Λ₁.s, Λ₁.fg, le_rfl, fun x => le_ext _ x.2⟩)
  refine ⟨Λ, fun {I} x => (h x).trans ((key _).trans ⟨fun hx => ?_, fun hx => ?_⟩)⟩
  · have := Bdd.map (φ := RingHom.id C) (R' := ⊤) (fun _ h => h) a hx
    convert this using 1
    exact funext fun i => (hab' (x i)).symm
  · exact Bdd.map (φ := RingHom.id C) (fun _ h => h) b hx

end MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.SubringLattice

end

@[expose] public section

/-! ## Systems of modules over a diagram of rings

Let `Φ` be a category in which only finitely many arrows end at each object, and `C` a functor from
`Φ` to commutative rings. A system of modules attaches a `C p`-module to every object `p`, with
semilinear maps. A complex of systems that is perfect at every object, with one bound for the
degrees, is quasi-isomorphic, through a zigzag of maps of complexes of systems, to a bounded complex
of systems of finite projective modules. -/

open CategoryTheory

namespace MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.SystemModel

open ProductCriterion

universe v

/- A functor from a category to commutative rings. -/
structure RingDiagram (Φ : Type) [Category.{0} Φ] where
  /- The rings. -/
  C : Φ → Type v
  [ring : ∀ p, CommRing (C p)]
  /- The ring maps. -/
  map : ∀ {p q : Φ}, (p ⟶ q) → C p →+* C q
  map_id : ∀ {p : Φ} (x : C p), map (𝟙 p) x = x
  map_map : ∀ {p q r : Φ} (f : p ⟶ q) (g : q ⟶ r) (x : C p), map g (map f x) = map (f ≫ g) x

attribute [instance] RingDiagram.ring

variable {Φ : Type} [Category.{0} Φ] {C : RingDiagram.{v} Φ}

/- A complex of systems: a complex `⋯ → X 1 → X 0` of modules at every object, with semilinear maps
that commute with the differentials. -/
structure SysSeq (C : RingDiagram.{v} Φ) where
  /- The complexes. -/
  X : ∀ p, ModSeq (C.C p)
  /- The semilinear maps. -/
  map : ∀ {p q : Φ} (_ : p ⟶ q) (i : ℕ), (X p).X i →+ (X q).X i
  map_smul : ∀ {p q : Φ} (f : p ⟶ q) (i : ℕ) (c : C.C p) (x : (X p).X i),
    map f i (c • x) = C.map f c • map f i x
  map_id : ∀ {p : Φ} (i : ℕ) (x : (X p).X i), map (𝟙 p) i x = x
  map_map : ∀ {p q r : Φ} (f : p ⟶ q) (g : q ⟶ r) (i : ℕ) (x : (X p).X i),
    map g i (map f i x) = map (f ≫ g) i x
  map_d : ∀ {p q : Φ} (f : p ⟶ q) (i : ℕ) (x : (X p).X (i + 1)),
    map f i ((X p).d i x) = (X q).d i (map f (i + 1) x)

/- A quasi-isomorphism of complexes of systems. -/
structure SysQIso (Y X : SysSeq C) where
  /- The quasi-isomorphisms. -/
  q : ∀ p, ModSeq.QIso (Y.X p) (X.X p)
  natural : ∀ {p r : Φ} (f : p ⟶ r) (i : ℕ) (x : (Y.X p).X i),
    X.map f i ((q p).f i x) = (q r).f i (Y.map f i x)

variable (X : SysSeq C)

/- **Compatible generators.** If only finitely many arrows end at each object, and the complexes are
perfect at every object, with one bound for the degrees, then there are finite sets of elements of
the last modules that generate modulo boundaries and that the maps of the system respect. -/
private theorem exists_generators [∀ q : Φ, Finite (Σ p : Φ, p ⟶ q)] (l : ℕ)
    (hX : ∀ p, (X.X p).Perf l) :
    ∃ t : ∀ p, Finset ((X.X p).X 0),
      (∀ {p q : Φ} (f : p ⟶ q), ∀ x ∈ t p, X.map f 0 x ∈ t q) ∧
        ∀ p (x : (X.X p).X 0), ∃ y ∈ Submodule.span (C.C p) (t p : Set ((X.X p).X 0)), ∃ w,
          x = y + (X.X p).d 0 w := by
  classical
  choose g hg using fun p => (hX p).exists_generators
  have := fun q => Fintype.ofFinite (Σ p : Φ, p ⟶ q)
  let t : ∀ p, Finset ((X.X p).X 0) := fun q =>
    Finset.univ.biUnion fun f : Σ p : Φ, p ⟶ q => (g f.1).image (X.map f.2 0)
  have ht : ∀ {q} {y : (X.X q).X 0}, y ∈ t q ↔ ∃ p, ∃ f : p ⟶ q, ∃ x ∈ g p, X.map f 0 x = y := by
    intro q y
    simp only [t, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Sigma.exists]
  refine ⟨t, fun {p q} f x hx => ?_, fun p x => ?_⟩
  · obtain ⟨r, h, z, hz, rfl⟩ := ht.mp hx
    exact ht.mpr ⟨r, h ≫ f, z, hz, (X.map_map _ _ _ _).symm⟩
  · obtain ⟨y, hy, w, e⟩ := hg p x
    refine ⟨y, Submodule.span_mono (fun z hz => ?_) hy, w, e⟩
    exact Finset.mem_coe.mpr (ht.mpr ⟨p, 𝟙 p, z, Finset.mem_coe.mp hz, X.map_id _ _⟩)

/- Compatible finite families of elements in the last modules of a complex of systems. -/
structure Gens where
  /- The numbers of elements. -/
  m : Φ → ℕ
  /- The maps of indices. -/
  σ : ∀ {p q : Φ}, (p ⟶ q) → Fin (m p) → Fin (m q)
  σ_id : ∀ {p : Φ} (j : Fin (m p)), σ (𝟙 p) j = j
  σ_σ : ∀ {p q r : Φ} (f : p ⟶ q) (g : q ⟶ r) (j : Fin (m p)), σ g (σ f j) = σ (f ≫ g) j
  /- The elements. -/
  e : ∀ p, Fin (m p) → (X.X p).X 0
  map_e : ∀ {p q : Φ} (f : p ⟶ q) (j : Fin (m p)), X.map f 0 (e p j) = e q (σ f j)

variable {X} (G : Gens X)

namespace Gens

/- The map of a free module given by the family. -/
private noncomputable def φ (p : Φ) : (Fin (G.m p) → C.C p) →ₗ[C.C p] (X.X p).X 0 :=
  Fintype.linearCombination (C.C p) (G.e p)

private theorem φ_apply (p : Φ) (v : Fin (G.m p) → C.C p) : G.φ p v = ∑ j, v j • G.e p j :=
  Fintype.linearCombination_apply _ _ _

/- The map of the free modules on the families. -/
private noncomputable def free {p q : Φ} (f : p ⟶ q) :
    (Fin (G.m p) → C.C p) →+ (Fin (G.m q) → C.C q) where
  toFun v := ∑ j, Pi.single (G.σ f j) (C.map f (v j))
  map_zero' := Finset.sum_eq_zero fun j _ => by simp
  map_add' v w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [Pi.add_apply, map_add, Pi.single_add]

private theorem free_apply {p q : Φ} (f : p ⟶ q) (v : Fin (G.m p) → C.C p) :
    G.free f v = ∑ j, Pi.single (G.σ f j) (C.map f (v j)) := rfl

/- The maps of the free modules are semilinear. -/
private theorem free_smul {p q : Φ} (f : p ⟶ q) (c : C.C p) (v : Fin (G.m p) → C.C p) :
    G.free f (c • v) = C.map f c • G.free f v := by
  rw [free_apply, free_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, map_mul, ← smul_eq_mul, ← Pi.single_smul]

private theorem free_single {p q : Φ} (f : p ⟶ q) (j : Fin (G.m p)) (c : C.C p) :
    G.free f (Pi.single j c) = Pi.single (G.σ f j) (C.map f c) := by
  rw [free_apply, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same]
  · intro i _ hi; rw [Pi.single_eq_of_ne hi, map_zero, Pi.single_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

private theorem free_ext {p : Φ} {N : Type*} [AddCommMonoid N] {a b : (Fin (G.m p) → C.C p) →+ N}
    (h : ∀ j c, a (Pi.single j c) = b (Pi.single j c)) : a = b :=
  AddMonoidHom.functions_ext _ _ _ h

/- The identity induces the identity of the free modules. -/
private theorem free_id {p : Φ} (v : Fin (G.m p) → C.C p) : G.free (𝟙 p) v = v := by
  have h : G.free (𝟙 p) = AddMonoidHom.id _ := G.free_ext fun j c => by
    rw [free_single, G.σ_id, C.map_id]; rfl
  exact DFunLike.congr_fun h v

/- The maps of the free modules are functorial. -/
private theorem free_free {p q r : Φ} (f : p ⟶ q) (g : q ⟶ r) (v : Fin (G.m p) → C.C p) :
    G.free g (G.free f v) = G.free (f ≫ g) v := by
  have h : (G.free g).comp (G.free f) = G.free (f ≫ g) := G.free_ext fun j c => by
    rw [AddMonoidHom.comp_apply, free_single, free_single, free_single, G.σ_σ, C.map_map]
  exact DFunLike.congr_fun h v

/- The maps given by the family are compatible with the maps of the system. -/
private theorem map_φ {p q : Φ} (f : p ⟶ q) (v : Fin (G.m p) → C.C p) :
    X.map f 0 (G.φ p v) = G.φ q (G.free f v) := by
  have h : (X.map f 0).comp (G.φ p).toAddMonoidHom = (G.φ q).toAddMonoidHom.comp (G.free f) :=
    G.free_ext fun j c => by
      change X.map f 0 (G.φ p (Pi.single j c)) = G.φ q (G.free f (Pi.single j c))
      rw [free_single, φ, φ, Fintype.linearCombination_apply_single,
        Fintype.linearCombination_apply_single, X.map_smul, G.map_e]
  exact DFunLike.congr_fun h v

/- The map on the last modules after attaching the families. -/
private noncomputable def pairMap {p q : Φ} (f : p ⟶ q) :
    (X.X p).pairs (G.φ p) →+ (X.X q).pairs (G.φ q) where
  toFun z := ⟨(X.map f 1 z.1.1, G.free f z.1.2), (ModSeq.mem_pairs _ _).mpr (by
    rw [← X.map_d, (ModSeq.mem_pairs _ _).mp z.2, G.map_φ])⟩
  map_zero' := Subtype.ext (Prod.ext (map_zero _) (map_zero _))
  map_add' z w := Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))

/- The complex of systems after attaching the families. -/
private noncomputable def attach : SysSeq C where
  X p := ModSeq.attach (X.X p) (G.φ p)
  map f
    | 0 => G.pairMap f
    | i + 1 => X.map f (i + 2)
  map_smul f
    | 0, c, _ => Subtype.ext (Prod.ext (X.map_smul f 1 c _) (G.free_smul f c _))
    | i + 1, c, z => X.map_smul f (i + 2) c z
  map_id
    | 0, _ => Subtype.ext (Prod.ext (X.map_id 1 _) (G.free_id _))
    | i + 1, z => X.map_id (i + 2) z
  map_map f g
    | 0, _ => Subtype.ext (Prod.ext (X.map_map f g 1 _) (G.free_free f g _))
    | i + 1, z => X.map_map f g (i + 2) z
  map_d f
    | 0, z => Subtype.ext (Prod.ext (X.map_d f 1 z) (map_zero _))
    | i + 1, z => X.map_d f (i + 2) z

/- A complex of systems with a compatible map from its last modules to the free modules, continued
by this map. -/
private noncomputable def extend (Y : SysSeq C) (δ : ∀ p,
    (Y.X p).X 0 →ₗ[C.C p] (Fin (G.m p) → C.C p))
    (hδ : ∀ p x, δ p ((Y.X p).d 0 x) = 0)
    (hδ' : ∀ {p q : Φ} (f : p ⟶ q) (x : (Y.X p).X 0), G.free f (δ p x) = δ q (Y.map f 0 x)) :
    SysSeq C where
  X p := ModSeq.extend (Y.X p) (δ p) (hδ p)
  map f
    | 0 => G.free f
    | i + 1 => Y.map f i
  map_smul f
    | 0, c, z => G.free_smul f c z
    | i + 1, c, z => Y.map_smul f i c z
  map_id
    | 0, z => G.free_id z
    | i + 1, z => Y.map_id i z
  map_map f g
    | 0, z => G.free_free f g z
    | i + 1, z => Y.map_map f g i z
  map_d f
    | 0, z => hδ' f z
    | i + 1, z => Y.map_d f i z

/- The projection of the attached complex to the free modules. -/
private noncomputable def proj {Y : SysSeq C} (Q : SysQIso Y G.attach) (p : Φ) :
    (Y.X p).X 0 →ₗ[C.C p] (Fin (G.m p) → C.C p) :=
  (LinearMap.snd _ _ _ ∘ₗ ModSeq.attachVal (X.X p) (G.φ p)) ∘ₗ (Q.q p).f 0

/- The projection vanishes on boundaries. -/
private theorem proj_d {Y : SysSeq C} (Q : SysQIso Y G.attach) (p : Φ) (x : (Y.X p).X 1) :
    G.proj Q p ((Y.X p).d 0 x) = 0 :=
  (congrArg (fun z : (X.X p).pairs (G.φ p) => z.1.2) ((Q.q p).comm 0 x)).symm

/- The projection is compatible with the maps of the systems. -/
private theorem free_proj {Y : SysSeq C} (Q : SysQIso Y G.attach) {p q : Φ} (f : p ⟶ q)
    (x : (Y.X p).X 0) : G.free f (G.proj Q p x) = G.proj Q q (Y.map f 0 x) :=
  congrArg (fun z : (X.X q).pairs (G.φ q) => z.1.2) (Q.natural f 0 x)

/- If the families generate the last modules modulo boundaries, a quasi-isomorphism to the attached
complex gives one to the original complex. -/
private noncomputable def extendQIso (hG : ∀ p x, ∃ v y, x = G.φ p v + (X.X p).d 0 y) {Y : SysSeq C}
    (Q : SysQIso Y G.attach) :
    SysQIso (G.extend Y (G.proj Q) (G.proj_d Q) (G.free_proj Q)) X where
  q p := (Q.q p).extend (hG p)
  natural f
    | 0, v => G.map_φ f v
    | 1, x => congrArg (fun z : (X.X _).pairs (G.φ _) => z.1.1) (Q.natural f 0 x)
    | i + 2, x => Q.natural f (i + 1) x

end Gens

/- A linear map that vanishes on the kernel of a surjection factors through it. -/
private theorem exists_factor {k M N P : Type*} [CommRing k] [AddCommGroup M] [Module k M]
    [AddCommGroup N]
    [Module k N] [AddCommGroup P] [Module k P] (g : M →ₗ[k] N) (hg : Function.Surjective g)
    (h : M →ₗ[k] P) (hgh : ∀ x, g x = 0 → h x = 0) : ∃ δ : N →ₗ[k] P, ∀ x, δ (g x) = h x := by
  have hle : LinearMap.ker g ≤ LinearMap.ker h := fun x hx => hgh x hx
  refine ⟨((LinearMap.ker g).liftQ h hle) ∘ₗ
    (g.quotKerEquivOfSurjective hg).symm.toLinearMap, fun x => ?_⟩
  have e : (g.quotKerEquivOfSurjective hg).symm (g x) = Submodule.Quotient.mk x := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  change (LinearMap.ker g).liftQ h hle ((g.quotKerEquivOfSurjective hg).symm (g x)) = h x
  rw [e]; rfl

/- Let `q` be a quasi-isomorphism from `Y` to `K`. A linear map from the last module of `Y` to a
finite free module that vanishes on boundaries descends to the last module of `K`. -/
private theorem exists_descent {k : Type v} [CommRing k] {Y K : ModSeq k} (q : ModSeq.QIso Y K)
    {m : ℕ}
    (δ : Y.X 0 →ₗ[k] (Fin m → k)) (hδ : ∀ x, δ (Y.d 0 x) = 0) :
    ∃ δ' : K.X 0 →ₗ[k] (Fin m → k), (∀ y w, δ' (q.f 0 y + K.d 0 w) = δ y) := by
  let g : (Y.X 0 × K.X 1) →ₗ[k] K.X 0 := (q.f 0).coprod (K.d 0)
  have hg : Function.Surjective g := fun b => by
    obtain ⟨y, -, w, hw⟩ := q.surj 0 b trivial
    exact ⟨(y, -w), by
      change q.f 0 y + K.d 0 (-w) = b
      rw [hw, map_neg]; exact add_neg_cancel_right _ _⟩
  obtain ⟨δ', h⟩ := exists_factor g hg (δ ∘ₗ LinearMap.fst k _ _) fun x hx => by
    have hx : q.f 0 x.1 + K.d 0 x.2 = 0 := hx
    obtain ⟨a, ha⟩ := q.inj 0 x.1 trivial ⟨-x.2, by
      rw [map_neg]; exact eq_neg_of_add_eq_zero_left hx⟩
    change δ x.1 = 0
    rw [← ha, hδ]
  exact ⟨δ', fun y w => h (y, w)⟩

private theorem descent_eq {k : Type v} [CommRing k] {Y K : ModSeq k} (q : ModSeq.QIso Y K) {m : ℕ}
    {δ : Y.X 0 →ₗ[k] (Fin m → k)} {δ' : K.X 0 →ₗ[k] (Fin m → k)}
    (h : ∀ y w, δ' (q.f 0 y + K.d 0 w) = δ y) {p : Y.X 0} {y : K.X 0} {w : K.X 1}
    (hw : q.f 0 p = y + K.d 0 w) : δ' y = δ p := by
  rw [← h p (-w), hw, map_neg]
  exact congrArg δ' (add_neg_cancel_right _ _).symm

/- Quasi-isomorphic complexes continued by compatible maps are quasi-isomorphic. -/
private noncomputable def extendMap {k : Type v} [CommRing k] {Y K : ModSeq k} (q : ModSeq.QIso Y K)
    {m : ℕ}
    {δ : Y.X 0 →ₗ[k] (Fin m → k)} {δ' : K.X 0 →ₗ[k] (Fin m → k)}
    (h : ∀ y w, δ' (q.f 0 y + K.d 0 w) = δ y) (hδ : ∀ x, δ (Y.d 0 x) = 0)
    (hδ' : ∀ x, δ' (K.d 0 x) = 0) :
    ModSeq.QIso (ModSeq.extend Y δ hδ) (ModSeq.extend K δ' hδ') where
  f
    | 0 => LinearMap.id
    | i + 1 => q.f i
  comm
    | 0, x => by
      have := h x 0
      rw [map_zero, add_zero] at this
      exact this
    | i + 1, x => q.comm i x
  surj
    | 0, y, _ => ⟨y, trivial, 0, by rw [map_zero]; exact (add_zero _).symm⟩
    | 1, y, hy => by
      obtain ⟨p, -, w, hw⟩ := q.surj 0 y trivial
      exact ⟨p, (descent_eq q h hw).symm.trans hy, w, hw⟩
    | i + 2, y, hy => q.surj (i + 1) y hy
  inj
    | 0, p, _, ⟨w, hw⟩ => by
      obtain ⟨y, -, w', hw'⟩ := q.surj 0 w trivial
      exact ⟨y, (descent_eq q h hw').symm.trans hw.symm⟩
    | 1, p, _, hw => q.inj 0 p trivial hw
    | i + 2, p, hp, hw => q.inj (i + 1) p hp hw

/- The map of the last homology modules of a complex of systems. -/
private noncomputable def topMap {p q : Φ} (f : p ⟶ q) :
    ((X.X p).X 0 ⧸ LinearMap.range ((X.X p).d 0)) →ₛₗ[C.map f]
      ((X.X q).X 0 ⧸ LinearMap.range ((X.X q).d 0)) :=
  (LinearMap.range ((X.X p).d 0)).mapQ (LinearMap.range ((X.X q).d 0))
    { toFun := X.map f 0, map_add' := map_add _, map_smul' := X.map_smul f 0 } (by
      rintro _ ⟨x, rfl⟩
      exact ⟨X.map f 1 x, (X.map_d f 0 x).symm⟩)

private theorem topMap_mk {p q : Φ} (f : p ⟶ q) (z : (X.X p).X 0) :
    topMap f (Submodule.Quotient.mk z : (X.X p).X 0 ⧸ LinearMap.range ((X.X p).d 0)) =
      Submodule.Quotient.mk (X.map f 0 z) := rfl

/- The identity induces the identity on the last homology. -/
private theorem topMap_id {p : Φ} (z : (X.X p).X 0 ⧸ LinearMap.range ((X.X p).d 0)) :
    topMap (𝟙 p) z = z := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [topMap_mk, X.map_id]

/- The maps of the last homology are functorial. -/
private theorem topMap_topMap {p q r : Φ} (f : p ⟶ q) (g : q ⟶ r)
    (z : (X.X p).X 0 ⧸ LinearMap.range ((X.X p).d 0)) :
    topMap g (topMap f z) = topMap (f ≫ g) z := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [topMap_mk, topMap_mk, topMap_mk, X.map_map]

/- The complex of systems given by the last homology. -/
private noncomputable def topSys (X : SysSeq C) : SysSeq C where
  X p :=
    { X := fun
        | 0 => ModuleCat.of (C.C p) ((X.X p).X 0 ⧸ LinearMap.range ((X.X p).d 0))
        | _ + 1 => ModuleCat.of (C.C p) PUnit
      d := fun _ => 0
      d_d := fun _ _ => rfl }
  map f
    | 0 => (topMap (X := X) f).toAddMonoidHom
    | _ + 1 => 0
  map_smul f
    | 0, c, z => (topMap (X := X) f).map_smulₛₗ c z
    | _ + 1, _, _ => rfl
  map_id
    | 0, z => topMap_id z
    | _ + 1, _ => rfl
  map_map f g
    | 0, z => topMap_topMap f g z
    | _ + 1, _ => rfl
  map_d f
    | 0, _ => map_zero (topMap (X := X) f)
    | _ + 1, _ => rfl

/- If a complex of systems is perfect in degree `0` only, at every object, it has a
quasi-isomorphism to its last homology. Of this hypothesis, the proof uses only the exactness in
positive degrees. -/
private noncomputable def topQIso (X : SysSeq C) (hX : ∀ p, (X.X p).Perf 0) :
    SysQIso X (topSys X) where
  q p :=
    { f := fun
        | 0 => (LinearMap.range ((X.X p).d 0)).mkQ
        | _ + 1 => 0
      comm := fun
        | 0, x => ((Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ x)).symm
        | _ + 1, _ => rfl
      surj := fun
        | 0, y, _ => by
          obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
          exact ⟨z, trivial, 0, (add_zero _).symm⟩
        | _ + 1, _, _ => ⟨0, map_zero _, 0, rfl⟩
      inj := fun
        | 0, p, _, ⟨_, hw⟩ => (Submodule.Quotient.mk_eq_zero _).mp hw
        | i + 1, y, hy, _ => by
          obtain ⟨w, hw⟩ := (hX p).zero.2 i y hy
          exact ⟨w, hw.symm⟩ }
  natural _
    | 0, _ => rfl
    | _ + 1, _ => rfl

/- The compatible family given by finite sets that the maps of the system respect. -/
private noncomputable def Gens.ofFinsets (t : ∀ p, Finset ((X.X p).X 0))
    (ht : ∀ {p q : Φ} (f : p ⟶ q), ∀ x ∈ t p, X.map f 0 x ∈ t q) : Gens X where
  m p := (t p).card
  σ {p q} f j := (t q).equivFin ⟨X.map f 0 ((t p).equivFin.symm j),
    ht f _ ((t p).equivFin.symm j).2⟩
  σ_id {p} j := by
    refine (Equiv.eq_symm_apply _).mp ?_
    exact Subtype.ext (X.map_id 0 _)
  σ_σ f g j := by
    congr 1
    refine Subtype.ext ?_
    simp only [Equiv.symm_apply_apply]
    exact X.map_map f g 0 _
  e p j := ((t p).equivFin.symm j : (X.X p).X 0)
  map_e f j := by simp only [Equiv.symm_apply_apply]

private theorem Gens.ofFinsets_generates (t : ∀ p, Finset ((X.X p).X 0))
    (ht : ∀ {p q : Φ} (f : p ⟶ q), ∀ x ∈ t p, X.map f 0 x ∈ t q) {p : Φ} {y : (X.X p).X 0}
    (hy : y ∈ Submodule.span (C.C p) (t p : Set ((X.X p).X 0))) :
    ∃ v, (Gens.ofFinsets t ht).φ p v = y := by
  have h : (t p : Set ((X.X p).X 0)) = Set.range ((Gens.ofFinsets t ht).e p) := by
    ext z
    constructor
    · intro hz
      exact ⟨(t p).equivFin ⟨z, hz⟩, by simp [Gens.ofFinsets]⟩
    · rintro ⟨j, rfl⟩
      exact ((t p).equivFin.symm j).2
  rw [h, Submodule.mem_span_range_iff_exists_fun] at hy
  obtain ⟨v, hv⟩ := hy
  exact ⟨v, (Gens.φ_apply _ p v).trans hv⟩

/- **Strict models.** If only finitely many arrows end at each object, a complex of systems that is
perfect in the degrees `0, …, l` at every object is quasi-isomorphic, through a zigzag, to a complex
of systems of finite projective modules in these degrees. -/
theorem exists_model [∀ q : Φ, Finite (Σ p : Φ, p ⟶ q)] (l : ℕ) : ∀ X : SysSeq C,
    (∀ p, (X.X p).Perf l) →
    ∃ Y K : SysSeq C, Nonempty (SysQIso Y X) ∧ Nonempty (SysQIso Y K) ∧
      (∀ p i, Module.Finite (C.C p) ((K.X p).X i) ∧ Module.Projective (C.C p) ((K.X p).X i)) ∧
        ∀ p i, l < i → Subsingleton ((K.X p).X i) := by
  induction l with
  | zero =>
    intro X hX
    refine ⟨X, topSys X, ⟨⟨fun p => ⟨fun _ => LinearMap.id, fun _ _ => rfl,
      fun i y hy => ⟨y, hy, 0, by simp⟩, fun i p _ ⟨w, hw⟩ => ⟨w, hw.symm⟩⟩, fun _ _ _ => rfl⟩⟩,
      ⟨topQIso X hX⟩, fun p i => ?_, fun p i hi => ?_⟩
    · cases i with
      | zero => exact (hX p).zero.1
      | succ i =>
        exact ⟨(inferInstance : Module.Finite (C.C p) PUnit),
          (inferInstance : Module.Projective (C.C p) PUnit)⟩
    · obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact (inferInstance : Subsingleton PUnit)
  | succ l ih =>
    intro X hX
    obtain ⟨t, ht, hgen⟩ := exists_generators X (l + 1) hX
    let G : Gens X := Gens.ofFinsets t ht
    have hG : ∀ p x, ∃ v y, x = G.φ p v + (X.X p).d 0 y := fun p x => by
      obtain ⟨y, hy, w, e⟩ := hgen p x
      obtain ⟨v, rfl⟩ := Gens.ofFinsets_generates t ht hy
      exact ⟨v, w, e⟩
    obtain ⟨Y, K, ⟨Q⟩, ⟨Q'⟩, hfin, hsub⟩ := ih G.attach fun p => (hX p).attach (hG p)
    choose δ hδ using fun p => exists_descent (Q'.q p) (G.proj Q p) (G.proj_d Q p)
    have h1 : ∀ p x, δ p ((K.X p).d 0 x) = 0 := fun p x => by
      have := hδ p 0 x
      rwa [map_zero, zero_add, map_zero] at this
    have h2 : ∀ {p q : Φ} (f : p ⟶ q) (b : (K.X p).X 0), G.free f (δ p b) = δ q (K.map f 0 b) := by
      intro p q f b
      obtain ⟨y, -, w, hw⟩ := (Q'.q p).surj 0 b trivial
      rw [descent_eq (Q'.q p) (hδ p) hw, G.free_proj Q f y]
      refine (descent_eq (Q'.q q) (hδ q) (w := K.map f 1 w) ?_).symm
      rw [← Q'.natural f 0 y, hw, map_add, K.map_d]
    refine ⟨G.extend Y (G.proj Q) (G.proj_d Q) (G.free_proj Q), G.extend K δ h1 h2,
      ⟨G.extendQIso hG Q⟩, ⟨⟨fun p => extendMap (Q'.q p) (hδ p) (G.proj_d Q p) (h1 p), ?_⟩⟩,
      fun p i => ?_, fun p i hi => ?_⟩
    · rintro p r f (_ | i) x
      · rfl
      · exact Q'.natural f i x
    · cases i with
      | zero =>
        exact ⟨(inferInstance : Module.Finite (C.C p) (Fin (G.m p) → C.C p)),
          (inferInstance : Module.Projective (C.C p) (Fin (G.m p) → C.C p))⟩
      | succ i => exact hfin p i
    · obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact hsub p i (by omega)

end MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.SystemModel

end
