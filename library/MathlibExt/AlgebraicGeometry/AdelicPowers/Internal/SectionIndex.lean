/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MetrizedFibrePowerModels
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.PicardGroup
import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.FractionLines
import MathlibExt.AlgebraicGeometry.LineBundleTensor
import MathlibExt.AlgebraicGeometry.Modules.InvertibleTensorSections
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Indices of global sections of line bundles on affine schemes

Let `S` be an integral affine scheme with ring of functions `R` and let `E` be a line bundle on `S`.
The global sections of `E` form an invertible `R`-module. Suppose that `R` is finitely generated as
an abelian group and let `t` be a nonzero global section of `E`.

## Main results

* `finite_quotient_span_singleton`: the submodule `R t` has finite index.
* `cardQuot_span_powerSectionAt`: the index of `R t ^ ⊗ r` in the global sections of `E ^ ⊗ r` is
  the `r`-th power of the index of `R t` in the global sections of `E`.
-/

public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.MetrizedFibrePowerModels
open MathlibExt.AlgebraicGeometry.SchemeModulesTensor (power)
open scoped TensorProduct

namespace MathlibExt.AlgebraicGeometry.AdelicPowers.Internal

/-! ### Indices of cyclic submodules of invertible modules -/

section Index

-- Let `N` be an invertible module over a commutative ring `R` and let `T` be an `R`-module with
-- finitely many elements. Then `N ⊗[R] T` and `T` have the same cardinality.
private theorem natCard_tensorProduct_of_invertible {R N T : Type*} [CommRing R] [AddCommGroup N]
    [Module R N] [AddCommGroup T] [Module R T] [Module.Invertible R N] [Finite T] :
    Nat.card (N ⊗[R] T) = Nat.card T := by
  let R' := R ⧸ Module.annihilator R T
  let _ : Module R' T := Module.quotientAnnihilator
  have : Finite R' := by
    refine Finite.of_injective (fun (a : R') (x : T) ↦ a • x) fun a b h ↦ ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine Ideal.Quotient.eq.2 (Module.mem_annihilator.2 fun x ↦ ?_)
    rw [sub_smul, sub_eq_zero]
    exact congrFun h x
  have : Finite (MaximalSpectrum R') := Finite.of_injective (fun J ↦ (J.asIdeal : Set R'))
    fun J J' h ↦ MaximalSpectrum.ext (SetLike.coe_injective h)
  obtain ⟨e⟩ := (Module.Invertible.free_iff_linearEquiv (R := R') (M := R' ⊗[R] N)).1 inferInstance
  exact Nat.card_congr <| (TensorProduct.comm R N T).toEquiv.trans <|
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R R' R' T N).symm.toEquiv.trans <|
      (TensorProduct.congr (LinearEquiv.refl R' T) e).toEquiv.trans (TensorProduct.rid R' T).toEquiv

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

private theorem exists_smul_eq_smul [Module.Invertible R M] {t : M} (ht : t ≠ 0) :
    ∃ b : R, b ≠ 0 ∧ ∀ x : M, ∃ a : R, b • x = a • t := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero R ht
  refine ⟨f t, hf, fun x ↦ ⟨f x, ?_⟩⟩
  have h := congrArg (fun z ↦ TensorProduct.lid R M (f.rTensor M z))
    (Module.Invertible.tmul_comm (R := R) (m₁ := t) (m₂ := x))
  simpa using h

-- Let `R` be a domain which is finitely generated as an abelian group and let `t` be a nonzero
-- element of an invertible module `M` over `R`. Then the quotient of `M` by `R t` is finite.
theorem finite_quotient_span_singleton [IsDomain R] [Module.Finite ℤ R] [Module.Invertible R M]
    {t : M} (ht : t ≠ 0) : Finite (M ⧸ (R ∙ t)) := by
  have : Module.Finite ℤ M := Module.Finite.trans R M
  have : Algebra.IsIntegral ℤ R := Algebra.IsIntegral.of_finite ℤ R
  obtain ⟨b, hb, hM⟩ := exists_smul_eq_smul (R := R) ht
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := (Ideal.span {b}).comap (algebraMap ℤ R)) fun h ↦
      hb (Ideal.span_singleton_eq_bot.1 (Ideal.eq_bot_of_under_eq_bot h))
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.mem_comap.1 hn)
  refine Module.finite_of_fg_torsion (M ⧸ (R ∙ t)) fun y ↦
    ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn0⟩, ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨a, ha⟩ := hM x
  change n • Submodule.Quotient.mk (p := R ∙ t) x = 0
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, ← algebraMap_smul R n x, ← hc,
    mul_smul, ha, smul_smul]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self t)

private theorem cardQuot_span_map (f : N →ₗ[R] M) (hf : Function.Injective f) (w : N) :
    (R ∙ f w).cardQuot = (R ∙ w).cardQuot * (LinearMap.range f).cardQuot := by
  have h1 : (R ∙ f w).toAddSubgroup = (R ∙ w).toAddSubgroup.map f.toAddMonoidHom := by
    rw [← Set.image_singleton, ← Submodule.map_span]
    rfl
  change (R ∙ f w).toAddSubgroup.index = _
  rw [h1, AddSubgroup.index_map, (AddMonoidHom.ker_eq_bot_iff _).2 hf, sup_bot_eq]
  rfl

private theorem cardQuot_span_equiv (e : N ≃ₗ[R] M) (w : N) :
    (R ∙ e w).cardQuot = (R ∙ w).cardQuot := by
  have h := cardQuot_span_map e.toLinearMap e.injective w
  rwa [LinearEquiv.range, Submodule.cardQuot_top, mul_one] at h

private theorem cardQuot_span_tmul [Module.Invertible R N] (w : N) (t : M)
    (ht : Function.Injective fun a : R ↦ a • t) [Finite (M ⧸ (R ∙ t))] :
    (R ∙ w ⊗ₜ[R] t).cardQuot = (R ∙ w).cardQuot * (R ∙ t).cardQuot := by
  let g : R →ₗ[R] M := LinearMap.toSpanSingleton R M t
  let f : N →ₗ[R] N ⊗[R] M := (g.lTensor N).comp (TensorProduct.rid R N).symm.toLinearMap
  have hf : Function.Injective f := (Module.Flat.lTensor_preserves_injective_linearMap g ht).comp
    (TensorProduct.rid R N).symm.injective
  have hfw : f w = w ⊗ₜ t := by
    change g.lTensor N (w ⊗ₜ 1) = _
    rw [LinearMap.lTensor_tmul]
    exact congrArg (w ⊗ₜ[R] ·) (one_smul R t)
  have h1 : LinearMap.range f = LinearMap.range (g.lTensor N) :=
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)
  have h2 : Function.Exact g (Submodule.mkQ (R ∙ t)) := by
    rw [LinearMap.exact_iff, Submodule.ker_mkQ, LinearMap.range_toSpanSingleton]
  rw [← hfw, cardQuot_span_map f hf, h1, Submodule.cardQuot_apply (LinearMap.range _),
    Submodule.cardQuot_apply (R ∙ t),
    Nat.card_congr (lTensor.equiv N h2 (Submodule.mkQ_surjective _)).toEquiv,
    natCard_tensorProduct_of_invertible]

end Index

/-! ### Global sections of line bundles on affine schemes -/

section Affine

variable {S : Scheme.{0}} {E F : S.Modules}

private noncomputable def sectionsEquiv (e : E ≅ F) : Γ(E, ⊤) ≃ₗ[Γ(S, ⊤)] Γ(F, ⊤) :=
  LinearEquiv.ofBijective { toFun := e.hom.app ⊤, map_add' := map_add _
                            map_smul' := fun a s ↦ e.hom.app_smul a s }
    (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤))

theorem cardQuot_span_app_iso (e : E ≅ F) (t : Γ(E, ⊤)) :
    (Γ(S, ⊤) ∙ (e.hom.app ⊤ t)).cardQuot = (Γ(S, ⊤) ∙ t).cardQuot :=
  cardQuot_span_equiv (sectionsEquiv e) t

variable [IsAffine S]

private noncomputable def tensorEquiv (hE : IsLineBundle E) (hF : IsLineBundle F) :
    Γ(E, ⊤) ⊗[Γ(S, ⊤)] Γ(F, ⊤) ≃ₗ[Γ(S, ⊤)] Γ(SchemeModulesTensor.moduleTensor S E F, ⊤) :=
  (LinearEquiv.ofBijective _ (hE.bijective_lift_tensorSectionsBilin hF
    ⟨⊤, isAffineOpen_top S⟩)).trans (sectionsEquiv (Scheme.Modules.moduleTensorIso E F)).symm

private theorem tensorEquiv_tmul (hE : IsLineBundle E) (hF : IsLineBundle F) (w : Γ(E, ⊤))
    (t : Γ(F, ⊤)) : tensorEquiv hE hF (w ⊗ₜ t) = tensorSectionAt E F ⊤ w t :=
  (LinearEquiv.symm_apply_eq _).2 rfl

-- The global sections of a line bundle on an affine scheme form an invertible module over the ring
-- of functions.
theorem invertible_sections (hE : IsLineBundle E) : Module.Invertible Γ(S, ⊤) Γ(E, ⊤) := by
  have := FractionDescent.evaluation_isIso hE (isLineBundle_structureModule S)
  exact Module.Invertible.left ((tensorEquiv hE
    (FractionDescent.isLine_quotient hE (isLineBundle_structureModule S))).trans
      (sectionsEquiv (asIso (FractionDescent.evaluation E (structureModule S)))))

variable [IsIntegral S] [Module.Finite ℤ Γ(S, ⊤)]

-- Let `S` be an integral affine scheme whose ring of functions `R` is finitely generated as an
-- abelian group, and let `t` be a nonzero global section of a line bundle `E` on `S`. For every
-- natural number `r`, the index of `R t ^ ⊗ r` in the module of global sections of `E ^ ⊗ r` is the
-- `r`-th power of the index of `R t` in the module of global sections of `E`.
theorem cardQuot_span_powerSectionAt (hE : IsLineBundle E) {t : Γ(E, ⊤)} (ht : t ≠ 0) (r : ℕ) :
    (Γ(S, ⊤) ∙ (powerSectionAt E ⊤ t r)).cardQuot = (Γ(S, ⊤) ∙ t).cardQuot ^ r := by
  induction r with
  | zero =>
    rw [pow_zero, Submodule.cardQuot_eq_one_iff]
    exact (Submodule.eq_top_iff').2 fun x ↦
      Submodule.mem_span_singleton.2 ⟨x, mul_one (show Γ(S, ⊤) from x)⟩
  | succ r ih =>
    have := invertible_sections hE
    have := invertible_sections (hE.power r)
    have := finite_quotient_span_singleton (R := Γ(S, ⊤)) ht
    change (Γ(S, ⊤) ∙ (tensorSectionAt (power E r) E ⊤ (powerSectionAt E ⊤ t r) t)).cardQuot = _
    rw [← tensorEquiv_tmul (hE.power r) hE, cardQuot_span_equiv,
      cardQuot_span_tmul _ t (smul_left_injective _ ht), ih, pow_succ]

end Affine

end MathlibExt.AlgebraicGeometry.AdelicPowers.Internal
