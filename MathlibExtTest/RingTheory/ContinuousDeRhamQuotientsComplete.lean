/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.ContinuousDeRhamQuotientsComplete
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Topology.UniformSpace.DiscreteUniformity

/-!
# Tests for `MathlibExt.RingTheory.ContinuousDeRhamQuotientsComplete`

Positive nonzero test on `A = ℚ`, `B = ℚ[X₀, X₁]` with the identity discrete continuous quotient
and the trivial integrable connection `∇(f) = 1 ⊗ df` (verifying `∇(X₀) ≠ 0` and `∇² = 0` in all
degrees), plus a genuine negative boundary test dropping ONLY integrability via the curved
connection `∇_bad(f) = 1 ⊗ df + f ⊗ (X₀ dX₁)` whose curvature `dX₀ ∧ dX₁ ≠ 0` refutes
`ExtensionSquareZero`.
-/

set_option backward.isDefEq.respectTransparency false

namespace MathlibExtTest.RingTheory.ContinuousDeRhamQuotientsComplete

open _root_.CategoryTheory _root_.KaehlerDifferential
open MathlibExt.RingTheory.ContinuousDeRhamQuotients
open MathlibExt.DeRhamSource
open MathlibExt.DeRhamSource.Crystalline
open MathlibExt.DeRhamSource.Stacks.DeRham.DifferentialDescent
open WantedExt.RingTheory.ContinuousDeRhamQuotients
open scoped TensorProduct

private abbrev B2 := MvPolynomial (Fin 2) ℚ

private local instance : TopologicalSpace ℚ := ⊥
private local instance : DiscreteTopology ℚ := ⟨rfl⟩
private local instance : IsTopologicalRing ℚ := {}
private local instance : TopologicalSpace B2 := ⊥
private local instance : DiscreteTopology B2 := ⟨rfl⟩
private local instance : IsTopologicalRing B2 := {}

private noncomputable def discreteQuotient : ContinuousQuotient ℚ B2 := by
  letI : UniformSpace (Ω[B2⁄ℚ]) := ⊥
  haveI : DiscreteUniformity (Ω[B2⁄ℚ]) := ⟨rfl⟩
  haveI : IsUniformAddGroup (Ω[B2⁄ℚ]) :=
    ⟨DiscreteUniformity.uniformContinuous (Ω[B2⁄ℚ] × Ω[B2⁄ℚ]) _⟩
  haveI : ContinuousSMul B2 (Ω[B2⁄ℚ]) := ⟨continuous_of_discreteTopology⟩
  refine
    { omega := ModuleCat.of B2 (Ω[B2⁄ℚ])
      uniformSpace := inferInstance
      uniformAdd := inferInstance
      continuousSMul := inferInstance
      complete := inferInstance
      hausdorff := inferInstance
      quotient := LinearMap.id
      surjective := Function.surjective_id
      generation := by
        dsimp only [SourceDeRham.GenerationHypothesis]
        rw [LinearMap.ker_id]
        exact (Submodule.span_eq_bot.mpr
          fun ω (hω : (sourceDeRham ℚ B2).GoodGenerator LinearMap.id ω) => hω.1).symm
      continuous := continuous_of_discreteTopology
      universal := fun M _ _ _ _ _ _ _ _ _ d _ => ?_ }
  refine ⟨d.liftKaehlerDifferential, ⟨continuous_of_discreteTopology, ?_⟩, ?_⟩
  · intro b; exact d.liftKaehlerDifferential_comp_D b
  · intro l ⟨_, hl⟩
    refine Derivation.liftKaehlerDifferential_unique l d.liftKaehlerDifferential ?_
    ext b
    simpa [Derivation.liftKaehlerDifferential_comp_D] using hl (MvPolynomial.X b)

/-- Trivial integrable connection `∇(f) = 1 ⊗ df` on `M = B2`. -/
private noncomputable def trivialConn : discreteQuotient.NativeConnection B2 where
  toAddMonoidHom :=
    { toFun := fun f => (1 : B2) ⊗ₜ[B2] discreteQuotient.quotient (KaehlerDifferential.D ℚ B2 f)
      map_zero' := by simp
      map_add' := fun f g => by rw [map_add, map_add, TensorProduct.tmul_add] }
  leibniz' := fun b f => by
    change (1 : B2) ⊗ₜ[B2] discreteQuotient.quotient (KaehlerDifferential.D ℚ B2 (b * f)) =
      b • ((1 : B2) ⊗ₜ[B2] discreteQuotient.quotient (KaehlerDifferential.D ℚ B2 f)) +
        f ⊗ₜ[B2] discreteQuotient.quotient (KaehlerDifferential.D ℚ B2 b)
    rw [Derivation.leibniz, map_add, map_smul, map_smul, TensorProduct.tmul_add,
      TensorProduct.tmul_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      TensorProduct.smul_tmul']
    simp [smul_eq_mul]

/-- Partial-derivative functional `Ω[B2⁄ℚ] →ₗ[B2] B2` sending `d(X i)` to `1`, `d(X j)` to `0`. -/
private noncomputable def pderivForm (i : Fin 2) : Ω[B2⁄ℚ] →ₗ[B2] B2 :=
  (MvPolynomial.pderiv i).liftKaehlerDifferential

private lemma pderivForm_D (i : Fin 2) (f : B2) :
    pderivForm i (KaehlerDifferential.D ℚ B2 f) = MvPolynomial.pderiv i f :=
  (MvPolynomial.pderiv i).liftKaehlerDifferential_comp_D f

/-- Alternating 2-form `(ω, η) ↦ p₀(ω) p₁(η) - p₀(η) p₁(ω)` on `Ω[B2⁄ℚ]`. -/
private noncomputable def det2Alt : AlternatingMap B2 (Ω[B2⁄ℚ]) B2 (Fin 2) :=
  AlternatingMap.mk
    { toFun := fun v => pderivForm 0 (v 0) * pderivForm 1 (v 1) -
        pderivForm 0 (v 1) * pderivForm 1 (v 0)
      map_update_add' := fun v i x y => by
        fin_cases i <;> simp [Function.update_self, Function.update_of_ne] <;> ring
      map_update_smul' := fun v i c x => by
        fin_cases i <;> simp [Function.update_self, Function.update_of_ne, smul_eq_mul] <;> ring }
    (fun v i j hv hij => by
      fin_cases i <;> fin_cases j <;> simp_all [sub_self])

private noncomputable def det2Linear : (⋀[B2]^2 (Ω[B2⁄ℚ])) →ₗ[B2] B2 :=
  exteriorPower.alternatingMapLinearEquiv det2Alt

private lemma det2Linear_ιMulti (ω₀ ω₁ : Ω[B2⁄ℚ]) :
    det2Linear (exteriorPower.ιMulti B2 2 ![ω₀, ω₁]) =
      pderivForm 0 ω₀ * pderivForm 1 ω₁ - pderivForm 0 ω₁ * pderivForm 1 ω₀ := by
  simp [det2Linear, det2Alt]

private lemma coe_oneEquiv_symm_B2 (η : discreteQuotient.omega) :
    ((exteriorPower.oneEquiv B2 discreteQuotient.omega).symm η :
      ExteriorAlgebra B2 discreteQuotient.omega) = ExteriorAlgebra.ι B2 η := by
  have h' : (exteriorPower.oneEquiv B2 discreteQuotient.omega).symm η =
      exteriorPower.ιMulti B2 1 (fun _ => η) := by
    apply (exteriorPower.oneEquiv B2 discreteQuotient.omega).injective
    simp [exteriorPower.oneEquiv]
  rw [h', coe_ιMulti_one]

/-- Positive nonzero test: `trivialConn` is nonzero (`∇(X₀) ≠ 0`), integrable, and
`extendedConnectionSquareZero` yields `∇_{n+1} ∘ ∇_n = 0` in every degree `n`. -/
example :
    trivialConn (MvPolynomial.X 0) ≠ 0 ∧
      discreteQuotient.ExtensionSquareZero B2 trivialConn := by
  have hnz : trivialConn (MvPolynomial.X 0) ≠ 0 := by
    intro h0
    have hev := congrArg (TensorProduct.lift (LinearMap.lsmul B2 B2).flip ∘
      TensorProduct.map LinearMap.id (pderivForm 0)) h0
    simp only [Function.comp_apply, trivialConn, discreteQuotient, map_zero, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lift.tmul,
      LinearMap.flip_apply, LinearMap.lsmul_apply, smul_eq_mul, mul_one, pderivForm_D,
      MvPolynomial.pderiv_X_self] at hev
    exact one_ne_zero hev
  have hint : discreteQuotient.IsIntegrable B2 trivialConn := by
    apply Connection.isIntegrable_of_comp_eq_zero
    intro f
    let E := discreteQuotient.extended B2 trivialConn
    apply (RestrictScalars.addEquiv ℚ B2 _).injective
    simp only [map_zero]
    have hmap : TensorProduct.map LinearMap.id
        (exteriorPower.oneEquiv B2 discreteQuotient.omega).symm.toLinearMap (trivialConn f) =
        (1 : B2) ⊗ₜ[B2] (exteriorPower.oneEquiv B2 discreteQuotient.omega).symm
          (KaehlerDifferential.D ℚ B2 f) := by
      simp [trivialConn, discreteQuotient]
    rw [hmap]
    change RestrictScalars.addEquiv ℚ B2 _ (E.toLinearMap 1
      ((1 : B2) ⊗ₜ[B2] (exteriorPower.oneEquiv B2 discreteQuotient.omega).symm
        (KaehlerDifferential.D ℚ B2 f))) = 0
    rw [E.map_tmul 1 1 _]
    have h1 : trivialConn (1 : B2) = 0 := by
      simp [trivialConn, Derivation.map_one_eq_zero]
    rw [h1, map_zero, zero_add]
    have hrule : SourceDeRham.SatisfiesRule discreteQuotient.quotient E.deRhamDifferential :=
      (Classical.choose_spec (exists_unique_quotient_deRhamDifferential (sourceDeRham ℚ B2)
        discreteQuotient.quotient discreteQuotient.surjective discreteQuotient.generation)).2.1
    have hone : (exteriorPower.oneEquiv B2 discreteQuotient.omega).symm
        (KaehlerDifferential.D ℚ B2 f) =
        SourceDeRham.tgtGen discreteQuotient.quotient 1 ![1, f] := by
      apply Subtype.ext
      dsimp only [SourceDeRham.tgtGen]
      have hfun : (fun i : Fin 1 =>
          SourceDeRham.targetD discreteQuotient.quotient ((![(1 : B2), f] : Fin 2 → B2) i.succ)) =
          (fun _ => KaehlerDifferential.D ℚ B2 f) :=
        funext fun i => by fin_cases i; rfl
      rw [hfun, Matrix.cons_val_zero, one_smul, coe_ιMulti_one]
      exact coe_oneEquiv_symm_B2 (KaehlerDifferential.D ℚ B2 f)
    rw [hone]
    change (1 : B2) ⊗ₜ[B2]
      RestrictScalars.addEquiv ℚ B2 _
        (E.deRhamDifferential 1 (SourceDeRham.tgtGen discreteQuotient.quotient 1 ![1, f])) = 0
    rw [hrule 1 ![1, f]]
    have hzero : SourceDeRham.tgtGenRes discreteQuotient.quotient 1 ![1, f] = 0 := by
      apply Subtype.ext
      dsimp only [SourceDeRham.tgtGenRes]
      rw [coe_ιMulti_succ]
      simp [SourceDeRham.targetD, Derivation.map_one_eq_zero]
    rw [show RestrictScalars.addEquiv ℚ B2 _
        (SourceDeRham.tgtGenRes discreteQuotient.quotient 1 ![1, f]) =
        SourceDeRham.tgtGenRes discreteQuotient.quotient 1 ![1, f] from rfl, hzero,
      TensorProduct.tmul_zero]
  exact ⟨hnz, extendedConnectionSquareZero ℚ B2 discreteQuotient B2 trivialConn hint⟩

private noncomputable def ω₀ : discreteQuotient.omega :=
  (MvPolynomial.X (0 : Fin 2) : B2) •
    discreteQuotient.quotient (KaehlerDifferential.D ℚ B2 (MvPolynomial.X (1 : Fin 2) : B2))

/-- Curved (non-integrable) connection `∇_bad(f) = 1 ⊗ df + f ⊗ (X₀ dX₁)` on `M = B2`. -/
private noncomputable def curvedConn : discreteQuotient.NativeConnection B2 where
  toAddMonoidHom :=
    { toFun := fun f =>
        (1 : B2) ⊗ₜ[B2] discreteQuotient.quotient (KaehlerDifferential.D ℚ B2 f) +
          f ⊗ₜ[B2] ω₀
      map_zero' := by simp
      map_add' := fun f g => by
        rw [map_add, map_add, TensorProduct.tmul_add, TensorProduct.add_tmul]
        abel_nf }
  leibniz' := fun b f => by
    change (1 : B2) ⊗ₜ[B2] discreteQuotient.quotient (KaehlerDifferential.D ℚ B2 (b * f)) +
        (b * f) ⊗ₜ[B2] ω₀ =
      b • ((1 : B2) ⊗ₜ[B2] discreteQuotient.quotient (KaehlerDifferential.D ℚ B2 f) +
        f ⊗ₜ[B2] ω₀) +
        f ⊗ₜ[B2] discreteQuotient.quotient (KaehlerDifferential.D ℚ B2 b)
    rw [Derivation.leibniz, map_add, map_smul, map_smul, TensorProduct.tmul_add,
      TensorProduct.tmul_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      TensorProduct.smul_tmul', smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    simp only [smul_eq_mul, mul_one]
    abel_nf

private lemma curvedConn_step0 :
    let E := discreteQuotient.extended B2 curvedConn
    E.toLinearMap 0 ((RestrictScalars.addEquiv ℚ B2 _).symm
      ((1 : B2) ⊗ₜ[B2] (1 : ⋀[B2]^0 discreteQuotient.omega))) =
      (RestrictScalars.addEquiv ℚ B2 _).symm
        ((1 : B2) ⊗ₜ[B2] (exteriorPower.oneEquiv B2 discreteQuotient.omega).symm ω₀) := by
  intro E
  apply (RestrictScalars.addEquiv ℚ B2 _).injective
  simp only [AddEquiv.apply_symm_apply]
  have hm0 := E.map_tmul 0 (1 : B2) (1 : ⋀[B2]^0 discreteQuotient.omega)
  change RestrictScalars.addEquiv ℚ B2 _
    (E.toLinearMap 0 ((1 : B2) ⊗ₜ[B2] (1 : ⋀[B2]^0 discreteQuotient.omega))) = _
  rw [hm0]
  have hrule : SourceDeRham.SatisfiesRule discreteQuotient.quotient E.deRhamDifferential :=
    (Classical.choose_spec (exists_unique_quotient_deRhamDifferential (sourceDeRham ℚ B2)
      discreteQuotient.quotient discreteQuotient.surjective discreteQuotient.generation)).2.1
  have h1_eq : (1 : ⋀[B2]^0 discreteQuotient.omega) =
      SourceDeRham.tgtGen discreteQuotient.quotient 0 ![(1 : B2)] := by
    apply Subtype.ext
    dsimp only [SourceDeRham.tgtGen]
    rw [Matrix.cons_val_zero, one_smul, exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.ιMulti_apply]
    simp
  have hd1 : RestrictScalars.addEquiv ℚ B2 _
      (E.deRhamDifferential 0 (1 : ⋀[B2]^0 discreteQuotient.omega)) = 0 := by
    rw [h1_eq, hrule 0 ![(1 : B2)]]
    change SourceDeRham.tgtGenRes discreteQuotient.quotient 0 ![(1 : B2)] = 0
    apply Subtype.ext
    dsimp only [SourceDeRham.tgtGenRes]
    rw [coe_ιMulti_succ]
    simp [SourceDeRham.targetD, Derivation.map_one_eq_zero]
  rw [hd1, TensorProduct.tmul_zero, add_zero]
  have hc1 : curvedConn (1 : B2) = (1 : B2) ⊗ₜ[B2] ω₀ := by
    simp [curvedConn, Derivation.map_one_eq_zero]
  rw [hc1, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.flip_apply]
  congr 1

/-- Genuine negative boundary test: dropping ONLY `Q.IsIntegrable M nabla` via `curvedConn`
refutes `Q.ExtensionSquareZero M curvedConn` (curvature `dX₀ ∧ dX₁ ≠ 0`). -/
example : ¬ discreteQuotient.ExtensionSquareZero B2 curvedConn := by
  intro hsq
  let E := discreteQuotient.extended B2 curvedConn
  have h0 := LinearMap.congr_fun (hsq 0)
    ((RestrictScalars.addEquiv ℚ B2 _).symm ((1 : B2) ⊗ₜ[B2] (1 : ⋀[B2]^0 discreteQuotient.omega)))
  have h0' := congrArg (RestrictScalars.addEquiv ℚ B2 _) h0
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero] at h0'
  rw [curvedConn_step0] at h0'
  -- Step 2: `E.toLinearMap 1 (1 ⊗ₜ ω₀) = 1 ⊗ₜ (dX₀ ∧ dX₁)`.
  change RestrictScalars.addEquiv ℚ B2 _
      (E.toLinearMap 1 ((1 : B2) ⊗ₜ[B2]
        (exteriorPower.oneEquiv B2 discreteQuotient.omega).symm ω₀)) = 0 at h0'
  have hm1 := E.map_tmul 1 (1 : B2) ((exteriorPower.oneEquiv B2 discreteQuotient.omega).symm ω₀)
  rw [hm1] at h0'
  have hc1 : curvedConn (1 : B2) = (1 : B2) ⊗ₜ[B2] ω₀ := by
    simp [curvedConn, Derivation.map_one_eq_zero]
  rw [hc1, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.flip_apply] at h0'
  have hself0 :
      leftWedge 1 ω₀ ((exteriorPower.oneEquiv B2 discreteQuotient.omega).symm ω₀) = 0 := by
    apply Subtype.ext
    rw [leftWedge_coe, coe_oneEquiv_symm_B2, ExteriorAlgebra.ι_sq_zero]
    rfl
  rw [hself0, TensorProduct.tmul_zero, zero_add] at h0'
  have hrule : SourceDeRham.SatisfiesRule discreteQuotient.quotient E.deRhamDifferential :=
    (Classical.choose_spec (exists_unique_quotient_deRhamDifferential (sourceDeRham ℚ B2)
      discreteQuotient.quotient discreteQuotient.surjective discreteQuotient.generation)).2.1
  let fb : Fin 2 → B2 := ![MvPolynomial.X 0, MvPolynomial.X 1]
  have hone : (exteriorPower.oneEquiv B2 discreteQuotient.omega).symm ω₀ =
      SourceDeRham.tgtGen discreteQuotient.quotient 1 fb := by
    apply Subtype.ext
    dsimp only [SourceDeRham.tgtGen]
    have hfun : (fun i : Fin 1 =>
        SourceDeRham.targetD discreteQuotient.quotient (fb i.succ)) =
        (fun _ => discreteQuotient.quotient
          (KaehlerDifferential.D ℚ B2 (MvPolynomial.X (1 : Fin 2) : B2))) :=
      funext fun i => by fin_cases i; rfl
    rw [coe_oneEquiv_symm_B2, hfun, Submodule.coe_smul, coe_ιMulti_one]
    simp [ω₀, fb, map_smul]
  rw [hone] at h0'
  change (1 : B2) ⊗ₜ[B2] RestrictScalars.addEquiv ℚ B2 _
      (E.deRhamDifferential 1 (SourceDeRham.tgtGen discreteQuotient.quotient 1 fb)) = 0 at h0'
  rw [hrule 1 fb] at h0'
  -- Step 3: Evaluate `det2Linear` on `1 ⊗ₜ (dX₀ ∧ dX₁)` to get `1 = 0`.
  have hres : SourceDeRham.tgtGenRes discreteQuotient.quotient 1 fb =
      exteriorPower.ιMulti B2 2
        ![discreteQuotient.quotient (KaehlerDifferential.D ℚ B2 (MvPolynomial.X (0 : Fin 2) : B2)),
          discreteQuotient.quotient
            (KaehlerDifferential.D ℚ B2 (MvPolynomial.X (1 : Fin 2) : B2))] := by
    dsimp only [SourceDeRham.tgtGenRes, SourceDeRham.targetD]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [show RestrictScalars.addEquiv ℚ B2 _
      (SourceDeRham.tgtGenRes discreteQuotient.quotient 1 fb) =
      SourceDeRham.tgtGenRes discreteQuotient.quotient 1 fb from rfl, hres] at h0'
  have hev := congrArg (TensorProduct.lift (LinearMap.lsmul B2 B2).flip ∘
    TensorProduct.map LinearMap.id
      (det2Linear : (⋀[B2]^2 discreteQuotient.omega) →ₗ[B2] B2)) h0'
  simp only [Function.comp_apply, map_zero, TensorProduct.map_tmul, LinearMap.id_apply,
    TensorProduct.lift.tmul, LinearMap.flip_apply, LinearMap.lsmul_apply, smul_eq_mul,
    mul_one] at hev
  change det2Linear (exteriorPower.ιMulti B2 2
      ![KaehlerDifferential.D ℚ B2 (MvPolynomial.X (0 : Fin 2) : B2),
        KaehlerDifferential.D ℚ B2 (MvPolynomial.X (1 : Fin 2) : B2)]) = 0 at hev
  rw [det2Linear_ιMulti, pderivForm_D, pderivForm_D, pderivForm_D, pderivForm_D,
    MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_self,
    MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
    MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)] at hev
  norm_num at hev

end MathlibExtTest.RingTheory.ContinuousDeRhamQuotientsComplete
