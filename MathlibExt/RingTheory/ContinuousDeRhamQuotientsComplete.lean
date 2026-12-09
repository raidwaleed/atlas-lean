/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.ContinuousDeRhamQuotients

import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Square zero of the actual continuous quotient coefficient differential

The differential in every degree is the completed public Stacks
`extendedConnection`, with the uniquely proved quotient differential.
This file proves its integrability implication: an integrable native
connection extends to a cochain complex (`∇² = 0` in every degree).

Source: Stacks Tags 07HY and 07I0; completed Atlas PR2245
`76de3f2665f9c44b06932f9861ee9aae65e04395`, AxiomMath/Stacks
`c496df0d9beea9deaeabcea8492605f9a0a2313b`, Apache 2.0.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

namespace WantedExt.RingTheory.ContinuousDeRhamQuotients

open MathlibExt.RingTheory.ContinuousDeRhamQuotients
open MathlibExt.DeRhamSource
open MathlibExt.DeRhamSource.Crystalline
open MathlibExt.DeRhamSource.Stacks.DeRham.DifferentialDescent
open scoped TensorProduct

section Helpers

universe u

variable {A B Omega : Type u}
  [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup Omega] [Module B Omega]

/-- Left exterior multiplication by a two-form, as a `B`-bilinear map
`⋀² Ω →ₗ[B] ⋀ᵖ Ω →ₗ[B] ⋀ᵖ⁺² Ω`. -/
private def wedge2 (p : ℕ) :
    (⋀[B]^2 Omega) →ₗ[B] (⋀[B]^p Omega) →ₗ[B] (⋀[B]^(p + 2) Omega) :=
  LinearMap.mk₂ B
    (fun α ω => ⟨(α : ExteriorAlgebra B Omega) * (ω : ExteriorAlgebra B Omega), by
      rw [add_comm]
      exact SetLike.mul_mem_graded α.2 ω.2⟩)
    (fun α₁ α₂ ω => Subtype.ext (by push_cast; rw [add_mul]))
    (fun c α ω => Subtype.ext (by push_cast; rw [smul_mul_assoc]))
    (fun α ω₁ ω₂ => Subtype.ext (by push_cast; rw [mul_add]))
    (fun c α ω => Subtype.ext (by push_cast; rw [mul_smul_comm]))

private lemma wedge2_coe (p : ℕ) (α : ⋀[B]^2 Omega) (ω : ⋀[B]^p Omega) :
    (wedge2 p α ω : ExteriorAlgebra B Omega) =
      (α : ExteriorAlgebra B Omega) * (ω : ExteriorAlgebra B Omega) :=
  rfl

private lemma coe_oneEquiv_symm (η : Omega) :
    ((exteriorPower.oneEquiv B Omega).symm η : ExteriorAlgebra B Omega) =
      ExteriorAlgebra.ι B η := by
  have h : (exteriorPower.oneEquiv B Omega).symm η =
      exteriorPower.ιMulti B 1 (fun _ => η) := by
    apply (exteriorPower.oneEquiv B Omega).injective
    simp [exteriorPower.oneEquiv]
  rw [h, coe_ιMulti_one]

/-- Associativity of left exterior multiplication:
`α ∧ (β ∧ ω) = (α ∧ β) ∧ ω` in `⋀ᵖ⁺² Ω`. -/
private lemma leftWedge_leftWedge (p : ℕ) (α β : Omega) (ω : ⋀[B]^p Omega) :
    leftWedge (p + 1) α (leftWedge p β ω) =
      wedge2 p (leftWedge 1 α ((exteriorPower.oneEquiv B Omega).symm β)) ω := by
  apply Subtype.ext
  rw [leftWedge_coe, leftWedge_coe, wedge2_coe, leftWedge_coe, coe_oneEquiv_symm, mul_assoc]

private lemma descendedDifferential_algebraMap_smul
    (dΩ : ∀ p, TgtA A B Omega p →ₗ[A] TgtA A B Omega (p + 1)) (p : ℕ) (a : A)
    (ω : ⋀[B]^p Omega) :
    descendedDifferential dΩ p (algebraMap A B a • ω) =
      algebraMap A B a • descendedDifferential dΩ p ω := by
  change RestrictScalars.addEquiv A B _
      (dΩ p ((RestrictScalars.addEquiv A B _).symm (algebraMap A B a • ω))) =
    algebraMap A B a • RestrictScalars.addEquiv A B _
      (dΩ p ((RestrictScalars.addEquiv A B _).symm ω))
  rw [RestrictScalars.addEquiv_symm_map_algebraMap_smul, map_smul,
    RestrictScalars.addEquiv_map_smul]

open Pointwise in
/-- Graded Leibniz rule for the descended de Rham differential on a wedge with a 1-form:
`d(η ∧ ω) = (d η) ∧ ω - η ∧ (d ω)`. -/
private lemma descendedDifferential_leftWedge
    (π : KaehlerDifferential A B →ₗ[B] Omega)
    (dΩ : ∀ p, TgtA A B Omega p →ₗ[A] TgtA A B Omega (p + 1))
    (hπ : Function.Surjective π) (hrule : SourceDeRham.SatisfiesRule π dΩ)
    (p : ℕ) (η : Omega) (ω : ⋀[B]^p Omega) :
    descendedDifferential dΩ (p + 1) (leftWedge p η ω) =
      wedge2 p (descendedDifferential dΩ 1 ((exteriorPower.oneEquiv B Omega).symm η)) ω -
        leftWedge (p + 1) η (descendedDifferential dΩ p ω) := by
  let : Module A Omega := Module.compHom Omega (algebraMap A B)
  have : IsScalarTower A B Omega := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  -- First reduce `η` to generators `f • targetD π b` using `targetD_span`.
  have hη_mem : η ∈ Submodule.span A
      (Set.range fun fb : B × B => fb.1 • SourceDeRham.targetD π fb.2) := by
    have hset : (Set.univ : Set B) • Set.range (SourceDeRham.targetD π) =
        Set.range fun fb : B × B => fb.1 • SourceDeRham.targetD π fb.2 := by
      ext x
      simp only [Set.mem_smul, Set.mem_univ, true_and, Set.mem_range, Prod.exists]
      constructor
      · rintro ⟨f, _, ⟨b, rfl⟩, rfl⟩; exact ⟨f, b, rfl⟩
      · rintro ⟨f, b, rfl⟩; exact ⟨f, _, ⟨b, rfl⟩, rfl⟩
    rw [← hset, Submodule.span_smul_of_span_eq_top Submodule.span_univ,
      targetD_span π hπ, Submodule.restrictScalars_top]
    exact Submodule.mem_top
  -- Next, prove for fixed `ω` by `A`-span induction on `η`, and on each generator `f • d b`
  -- by `A`-span induction on `ω` over `c 0 • ιMulti (targetD π ∘ c ∘ succ)`.
  have h_gen : ∀ (f b : B) (ω : ⋀[B]^p Omega),
      descendedDifferential dΩ (p + 1) (leftWedge p (f • SourceDeRham.targetD π b) ω) =
        wedge2 p (descendedDifferential dΩ 1
          ((exteriorPower.oneEquiv B Omega).symm (f • SourceDeRham.targetD π b))) ω -
          leftWedge (p + 1) (f • SourceDeRham.targetD π b) (descendedDifferential dΩ p ω) := by
    intro f b ω
    have hω_mem : ω ∈ Submodule.span A
        (Set.range fun c : Fin (p + 1) → B =>
          c 0 • exteriorPower.ιMulti B p fun i => SourceDeRham.targetD π (c i.succ)) := by
      rw [span_range_smul_ιMulti_eq_top (R := A) (SourceDeRham.targetD π) (targetD_span π hπ) p]
      exact Submodule.mem_top
    induction hω_mem using Submodule.span_induction with
    | mem v hv =>
        obtain ⟨c, rfl⟩ := hv
        -- Express `leftWedge p (f • d b) (tgtGen π p c)` as `tgtGen π (p + 1) c'`.
        let c' : Fin (p + 2) → B := Fin.cons (f * c 0) (Fin.cons b (fun i => c i.succ))
        let fb : Fin 2 → B := ![f, b]
        have h_lhs_in : leftWedge p (f • SourceDeRham.targetD π b) (SourceDeRham.tgtGen π p c) =
            SourceDeRham.tgtGen π (p + 1) c' := by
          dsimp only [SourceDeRham.tgtGen]
          rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm (c 0) f,
            leftWedge_ιMulti]
          congr 1
          congr 1
          funext i
          cases i using Fin.cases <;> simp [c']
        have hfb_fun : (fun i : Fin 1 => SourceDeRham.targetD π (fb i.succ)) =
            (fun _ => SourceDeRham.targetD π b) :=
          funext fun i => by fin_cases i; rfl
        have h_one_in : (exteriorPower.oneEquiv B Omega).symm (f • SourceDeRham.targetD π b) =
            SourceDeRham.tgtGen π 1 fb := by
          apply Subtype.ext
          dsimp only [SourceDeRham.tgtGen]
          rw [coe_oneEquiv_symm, hfb_fun, Submodule.coe_smul, coe_ιMulti_one]
          simp [fb, map_smul]
        have hd_lhs : descendedDifferential dΩ (p + 1) (SourceDeRham.tgtGen π (p + 1) c') =
            SourceDeRham.tgtGenRes π (p + 1) c' := by
          change RestrictScalars.addEquiv A B _ (dΩ (p + 1) (SourceDeRham.tgtGen π (p + 1) c')) = _
          rw [hrule (p + 1) c']
          rfl
        have hd_one : descendedDifferential dΩ 1 (SourceDeRham.tgtGen π 1 fb) =
            SourceDeRham.tgtGenRes π 1 fb := by
          change RestrictScalars.addEquiv A B _ (dΩ 1 (SourceDeRham.tgtGen π 1 fb)) = _
          rw [hrule 1 fb]
          rfl
        have hd_ω : descendedDifferential dΩ p (SourceDeRham.tgtGen π p c) =
            SourceDeRham.tgtGenRes π p c := by
          change RestrictScalars.addEquiv A B _ (dΩ p (SourceDeRham.tgtGen π p c)) = _
          rw [hrule p c]
          rfl
        change descendedDifferential dΩ (p + 1)
            (leftWedge p (f • SourceDeRham.targetD π b) (SourceDeRham.tgtGen π p c)) =
          wedge2 p (descendedDifferential dΩ 1
            ((exteriorPower.oneEquiv B Omega).symm (f • SourceDeRham.targetD π b)))
            (SourceDeRham.tgtGen π p c) -
          leftWedge (p + 1) (f • SourceDeRham.targetD π b)
            (descendedDifferential dΩ p (SourceDeRham.tgtGen π p c))
        rw [h_lhs_in, h_one_in, hd_lhs, hd_one, hd_ω]
        apply Subtype.ext
        rw [Submodule.coe_sub, wedge2_coe, leftWedge_coe]
        dsimp only [SourceDeRham.tgtGenRes, SourceDeRham.tgtGen]
        rw [coe_ιMulti_succ, coe_ιMulti_succ, coe_ιMulti_succ, coe_ιMulti_succ, coe_ιMulti_succ,
          Submodule.coe_smul]
        have hzero0 : (exteriorPower.ιMulti B 0 (fun i => SourceDeRham.targetD π (fb i.succ.succ)) :
            ExteriorAlgebra B Omega) = 1 := by
          rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
          simp
        rw [hzero0, mul_one]
        simp only [c', fb, Fin.cons_zero, Fin.cons_succ, Matrix.cons_val_zero]
        have hleib : SourceDeRham.targetD π (f * c 0) =
            f • SourceDeRham.targetD π (c 0) + c 0 • SourceDeRham.targetD π f := by
          simp only [SourceDeRham.targetD, Derivation.leibniz, map_add, map_smul]
        rw [hleib, map_add, map_smul, map_smul, map_smul]
        have hswap : ExteriorAlgebra.ι B (SourceDeRham.targetD π (c 0)) *
            ExteriorAlgebra.ι B (SourceDeRham.targetD π b) =
            -(ExteriorAlgebra.ι B (SourceDeRham.targetD π b) *
              ExteriorAlgebra.ι B (SourceDeRham.targetD π (c 0))) :=
          eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
        set tail : ExteriorAlgebra B Omega :=
          (exteriorPower.ιMulti B p fun i => SourceDeRham.targetD π (c i.succ) :
            ExteriorAlgebra B Omega)
        set df : ExteriorAlgebra B Omega := ExteriorAlgebra.ι B (SourceDeRham.targetD π f)
        set db : ExteriorAlgebra B Omega := ExteriorAlgebra.ι B (SourceDeRham.targetD π b)
        set dc0 : ExteriorAlgebra B Omega := ExteriorAlgebra.ι B (SourceDeRham.targetD π (c 0))
        calc
          (f • dc0 + c 0 • df) * (db * tail)
              = f • ((dc0 * db) * tail) + c 0 • ((df * db) * tail) := by
                rw [add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_assoc]
          _ = f • (-(db * dc0) * tail) + (df * db) * (c 0 • tail) := by
                rw [hswap, mul_smul_comm]
          _ = (df * db) * (c 0 • tail) - (f • db) * (dc0 * tail) := by
                rw [neg_mul, smul_neg, smul_mul_assoc, mul_assoc, sub_eq_add_neg, add_comm]
    | zero => simp
    | add v w _ _ ihv ihw =>
        simp only [map_add, ihv, ihw]
        abel
    | smul a v _ ih =>
        have hsmul_v : a • v = algebraMap A B a • v :=
          (IsScalarTower.algebraMap_smul B a v).symm
        have h1 : descendedDifferential dΩ (p + 1)
            (leftWedge p (f • SourceDeRham.targetD π b) (a • v)) =
            algebraMap A B a • descendedDifferential dΩ (p + 1)
              (leftWedge p (f • SourceDeRham.targetD π b) v) := by
          rw [hsmul_v, map_smul]
          exact descendedDifferential_algebraMap_smul dΩ (p + 1) a _
        have h2 : descendedDifferential dΩ p (a • v) =
            algebraMap A B a • descendedDifferential dΩ p v := by
          rw [hsmul_v]
          exact descendedDifferential_algebraMap_smul dΩ p a v
        rw [h1, h2, ih]
        rw [hsmul_v, LinearMap.map_smul (wedge2 p _),
          LinearMap.map_smul (leftWedge (p + 1) _), smul_sub]
  -- Now finish by `A`-span induction on `η`.
  induction hη_mem using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨⟨f, b⟩, rfl⟩ := hx
      exact h_gen f b ω
  | zero => simp
  | add x y _ _ ihx ihy =>
      simp only [map_add, LinearMap.add_apply, ihx, ihy]
      abel
  | smul a x _ ih =>
      have hsmul_x : a • x = algebraMap A B a • x :=
        (IsScalarTower.algebraMap_smul B a x).symm
      have h1 : descendedDifferential dΩ (p + 1) (leftWedge p (a • x) ω) =
          algebraMap A B a • descendedDifferential dΩ (p + 1) (leftWedge p x ω) := by
        rw [hsmul_x, map_smul, LinearMap.smul_apply]
        exact descendedDifferential_algebraMap_smul dΩ (p + 1) a _
      have h2 : descendedDifferential dΩ 1 ((exteriorPower.oneEquiv B Omega).symm (a • x)) =
          algebraMap A B a •
            descendedDifferential dΩ 1 ((exteriorPower.oneEquiv B Omega).symm x) := by
        rw [hsmul_x, map_smul]
        exact descendedDifferential_algebraMap_smul dΩ 1 a _
      rw [h1, h2, ih, hsmul_x, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
        smul_sub]

end Helpers

universe u

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
  [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalRing A] [IsTopologicalRing B]
  (Q : ContinuousQuotient A B) (M : Type u) [AddCommGroup M] [Module B M]
  (nabla : Q.NativeConnection M)

omit [TopologicalSpace A] [IsTopologicalRing A] [IsTopologicalRing B] in
/-- **Extended connection square zero (`∇² = 0`) on continuous de Rham quotients.**
An integrable native connection on a continuous quotient `Q` extends to a cochain complex:
`∇_{n+1} ∘ ∇_n = 0` in every degree `n : ℕ`. -/
public theorem extendedConnectionSquareZero (h : Q.IsIntegrable M nabla) :
    Q.ExtensionSquareZero M nabla := by
  intro n
  let E := Q.extended M nabla
  let dΩ := E.deRhamDifferential
  have hrule : SourceDeRham.SatisfiesRule Q.quotient dΩ :=
    (Classical.choose_spec (exists_unique_quotient_deRhamDifferential (sourceDeRham A B)
      Q.quotient Q.surjective Q.generation)).2.1
  have hdΩ_sq : ∀ p (ω : ⋀[B]^p Q.omega),
      descendedDifferential dΩ (p + 1) (descendedDifferential dΩ p ω) = 0 := by
    intro p ω
    change RestrictScalars.addEquiv A B _
        (dΩ (p + 1) (dΩ p ((RestrictScalars.addEquiv A B _).symm ω))) = 0
    rw [← LinearMap.comp_apply, E.deRhamDifferential_comp_self p, LinearMap.zero_apply, map_zero]
  -- Key identity relating `∇_{n+1}(t ∧ ω) + t ∧ (d ω)` to `(∇_1 t) ∧ ω` for `t : M ⊗[B] Q.omega`.
  have hcurv : ∀ (t : M ⊗[B] Q.omega) (ω : ⋀[B]^n Q.omega),
      RestrictScalars.addEquiv A B _ (E.toLinearMap (n + 1)
        ((RestrictScalars.addEquiv A B _).symm
          (TensorProduct.map LinearMap.id ((leftWedge n).flip ω) t))) +
        TensorProduct.map LinearMap.id
          ((leftWedge (n + 1)).flip (descendedDifferential dΩ n ω)) t =
      TensorProduct.map LinearMap.id ((wedge2 n).flip ω)
        (RestrictScalars.addEquiv A B _ (E.toLinearMap 1
          ((RestrictScalars.addEquiv A B _).symm
            (TensorProduct.map LinearMap.id
              (exteriorPower.oneEquiv B Q.omega).symm.toLinearMap t)))) := by
    intro t ω
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ ih₁ ih₂ =>
        simp only [map_add]
        rw [← ih₁, ← ih₂]
        abel
    | tmul m η =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.flip_apply,
          LinearEquiv.coe_toLinearMap]
        have hm1 := E.map_tmul (n + 1) m (leftWedge n η ω)
        have hm2 := E.map_tmul 1 m ((exteriorPower.oneEquiv B Q.omega).symm η)
        change RestrictScalars.addEquiv A B _
            (E.toLinearMap (n + 1) (m ⊗ₜ[B] leftWedge n η ω)) +
            m ⊗ₜ[B] leftWedge (n + 1) η (descendedDifferential dΩ n ω) =
          TensorProduct.map LinearMap.id ((wedge2 n).flip ω)
            (RestrictScalars.addEquiv A B _
              (E.toLinearMap 1 (m ⊗ₜ[B] (exteriorPower.oneEquiv B Q.omega).symm η)))
        have hcomp_lw : ((wedge2 n).flip ω).comp
            ((leftWedge 1).flip ((exteriorPower.oneEquiv B Q.omega).symm η)) =
            (leftWedge (n + 1)).flip (leftWedge n η ω) := by
          ext α
          simp only [LinearMap.comp_apply, LinearMap.flip_apply]
          exact congrArg Subtype.val (leftWedge_leftWedge n α η ω).symm
        have hmap_comp :
            TensorProduct.map LinearMap.id ((wedge2 n).flip ω)
              (TensorProduct.map LinearMap.id
                ((leftWedge 1).flip ((exteriorPower.oneEquiv B Q.omega).symm η)) (nabla m)) =
            TensorProduct.map LinearMap.id ((leftWedge (n + 1)).flip (leftWedge n η ω))
              (nabla m) := by
          rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp, hcomp_lw]
        rw [hm1, hm2, map_add, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.flip_apply,
          hmap_comp]
        have hleib := descendedDifferential_leftWedge Q.quotient dΩ Q.surjective hrule n η ω
        change TensorProduct.map LinearMap.id ((leftWedge (n + 1)).flip (leftWedge n η ω))
            (nabla m) +
            m ⊗ₜ[B] descendedDifferential dΩ (n + 1) (leftWedge n η ω) +
            m ⊗ₜ[B] leftWedge (n + 1) η (descendedDifferential dΩ n ω) =
          TensorProduct.map LinearMap.id ((leftWedge (n + 1)).flip (leftWedge n η ω))
            (nabla m) +
            m ⊗ₜ[B] wedge2 n
              (descendedDifferential dΩ 1 ((exteriorPower.oneEquiv B Q.omega).symm η)) ω
        rw [hleib, TensorProduct.tmul_sub]
        abel
  -- Prove `E.toLinearMap (n + 1) (E.toLinearMap n x) = 0` by `TensorProduct.inductionOn`.
  ext x
  apply (RestrictScalars.addEquiv A B _).injective
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero]
  let y : M ⊗[B] (⋀[B]^n Q.omega) := RestrictScalars.addEquiv A B _ x
  have hx : x = (RestrictScalars.addEquiv A B _).symm y := by simp [y]
  rw [hx]
  induction y using TensorProduct.inductionOn with
  | add y₁ y₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, add_zero]
  | tmul m ω =>
      have h1 : RestrictScalars.addEquiv A B _
          (E.toLinearMap n ((RestrictScalars.addEquiv A B _).symm (m ⊗ₜ[B] ω))) =
          TensorProduct.map LinearMap.id ((leftWedge n).flip ω) (nabla m) +
            m ⊗ₜ[B] descendedDifferential dΩ n ω := E.map_tmul n m ω
      have h1' : E.toLinearMap n ((RestrictScalars.addEquiv A B _).symm (m ⊗ₜ[B] ω)) =
          (RestrictScalars.addEquiv A B _).symm
            (TensorProduct.map LinearMap.id ((leftWedge n).flip ω) (nabla m)) +
          (RestrictScalars.addEquiv A B _).symm (m ⊗ₜ[B] descendedDifferential dΩ n ω) := by
        apply (RestrictScalars.addEquiv A B _).injective
        simpa only [map_add, AddEquiv.apply_symm_apply] using h1
      rw [h1', map_add, map_add]
      have h2 : RestrictScalars.addEquiv A B _
          (E.toLinearMap (n + 1)
            ((RestrictScalars.addEquiv A B _).symm (m ⊗ₜ[B] descendedDifferential dΩ n ω))) =
          TensorProduct.map LinearMap.id
            ((leftWedge (n + 1)).flip (descendedDifferential dΩ n ω)) (nabla m) +
            m ⊗ₜ[B] descendedDifferential dΩ (n + 1) (descendedDifferential dΩ n ω) :=
        E.map_tmul (n + 1) m (descendedDifferential dΩ n ω)
      rw [h2, hdΩ_sq n ω, TensorProduct.tmul_zero, add_zero, hcurv (nabla m) ω]
      have hint := h.comp_eq_zero m
      change E.toLinearMap 1
        ((RestrictScalars.addEquiv A B _).symm
          (TensorProduct.map LinearMap.id
            (exteriorPower.oneEquiv B Q.omega).symm.toLinearMap (nabla m))) = 0 at hint
      rw [hint, map_zero, map_zero]

end WantedExt.RingTheory.ContinuousDeRhamQuotients
