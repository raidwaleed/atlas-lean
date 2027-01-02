/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicPermutationBundle.LocalTriviality
public import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# The torsor-pullback frame

For a finite constant `H`-torsor `P` over a smooth quotient over a field `k` and an action
`r : H →* Equiv.Perm (Fin n)`, evaluation identifies the torsor pullback of the invariant
module with the free sheaf on `Fin n`.
-/

set_option autoImplicit false
noncomputable section

open _root_.CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry.MotivicFinitePermutationModels
open MathlibExt.AlgebraicGeometry.GenericSectionMaps
open MathlibExt.AlgebraicGeometry.CurveVectorBundles (trivialBundle)
namespace MotivicPermutationDescent

variable {k H : Type} [Field k] [Group H] [Finite H] [C : ConstantGroupGeometry (k := k) (H := H)]
  (P : FreeQuotient (k := k) (H := H)) {n : ℕ} (r : H →* Equiv.Perm (Fin n))
  {N : P.total.scheme.left.Modules}

private abbrev push (N : P.total.scheme.left.Modules) := (Scheme.Modules.pushforward
    P.projection.left).obj N
private abbrev func (g : invariantModule P r ⟶ push P N) (U : P.base.scheme.left.Opens)
    (hU : IsAffineOpen U) :
    (Fin n → upstairs P U) →ₗ[upstairs P U] Γ(N, V P U) := by
  let ab := (P.projection.left.app U).hom.toAlgebra
  let am := Module.compHom Γ(N, V P U) ab.algebraMap
  have tw : IsScalarTower (downstairs P U) (upstairs P U) Γ(N, V P U) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let L : sections P r U →ₗ[downstairs P U] Γ(N, V P U) := (g.val.app (op U)).hom
  exact (coords_baseChange P r U hU).lift L

private lemma func_spec (g : invariantModule P r ⟶ push P N) (U : P.base.scheme.left.Opens)
    (hU : IsAffineOpen U)
    (s : sections P r U) : func P r g U hU (coords P r U s) = g.app U s := by
  let ab := (P.projection.left.app U).hom.toAlgebra
  let am := Module.compHom Γ(N, V P U) ab.algebraMap
  have tw : IsScalarTower (downstairs P U) (upstairs P U) Γ(N, V P U) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let L : sections P r U →ₗ[downstairs P U] Γ(N, V P U) := (g.val.app (op U)).hom
  exact (coords_baseChange P r U hU).lift_eq L s

private lemma func_res (g : invariantModule P r ⟶ push P N) {U W : P.base.scheme.left.Opens}
    (i : W ⟶ U)
    (hU : IsAffineOpen U) (hW : IsAffineOpen W) (v : Fin n → upstairs P U) :
    N.presheaf.map ((TopologicalSpace.Opens.map P.projection.left.base).map i).op
      (func P r g U hU v) =
      func P r g W hW (fun j ↦ P.total.scheme.left.presheaf.map
        ((TopologicalSpace.Opens.map P.projection.left.base).map i).op (v j)) := by
  let a := (TopologicalSpace.Opens.map P.projection.left.base).map i
  let t := P.total.scheme.left.presheaf.map a.op
  let ab := (P.projection.left.app U).hom.toAlgebra
  let bd := t.hom.toAlgebra
  let bn := Module.compHom Γ(N, V P W) t.hom
  let bdn : IsScalarTower (upstairs P U) (upstairs P W) Γ(N, V P W) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let m₁ := (moduleRes N a).comp (func P r g U hU)
  let m₂ := ((func P r g W hW).restrictScalars (upstairs P U)).comp
    ((Algebra.linearMap (upstairs P U) (upstairs P W)).compLeft (Fin n))
  suffices m₁ = m₂ from LinearMap.congr_fun this v
  apply (coords_baseChange P r U hU).algHom_ext
  intro s
  change N.presheaf.map a.op (func P r g U hU (coords P r U s)) =
    func P r g W hW (fun j ↦ t (coords P r U s j))
  have nat (j : Fin n) : t (coords P r U s j) = coords P r W
    ((invariantModule P r).presheaf.map i.op s) j :=
    (PresheafOfModules.naturality_apply (invariantCoordinate P r j).val i.op s).symm
  rw [funext nat, func_spec, func_spec]
  exact (PresheafOfModules.naturality_apply g.val i.op s).symm

private lemma glueColumn (g : invariantModule P r ⟶ push P N) (j : Fin n) :
    ∃! s : Γ(N, ⊤), ∀ (U : P.base.scheme.left.Opens) (hU : IsAffineOpen U),
      N.presheaf.map (homOfLE (le_top : V P U ≤ ⊤)).op s = func P r g U hU (Pi.single j 1) := by
  let E := push P N
  let Sh : TopCat.Sheaf Ab P.base.scheme.left := ⟨E.presheaf, E.isSheaf⟩
  let A := P.base.scheme.left.affineOpens
  let v (i : A) : Γ(E, i.val) := func P r g i.val i.property (Pi.single j 1)
  have compat : TopCat.Presheaf.IsCompatible Sh.obj (fun i : A ↦ i.val) v := by
    intro a b
    have hab : IsAffineOpen (a.val ⊓ b.val) := (isAffineHom_diagonal_iff
      (f := P.base.scheme.hom)).mp
      (inferInstance : IsAffineHom (pullback.diagonal P.base.scheme.hom))
      ⊤ (isAffineOpen_top _) a.val le_top b.val le_top a.property b.property
    have hr (U : A) (i : a.val ⊓ b.val ⟶ U.val) : E.presheaf.map i.op (v U) =
        func P r g _ hab (Pi.single j 1) := by
      refine (func_res P r g i U.property hab _).trans ?_
      apply congrArg (func P r g _ hab)
      funext l
      by_cases e : l = j <;> simp [e]
    exact (hr a (homOfLE inf_le_left)).trans (hr b (homOfLE inf_le_right)).symm
  obtain ⟨s, hs, hu⟩ := Sh.existsUnique_gluing' (fun i : A ↦ i.val) ⊤ (fun _ ↦ homOfLE le_top)
    (iSup_affineOpens_eq_top P.base.scheme.left).ge v compat
  exact ⟨s, fun U hU ↦ hs ⟨U, hU⟩, fun s' h ↦ hu s' fun U ↦ h U.val U.property⟩

end MotivicPermutationDescent

open _root_.CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry.MotivicFinitePermutationModels
open MathlibExt.AlgebraicGeometry.GenericSectionMaps
namespace MotivicPermutationDescent

/-- Evaluating a finite sum of sheaf morphisms is pointwise addition. -/
public lemma app_sum {X : Scheme.{0}} {M N : X.Modules} {I : Type} [Fintype I] (t : I → (M ⟶ N))
    (U : X.Opens) (x : Γ(M, U)) : (∑ i, t i).app U x = ∑ i, (t i).app U x := by
  let F : X.Modules ⥤ _ := SheafOfModules.evaluation X.ringCatSheaf (op U)
  have addF : F.Additive := ⟨rfl⟩
  change (F.map (∑ i, t i)).hom x = ∑ i, (F.map (t i)).hom x
  rw [F.map_sum, ModuleCat.hom_sum]
  exact LinearMap.sum_apply Finset.univ (fun i ↦ (F.map (t i)).hom) (show F.obj M from x)

variable {k H : Type} [Field k] [Group H] [C : ConstantGroupGeometry (k := k) (H := H)]
  (P : FreeQuotient (k := k) (H := H)) {n : ℕ} (r : H →* Equiv.Perm
    (Fin n)) {N : P.total.scheme.left.Modules}

private abbrev forward (l : trivialBundle P.total.scheme.left n ⟶ N) :
    invariantModule P r ⟶ push P N :=
  (Scheme.Modules.pullbackPushforwardAdjunction P.projection.left).homEquiv _ _ (frameMap P r ≫ l)

/-- Let `P` be a torsor under the constant group scheme of a group `H` over a smooth quotient over a
field `k`, and let `N` be a module sheaf on its total space. A morphism from the trivial bundle of
rank `n` to `N` amounts to `n` global sections of `N`, its values on the standard frame. -/
private def columns : (trivialBundle P.total.scheme.left n ⟶ N) ≃ (Fin n → Γ(N, ⊤)) :=
  let T := Over.mk P.total.scheme.left.toSpecΓ
  N.freeHomEquiv.trans (Equiv.piCongrRight fun _ ↦ N.unitHomEquiv.symm.trans
    ⟨homSection T, sectionHom T N, sectionHom_homSection T N, homSection_sectionHom T N⟩)

/-- Let `P` be a torsor under the constant group scheme of a group `H` over a smooth quotient over a
field `k`, let `l` be a morphism from the trivial bundle of rank `n` to a module sheaf `N` on its
total space, and let `U` be an open of the quotient. This linear map sends `n` functions on the
preimage of `U` to the combination, with these coefficients, of the values of `l` on the standard
frame restricted to that preimage. -/
private abbrev colMap (l : trivialBundle P.total.scheme.left n ⟶ N)
    (U : P.base.scheme.left.Opens) :
    (Fin n → upstairs P U) →ₗ[upstairs P U] Γ(N, V P U) :=
  Fintype.linearCombination (upstairs P U) fun j ↦
    N.presheaf.map (homOfLE (le_top : V P U ≤ ⊤)).op (columns P l j)

private lemma forward_app (l : trivialBundle P.total.scheme.left n ⟶ N)
    (U : P.base.scheme.left.Opens) (s : sections P r U) :
    (forward P r l).app U s = colMap P l U (coords P r U s) := by
  let p := P.projection.left
  let A := Scheme.Modules.pullbackPushforwardAdjunction p
  have eqn : forward P r l = ∑ i, invariantCoordinate P r i ≫
      (Scheme.Modules.pushforward p).map (SheafOfModules.ιFree i ≫ l) := by
    have hf : frameMap P r ≫ l = ∑ i, evaluation P r i ≫ SheafOfModules.ιFree i ≫ l :=
      (Preadditive.sum_comp (C := P.total.scheme.left.Modules) _
        (fun i ↦ evaluation P r i ≫ SheafOfModules.ιFree i) l).trans
          (Finset.sum_congr rfl fun _ _ ↦ Category.assoc ..)
    rw [forward, hf, ← Adjunction.homAddEquiv_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine (A.homEquiv_naturality_right (evaluation P r i) _).trans ?_
    exact congrArg (· ≫ _) (A.homEquiv _ _ |>.apply_symm_apply (invariantCoordinate P r i))
  rw [eqn, app_sum, Fintype.linearCombination_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let c : Scheme.Modules.Hom _ N := SheafOfModules.ιFree j ≫ l
  have hc : columns P l j = c.app ⊤ (1 : Γ(P.total.scheme.left, ⊤)) :=
    congrArg (homSection (Over.mk P.total.scheme.left.toSpecΓ))
      (SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply l j)
  have hr : N.presheaf.map (homOfLE (le_top : V P U ≤ ⊤)).op (columns P l j) =
      c.app (V P U) (1 : upstairs P U) :=
    hc ▸ (N.unitHomEquiv c).property (homOfLE (le_top : V P U ≤ ⊤)).op
  rw [hr]
  exact (congrArg (c.app (V P U)) (mul_one (coords P r U s j)).symm).trans
    (Scheme.Modules.Hom.app_smul c (coords P r U s j) (1 : upstairs P U))

variable [Finite H]

private lemma func_forward (l : trivialBundle P.total.scheme.left n ⟶ N)
    (U : P.base.scheme.left.Opens)
    (hU : IsAffineOpen U) :
    func P r (forward P r l) U hU = colMap P l U := by
  let ab := (P.projection.left.app U).hom.toAlgebra
  apply (coords_baseChange P r U hU).algHom_ext
  intro s
  exact (func_spec P r _ U hU s).trans (forward_app P r l U s)

end MotivicPermutationDescent

open _root_.CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry.MotivicFinitePermutationModels
open MathlibExt.AlgebraicGeometry.GenericSectionMaps
namespace MotivicPermutationDescent

/-- Maps of module sheaves are determined by their values on affine opens. -/
public lemma affine_hom_ext {X : Scheme.{0}} {M N : X.Modules} {f g : M ⟶ N}
    (h : ∀ U : X.Opens, IsAffineOpen U → ∀ s : Γ(M, U), f.app U s = g.app U s) : f = g := by
  apply (Scheme.Modules.toPresheaf X).map_injective
  exact TopCat.Sheaf.hom_ext (B := fun U : X.affineOpens ↦ U.val) M.presheaf ⟨N.presheaf, N.isSheaf⟩
    (by rw [Subtype.range_coe]; exact X.isBasis_affineOpens)
    fun U ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext (h U.val U.property))

variable {k H : Type} [Field k] [Group H] [Finite H] [C : ConstantGroupGeometry (k := k) (H := H)]
  (P : FreeQuotient (k := k) (H := H)) {n : ℕ} (r : H →* Equiv.Perm
    (Fin n)) {N : P.total.scheme.left.Modules}

/-- Let `P` be a torsor under the constant group scheme of a finite group `H` over a smooth quotient
over a field `k`, let `r` be a homomorphism from `H` to the permutations of `Fin n`, and let `N` be
a module sheaf on the total space. Let `l` be a morphism from the trivial bundle of rank `n` to `N`,
and `g` one from the invariant module to the pushforward of `N`. The adjoint of the frame map
followed by `l` is `g` exactly when, for each `j` and each affine open `U` of the quotient, the
value of `l` on the `j`-th frame section restricts on the preimage of `U` to the value at the `j`-th
unit vector of the linear map induced by `g`. -/
private lemma forward_eq_iff (g : invariantModule P r ⟶ push P N)
    (l : trivialBundle P.total.scheme.left n ⟶ N) :
    forward P r l = g ↔ ∀ j (U : P.base.scheme.left.Opens) (hU : IsAffineOpen U),
      N.presheaf.map (homOfLE (le_top : V P U ≤ ⊤)).op (columns P l j) =
        func P r g U hU (Pi.single j 1) := by
  constructor
  · rintro rfl j U hU
    rw [func_forward, Fintype.linearCombination_apply_single, one_smul]
  · refine fun h ↦ affine_hom_ext fun U hU m ↦ ?_
    have e : colMap P l U = func P r g U hU := (Pi.basisFun (upstairs P U) (Fin n)).ext fun j ↦ by
      rw [Pi.basisFun_apply, Fintype.linearCombination_apply_single, one_smul, h]
    rw [forward_app, e]
    exact func_spec P r g U hU m

/-- The canonical evaluation map trivializes the invariant module on the torsor. -/
public theorem frame_iso : IsIso (frameMap P r) := by
  apply isIso_of_coyoneda_map_bijective
  intro N
  let e := (Scheme.Modules.pullbackPushforwardAdjunction P.projection.left).homEquiv
    (invariantModule P r) N
  refine (e.bijective.of_comp_iff' _).mp (Function.bijective_iff_existsUnique _ |>.mpr fun g ↦ ?_)
  choose s hs hu using glueColumn P r g
  refine ⟨(columns P).symm s, (forward_eq_iff P r g _).mpr (by simpa using hs), fun l hl ↦ ?_⟩
  exact (columns P).eq_symm_apply.mpr (funext fun j ↦ hu j _ ((forward_eq_iff P r g l).mp hl j))

end MotivicPermutationDescent
