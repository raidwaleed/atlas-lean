/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModuleUniversalConeModels
public import MathlibExt.CategoryTheory.DGModuleCone

/-!
# Maps of DG module cones from homotopy-commutative squares

At each object, descend into the target mapping cone using the column with entries `a` and `h`
and the column with entries `0` and `b`. The boundary of `h` cancels the contribution of `a`
to the first column's differential. Transport the resulting map by the two given cone models.
-/

noncomputable section

open CategoryTheory MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGModuleUniversalConeModels
open CochainComplex CochainComplex.HomComplex

universe u

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.CategoryTheory.DGDiagramConeMap

variable {k : Type u} [Field k] {C : DGCat k} {M N M' N' : RightModule k C}
    (f : M ⟶ N) (g : M' ⟶ N') (Q : ModuleConeModel f) (Q' : ModuleConeModel g)
    (a : M ⟶ M') (b : N ⟶ N') (h : DGHom k (-1) M N')
    (boundary : dgDifferential k (-1) h = moduleCycle (f ≫ b) - moduleCycle (a ≫ g))

private def column (x : Cᵒᵖ) :
    Cochain (M.toEnrichedFunctor.obj x) (mappingCone (moduleComponent g x)) (-1) :=
  (Cochain.ofHom (moduleComponent a x)).comp (mappingCone.inl (moduleComponent g x)) (zero_add _) +
    (DGFunctor.dgApp k (-1) x h : Cochain _ _ (-1)).comp
      (Cochain.ofHom (mappingCone.inr (moduleComponent g x))) (add_zero _)

private lemma column_v (x : Cᵒᵖ) (r : ℤ) :
    (column g a h x).v (r + 1) r (by omega) =
      (moduleComponent a x).f (r + 1) ≫
        (mappingCone.inl (moduleComponent g x)).v (r + 1) r (by omega) +
      (DGFunctor.dgApp k (-1) x h : Cochain _ _ (-1)).v (r + 1) r (by omega) ≫
        (mappingCone.inr (moduleComponent g x)).f r := by
  rw [column, Cochain.add_v,
    Cochain.comp_v _ _ _ (r + 1) (r + 1) r (add_zero _) (by omega),
    Cochain.comp_v _ _ _ (r + 1) r r (by omega) (add_zero _),
    Cochain.ofHom_v (moduleComponent a x), Cochain.ofHom_v (mappingCone.inr (moduleComponent g x))]

include boundary in
private lemma column_boundary (x : Cᵒᵖ) : δ (-1) 0 (column g a h x) =
    Cochain.ofHom (moduleComponent f x ≫ moduleComponent b x ≫
      mappingCone.inr (moduleComponent g x)) := by
  have eval (s : M ⟶ N') : (DGFunctor.dgApp k 0 x (moduleCycle s) : Cochain _ _ 0) =
      Cochain.ofHom (moduleComponent s x) := by
    refine Cochain.ext₀ _ _ fun i => ?_
    rw [Cochain.ofHom_v, moduleComponent_f, moduleCycle, DGFunctor.dgApp_homEquivDGCycles_apply,
      DGNatTrans.dgApp_eq_dgClosedHom]
  have hd : δ (-1) 0 (DGFunctor.dgApp k (-1) x h : Cochain _ _ (-1)) =
      Cochain.ofHom (moduleComponent f x ≫ moduleComponent b x) -
      Cochain.ofHom (moduleComponent a x ≫ moduleComponent g x) := by
    have e := DGFunctor.dgApp_dgDifferential k h x
    rw [dgDifferential_linearHomComplex] at e
    refine e.symm.trans ?_
    rw [boundary, map_sub, ← moduleComponent_comp, ← moduleComponent_comp]
    exact congrArg₂ (· - ·) (eval (f ≫ b)) (eval (a ≫ g))
  rw [column, δ_add, δ_ofHom_comp, δ_comp_ofHom, mappingCone.δ_inl, hd,
    Cochain.sub_comp, ← Cochain.ofHom_comp, ← Cochain.ofHom_comp, ← Cochain.ofHom_comp,
    Category.assoc, Category.assoc, add_sub_cancel]

private def matrix
    (boundary : dgDifferential k (-1) h = moduleCycle (f ≫ b) - moduleCycle (a ≫ g)) (x : Cᵒᵖ) :=
  mappingCone.desc (moduleComponent f x) (column g a h x)
    (moduleComponent b x ≫ mappingCone.inr (moduleComponent g x))
    (column_boundary f g a b h boundary x)

private def component
    (boundary : dgDifferential k (-1) h = moduleCycle (f ≫ b) - moduleCycle (a ≫ g)) (x : Cᵒᵖ) :
    Q.module.toEnrichedFunctor.obj x ⟶ Q'.module.toEnrichedFunctor.obj x :=
  (Q.valueIso x).hom ≫ matrix f g a b h boundary x ≫ (Q'.valueIso x).inv

@[reassoc]
private lemma component_eq (x : Cᵒᵖ) (r : ℤ) :
    (component f g Q Q' a b h boundary x).f r ≫ (Q'.valueIso x).hom.f r =
      (Q.valueIso x).hom.f r ≫ (matrix f g a b h boundary x).f r := by
  rw [component, ← HomologicalComplex.comp_f, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, HomologicalComplex.comp_f]

-- Moving a degree p action past h gives the sign on the shifted source block.
private lemma homotopy_naturality {x y : Cᵒᵖ} {p : ℤ} (u : DGHom k p x y) (r : ℤ) :
    p.negOnePow • ((M.toEnrichedFunctor.dgMap p u : Cochain _ _ p).v
      (r + 1) (r + p + 1) (by omega) ≫ (DGFunctor.dgApp k (-1) y h : Cochain _ _ (-1)).v
      (r + p + 1) (r + p) (by omega)) =
      (DGFunctor.dgApp k (-1) x h : Cochain _ _ (-1)).v (r + 1) r (by omega) ≫
      (N'.toEnrichedFunctor.dgMap p u : Cochain _ _ p).v r (r + p) rfl := by
  have e := DGFunctor.dgComp_dgMap_dgApp k h u rfl (add_comm _ _)
  have e' := congrArg (fun z : Cochain _ _ (p + -1) => z.v (r + 1) (r + p) (by omega)) e
  rw [dgComp_v k _ _ _ (r + 1) (r + p + 1) (r + p) (by omega) (by omega),
    Cochain.units_smul_v, dgComp_v k _ _ _ (r + 1) r (r + p) (by omega) rfl] at e'
  simpa only [mul_neg_one, neg_one_mul, Int.negOnePow_neg, smul_smul, Int.units_mul_self,
    one_smul] using e'

private lemma matrix_naturality {x y : Cᵒᵖ} (p : ℤ) (u : DGHom k p x y) (r : ℤ) :
    coneActionDegree f x y p r u ≫ (matrix f g a b h boundary y).f (r + p) =
      (matrix f g a b h boundary x).f r ≫ coneActionDegree g x y p r u := by
  rw [mappingCone.ext_from_iff _ (r + 1) r rfl]
  simp only [matrix, coneActionDegree, Preadditive.add_comp, Preadditive.comp_add,
    Category.assoc, Linear.units_smul_comp, Linear.comp_units_smul,
    mappingCone.inl_v_fst_v_assoc, mappingCone.inr_f_fst_v_assoc,
    mappingCone.inl_v_snd_v_assoc, mappingCone.inr_f_snd_v_assoc,
    mappingCone.inl_v_desc_f, mappingCone.inr_f_desc_f, mappingCone.inl_v_desc_f_assoc,
    mappingCone.inr_f_desc_f_assoc, Limits.zero_comp, smul_zero, add_zero, zero_add]
  simp only [column_v, HomologicalComplex.comp_f, Preadditive.add_comp, Preadditive.comp_add,
    Category.assoc, smul_add,
    mappingCone.inl_v_fst_v_assoc, mappingCone.inr_f_fst_v_assoc,
    mappingCone.inl_v_snd_v_assoc, mappingCone.inr_f_snd_v_assoc,
    Limits.zero_comp, Limits.comp_zero, smul_zero, add_zero, zero_add,
    moduleComponent_dgMap_assoc, and_true]
  congr 1
  rw [← Category.assoc, ← Linear.units_smul_comp, homotopy_naturality, Category.assoc]

private lemma naturality {x y : Cᵒᵖ} (p : ℤ) (u : DGHom k p x y) :
    dgComp k (Q.module.toEnrichedFunctor.dgMap p u)
        (Cochain.ofHom (component f g Q Q' a b h boundary y) : DGHom k 0 _ _) (add_zero p) =
      dgComp k (Cochain.ofHom (component f g Q Q' a b h boundary x) : DGHom k 0 _ _)
        (Q'.module.toEnrichedFunctor.dgMap p u) (zero_add p) := by
  refine Cochain.ext _ _ (fun r q hrq => ?_)
  subst q
  rw [dgComp_v k _ _ _ r (r + p) (r + p) rfl (add_zero _),
    dgComp_v k _ _ _ r r (r + p) (add_zero _) rfl, Cochain.ofHom_v, Cochain.ofHom_v]
  simp only [mul_zero, zero_mul, Int.negOnePow_zero, one_smul]
  apply (cancel_mono ((Q'.valueIso y).hom.f (r + p))).mp
  rw [Category.assoc, component_eq, ← Category.assoc, Q.action_eq, Category.assoc,
    Category.assoc, Q'.action_eq, component_eq_assoc, matrix_naturality]

end MathlibExt.CategoryTheory.DGDiagramConeMap

namespace WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

open MathlibExt.CategoryTheory.DGDiagramConeMap

/-- For closed maps $f : M \to N$ and $g : M' \to N'$ of right DG modules over a DG category $C$
over a field $k$, with cone models $Q$ of $f$ and $Q'$ of $g$, closed maps $a : M \to M'$ and
$b : N \to N'$, and a degree $-1$ map $h : M \to N'$ with $dh = b \circ f - g \circ a$: a map from
the cone of $f$ to the cone of $g$ which, at every object of $C$ and under the identifications of
$Q$ and $Q'$ with the mapping cones of the components of $f$ and $g$ (in degree $r$, the terms
$M^{r+1} \oplus N^r$ and $(M')^{r+1} \oplus (N')^r$, with the conventions of
`CochainComplex.mappingCone`), has the blocks $a : M^{r+1} \to (M')^{r+1}$,
$h : M^{r+1} \to (N')^r$ and $b : N^r \to (N')^r$. -/
@[nolint defsWithUnderscore]
public def dg_diagram_cone_map (k : Type u) [Field k] (C : DGCat k)
    (M N M' N' : RightModule k C) (f : M ⟶ N) (g : M' ⟶ N')
    (Q : ModuleConeModel f) (Q' : ModuleConeModel g) (a : M ⟶ M') (b : N ⟶ N')
    (h : DGHom k (-1) M N')
    (boundary : dgDifferential k (-1) h = moduleCycle (f ≫ b) - moduleCycle (a ≫ g)) :
  ModuleConeMapModel f g Q Q' a b h boundary where
  map := DGNatTrans.ofDGApp
    (fun x => (Cochain.ofHom (component f g Q Q' a b h boundary x) : DGHom k 0 _ _))
    (fun x => by rw [mem_dgCycles, dgDifferential_linearHomComplex]; exact δ_ofHom _)
    (fun p u => naturality f g Q Q' a b h boundary p u)
  normalized x r := by
    rw [moduleComponent_f, DGNatTrans.dgApp_ofDGApp, Cochain.ofHom_v,
      component_eq, matrix, mappingCone.desc_f _ _ _ _ r (r + 1) rfl, column_v,
      HomologicalComplex.comp_f (moduleComponent b x) (mappingCone.inr (moduleComponent g x))]

end WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted
