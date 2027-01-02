/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGInductionSplittingModels
import MathlibExt.CategoryTheory.DGBarEnvelopingActions
import MathlibExt.CategoryTheory.DGCoproductFunctor
import MathlibExt.CategoryTheory.DGModuleAcyclicHom
import MathlibExt.CategoryTheory.DGModuleBiproduct
import MathlibExt.AlgebraicGeometry.DGModuleBiproductDesc
import MathlibExt.AlgebraicGeometry.DGRelativeCYDiagramLedgerRelativeCyBarCounitSquare

/-!
# Splitting the pushed diagonal of a DG coproduct

The two prescribed unit mates are the restrictions of one homotopy equivalence from the
biproduct of the induced bar diagonals to the induced bar diagonal of the coproduct.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGBar (col_ext component_moduleMap total_ext)
open MathlibExt.CategoryTheory.DGBarDiagonalModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGBimodulePushforwardModels
open MathlibExt.CategoryTheory.DGInductionCoherenceModels
open MathlibExt.CategoryTheory.DGModuleBiproductModels
open MathlibExt.CategoryTheory.DGInductionSplittingModels
open MathlibExt.CategoryTheory.DGMoritaCospanModels
open MathlibExt.CategoryTheory.DGCoproductFunctor
open MathlibExt.CategoryTheory.DGModuleAcyclicHom
open MathlibExt.AlgebraicGeometry.DGRelativeCYDiagramLedgerRelativeCyBarCounitSquare
open MathlibExt.Algebra.Homology.DGCategoryCyclicBarModels

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

universe u
variable {k : Type u} [Field k] {A B D X : DGCat k}

private theorem extendFamily {I J : Type*} (i : I → J) (hi : Function.Injective i)
    (V : J → Type*) [∀ j, Zero (V j)] (f : ∀ a, V (i a)) :
    ∃ g : ∀ j, V j, ∀ a, g (i a) = f a := by
  have h (j : J) : ∃ t : V j, ∀ a (e : i a = j), e ▸ f a = t := by
    by_cases hj : j ∈ Set.range i
    · obtain ⟨b, rfl⟩ := hj
      refine ⟨f b, fun a e => ?_⟩
      obtain rfl := hi e
      rfl
    · exact ⟨0, fun a e => (hj ⟨a, e⟩).elim⟩
  choose g hg using h
  exact ⟨g, fun a => (hg _ a rfl).symm⟩

private theorem reindexIso {I J : Type u} (V : I → Cochains k) (W : J → Cochains k)
    (i : I → J) (hi : Function.Injective i) (m : ∀ a, V a ⟶ W (i a))
    (hm : ∀ a, IsIso (m a)) (hz : ∀ j, j ∈ Set.range i ∨ IsZero (W j)) :
    IsIso (Sigma.desc (fun a => m a ≫ Sigma.ι W (i a))) := by
  let _ := hm
  obtain ⟨g, hg⟩ := extendFamily i hi (fun j => W j ⟶ ∐ V)
    (fun a => inv (m a) ≫ Sigma.ι V a)
  refine ⟨Sigma.desc g, ?_, ?_⟩
  · apply Sigma.hom_ext
    intro a
    simp only [Sigma.ι_comp_desc_assoc, Category.assoc, Sigma.ι_comp_desc, hg,
      IsIso.hom_inv_id_assoc, Category.comp_id]
  · apply Sigma.hom_ext
    intro j
    rcases hz j with ⟨a, rfl⟩ | h
    · simp only [Sigma.ι_comp_desc_assoc, hg, Category.assoc, Sigma.ι_comp_desc,
        IsIso.inv_hom_id_assoc, Category.comp_id]
    · exact h.eq_of_src _ _

private structure Summand (i : A ⟶ D) : Prop where
  inj : Function.Injective i.obj
  full : ∀ x y, IsIso (i.map x y)
  sep : ∀ a z, z ∈ Set.range i.obj ∨
    IsZero (dgHomComplex k (i.obj a) z) ∧ IsZero (dgHomComplex k z (i.obj a))

private theorem Summand.paths {i : A ⟶ D} (s : Summand i) (a : A) (xs : List D) (b : D) :
    ((∃ ys : List A, ys.map i.obj = xs) ∧ b ∈ Set.range i.obj) ∨
      IsZero (pathTensor D (i.obj a) xs b) := by
  induction xs generalizing a with
  | nil =>
    rcases s.sep a b with h | h
    · exact .inl ⟨⟨[], rfl⟩, h⟩
    · exact .inr (tensorZero (.inl h.1))
  | cons z xs ih =>
    rcases s.sep a z with ⟨c, rfl⟩ | h
    · rcases ih c with ⟨⟨ys, rfl⟩, hb⟩ | h
      · exact .inl ⟨⟨c :: ys, rfl⟩, hb⟩
      · exact .inr (tensorZero (.inr h))
    · exact .inr (tensorZero (.inl h.1))

private theorem Summand.term {i : A ⟶ D} (s : Summand i) (x : A) (y : Aᵒᵖ) (n : ℕ) :
    IsIso (Sigma.desc (fun v : PathVertices A n => mapPathTensor i y.unop v.val x ≫
      Sigma.ι (fun w : PathVertices D n => pathTensor D (i.obj y.unop) w.val (i.obj x))
        (mappedPath i v))) := by
  refine reindexIso (fun v : PathVertices A n => pathTensor A y.unop v.val x)
    (fun w : PathVertices D n => pathTensor D (i.obj y.unop) w.val (i.obj x))
    (mappedPath i) ?_ (fun v => mapPathTensor i y.unop v.val x) ?_ ?_
  · intro v w h
    exact Subtype.ext (List.map_injective_iff.mpr s.inj (congrArg Subtype.val h))
  · intro v
    have h (a : A) (xs : List A) : IsIso (mapPathTensor i a xs x) := by
      induction xs generalizing a with
      | nil =>
        have := s.full a x
        rw [mapPathTensor]
        exact (tensorIso (asIso (i.map a x)) (Iso.refl _)).isIso_hom
      | cons b xs ih =>
        have := s.full a b
        have := ih b
        rw [mapPathTensor]
        infer_instance
    exact h _ _
  · intro w
    rcases s.paths y.unop w.val (i.obj x) with ⟨⟨ys, e⟩, _⟩ | h
    · exact .inl ⟨⟨ys, by simpa only [List.length_map] using
        (congrArg List.length e).trans w.property⟩, Subtype.ext e⟩
    · exact .inr h

private theorem Summand.mixed {i : A ⟶ D} (s : Summand i) (a : A) (z : D)
    (hz : z ∉ Set.range i.obj) {DD : EnvelopingModuleModel (diagonal D)}
    {FD : FreeDiagonalSystem D} (PD : BarDiagonalModel DD FD) :
    IsZero (PD.module.toEnrichedFunctor.obj (moduleIndex D D z (op (i.obj a)))) := by
  rw [IsZero.iff_id_eq_zero]
  ext1 r
  suffices h : IsZero (ModuleCat.of k (DiagonalValues D z (op (i.obj a)) r)) from
    (h.of_iso (PD.termIso z (op (i.obj a)) r)).eq_of_src _ _
  rw [IsZero.iff_id_eq_zero]
  apply total_ext (X := moduleIndex D D z (op (i.obj a)))
  intro n t
  have h : 𝟙 (diagonalBarTerm D n z (op (i.obj a))) = 0 := Sigma.hom_ext _ _ fun v =>
    ((s.paths a v.val z).resolve_left fun h => hz h.2).eq_of_src _ _
  have ht : t = 0 :=
    congrArg (fun f => ModuleCat.Hom.hom (HomologicalComplex.Hom.f f (r + (n : ℤ))) t) h
  rw [ht, map_zero, map_zero, map_zero]

private theorem Summand.barComponent {i : A ⟶ D} (s : Summand i)
    {T : EnvelopingMap i} {R : RestrictionModel T.functor}
    {DA : EnvelopingModuleModel (diagonal A)} {DD : EnvelopingModuleModel (diagonal D)}
    {FA : FreeDiagonalSystem A} {FD : FreeDiagonalSystem D}
    {PA : BarDiagonalModel DA FA} {PD : BarDiagonalModel DD FD}
    (b : BarRestrictionMapModel i T R PA PD) (x : A) (y : Aᵒᵖ) (r : ℤ) :
    IsIso ((moduleComponent b.map (moduleIndex A A x y)).f r) := by
  let y' := op (i.obj y.unop)
  let m (n : ℕ) : diagonalBarTerm A n x y ⟶ diagonalBarTerm D n (i.obj x) y' :=
    Sigma.desc (fun v : PathVertices A n => mapPathTensor i y.unop v.val x ≫
      Sigma.ι (fun w : PathVertices D n => pathTensor D (i.obj y.unop) w.val (i.obj x))
        (mappedPath i v))
  have hm (n : ℕ) : IsIso (m n) := s.term x y n
  let e : DiagonalValues A x y r ≃ₗ[k] DiagonalValues D (i.obj x) y' r :=
    DirectSum.congrLinearEquiv (fun n : ℕ =>
      (HomologicalComplex.Hom.isoApp (asIso (m n)) (r + (n : ℤ))).toLinearEquiv)
  let t := (restrictionValueIso T R PD.module x y).hom.f r ≫ (PD.termIso (i.obj x) y' r).hom
  let g := (PA.termIso x y r).inv ≫ (moduleComponent b.map (moduleIndex A A x y)).f r ≫ t
  have he : g = e.toModuleIso.hom := by
    apply total_ext (X := moduleIndex A A x y)
    intro n
    have hn : ModuleCat.ofHom (includeDiagonal A x y r n) ≫ g =
        ModuleCat.ofHom (includeDiagonal A x y r n) ≫ e.toModuleIso.hom := by
      apply col_ext FA (X := moduleIndex A A x y)
      refine fun v => ModuleCat.hom_ext (LinearMap.ext fun w => ?_)
      let z := (freeToPathIso FA n v x y).hom.f (r + (n : ℤ)) w
      refine (b.normalized x y r n v z).trans ?_
      have h := congrArg (fun f => ModuleCat.Hom.hom (HomologicalComplex.Hom.f f (r + (n : ℤ))) z)
        (Sigma.ι_comp_desc (fun w : PathVertices A n => mapPathTensor i y.unop w.val x ≫
          Sigma.ι (fun w : PathVertices D n => pathTensor D (i.obj y.unop) w.val (i.obj x))
            (mappedPath i w)) v)
      refine (congrArg (includeDiagonal D (i.obj x) y' r n) h.symm).trans ?_
      exact (DirectSum.lmap_lof (R := k) (fun j : ℕ => ((m j).f (r + (j : ℤ))).hom) n _).symm
    exact fun z => congrArg (fun f => ModuleCat.Hom.hom f z) hn
  have ht : IsIso t := by unfold t; infer_instance
  have : IsIso g := he.symm ▸ e.toModuleIso.isIso_hom
  have := IsIso.of_isIso_comp_left (PA.termIso x y r).inv
    ((moduleComponent b.map (moduleIndex A A x y)).f r ≫ t)
  exact IsIso.of_isIso_comp_right _ t

private theorem isoOfComponents {M N : RightModule k D} (g : M ⟶ N)
    (h : ∀ x, IsIso (moduleComponent g x)) : IsIso g := by
  obtain ⟨j, hj⟩ : ∃ j : N ⟶ M, ∀ x, moduleComponent j x = inv (moduleComponent g x) := by
    refine ⟨_, component_moduleMap _ fun {x y} n a l r e => ?_⟩
    apply (cancel_epi ((moduleComponent g x).f l)).mp
    apply (cancel_mono ((moduleComponent g y).f r)).mp
    simp only [Category.assoc, ← HomologicalComplex.comp_f, IsIso.inv_hom_id]
    rw [moduleComponent_dgMap g a l r e, ← Category.assoc, ← HomologicalComplex.comp_f,
      IsIso.hom_inv_id]
    simp
  refine ⟨j, ?_, ?_⟩ <;> apply moduleMap_ext_of_components <;> intro x <;>
    rw [moduleComponent_comp, hj] <;>
    simp only [IsIso.hom_inv_id, IsIso.inv_hom_id] <;>
    exact ((moduleEvaluationFunctor x).map_id _).symm

private theorem Summand.barIso {i : A ⟶ D} (s : Summand i)
    {T : EnvelopingMap i} {R : RestrictionModel T.functor}
    {DA : EnvelopingModuleModel (diagonal A)} {DD : EnvelopingModuleModel (diagonal D)}
    {FA : FreeDiagonalSystem A} {FD : FreeDiagonalSystem D}
    {PA : BarDiagonalModel DA FA} {PD : BarDiagonalModel DD FD}
    (b : BarRestrictionMapModel i T R PA PD) : IsIso b.map := by
  apply isoOfComponents
  intro z
  have h (r : ℤ) : IsIso ((moduleComponent b.map z).f r) :=
    s.barComponent b z.unop.1.unop (op z.unop.2) r
  exact HomologicalComplex.Hom.isIso_of_components _

private def res {i : A ⟶ D} (R : RestrictionModel i) {M N : RightModule k D} (g : M ⟶ N) :
    R.functor.obj M ⟶ R.functor.obj N :=
  (DGFunctor.homEquivDGCycles k _ _).symm
    ⟨R.functor.dgMap 0 (moduleCycle g),
      R.functor.dgMap_mem_dgCycles (DGFunctor.homEquivDGCycles k M N g).property⟩

private theorem res_cycle {i : A ⟶ D} (R : RestrictionModel i) {M N : RightModule k D}
    (g : M ⟶ N) : moduleCycle (res R g) = R.functor.dgMap 0 (moduleCycle g) :=
  congrArg Subtype.val ((DGFunctor.homEquivDGCycles k _ _).apply_symm_apply _)

private def raw {i : A ⟶ D} (R : RestrictionModel i) (M N : RightModule k D) :
    (R.functor.obj M ⟶ R.functor.obj N) ≃ (restrictModule i M ⟶ restrictModule i N) :=
  (eqToIso (R.object_eq M)).homCongr (eqToIso (R.object_eq N))

private theorem raw_app {i : A ⟶ D} (R : RestrictionModel i) {M N : RightModule k D}
    (g : M ⟶ N) (x : Aᵒᵖ) :
    moduleComponent (raw R M N (res R g)) x = moduleComponent g (op (i.obj x.unop)) := by
  have h := R.component_eq M N 0 (moduleCycle g) x
  rw [← res_cycle] at h
  suffices ∀ (M' N' : RightModule k A) (e : M' = restrictModule i M)
      (d : N' = restrictModule i N) (a : M' ⟶ N'),
      HEq (DGFunctor.dgApp k 0 x (moduleCycle a))
        (DGFunctor.dgApp k 0 (op (i.obj x.unop)) (moduleCycle g)) →
      moduleComponent (((eqToIso e).homCongr (eqToIso d)) a) x =
        moduleComponent g (op (i.obj x.unop)) from this _ _ _ _ _ h
  intro M' N' e d a ha
  subst M' N'
  simp only [Iso.homCongr_apply, eqToIso_refl, Iso.refl_inv, Iso.refl_hom,
    Category.id_comp, Category.comp_id]
  ext1 n
  rw [moduleComponent_f_eq, moduleComponent_f_eq]
  exact congrArg (fun f : CochainComplex.HomComplex.Cochain _ _ 0 => f.v n n (add_zero n))
    (eq_of_heq ha)

private abbrev atImage (i : A ⟶ D) (x : Aᵒᵖ) := op (i.obj x.unop)

private theorem naturalOn {i : A ⟶ D} (hf : ∀ x y, IsIso (i.map x y))
    {M N : RightModule k D} (g : restrictModule i M ⟶ restrictModule i N)
    (x y : Aᵒᵖ) (n : ℤ) (a : DGHom k n (atImage i x) (atImage i y))
    (l r : ℤ) (e : l + n = r) :
    (M.toEnrichedFunctor.dgMap n a : CochainComplex.HomComplex.Cochain _ _ n).v l r e ≫
      (moduleComponent g y).f r = (moduleComponent g x).f l ≫
        (N.toEnrichedFunctor.dgMap n a : CochainComplex.HomComplex.Cochain _ _ n).v l r e := by
  let j := EnrichedFunctor.op (V := Cochains k) i
  have h : IsIso (j.map x y) := hf y.unop x.unop
  let b : DGHom k n x y := (inv (j.map x y)).f n a
  have hb : j.dgMap n b = a := by
    rw [EnrichedFunctor.dgMap_apply]
    exact congrArg (fun f => ModuleCat.Hom.hom (HomologicalComplex.Hom.f f n) a)
      (IsIso.inv_hom_id (j.map x y))
  have hnat := moduleComponent_dgMap g b l r e
  simp only [restrictModule, EnrichedFunctor.comp_dgMap] at hnat
  rw [show EnrichedFunctor.dgMap j n b = a from hb] at hnat
  exact hnat

private theorem Summand.envelope {i : A ⟶ D} (s : Summand i) (T : EnvelopingMap i) :
    Summand T.functor where
  inj := by
    intro x y h
    rw [T.object_eq, T.object_eq] at h
    exact Prod.ext (unop_injective (s.inj (congrArg (fun z => z.1.unop) h)))
      (s.inj (congrArg Prod.snd h))
  full x y := by
    have := s.full y.1.unop x.1.unop
    have := s.full x.2 y.2
    let e := eqToIso (by rw [T.object_eq, T.object_eq]; rfl :
      dgHomComplex k (T.functor.obj x) (T.functor.obj y) =
        dgHomComplex k (i.obj y.1.unop) (i.obj x.1.unop) ⊗ dgHomComplex k (i.obj x.2) (i.obj y.2))
    have : IsIso (T.functor.map x y ≫ e.hom) := by
      erw [T.map_eq x y]
      exact (tensorIso (asIso (i.map y.1.unop x.1.unop)) (asIso (i.map x.2 y.2))).isIso_hom
    exact IsIso.of_isIso_comp_right _ e.hom
  sep x z := by
    rw [T.object_eq]
    rcases s.sep x.1.unop z.1.unop with ⟨a, ha⟩ | h
    · rcases s.sep x.2 z.2 with ⟨b, hb⟩ | h
      · exact .inl ⟨(op a, b), (T.object_eq _).trans
          (Prod.ext (unop_injective ha) hb)⟩
      · exact .inr ⟨tensorZero (.inr h.1), tensorZero (.inr h.2)⟩
    · exact .inr ⟨tensorZero (.inl h.2), tensorZero (.inl h.1)⟩

private theorem naturalBlock {i : A ⟶ D} (s : Summand i) {M N : RightModule k D}
    (g : restrictModule i M ⟶ restrictModule i N)
    (c : ∀ z, M.toEnrichedFunctor.obj z ⟶ N.toEnrichedFunctor.obj z)
    (hc : ∀ a, c (atImage i a) = moduleComponent g a) (x : Aᵒᵖ) (y : Dᵒᵖ)
    (n : ℤ) (a : DGHom k n (atImage i x) y) (l r : ℤ) (e : l + n = r) :
    (M.toEnrichedFunctor.dgMap n a : CochainComplex.HomComplex.Cochain _ _ n).v l r e ≫
      (c y).f r = (c (atImage i x)).f l ≫
        (N.toEnrichedFunctor.dgMap n a : CochainComplex.HomComplex.Cochain _ _ n).v l r e := by
  rcases s.sep x.unop y.unop with ⟨b, hb⟩ | h
  · have eq : y = atImage i (op b) := congrArg op hb.symm
    subst y
    rw [hc, hc]
    exact naturalOn s.full g x (op b) n a l r e
  · have ha : a = 0 := congrArg (fun f => ModuleCat.Hom.hom (HomologicalComplex.Hom.f f n) a)
      (h.2.eq_of_src (𝟙 _) 0)
    rw [ha, map_zero, map_zero]
    simp

private theorem glue {i : A ⟶ D} {j : B ⟶ D} (si : Summand i) (sj : Summand j)
    (disjoint : ∀ a b, i.obj a ≠ j.obj b) (R : RestrictionModel i) (S : RestrictionModel j)
    (M N : RightModule k D)
    (supp : ∀ x : Dᵒᵖ, x ∈ Set.range (atImage i) ∨ x ∈ Set.range (atImage j) ∨
      IsZero (M.toEnrichedFunctor.obj x)) :
    Function.Bijective (fun g : M ⟶ N => (res R g, res S g)) := by
  apply ((raw R M N).prodCongr (raw S M N)).bijective.of_comp_iff' _ |>.mp
  constructor
  · intro f g h
    change (raw R M N (res R f), raw S M N (res S f)) =
      (raw R M N (res R g), raw S M N (res S g)) at h
    apply moduleMap_ext_of_components
    intro x
    rcases supp x with ⟨a, rfl⟩ | ⟨b, rfl⟩ | h0
    · simpa only [raw_app] using congrArg (fun u => moduleComponent u a) (Prod.mk.inj h).1
    · simpa only [raw_app] using congrArg (fun u => moduleComponent u b) (Prod.mk.inj h).2
    · exact h0.eq_of_src _ _
  · rintro ⟨f, g⟩
    let t := Sum.elim (atImage i) (atImage j)
    have hi : Function.Injective t := Sum.elim_injective.mpr
      ⟨fun _ _ h => unop_injective (si.inj (congrArg unop h)),
       fun _ _ h => unop_injective (sj.inj (congrArg unop h)),
       fun _ _ h => disjoint _ _ (congrArg unop h)⟩
    let u : ∀ a, M.toEnrichedFunctor.obj (t a) ⟶ N.toEnrichedFunctor.obj (t a)
      | .inl a => moduleComponent f a
      | .inr b => moduleComponent g b
    obtain ⟨c, hc⟩ := extendFamily t hi
      (fun z => M.toEnrichedFunctor.obj z ⟶ N.toEnrichedFunctor.obj z) u
    have left (a) : c (atImage i a) = moduleComponent f a := hc (.inl a)
    have right (b) : c (atImage j b) = moduleComponent g b := hc (.inr b)
    obtain ⟨m, hm⟩ : ∃ m : M ⟶ N, ∀ x, moduleComponent m x = c x := by
      refine ⟨_, component_moduleMap c fun {x y} n a l r e => ?_⟩
      rcases supp x with ⟨z, rfl⟩ | ⟨z, rfl⟩ | h0
      · exact (naturalBlock si f c left z y n a l r e).symm
      · exact (naturalBlock sj g c right z y n a l r e).symm
      · exact ((HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℤ) l).map_isZero
          h0).eq_of_src _ _
    refine ⟨m, Prod.ext ?_ ?_⟩
    · change raw R M N (res R m) = f
      apply moduleMap_ext_of_components
      intro a
      rw [raw_app, hm]
      exact left a
    · change raw S M N (res S m) = g
      apply moduleMap_ext_of_components
      intro b
      rw [raw_app, hm]
      exact right b

private theorem Summand.support {i : A ⟶ D} (s : Summand i) (T : EnvelopingMap i)
    {DD : EnvelopingModuleModel (diagonal D)} {FD : FreeDiagonalSystem D}
    (PD : BarDiagonalModel DD FD) (a : A) (z : D) :
    moduleIndex D D z (op (i.obj a)) ∈ Set.range (atImage T.functor) ∨
      IsZero (PD.module.toEnrichedFunctor.obj (moduleIndex D D z (op (i.obj a)))) := by
  by_cases h : z ∈ Set.range i.obj
  · obtain ⟨x, rfl⟩ := h
    exact .inl ⟨op (op x, a), congrArg op (T.object_eq (op x, a))⟩
  · exact .inr (s.mixed a z h PD)

private theorem cover (P : DGCoproductModel A B) (z : P.category) :
    z ∈ Set.range P.inl.obj ∨ z ∈ Set.range P.inr.obj := by
  cases e : P.objects z with
  | inl a => exact .inl ⟨a, P.objects.injective ((P.inl_object a).trans e.symm)⟩
  | inr b => exact .inr ⟨b, P.objects.injective ((P.inr_object b).trans e.symm)⟩

private theorem barGlue (P : DGCoproductModel A B)
    {Ta : EnvelopingMap P.inl} {Tb : EnvelopingMap P.inr}
    {Ra : RestrictionModel Ta.functor} {Rb : RestrictionModel Tb.functor}
    {DA : EnvelopingModuleModel (diagonal A)} {DB : EnvelopingModuleModel (diagonal B)}
    {DD : EnvelopingModuleModel (diagonal P.category)}
    {FA : FreeDiagonalSystem A} {FB : FreeDiagonalSystem B} {FD : FreeDiagonalSystem P.category}
    {PA : BarDiagonalModel DA FA} {PB : BarDiagonalModel DB FB} {PD : BarDiagonalModel DD FD}
    (ba : BarRestrictionMapModel P.inl Ta Ra PA PD)
    (bb : BarRestrictionMapModel P.inr Tb Rb PB PD)
    (N : RightModule k (enveloping P.category P.category)) :
    Function.Bijective (fun g : PD.module ⟶ N => (ba.map ≫ res Ra g, bb.map ≫ res Rb g)) := by
  have sa : Summand P.inl := by
    refine ⟨fun x y h => ?_, P.inl_fullyFaithful, fun a z => ?_⟩
    · simpa only [P.inl_object, Sum.inl.injEq] using congrArg P.objects h
    · rcases cover P z with h | ⟨b, rfl⟩
      · exact .inl h
      · exact .inr (P.cross_zero a b)
  have sb : Summand P.inr := by
    refine ⟨fun x y h => ?_, P.inr_fullyFaithful, fun b z => ?_⟩
    · simpa only [P.inr_object, Sum.inr.injEq] using congrArg P.objects h
    · rcases cover P z with ⟨a, rfl⟩ | h
      · exact .inr (P.cross_zero a b).symm
      · exact .inl h
  have hd (a : enveloping A A) (b : enveloping B B) : Ta.functor.obj a ≠ Tb.functor.obj b := by
    intro e
    rw [Ta.object_eq, Tb.object_eq] at e
    have h := congrArg P.objects (congrArg Prod.snd e)
    simp only [P.inl_object, P.inr_object, reduceCtorEq] at h
  have h := glue (sa.envelope Ta) (sb.envelope Tb) hd Ra Rb PD.module N (by
    intro x
    let z := x.unop.1.unop
    change moduleIndex P.category P.category z (op x.unop.2) ∈ _ ∨
      moduleIndex P.category P.category z (op x.unop.2) ∈ _ ∨
        IsZero (PD.module.toEnrichedFunctor.obj
          (moduleIndex P.category P.category z (op x.unop.2)))
    rcases cover P x.unop.2 with ⟨a, ha⟩ | ⟨b, hb⟩
    · rw [← ha]
      exact (sa.support Ta PD a z).imp_right Or.inr
    · rw [← hb]
      exact .inr (sb.support Tb PD b z))
  have := sa.barIso ba
  have := sb.barIso bb
  have pre {C : DGCat k} {M M' V : RightModule k C} (f : M ⟶ M') [IsIso f] :
      Function.Bijective (fun g : M' ⟶ V => f ≫ g) := by
    have e : (fun g : M' ⟶ V => f ≫ g) = ⇑((asIso f).symm.homCongr (Iso.refl V)) := by
      funext g
      simp only [Iso.homCongr_apply, Iso.symm_inv, asIso_hom, Iso.refl_hom, Category.comp_id]
    rw [e]
    exact Equiv.bijective _
  exact ((pre ba.map).prodMap (pre bb.map)).comp h

private theorem cycle_ext {M N : RightModule k D} {g h : M ⟶ N}
    (e : moduleCycle g = moduleCycle h) : g = h :=
  (DGFunctor.homEquivDGCycles k _ _).injective (Subtype.ext e)

private theorem res_comp {i : A ⟶ D} (R : RestrictionModel i) {M N V : RightModule k D}
    (g : M ⟶ N) (h : N ⟶ V) : res R (g ≫ h) = res R g ≫ res R h := by
  apply cycle_ext
  rw [res_cycle, moduleCycle_comp, moduleCycle_comp, res_cycle, res_cycle,
    EnrichedFunctor.dgMap_dgComp]

private def adj {i : A ⟶ D} {R : RestrictionModel i} (L : ExtensionModel i R)
    (M : DGDerivedModules k A) (N : RightModule k D) :
    ((L.functor.obj M).obj ⟶ N) ≃ (M.obj ⟶ R.functor.obj N) :=
  let e := L.homIso M N
  let t : dgCycles k (L.functor.obj M).obj N ≃ dgCycles k M.obj (R.functor.obj N) := {
    toFun a := ⟨e.hom.f 0 a.val, map_mem_dgCycles k e.hom a.property⟩
    invFun a := ⟨e.inv.f 0 a.val, map_mem_dgCycles k e.inv a.property⟩
    left_inv a := Subtype.ext (congrArg (fun f =>
      ModuleCat.Hom.hom (HomologicalComplex.Hom.f f 0) a.val) e.hom_inv_id)
    right_inv a := Subtype.ext (congrArg (fun f =>
      ModuleCat.Hom.hom (HomologicalComplex.Hom.f f 0) a.val) e.inv_hom_id) }
  (DGFunctor.homEquivDGCycles k _ _).trans (t.trans (DGFunctor.homEquivDGCycles k _ _).symm)

private theorem adj_cycle {i : A ⟶ D} {R : RestrictionModel i} (L : ExtensionModel i R)
    (M : DGDerivedModules k A) (N : RightModule k D) (g : (L.functor.obj M).obj ⟶ N) :
    moduleCycle (adj L M N g) = (L.homIso M N).hom.f 0 (moduleCycle g) :=
  congrArg Subtype.val ((DGFunctor.homEquivDGCycles k _ _).apply_symm_apply _)

private theorem adj_comp {i : A ⟶ D} {R : RestrictionModel i} (L : ExtensionModel i R)
    (M : DGDerivedModules k A) {N V : RightModule k D} (g : (L.functor.obj M).obj ⟶ N)
    (h : N ⟶ V) : adj L M V (g ≫ h) = adj L M N g ≫ res R h := by
  apply cycle_ext
  rw [adj_cycle, moduleCycle_comp, moduleCycle_comp, adj_cycle, res_cycle, L.target_naturality]

section Mate

variable {i : A ⟶ D} {f : D ⟶ X} {Ta : EnvelopingMap i} {Tf : EnvelopingMap f}
  {Tea : EnvelopingMap (i ≫ f)} {Ra : RestrictionModel Ta.functor}
  {Rf : RestrictionModel Tf.functor} {Rea : RestrictionModel Tea.functor}
  (Lf : ExtensionModel Tf.functor Rf) (Lea : ExtensionModel Tea.functor Rea)
  (CA : RestrictionCompositionModel i f Ta Tf Tea Ra Rf Rea)
  {DA : EnvelopingModuleModel (diagonal A)} {DD : EnvelopingModuleModel (diagonal D)}
  {FA : FreeDiagonalSystem A} {FD : FreeDiagonalSystem D}
  {PA : BarDiagonalModel DA FA} {PD : BarDiagonalModel DD FD}
  (b : BarRestrictionMapModel i Ta Ra PA PD)

private def inclusion : (pushedDiagonal Lea PA).obj ⟶ (pushedDiagonal Lf PD).obj :=
  (adj Lea ⟨PA.module, PA.cofibrant⟩ _).symm
    (b.map ≫ res Ra (adj Lf ⟨PD.module, PD.cofibrant⟩ _ (𝟙 _)) ≫ (CA.iso _).inv)

private theorem inclusion_mate :
    (Lea.homIso ⟨PA.module, PA.cofibrant⟩ (pushedDiagonal Lf PD).obj).hom.f 0
      (moduleCycle (inclusion Lf Lea CA b)) = barInclusionUnit Lf CA b := by
  rw [← adj_cycle, inclusion, Equiv.apply_symm_apply]
  rw [moduleCycle_comp, moduleCycle_comp, res_cycle, adj_cycle, Lf.hom_formula]
  simp only [barInclusionUnit, pushedDiagonal, moduleCycle, DGFunctor.homEquivDGCycles_id,
    EnrichedFunctor.dgMap_dgId, dgComp_dgId]

private theorem inclusion_comp {N : RightModule k (enveloping X X)}
    (g : (pushedDiagonal Lf PD).obj ⟶ N) :
    adj Lea ⟨PA.module, PA.cofibrant⟩ N (inclusion Lf Lea CA b ≫ g) =
      b.map ≫ res Ra (adj Lf ⟨PD.module, PD.cofibrant⟩ N g) ≫ (CA.iso N).inv := by
  have h : res Rea g ≫ (CA.iso N).hom =
      (CA.iso (pushedDiagonal Lf PD).obj).hom ≫ res Ra (res Rf g) := by
    apply cycle_ext
    rw [moduleCycle_comp, moduleCycle_comp, res_cycle, res_cycle Ra, res_cycle Rf]
    exact restriction_naturality k i f Ta Tf Tea Ra Rf Rea CA _ _ _
  rw [adj_comp, inclusion, Equiv.apply_symm_apply]
  apply (cancel_mono (CA.iso N).hom).mp
  simp only [Category.assoc, h, pushedDiagonal, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id]
  rw [← res_comp, ← adj_comp, Category.id_comp]

end Mate

private theorem sumHom {M N V : RightModule k D} (Q : ModuleBiproductModel M N) :
    Function.Bijective (fun g : Q.module ⟶ V => (Q.inl ≫ g, Q.inr ≫ g)) := by
  constructor
  · intro g h e
    apply moduleMap_ext_of_components
    intro x
    apply (cancel_epi (Q.valueIso x).inv).mp
    apply biprod.hom_ext'
    · simp only [← Q.inl_eq, Category.assoc, Iso.hom_inv_id_assoc, ← moduleComponent_comp,
        (Prod.mk.inj e).1]
    · simp only [← Q.inr_eq, Category.assoc, Iso.hom_inv_id_assoc, ← moduleComponent_comp,
        (Prod.mk.inj e).2]
  · rintro ⟨a, b⟩
    let d := dg_diagram_biproduct_desc k D M N V Q a b
    refine ⟨d.map, Prod.ext ?_ ?_⟩ <;> apply moduleMap_ext_of_components <;> intro x
    · rw [moduleComponent_comp, d.normalized, ← Category.assoc, Q.inl_eq, biprod.inl_desc]
    · rw [moduleComponent_comp, d.normalized, ← Category.assoc, Q.inr_eq, biprod.inr_desc]

private theorem sumIso {M N W : RightModule k D} (Q : ModuleBiproductModel M N)
    (a : M ⟶ W) (b : N ⟶ W)
    (e : ∀ V : RightModule k D, Function.Bijective (fun g : W ⟶ V => (a ≫ g, b ≫ g))) :
    ∃ d : Q.module ⟶ W, Q.inl ≫ d = a ∧ Q.inr ≫ d = b ∧ IsIso d := by
  obtain ⟨d, hd⟩ := (sumHom (V := W) Q).2 (a, b)
  obtain ⟨ha, hb⟩ := Prod.mk.inj hd
  refine ⟨d, ha, hb, isIso_of_coyoneda_map_bijective d fun V => ?_⟩
  apply ((sumHom (V := V) Q).of_comp_iff' _).mp
  simpa only [Function.comp_def, ← Category.assoc, ha, hb] using e V

private def strictEquivalence {M N : RightModule k D} (g : M ⟶ N) [IsIso g] :
    ModuleHomotopyEquivalence g where
  inverse := inv g
  left := 0
  right := 0
  left_eq := by simp only [IsIso.hom_inv_id, moduleCycle, DGFunctor.homEquivDGCycles_id,
    sub_self, map_zero]
  right_eq := by simp only [IsIso.inv_hom_id, moduleCycle, DGFunctor.homEquivDGCycles_id,
    sub_self, map_zero]

private theorem postIso {M N V : RightModule k D} (e : N ≅ V) :
    Function.Bijective (fun g : M ⟶ V => g ≫ e.inv) := by
  have h : (fun g : M ⟶ V => g ≫ e.inv) = ⇑((Iso.refl M).homCongr e.symm) := by
    funext g
    simp only [Iso.homCongr_apply, Iso.refl_inv, Category.id_comp, Iso.symm_hom]
  rw [h]
  exact Equiv.bijective _

/-- The pushed diagonal of a genuine DG coproduct splits by its fixed bar-inclusion unit mates. -/
public def dg_pushed_diagonal_split (k : Type u) [Field k] (A B X : DGCat k)
    (P : DGCoproductModel A B) (f : P.category ⟶ X)
    (Ta : EnvelopingMap P.inl) (Tb : EnvelopingMap P.inr) (Tf : EnvelopingMap f)
    (Tea : EnvelopingMap (P.inl ≫ f)) (Teb : EnvelopingMap (P.inr ≫ f))
    (Ra : RestrictionModel Ta.functor) (Rb : RestrictionModel Tb.functor)
    (Rf : RestrictionModel Tf.functor)
    (Rea : RestrictionModel Tea.functor) (Reb : RestrictionModel Teb.functor)
    (Lf : ExtensionModel Tf.functor Rf)
    (Lea : ExtensionModel Tea.functor Rea) (Leb : ExtensionModel Teb.functor Reb)
    (CA : RestrictionCompositionModel P.inl f Ta Tf Tea Ra Rf Rea)
    (CB : RestrictionCompositionModel P.inr f Tb Tf Teb Rb Rf Reb)
    (DA : EnvelopingModuleModel (diagonal A)) (DB : EnvelopingModuleModel (diagonal B))
    (DD : EnvelopingModuleModel (diagonal P.category))
    (FA : FreeDiagonalSystem A) (FB : FreeDiagonalSystem B) (FD : FreeDiagonalSystem P.category)
    (PA : BarDiagonalModel DA FA) (PB : BarDiagonalModel DB FB) (PD : BarDiagonalModel DD FD)
    (ba : BarRestrictionMapModel P.inl Ta Ra PA PD)
    (bb : BarRestrictionMapModel P.inr Tb Rb PB PD) :
  PushedDiagonalSplitModel P f Ta Tb Tf Tea Teb Ra Rb Rf Rea Reb Lf Lea Leb CA CB PA PB PD ba bb
    := by
  let Q := dg_module_biproduct k (enveloping X X) (pushedDiagonal Lea PA) (pushedDiagonal Leb PB)
  have h := sumIso Q.toModuleBiproductModel (inclusion Lf Lea CA ba) (inclusion Lf Leb CB bb) (by
    intro N
    let e := (adj Lea ⟨PA.module, PA.cofibrant⟩ N).prodCongr (adj Leb ⟨PB.module, PB.cofibrant⟩ N)
    apply (e.bijective.of_comp_iff' _).mp
    have he (g : (pushedDiagonal Lf PD).obj ⟶ N) :
        e (inclusion Lf Lea CA ba ≫ g, inclusion Lf Leb CB bb ≫ g) =
          (ba.map ≫ res Ra (adj Lf ⟨PD.module, PD.cofibrant⟩ N g) ≫ (CA.iso N).inv,
           bb.map ≫ res Rb (adj Lf ⟨PD.module, PD.cofibrant⟩ N g) ≫ (CB.iso N).inv) :=
      Prod.ext (inclusion_comp Lf Lea CA ba g) (inclusion_comp Lf Leb CB bb g)
    simp only [Function.comp_def, he]
    have g := (barGlue P ba bb (Rf.functor.obj N)).comp
      (adj Lf ⟨PD.module, PD.cofibrant⟩ N).bijective
    simpa only [Function.comp_def, Prod.map_apply, Category.assoc] using!
      ((postIso (M := PA.module) (CA.iso N)).prodMap
        (postIso (M := PB.module) (CB.iso N))).comp g)
  have := h.choose_spec.2.2
  exact ⟨Q, inclusion Lf Lea CA ba, inclusion Lf Leb CB bb, inclusion_mate Lf Lea CA ba,
    inclusion_mate Lf Leb CB bb, h.choose, h.choose_spec.1, h.choose_spec.2.1,
    strictEquivalence h.choose⟩

end WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted
