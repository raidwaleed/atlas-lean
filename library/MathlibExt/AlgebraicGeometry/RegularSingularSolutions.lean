/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RegularSingularConnections
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Topology.Sheaves.LocallySurjective
import MathlibExt.AlgebraicGeometry.RegularSingularSolutionSheaf
import MathlibExt.Analysis.Matrix.ProductRule
import MathlibExt.Analysis.ODE.HolomorphicLinear

/-!
# The local system of horizontal sections

The sheaf of holomorphic solutions of a rational matrix differential equation has constant
rank on the complement of the poles.
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.RegularSingularRiemannHilbertWanted

open CategoryTheory TopologicalSpace Opposite Metric
open scoped Matrix
open MathlibExt.AlgebraicGeometry.RegularSingularConnections
open MathlibExt.AlgebraicGeometry.ConstructibleComplexes
open MathlibExt.Analysis.ODE.HolomorphicLinear

private lemma constant_on_open {X : TopCat.{0}} (F : TopCat.Sheaf (ModuleCat.{0} ℂ) X)
    (U : Opens X) (V : ModuleCat.{0} ℂ) (e : V ⟶ F.obj.obj (op U))
    (h : ∀ y : X, ∀ hy : y ∈ U, Function.Bijective (e ≫ F.presheaf.germ U y hy)) :
    Nonempty ((TopCat.Sheaf.pullback (ModuleCat.{0} ℂ) U.inclusion').obj F ≅
      (constantSheaf (Opens.grothendieckTopology (TopCat.of U)) (ModuleCat.{0} ℂ)).obj V) := by
  let J := Opens.grothendieckTopology (TopCat.of U)
  let G : TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of U) := U.sheafRestrict.obj F
  let P := (Functor.const (Opens U)ᵒᵖ).obj V
  let H : Opens U ⥤ Opens X := U.isOpenEmbedding.functor
  let i (W : Opens U) : H.obj W ⟶ U := homOfLE (by
    rintro _ ⟨y, _, rfl⟩
    exact y.property)
  let t : P ⟶ G.obj :=
    { app := fun W ↦ e ≫ F.obj.map (i W.unop).op
      naturality := by
        intro W W' j
        change 𝟙 V ≫ _ = (e ≫ F.obj.map (i W.unop).op) ≫ F.obj.map (H.map j.unop).op
        exact (Category.id_comp _).trans ((congrArg (e ≫ ·)
          (F.obj.map_comp (i W.unop).op (H.map j.unop).op)).trans (Category.assoc ..).symm) }
  have hti : Presheaf.IsLocallyInjective J t := by
    constructor
    intro W u v huv y hy
    have hy' : y.val ∈ H.obj W.unop := ⟨y, hy, rfl⟩
    have heq := congrArg (F.presheaf.germ _ y.val hy') huv
    change F.presheaf.germ _ y.val hy' (F.obj.map (i W.unop).op (e u)) =
      F.presheaf.germ _ y.val hy' (F.obj.map (i W.unop).op (e v)) at heq
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply] at heq
    have : u = v := (h y.val y.property).1 heq
    subst v
    exact ⟨W.unop, 𝟙 _, rfl, hy⟩
  have hts : Presheaf.IsLocallySurjective J t := by
    constructor
    intro W s y hy
    have hy' : y.val ∈ H.obj W := ⟨y, hy, rfl⟩
    obtain ⟨u, hu⟩ := (h y.val y.property).2 (F.presheaf.germ _ y.val hy' s)
    obtain ⟨O, hyO, j, k, hjk⟩ := F.presheaf.germ_eq y.val y.property hy' (e u) s hu
    let L : Opens U := (Opens.map U.inclusion').obj O ⊓ W
    let l : L ⟶ W := homOfLE inf_le_right
    let a : H.obj L ⟶ O := homOfLE (by
      rintro _ ⟨z, hz, rfl⟩
      exact hz.1)
    refine ⟨L, l, ⟨u, ?_⟩, hyO, hy⟩
    exact (ConcreteCategory.congr_hom (F.obj.map_comp j.op a.op) (e u)).trans
      ((congrArg (F.obj.map a.op) hjk).trans
        (ConcreteCategory.congr_hom (F.obj.map_comp k.op a.op) s).symm)
  let φ : (constantSheaf J (ModuleCat.{0} ℂ)).obj V ⟶ G := ⟨sheafifyLift J t G.property⟩
  have hφ : toSheafify J P ≫ φ.hom = t := toSheafify_sheafifyLift _ _ _
  have : IsIso φ := (Sheaf.isLocallyBijective_iff_isIso φ).mp
    ⟨(Presheaf.comp_isLocallyInjective_iff J (toSheafify J P) φ.hom).mp (hφ.symm ▸ hti),
     (Presheaf.comp_isLocallySurjective_iff J (toSheafify J P) φ.hom).mp (hφ.symm ▸ hts)⟩
  exact ⟨(U.isOpenEmbedding.sheafPullbackIso (ModuleCat.{0} ℂ)).app F ≪≫ (asIso φ).symm⟩

variable {S : Finset ℂ} {r : ℕ} {A : Matrix (Fin r) (Fin r) RationalFunctions}

/-- Let `A` be a square matrix of rational functions with poles in the finite set `S`. Restricting
a solution section over `U` to a smaller open `W` does not change its value at an affine point `z`
of `W`. -/
private lemma restrict_apply (hA : PolesWithin S A) {U W : Opens (puncturedLine S)} (i : W ⟶ U)
    (f : solutionSections S A hA U) {z : ℂ} (hz : z ∈ ambientOpen S W) :
    (restrictSolution S A hA i.le f).val z = f.val z := by
  simp [restrictSolution, hz]

/-- Let `A` be an `r × r` matrix of rational functions with poles in the finite set `S`. Every point
`x` of the punctured line has an open neighbourhood `U` with a linear map from `ℂ^r` to the sections
of the solution sheaf over `U` whose composite with the germ map at each point of `U` is
bijective. -/
private lemma exists_local_frame (hA : PolesWithin S A) (x : puncturedLine S) :
    ∃ U : Opens (puncturedLine S), x ∈ U ∧
      ∃ e : ModuleCat.of ℂ (Fin r → ℂ) ⟶ (solutionSheaf S A hA).obj.obj (op U),
        ∀ y : puncturedLine S, ∀ hy : y ∈ U,
          Function.Bijective (e ≫ (solutionSheaf S A hA).presheaf.germ U y hy) := by
  classical
  have hdiff (i j : Fin r) : DifferentiableOn ℂ (fun z ↦ evaluatedAt hA z i j) {z | z ∉ S} :=
    fun z hz ↦ DifferentiableAt.differentiableWithinAt <|
      (A i j).num.differentiableAt.div (A i j).denom.differentiableAt (hA z hz i j)
  obtain ⟨ρ, hρ, -, Φ, Ψ, -, h⟩ := exists_fundamentalMatrix
    (S.finite_toSet.isClosed.isOpen_compl.mem_nhds x.property) hdiff
  let P : TopCat.Presheaf (ModuleCat.{0} ℂ) (puncturedLine S) := solutionPresheaf S A hA
  let U : Opens (puncturedLine S) :=
    ⟨Subtype.val ⁻¹' ball x.val ρ, isOpen_ball.preimage continuous_subtype_val⟩
  have hU {z : ℂ} (hz : z ∈ ambientOpen S U) : z ∈ ball x.val ρ := by
    obtain ⟨w, hw, rfl⟩ := hz
    exact hw
  let s (v : Fin r → ℂ) (z : ℂ) : EuclideanSpace ℂ (Fin r) :=
    if z ∈ ambientOpen S U then WithLp.toLp 2 (Φ z *ᵥ v) else 0
  have hs (v : Fin r → ℂ) {z : ℂ} (hz : z ∈ ambientOpen S U) : s v z = WithLp.toLp 2 (Φ z *ᵥ v) :=
    ite_eq_left hz
  let e : (Fin r → ℂ) →ₗ[ℂ] solutionSections S A hA U :=
    { toFun v := ⟨s v, fun z hz ↦ ite_eq_right hz, fun z hz i ↦ by
        have hd := (h z (hU hz)).1.matrix_mulVec (hasDerivAt_const z v)
        rw [Matrix.mulVec_zero, add_zero, ← Matrix.mulVec_mulVec] at hd
        rw [hs v hz]
        exact (hasDerivAt_pi.mp hd i).hasDerivWithinAt.congr
          (fun t ht ↦ by rw [hs v ht]) (by rw [hs v hz])⟩
      map_add' v w := by
        ext z : 2
        by_cases hz : z ∈ ambientOpen S U <;> simp [s, hz, Matrix.mulVec_add]
      map_smul' c v := by
        ext z : 2
        by_cases hz : z ∈ ambientOpen S U <;> simp [s, hz, Matrix.mulVec_smul] }
  refine ⟨U, mem_ball_self hρ, ModuleCat.ofHom e ≫ (solutionUnit S A hA).app (op U), fun y hy ↦ ?_⟩
  have hyU : y.val ∈ ambientOpen S U := ⟨y, hy, rfl⟩
  let T := TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℂ) y
  have : IsIso (T.map (solutionUnit S A hA)) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y _ P
  change Function.Bijective (((solutionUnit S A hA).app (op U) ≫
    (solutionSheaf S A hA).presheaf.germ U y hy) ∘ e)
  rw [← TopCat.Presheaf.stalkFunctor_map_germ]
  refine (ConcreteCategory.bijective_of_isIso (T.map (solutionUnit S A hA))).comp
    (f := P.germ U y hy ∘ e) ⟨fun v w hvw ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨W, hyW, i, j, hij⟩ := P.germ_eq y hy hy (e v) (e w) hvw
    have hyW' : y.val ∈ ambientOpen S W := ⟨y, hyW, rfl⟩
    have he := (restrict_apply hA i (e v) hyW').symm.trans
      ((congrArg (fun f : solutionSections S A hA W ↦ f.val y.val) hij).trans
        (restrict_apply hA j (e w) hyW'))
    have hvw : Φ y.val *ᵥ v = Φ y.val *ᵥ w :=
      congrArg WithLp.ofLp ((hs v hyU).symm.trans (he.trans (hs w hyU)))
    simpa [Matrix.mulVec_mulVec, (h _ (hU hyU)).2.2.2] using congrArg (Ψ y.val *ᵥ ·) hvw
  · obtain ⟨O, hO, hyO, g, rfl⟩ := P.exists_le_germ_eq a hy
    change solutionSections S A hA O at g
    obtain ⟨d, hd, hsub⟩ := Metric.isOpen_iff.mp (isOpen_ambientOpen S O) y.val ⟨y, hyO, rfl⟩
    have hball {z : ℂ} (hz : z ∈ ball y.val d) := h z (hU (ambientOpen_mono S hO (hsub hz)))
    have hconst (z : ℂ) (hz : z ∈ ball y.val d) :
        HasDerivAt (fun t ↦ Ψ t *ᵥ (g.val t).ofLp) 0 z := by
      have hg := (hball hz).2.1.matrix_mulVec (hasDerivAt_pi.mpr fun i ↦
        (g.property.2 z (hsub hz) i).hasDerivAt ((isOpen_ambientOpen S O).mem_nhds (hsub hz)))
      rwa [Matrix.neg_mulVec, Matrix.mulVec_mulVec, neg_add_cancel] at hg
    let W : Opens (puncturedLine S) :=
      O ⊓ ⟨Subtype.val ⁻¹' ball y.val d, isOpen_ball.preimage continuous_subtype_val⟩
    let j : W ⟶ O := homOfLE inf_le_left
    let i : W ⟶ U := homOfLE (inf_le_left.trans hO)
    let v := Ψ y.val *ᵥ (g.val y.val).ofLp
    have he : P.map i.op (e v) = P.map j.op g := by
      refine Subtype.ext (funext fun z ↦ ?_)
      by_cases hz : z ∈ ambientOpen S W
      · refine (restrict_apply hA i (e v) hz).trans (Eq.trans ?_ (restrict_apply hA j g hz).symm)
        have hzd : z ∈ ball y.val d := by
          obtain ⟨w, hw, rfl⟩ := hz
          exact hw.2
        have hv : v = Ψ z *ᵥ (g.val z).ofLp := isOpen_ball.is_const_of_deriv_eq_zero
          (convex_ball y.val d).isPreconnected
          (fun w hw ↦ (hconst w hw).differentiableAt.differentiableWithinAt)
          (fun w hw ↦ (hconst w hw).deriv) (mem_ball_self hd) hzd
        rw [hv]
        refine (hs _ (ambientOpen_mono S i.le hz)).trans ?_
        rw [Matrix.mulVec_mulVec, (hball hzd).2.2.1, Matrix.one_mulVec]
      · exact ((P.map i.op (e v)).property.1 z hz).trans ((P.map j.op g).property.1 z hz).symm
    have hyW : y ∈ W := ⟨hyO, mem_ball_self hd⟩
    exact ⟨v, (P.germ_res_apply i y hyW (e v)).symm.trans
      ((congrArg (P.germ W y hyW) he).trans (P.germ_res_apply j y hyW g))⟩

/-- Actual holomorphic solutions form a complex local system of rank `r` (every stalk has
dimension `r`) where all actual matrix coefficient denominators are nonzero. -/
public theorem solutions_local_system (S : Finset ℂ) (r : ℕ)
    (A : Matrix (Fin r) (Fin r) RationalFunctions) (hA : PolesWithin S A) :
    IsFiniteRankLocalSystem ℂ (puncturedLine S) (solutionSheaf S A hA) ∧
      ∀ z : puncturedLine S, Module.finrank ℂ ((solutionSheaf S A hA).presheaf.stalk z) = r := by
  constructor <;> intro x <;> obtain ⟨U, hx, e, he⟩ := exists_local_frame hA x
  · exact ⟨U, hx, _, inferInstanceAs (FiniteDimensional ℂ (Fin r → ℂ)),
      constant_on_open _ U _ e he⟩
  · exact (LinearEquiv.ofBijective _ (he x hx)).finrank_eq.symm.trans (Module.finrank_fin_fun ℂ)

end WantedExt.AlgebraicGeometry.RegularSingularRiemannHilbertWanted
