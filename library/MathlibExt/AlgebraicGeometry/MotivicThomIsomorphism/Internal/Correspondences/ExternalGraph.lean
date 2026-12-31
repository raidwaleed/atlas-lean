/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicFinitePowerCycles
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Correspondences.GraphPieces
public import MathlibExt.AlgebraicGeometry.FiniteTransferProductModels

/-!
# External products of graphs

The external product of the finite correspondences of two maps `a : U ⟶ X` and `b : V ⟶ Y` of
smooth schemes is the finite correspondence of `a × b` (`external_graph`). So the tensor product
of correspondences agrees with the product of schemes on maps of schemes (`tensor_graph`).

Proof: for a component of `U` and one of `V`, the external scheme is an open piece of `U × V`, so it
is reduced and its multiplicities are one. These pieces are disjoint and cover `U × V`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.GraphProducts
open _root_.CategoryTheory _root_.CategoryTheory.Limits
open _root_.AlgebraicGeometry TopologicalSpace Topology
open MathlibExt.AlgebraicGeometry FiniteTransferCycleModels FiniteTransferProductModels
open MathlibExt.AlgebraicGeometry.MotivicFinitePowerCycles (productMap)

variable {k : Type} [Field k] {P : SmoothProductSystem k}

lemma productMap_fst {U X V Y : SmoothScheme k} (a : U ⟶ X) (b : V ⟶ Y) :
    productMap P a b ≫ (P.geometry X Y).fst = (P.geometry U V).fst ≫ a :=
  (Category.assoc _ _ _).trans (P.map_fst U X V Y a b)

lemma productMap_snd {U X V Y : SmoothScheme k} (a : U ⟶ X) (b : V ⟶ Y) :
    productMap P a b ≫ (P.geometry X Y).snd = (P.geometry U V).snd ≫ b :=
  (Category.assoc _ _ _).trans (P.map_snd U X V Y a b)

/- A generator is determined by its support. -/
lemma generator_ext {U X : SmoothScheme k} {g h : Generator U X}
    (e : (g.support : Set (productScheme U X)) = h.support) : g = h := by
  cases g with | mk s hs => cases h with | mk t ht =>
    obtain rfl : s = t := SetLike.coe_injective e
    rfl

section Piece
variable (G : GraphSystem k) {U X V Y : SmoothScheme k} (a : U ⟶ X) (b : V ⟶ Y)
  (z : irreducibleComponents U.scheme.left) (w : irreducibleComponents V.scheme.left)
  (D : ExternalGeometry P ((G.geometry U X a).image z) ((G.geometry V Y b).image w))

/- The projection of an external scheme to the source. -/
def source : externalScheme ((G.geometry U X a).image z) ((G.geometry V Y b).image w) ⟶
    (P.obj U V).scheme.left :=
  D.projection.map ≫ pullback.fst (P.obj U V).scheme.hom (P.obj X Y).scheme.hom

/- The inclusion of a component of the source of a graph. -/
abbrev pieceTo : ((G.geometry U X a).image z).presentation.scheme ⟶ U.scheme.left :=
  ((G.geometry U X a).image z).presentation.inclusion ≫ pullback.fst U.scheme.hom X.scheme.hom

private lemma source_fst : source G a b z w D ≫ (P.geometry U V).fst.left =
    pullback.fst (generatorBase _) (generatorBase _) ≫ pieceTo G a z :=
  (Category.assoc _ _ _).trans D.projection.firstSource

private lemma source_snd : source G a b z w D ≫ (P.geometry U V).snd.left =
    pullback.snd (generatorBase _) (generatorBase _) ≫ pieceTo G b w :=
  (Category.assoc _ _ _).trans D.projection.secondSource

/- Up to the identification of the product, it is the product of the two inclusions. -/
lemma source_iso : source G a b z w D ≫ (P.geometry U V).iso.hom =
    pullback.map (generatorBase ((G.geometry U X a).image z))
      (generatorBase ((G.geometry V Y b).image w)) U.scheme.hom V.scheme.hom
      (pieceTo G a z) (pieceTo G b w) (𝟙 _)
      (by rw [Category.comp_id]; exact (Category.assoc _ _ _).symm)
      (by rw [Category.comp_id]; exact (Category.assoc _ _ _).symm) := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc]
    exact source_fst G a b z w D
  · rw [pullback.lift_snd, Category.assoc]
    exact source_snd G a b z w D

/- It is an open immersion. -/
lemma source_open : IsOpenImmersion (source G a b z w D) := by
  have h₁ := (graph_piece G a z).1
  have h₂ := (graph_piece G b w).1
  have h : IsOpenImmersion (source G a b z w D ≫ (P.geometry U V).iso.hom) := by
    rw [source_iso]
    infer_instance
  have e : source G a b z w D = (source G a b z w D ≫ (P.geometry U V).iso.hom) ≫
      (P.geometry U V).iso.inv := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [e]
  infer_instance

/- Its image is the product of the two components. -/
private lemma source_range : Set.range (source G a b z w D) =
    (P.geometry U V).fst.left ⁻¹' z.1 ∩ (P.geometry U V).snd.left ⁻¹' w.1 := by
  have h := congrArg (fun f : _ ⟶ productScheme U V => Set.range f) (source_iso G a b z w D)
  have h' := h.trans (Scheme.Pullback.range_map _ _ _ _ _ _ _ _ _)
  rw [(graph_piece G a z).2.1, (graph_piece G b w).2.1] at h'
  have e : Set.range (source G a b z w D) = (P.geometry U V).iso.hom ⁻¹'
      Set.range (source G a b z w D ≫ (P.geometry U V).iso.hom) := by
    have hc : Set.range (source G a b z w D ≫ (P.geometry U V).iso.hom) =
        (P.geometry U V).iso.hom '' Set.range (source G a b z w D) := by
      rw [← Set.range_comp]
      rfl
    rw [hc, Set.preimage_image_eq _ (P.geometry U V).iso.hom.isOpenEmbedding.injective]
  rw [e, h']
  rfl

/- The external scheme lies on the graph of the product. -/
private lemma source_graph :
    D.projection.map = source G a b z w D ≫ graphMap (productMap P a b) := by
  have ha : ((G.geometry U X a).image z).presentation.inclusion ≫
      pullback.snd U.scheme.hom X.scheme.hom = pieceTo G a z ≫ a.left := by
    refine (congrArg (· ≫ pullback.snd U.scheme.hom X.scheme.hom) (graph_piece G a z).2.2).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))
  have hb : ((G.geometry V Y b).image w).presentation.inclusion ≫
      pullback.snd V.scheme.hom Y.scheme.hom = pieceTo G b w ≫ b.left := by
    refine (congrArg (· ≫ pullback.snd V.scheme.hom Y.scheme.hom) (graph_piece G b w).2.2).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))
  have e₁ : (productMap P a b).left ≫ (P.geometry X Y).fst.left = (P.geometry U V).fst.left ≫
      a.left :=
    congrArg (fun f : P.obj U V ⟶ X => f.left) (productMap_fst (P := P) a b)
  have e₂ : (productMap P a b).left ≫ (P.geometry X Y).snd.left = (P.geometry U V).snd.left ≫
      b.left :=
    congrArg (fun f : P.obj U V ⟶ Y => f.left) (productMap_snd (P := P) a b)
  apply pullback.hom_ext
  · refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (source G a b z w D ≫ ·) (pullback.lift_fst _ _ _)).symm
    exact (Category.comp_id _).symm
  · refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (source G a b z w D ≫ ·) (pullback.lift_snd _ _ _)).symm
    apply (cancel_mono (P.geometry X Y).iso.hom).1
    apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine D.projection.firstTarget.trans ?_
      refine (congrArg (_ ≫ ·) ha).trans (Eq.trans ?_ (congrArg (_ ≫ ·) e₁).symm)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a.left)
        (source_fst G a b z w D)).symm.trans (Category.assoc _ _ _))
    · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine D.projection.secondTarget.trans ?_
      refine (congrArg (_ ≫ ·) hb).trans (Eq.trans ?_ (congrArg (_ ≫ ·) e₂).symm)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b.left)
        (source_snd G a b z w D)).symm.trans (Category.assoc _ _ _))

/- The support attached to a component of the external scheme. -/
private lemma image_eq_graph (c : irreducibleComponents
    (externalScheme ((G.geometry U X a).image z) ((G.geometry V Y b).image w))) :
    D.image c = (G.geometry _ _ (productMap P a b)).image
      ⟨closure (source G a b z w D '' c.1),
        image_component (source_open G a b z w D).base_open c⟩ := by
  let e : irreducibleComponents (P.obj U V).scheme.left := ⟨closure (source G a b z w D '' c.1),
    image_component (source_open G a b z w D).base_open c⟩
  have hc := c.2.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ c.2)
  have he := e.2.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ e.2)
  have hx : source G a b z w D c.2.1.genericPoint = e.2.1.genericPoint :=
    (hc.image (source G a b z w D).continuous).eq he
  apply generator_ext
  refine (D.image_eq c).trans (Eq.trans ?_ ((G.geometry _ _ (productMap P a b)).image_eq e).symm)
  rw [← hx]
  exact congrArg (fun f : _ ⟶ productScheme (P.obj U V) (P.obj X Y) =>
    closure {f c.2.1.genericPoint}) (source_graph G a b z w D)

include D in
/- All multiplicities are one. -/
lemma length_eq_one (c : irreducibleComponents
    (externalScheme ((G.geometry U X a).image z) ((G.geometry V Y b).image w))) :
    Module.length ((externalScheme _ _).presheaf.stalk c.2.1.genericPoint)
      ((externalScheme _ _).presheaf.stalk c.2.1.genericPoint) = 1 := by
  have := source_open G a b z w D
  have : IsReduced (externalScheme ((G.geometry U X a).image z) ((G.geometry V Y b).image w)) :=
    isReduced_of_isOpenImmersion (source G a b z w D)
  let _ := (isField_stalk_of_closure_mem_irreducibleComponents _ c.2.1.genericPoint
    (genericPoints.ofComponent c).property).toField
  exact Module.length_eq_one _ _

end Piece

/- The external product of sums of generators. -/
private lemma externalCycles_sum (E : ExternalSystem P) {U X V Y : SmoothScheme k} {ι κ : Type*}
    [Fintype ι]
    [Fintype κ] (g : ι → Generator U X) (h : κ → Generator V Y) :
    externalCycles E (∑ i, generatorCycle (g i)) (∑ j, generatorCycle (h j)) =
      ∑ i, ∑ j, (E.geometry U X V Y (g i) (h j)).cycle := by
  classical
  have h₂ (g : Generator U X) (m : ℤ) : (∑ j, generatorCycle (h j)).sum
      (fun h n => (m * n) • (E.geometry U X V Y g h).cycle) =
        m • ∑ j, (E.geometry U X V Y g (h j)).cycle := by
    rw [← Finsupp.sum_finsetSum_index (by simp) (by intro a b₁ b₂; rw [mul_add, add_zsmul]),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [generatorCycle, Finsupp.sum_single_index (by simp), mul_one]
  unfold externalCycles
  simp only [h₂]
  rw [← Finsupp.sum_finsetSum_index (by simp) (by intro a b₁ b₂; rw [add_zsmul])]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [generatorCycle, Finsupp.sum_single_index (by simp), one_smul]

/- **The external product of two graphs is the graph of the product.** -/
theorem external_graph (E : ExternalSystem P) (G : GraphSystem k) {U X V Y : SmoothScheme k}
    (a : U ⟶ X) (b : V ⟶ Y) :
    externalCycles E (graphCycle G a) (graphCycle G b) = graphCycle G (productMap P a b) := by
  classical
  let _ := U.noetherian
  let _ := V.noetherian
  let _ := (P.obj U V).noetherian
  have f₁ : Finite (irreducibleComponents U.scheme.left) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  have f₂ : Finite (irreducibleComponents V.scheme.left) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  have f₃ : Finite (irreducibleComponents (P.obj U V).scheme.left) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  let _ := Fintype.ofFinite (irreducibleComponents U.scheme.left)
  let _ := Fintype.ofFinite (irreducibleComponents V.scheme.left)
  let _ := Fintype.ofFinite (irreducibleComponents (P.obj U V).scheme.left)
  let D (i : irreducibleComponents U.scheme.left × irreducibleComponents V.scheme.left) :=
    E.geometry U X V Y ((G.geometry U X a).image i.1) ((G.geometry V Y b).image i.2)
  let S (i : irreducibleComponents U.scheme.left × irreducibleComponents V.scheme.left) :=
    externalScheme ((G.geometry U X a).image i.1) ((G.geometry V Y b).image i.2)
  have f₄ (i) : Finite (irreducibleComponents (S i)) :=
    let _ := (D i).noetherian
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  let _ (i) : Fintype (irreducibleComponents (S i)) := Fintype.ofFinite _
  have hn (i) := (source_open G a b i.1 i.2 (D i)).base_open
  let f (e : irreducibleComponents (P.obj U V).scheme.left) : Cycles (P.obj U V) (P.obj X Y) :=
    generatorCycle ((G.geometry _ _ (productMap P a b)).image e)
  -- the cycle of one pair of components
  have hD (i) : (D i).cycle = ∑ c : irreducibleComponents (S i), f (pieceMap hn ⟨i, c⟩) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [length_eq_one G a b i.1 i.2 (D i) c, image_eq_graph G a b i.1 i.2 (D i) c]
    simp only [ENat.toNat_one, Nat.cast_one, one_smul]
    rfl
  -- the pieces are disjoint and cover the product
  have hb : Function.Bijective (pieceMap hn) := by
    refine pieceMap_bijective hn (fun i j h => ?_) fun t => ?_
    · obtain ⟨t, h₁, h₂⟩ := h
      have h₁ := (source_range G a b i.1 i.2 (D i)).subset h₁
      have h₂ := (source_range G a b j.1 j.2 (D j)).subset h₂
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · exact (component_eq_connected G i.1 h₁.1).trans (component_eq_connected G j.1 h₂.1).symm
      · exact (component_eq_connected G i.2 h₁.2).trans (component_eq_connected G j.2 h₂.2).symm
    · refine ⟨⟨⟨_, irreducibleComponent_mem_irreducibleComponents ((P.geometry U V).fst.left t)⟩,
        ⟨_, irreducibleComponent_mem_irreducibleComponents ((P.geometry U V).snd.left t)⟩⟩, ?_⟩
      exact (source_range G a b _ _ (D _)).superset ⟨mem_irreducibleComponent,
          mem_irreducibleComponent⟩
  change externalCycles E (∑ i, generatorCycle ((G.geometry U X a).image i))
    (∑ j, generatorCycle ((G.geometry V Y b).image j)) = ∑ e, f e
  rw [externalCycles_sum, ← Fintype.sum_prod_type']
  calc _ = ∑ i, (D i).cycle := rfl
    _ = ∑ i, ∑ c : irreducibleComponents (S i), f (pieceMap hn ⟨i, c⟩) :=
        Finset.sum_congr rfl fun i _ => hD i
    _ = ∑ c : Σ i, irreducibleComponents (S i), f (pieceMap hn c) :=
        (Fintype.sum_sigma' fun i c => f (pieceMap hn ⟨i, c⟩)).symm
    _ = _ := hb.sum_comp f

variable {D₀ : CompositionSystem k} {G₀ : GraphSystem k} [CorrespondenceLaws D₀ G₀]
  {E : ExternalSystem P} (C : CorrespondenceProductModel D₀ G₀ P E)

/- **On maps of schemes, the tensor product of correspondences is the product of schemes.** -/
theorem tensor_graph {U X V Y : SmoothScheme k} (a : U ⟶ X) (b : V ⟶ Y) :
    (C.tensor.map ((graphFunctor D₀ G₀).map a)).app ⟨V⟩ ≫
        (C.tensor.obj ⟨X⟩).map ((graphFunctor D₀ G₀).map b) ≫ eqToHom (C.objects_eq ⟨X⟩ ⟨Y⟩) =
      eqToHom (C.objects_eq ⟨U⟩ ⟨V⟩) ≫ (graphFunctor D₀ G₀).map (productMap P a b) := by
  apply (cancel_epi (eqToHom (C.objects_eq ⟨U⟩ ⟨V⟩).symm)).1
  have h := C.maps_eq ⟨U⟩ ⟨X⟩ ⟨V⟩ ⟨Y⟩ ((graphFunctor D₀ G₀).map a) ((graphFunctor D₀ G₀).map b)
  rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact h.trans (external_graph E G₀ a b)

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.GraphProducts
