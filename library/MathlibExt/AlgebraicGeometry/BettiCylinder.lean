/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.BettiPullbackComposition
public import Mathlib.Topology.Homotopy.Basic
import MathlibExt.AlgebraicGeometry.BettiKunneth.TopologicalKunneth
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Homotopy invariance for rational Betti pullbacks from compact Hausdorff spaces

For a compact Hausdorff space `X`, Künneth expresses each class of the cylinder `I × X` in
terms of classes on `I` and `X`. Restriction to a time slice kills the positive-degree terms
from `I` because a constant map factors through a point. The degree-zero terms from `I` are
scalars, so both endpoint restrictions agree. This only needs the dimension bound on `I`,
not a separate computation of its positive cohomology.
-/

public section

namespace MathlibExt.AlgebraicGeometry.BettiFunctoriality

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopCat Opposite CategoryTheory.Abelian
open PerverseSheaves BettiRealization BettiKunneth
open scoped TensorProduct Topology
attribute [local instance] HasDerivedCategory.standard
attribute [local instance high] CategoryTheory.Abelian.toPreadditive
variable {X Y Z : TopCat.{0}}

private theorem one_ne (z : Z) : BettiKunneth.one z ≠ 0 := by
  let P : TopCat.Presheaf (ModuleCat.{0} ℚ) Z :=
    (Functor.const (Opens Z)ᵒᵖ).obj (ModuleCat.of ℚ ℚ)
  let η := toSheafify (Opens.grothendieckTopology Z) P
  have : IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) z).map η) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso z (ModuleCat.{0} ℚ) P
  intro h
  have h' : P.germ ⊤ z trivial (1 : ℚ) = P.germ ⊤ z trivial (0 : ℚ) := by
    apply (ConcreteCategory.bijective_of_isIso
      ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) z).map η)).injective
    refine (TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ z (Opens.mem_top z) η
      (1 : ℚ)).trans (h.trans ?_)
    let m := ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) z).map η).hom
    exact ((congrArg m (map_zero (P.germ ⊤ z (Opens.mem_top z)).hom)).trans (map_zero m)).symm
  obtain ⟨V, hv, i, j, he⟩ := P.germ_eq z (Opens.mem_top z) (Opens.mem_top z) _ _ h'
  exact one_ne_zero (α := ℚ) he

private theorem val_scalar (c : ℚ) (z : Z) :
    val (c • 𝟙 (rationalConstantSheaf Z)) z = c • BettiKunneth.one z := by
  unfold val
  rw [Functor.map_smul, (st z).map_id]
  rfl

private theorem scalar_end [PreconnectedSpace Z]
    (a : rationalConstantSheaf Z ⟶ rationalConstantSheaf Z) :
    ∃ c : ℚ, a = c • 𝟙 _ := by
  choose u hu using fun z : Z ↦ exists_eq_smul_one z (val a z)
  have hl : IsLocallyConstant u := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun z ↦ ?_
    obtain ⟨V, hz, hv⟩ := exists_open_val_eq_zero (a - u z • 𝟙 _) z (by
      rw [val_sub, val_scalar, hu, sub_self])
    filter_upwards [V.isOpen.mem_nhds hz] with w hw
    have h := hv w hw
    rw [val_sub, val_scalar, hu, sub_eq_zero] at h
    exact smul_left_injective ℚ (one_ne w) h
  obtain ⟨c, rfl'⟩ := hl.exists_eq_const
  exact ⟨c, val_ext fun z ↦ by rw [hu, val_scalar, rfl']; rfl⟩

/-- On a preconnected space every rational Betti class of degree zero is a scalar multiple
of the identity class. -/
theorem exists_smul_unit_of_preconnected [PreconnectedSpace Z] (a : Cohomology Z 0) :
    ∃ c : ℚ, a = c • ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 (rationalUnit Z)) := by
  obtain ⟨b, hb⟩ := (ShiftedHom.homEquiv (0 : ℤ) rfl).surjective a
  obtain ⟨f, rfl⟩ := (DerivedCategory.singleFunctor (RationalSheaf Z) 0).map_surjective b
  obtain ⟨c, rfl⟩ := scalar_end f
  refine ⟨c, ?_⟩
  rw [← hb, ShiftedHom.homEquiv_apply, Functor.map_smul, CategoryTheory.Functor.map_id,
    ShiftedHom.mk₀, ShiftedHom.mk₀, Linear.smul_comp]

private theorem point_vanish {k : ℕ} (hk : 0 < k) (a : Cohomology (TopCat.of Unit) (k : ℤ)) :
    a = 0 := by
  have h : NoCohAbove (rationalConstantSheaf (TopCat.of Unit)) 0 := by
    refine noCohAbove_of_local_coordinates (fun z ↦ ⟨⊤, Opens.mem_top z, 0, ?_⟩) _
    exact fun _ _ _ ↦ Subsingleton.elim _ _
  obtain ⟨b, hb⟩ := Ext.homEquiv.surjective a
  change b.hom = a at hb
  rw [← hb, h k hk b, Ext.zero_hom]

private theorem bounds : NoCohAbove (rationalConstantSheaf (TopCat.of unitInterval)) 1 := by
  refine noCohAbove_of_local_coordinates ?_ _
  intro z
  let ϕ : C((⊤ : Opens unitInterval), Fin 1 → ℝ) :=
    ⟨fun x _ ↦ x.1.1, continuous_pi fun _ ↦ continuous_subtype_val.comp continuous_subtype_val⟩
  exact ⟨⊤, Opens.mem_top z, ϕ, fun x y h ↦ Subtype.ext (Subtype.ext (congrFun h 0))⟩

private theorem proj [CompactSpace X] [T2Space X] [T2Space Y] :
    HasFibreSections (W := TopCat.of (X × Y)) (X := X) (Y := Y)
      (TopCat.ofHom ContinuousMap.fst) (TopCat.ofHom ContinuousMap.snd) := by
  refine ⟨fun y ↦ ?_⟩
  let s : X ⟶ TopCat.of (X × Y) :=
    TopCat.ofHom ⟨fun x ↦ (x, y), continuous_id.prodMk continuous_const⟩
  refine ⟨s, rfl, s.hom.continuous.isClosedEmbedding (fun _ _ h ↦ congrArg Prod.fst h), ?_⟩
  ext ⟨x, v⟩
  exact ⟨by rintro ⟨x', h⟩; exact (congrArg Prod.snd h).symm,
    fun h ↦ ⟨x, Prod.ext rfl (show v = y from h).symm⟩⟩

private theorem const_apply [PreconnectedSpace Z] (z w : Z) (k : ℕ) (a : Cohomology Z k) :
    cohomologyPullback (Z := X) (TopCat.ofHom (ContinuousMap.const X z)) k a =
      cohomologyPullback (TopCat.ofHom (ContinuousMap.const X w)) k a := by
  by_cases hk : k = 0
  · subst k
    obtain ⟨c, hc⟩ := exists_smul_unit_of_preconnected a
    change cohomologyPullback _ 0 a = cohomologyPullback _ 0 a
    rw [hc, map_smul, map_smul, cohomologyPullback_mk₀_id, cohomologyPullback_mk₀_id]
  let p : X ⟶ TopCat.of Unit := TopCat.ofHom (ContinuousMap.const X ())
  let i (u : Z) : TopCat.of Unit ⟶ Z := TopCat.ofHom (ContinuousMap.const Unit u)
  change cohomologyPullback (p ≫ i z) k a = cohomologyPullback (p ≫ i w) k a
  rw [← cohomologyPullback_comp, ← cohomologyPullback_comp,
    point_vanish (Nat.pos_of_ne_zero hk) (cohomologyPullback (i z) k a),
    point_vanish (Nat.pos_of_ne_zero hk) (cohomologyPullback (i w) k a)]

private theorem slice {W : TopCat.{0}} [CompactSpace W] [T2Space W] [CompactSpace X] [T2Space X]
    {p : W ⟶ Z} {q : W ⟶ X} (hpq : HasFibreSections p q) {d : ℕ}
    (hd : NoCohAbove (rationalConstantSheaf Z) d) (s t : X ⟶ W)
    (hs : ∀ (k : ℕ) (a : Cohomology Z k),
      cohomologyPullback (s ≫ p) k a = cohomologyPullback (t ≫ p) k a)
    (ht : s ≫ q = t ≫ q) (n : ℤ) (x : Cohomology W n) :
    cohomologyPullback s n x = cohomologyPullback t n x := by
  let κ := cupMap ℚ (pb p).mapDerivedCategory (pb q).mapDerivedCategory
    (unitIso (pb p) (unitPb p)) (unitIso (pb q) (unitPb q)) d n
  have h : cohomologyPullback s n ∘ₗ κ = cohomologyPullback t n ∘ₗ κ := by
    refine LinearMap.pi_ext' fun i ↦ TensorProduct.ext' fun a b ↦ ?_
    change cohomologyPullback s n (κ (Pi.single i (a ⊗ₜ[ℚ] b))) =
      cohomologyPullback t n (κ (Pi.single i (a ⊗ₜ[ℚ] b)))
    have hv : κ (Pi.single i (a ⊗ₜ[ℚ] b)) =
        ShiftedHom.comp (cohomologyPullback p _ a) (cohomologyPullback q _ b)
          (sub_add_cancel n (i.val : ℤ)) := cupMap_single ℚ _ _ _ _ d n i a b
    rw [hv, cohomologyPullback_shiftedComp, cohomologyPullback_shiftedComp,
      cohomologyPullback_comp, cohomologyPullback_comp, cohomologyPullback_comp,
      cohomologyPullback_comp, hs, ht]
  obtain ⟨v, hv⟩ := (hpq.bijective_cupMap hd n).surjective x
  rw [← hv]
  exact LinearMap.congr_fun h v

/-- Homotopic continuous maps from a compact Hausdorff space to any topological space induce
the same pullback in every degree of rational Betti cohomology of the constant sheaf. -/
theorem cohomologyPullback_eq_of_homotopic [CompactSpace X] [T2Space X] (f g : X ⟶ Y)
    (h : ContinuousMap.Homotopic f.hom g.hom) (n : ℤ) :
    cohomologyPullback f n = cohomologyPullback g n := by
  obtain ⟨H⟩ := h
  let W := TopCat.of (unitInterval × X)
  let F : W ⟶ Y := TopCat.ofHom H.toContinuousMap
  let s (t : unitInterval) : X ⟶ W := TopCat.ofHom
    ⟨fun x ↦ (t, x), continuous_const.prodMk continuous_id⟩
  have h0 : s 0 ≫ F = f := by ext x; exact H.map_zero_left x
  have h1 : s 1 ≫ F = g := by ext x; exact H.map_one_left x
  apply LinearMap.ext
  intro a
  rw [← h0, ← h1, ← cohomologyPullback_comp, ← cohomologyPullback_comp]
  exact slice (proj (X := TopCat.of unitInterval) (Y := X)) bounds (s 0) (s 1)
    (const_apply (X := X) (Z := TopCat.of unitInterval) 0 1) rfl n _

end MathlibExt.AlgebraicGeometry.BettiFunctoriality
