/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.LocalSystemStalkCoordinates
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Subpath

/-!
# Monodromy of a locally constant coefficient sheaf

A frame gives a sheet for each **constant** coordinate vector. All locally constant
sections on the frame open need not be determined by one germ, since the open need
not be connected. Use the sheets to exhibit the étalé space as a covering, then
subdivide paths to prove that its transport is linear on stalks.
-/

open CategoryTheory Opposite TopologicalSpace Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false
open MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry
open MathlibExt.AlgebraicGeometry.HarmonicReconstructionInterfaces
open MathlibExt.AlgebraicGeometry.FlatBundleMonodromyModels

noncomputable section

variable {M : Type} [TopologicalSpace M]

namespace LocalSystemTransport

variable {G : CoefficientSheaf (M := M)} {U : Opens M} {r : ℕ}

private abbrev presheaf (G : CoefficientSheaf (M := M)) :
    TopCat.Presheaf (ModuleCat.{0} ℂ) (TopCat.of M) := G.obj

private abbrev base (G : CoefficientSheaf (M := M)) : (presheaf G).EtaleSpace → M :=
  TopCat.Presheaf.EtaleSpace.base

private def sheet (F : LocalCoefficientFrame G U r) (v : FiberCoordinates r)
    (x : U) : (presheaf G).EtaleSpace :=
  ⟨x.val, ((presheaf G).germ U x.val x.property).hom
    ((F.coordinates U le_rfl).symm (LocallyConstant.const U v))⟩

private theorem sheet_coord (F : LocalCoefficientFrame G U r) (v : FiberCoordinates r)
    (x : M) (hx : x ∈ U) (C : LocalStalkCoordinates F x hx) :
    C.iso (sheet F v ⟨x, hx⟩).germ = v := by
  refine (C.normalized U le_rfl hx ((F.coordinates U le_rfl).symm
    (LocallyConstant.const U v))).trans ?_
  simp only [LinearEquiv.apply_symm_apply]
  rfl

private theorem continuous_sheet (F : LocalCoefficientFrame G U r) (v : FiberCoordinates r) :
    Continuous (sheet F v) := by
  let s := (F.coordinates U le_rfl).symm (LocallyConstant.const U v)
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨V, t, rfl⟩
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx, he⟩
  obtain ⟨W, hw, i, j, e⟩ := (presheaf G).germ_eq x.val x.property hx s t he
  filter_upwards [W.isOpen.preimage (continuous_subtype_val (p := (· ∈ U))) |>.mem_nhds hw]
    with y hy
  refine ⟨j.le hy, ?_⟩
  change ConcreteCategory.hom ((presheaf G).germ U y.val y.property) s = _
  rw [← TopCat.Presheaf.germ_res_apply (presheaf G) i y.val hy s, e,
    TopCat.Presheaf.germ_res_apply]
  rfl

private def chart (F : LocalCoefficientFrame G U r) :
    (base G ⁻¹' (U : Set M)) ≃ₜ U × WithDiscreteTopology (FiberCoordinates r) where
  toFun z := (⟨z.val.base, z.property⟩, .toTopology ⊥
    ((native_local_system_stalk_coordinates G U r F z.val.base z.property).iso z.val.germ))
  invFun w := ⟨sheet F w.2.ofTopology w.1, w.1.property⟩
  left_inv := by
    rintro ⟨⟨x, v⟩, hx⟩
    let C := native_local_system_stalk_coordinates G U r F x hx
    apply Subtype.ext
    exact congrArg (fun w : coefficientStalk G x =>
      (⟨x, w⟩ : (presheaf G).EtaleSpace)) (C.iso.injective (sheet_coord F (C.iso v) x hx C))
  right_inv := by
    rintro ⟨⟨x, hx⟩, ⟨v⟩⟩
    exact Prod.ext rfl (congrArg (WithTopology.toTopology ⊥)
      (sheet_coord F v x hx (native_local_system_stalk_coordinates G U r F x hx)))
  continuous_toFun := by
    refine Continuous.prodMk (((TopCat.Presheaf.EtaleSpace.continuous_base
      (presheaf G)).comp continuous_subtype_val).subtype_mk _) ?_
    rw [continuous_iff_continuousAt]
    rintro ⟨z, hz⟩
    rw [ContinuousAt, nhds_discrete (WithDiscreteTopology (FiberCoordinates r)), tendsto_pure]
    let C := native_local_system_stalk_coordinates G U r F z.base hz
    let v := C.iso z.germ
    let s := (F.coordinates U le_rfl).symm (LocallyConstant.const U v)
    have he : ConcreteCategory.hom ((presheaf G).germ U z.base hz) s = z.germ :=
      C.iso.injective (sheet_coord F v z.base hz C)
    filter_upwards [((continuous_subtype_val.tendsto
      (⟨z, hz⟩ : base G ⁻¹' (U : Set M))).eventually (z.eventually_nhds hz s he))] with w hw
    obtain ⟨hwU, hwg⟩ := hw
    let D := native_local_system_stalk_coordinates G U r F w.val.base hwU
    exact congrArg (WithTopology.toTopology ⊥)
      ((congrArg D.iso hwg).trans (sheet_coord F v w.val.base hwU D))
  continuous_invFun := by
    simp_rw [continuous_iff_continuousAt, continuousAt_prod_of_discrete_right]
    intro w
    exact ((continuous_sheet F w.2.ofTopology).subtype_mk (fun x => x.property)).continuousAt

private theorem covering (h : LocallyConstantFinite G) : IsCoveringMap (base G) := by
  intro x
  obtain ⟨U, hx, r, e, he⟩ := h x
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := WithDiscreteTopology
    (FiberCoordinates r)) ?_
  exact ⟨inferInstance, U, hx, U.isOpen,
    U.isOpen.preimage (TopCat.Presheaf.EtaleSpace.continuous_base (presheaf G)),
    chart (G := G) (U := U) (r := r) ⟨e, he⟩, fun _ => rfl⟩

private def fibre (G : CoefficientSheaf (M := M)) (x : M) :
    coefficientStalk G x ≃ (base G ⁻¹' {x}) where
  toFun v := ⟨⟨x, v⟩, rfl⟩
  invFun z := (show z.val.base = x from z.property) ▸ z.val.germ
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨y, v⟩, hy⟩
    change y = x at hy
    subst y
    rfl

variable (h : LocallyConstantFinite G) {x y z : M}

private def transport (p : Path.Homotopic.Quotient x y) (v : coefficientStalk G x) :
    coefficientStalk G y :=
  (fibre G y).symm ((covering h).monodromy p (fibre G x v))

private theorem transport_refl (v : coefficientStalk G x) :
    transport h (.refl x) v = v := by
  rw [transport, IsCoveringMap.monodromy_refl, id_eq, Equiv.symm_apply_apply]

private theorem transport_trans (p : Path.Homotopic.Quotient x y)
    (q : Path.Homotopic.Quotient y z) (v : coefficientStalk G x) :
    transport h (p.trans q) v = transport h q (transport h p v) := by
  simp only [transport, IsCoveringMap.monodromy_trans_apply, Equiv.apply_symm_apply]

open scoped unitInterval

-- The lift on one frame open is given by a single sheet, including both endpoints.
private theorem local_transport (F : LocalCoefficientFrame G U r) (hx : x ∈ U) (hy : y ∈ U)
    (Cx : LocalStalkCoordinates F x hx) (Cy : LocalStalkCoordinates F y hy)
    (p : Path x y) (hp : Set.range p ⊆ U) (v : coefficientStalk G x) :
    Cy.iso (transport h (.mk p) v) = Cx.iso v := by
  let a := Cx.iso v
  let q : C(I, U) := ⟨fun t => ⟨p t, hp (Set.mem_range_self t)⟩,
    p.continuous.subtype_mk _⟩
  let l : C(I, (presheaf G).EtaleSpace) := ⟨_, (continuous_sheet F a).comp q.continuous⟩
  have h0 : l 0 = (fibre G x v).val := by
    have e : q 0 = ⟨x, hx⟩ := Subtype.ext p.source
    refine (congrArg (sheet F a) e).trans ?_
    exact congrArg (fun w : coefficientStalk G x => (⟨x, w⟩ : (presheaf G).EtaleSpace))
      (Cx.iso.injective (sheet_coord F a x hx Cx))
  have h1 : (covering h).monodromy (.mk p) (fibre G x v) =
      fibre G y (sheet F a ⟨y, hy⟩).germ := by
    apply Subtype.ext
    exact ((covering h).monodromy_eq_apply_one (γ := p) (Γ := l) (e := fibre G x v) rfl h0).trans
      (congrArg (sheet F a) (show q 1 = ⟨y, hy⟩ from Subtype.ext p.target))
  rw [transport, h1, Equiv.symm_apply_apply]
  exact sheet_coord F a y hy Cy

private theorem linear_on_frame (F : LocalCoefficientFrame G U r) (p : Path x y)
    (hp : Set.range p ⊆ U) : IsLinearMap ℂ (transport h (.mk p)) := by
  have hx : x ∈ U := hp ⟨0, p.source⟩
  have hy : y ∈ U := hp ⟨1, p.target⟩
  let Cx := native_local_system_stalk_coordinates G U r F x hx
  let Cy := native_local_system_stalk_coordinates G U r F y hy
  have e := local_transport h F hx hy Cx Cy p hp
  constructor
  · intro v w
    apply Cy.iso.injective
    rw [e, map_add, map_add, e, e]
  · intro c v
    apply Cy.iso.injective
    rw [e, map_smul, map_smul, e]

private theorem linear (p : Path.Homotopic.Quotient x y) : IsLinearMap ℂ (transport h p) := by
  obtain ⟨p⟩ := p
  choose V hV k e he using fun a => h a
  obtain ⟨t, h0, hm, ⟨N, hN⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun a => p ⁻¹' (V a : Set M)) (fun a => (V a).isOpen.preimage p.continuous)
    fun s _ => Set.mem_iUnion.2 ⟨p s, hV (p s)⟩
  have key (n : ℕ) : IsLinearMap ℂ (transport h (.mk (p.subpath (t 0) (t n)))) := by
    induction n with
    | zero =>
      rw [Path.subpath_self, Path.Homotopic.Quotient.mk_refl]
      constructor <;> intros <;> simp only [transport_refl]
    | succ n ih =>
      obtain ⟨a, ha⟩ := ht n
      have hs : Set.range (p.subpath (t n) (t (n + 1))) ⊆ V a := by
        rw [p.range_subpath_of_le _ _ (hm n.le_succ)]
        exact Set.image_subset_iff.mpr ha
      have step := linear_on_frame h (U := V a) (r := k a) ⟨e a, he a⟩
        (p.subpath (t n) (t (n + 1))) hs
      rw [← Path.Homotopic.mk_subpath_trans_mk_subpath p (t 0) (t n) (t (n + 1))]
      constructor
      · intro v w
        simp only [transport_trans, ih.map_add, step.map_add]
      · intro c v
        simp only [transport_trans, ih.map_smul, step.map_smul]
  have last := key N
  rw [h0, hN N le_rfl, Path.subpath_zero_one] at last
  have uncast {a b : M} (ha : a = x) (hb : b = y)
      (hl : IsLinearMap ℂ (transport h (.mk (p.cast ha hb)))) :
      IsLinearMap ℂ (transport h (.mk p)) := by
    subst a b
    exact hl
  exact uncast p.source p.target last

private def model : StalkFunctorModel G where
  functor := {
    obj x := coefficientStalk G x.as
    map p := ModuleCat.ofHom {
      toFun := transport h p
      map_add' := (linear h p).map_add
      map_smul' := (linear h p).map_smul }
    map_id x := by
      ext v
      exact transport_refl h v
    map_comp p q := by
      ext v
      exact transport_trans h p q v }
  objects _ := rfl

end LocalSystemTransport

open LocalSystemTransport

/--
The same actual locally constant sheaf has native path-groupoid transport fixed on every local path.
-/
public def native_local_system_monodromy (G : CoefficientSheaf (M := M))
    (h : LocallyConstantFinite G) : StalkMonodromySource G where
  toStalkFunctorModel := model h
  normalized _ _ F _ _ hx hy Cx Cy p hp := local_transport h F hx hy Cx Cy p hp

end
