/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGBimodulePushforwardModels
import MathlibExt.CategoryTheory.DGModuleHomogeneousMaps
import MathlibExt.CategoryTheory.DGPerfectExtension.GeneratorLifts
import MathlibExt.CategoryTheory.DGSource.DGTensorProduct
import Mathlib.Algebra.Module.Shrink
import Mathlib.Logic.Small.Set

/-!
# The left dual of an enveloping DG module

The dual sends an enveloping arrow through the cochain braiding, Yoneda, and postcomposition.
Its values are the Hom complexes from the given module to the swapped representables.

To resolve this dual without a finiteness hypothesis, adjoin formal fillers. A filler over an
element has the prescribed differential whenever its proposed boundary is closed and maps to
the differential of that element. Interpret finite expressions in pairs of DG modules and
identify expressions equal in every such interpretation. Two coordinates suffice for the lifting
property: the first recovers the expression in the resolution, and the second lifts its image
through a trivial fibration. These interpretations are used to define equality, not enumerated.

## References

* [B. Keller, *Deriving DG categories* (§3.1)][keller1994deriving]
-/

noncomputable section

open CategoryTheory Opposite HomologicalComplex
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGBimodulePushforwardModels
open CochainComplex.HomComplex

namespace WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

universe u

section Resolution

variable {k : Type u} [CommRing k] {C : DGCat k} (M : RightModule k C)

private abbrev dAt (x : Cᵒᵖ) (i : ℤ) := ((M.toEnrichedFunctor.obj x).d i (i + 1)).hom

-- A filler over v has degree i and a proposed boundary in degree i+1.
private inductive Cell : Cᵒᵖ → ℤ → Type u where
  | zero {x i} : Cell x i
  | add {x i} : Cell x i → Cell x i → Cell x i
  | scale {x i} : k → Cell x i → Cell x i
  | diff {x i} : Cell x i → Cell x (i + 1)
  | apply {x y : Cᵒᵖ} {i j p : ℤ} : DGHom k p x y → i + p = j → Cell x i → Cell y j
  | fill {x i} : Fiber M x i → Cell x (i + 1) → Cell x i

private structure Coordinates where
  obj : Bool → RightModule k C
  fill : ∀ {x i}, Fiber M x i → (∀ b, Fiber (obj b) x (i + 1)) → ∀ b, Fiber (obj b) x i

private def interpret (E : Coordinates M) : ∀ {x i}, Cell M x i → ∀ b, Fiber (E.obj b) x i
  | _, _, .zero => 0
  | _, _, .add s t => interpret E s + interpret E t
  | _, _, .scale c t => c • interpret E t
  | _, _, .diff t => fun b ↦ dAt (E.obj b) _ _ (interpret E t b)
  | _, _, .apply a h t => fun b ↦ act (E.obj b) a h (interpret E t b)
  | _, _, .fill v t => E.fill v (interpret E t)

private def original : Coordinates M where
  obj _ := M
  fill v _ _ := v

private abbrev baseValue {x i} (t : Cell M x i) := interpret M (original M) t false

private structure FillSystem extends Coordinates M where
  boundary : ∀ {x i} (v : Fiber M x i) (t : Cell M x (i + 1)),
    dAt M x i v = baseValue M t → (∀ b, dAt (obj b) x (i + 1) (interpret M toCoordinates t b) = 0) →
    ∀ b, dAt (obj b) x i (fill v (interpret M toCoordinates t) b) = interpret M toCoordinates t b

private abbrev Observations (x : Cᵒᵖ) (i : ℤ) := ∀ (E : FillSystem M) b, Fiber (E.obj b) x i

private def observe {x i} (t : Cell M x i) : Observations M x i :=
  fun E ↦ interpret M E.toCoordinates t

private def generated (x : Cᵒᵖ) (i : ℤ) : Submodule k (Observations M x i) where
  carrier := Set.range (observe M)
  zero_mem' := ⟨.zero, rfl⟩
  add_mem' := by rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩; exact ⟨.add s t, rfl⟩
  smul_mem' := by rintro c _ ⟨t, rfl⟩; exact ⟨.scale c t, rfl⟩

private instance smallGenerated (x : Cᵒᵖ) (i : ℤ) : Small.{u} (generated M x i) :=
  inferInstanceAs (Small.{u} (Set.range (observe M (x := x) (i := i))))

private abbrev Piece (x : Cᵒᵖ) (i : ℤ) := Shrink.{u} (generated M x i)

private abbrev expand (x : Cᵒᵖ) (i : ℤ) : Piece M x i ≃ₗ[k] (generated M x i) :=
  Shrink.linearEquiv k _

private def coord {x i} (E : FillSystem M) (b : Bool) : Piece M x i →ₗ[k] Fiber (E.obj b) x i :=
  (LinearMap.proj b).comp <| (LinearMap.proj E).comp <|
    (generated M x i).subtype.comp (expand M x i).toLinearMap

private theorem coord_ext {x i} {v w : Piece M x i}
    (h : ∀ E b, coord M E b v = coord M E b w) : v = w :=
  (expand M x i).injective (Subtype.ext (funext fun E ↦ funext (h E)))

private def cellValue {x i} (t : Cell M x i) : Piece M x i :=
  (expand M x i).symm ⟨observe M t, t, rfl⟩

private theorem coord_cell {x i} (t : Cell M x i) (E : FillSystem M) (b : Bool) :
    coord M E b (cellValue M t) = interpret M E.toCoordinates t b := by
  change ((expand M x i) ((expand M x i).symm _)).val E b = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

private theorem cell_surj {x i} (v : Piece M x i) : ∃ t, cellValue M t = v := by
  obtain ⟨t, ht⟩ := (expand M x i v).property
  refine ⟨t, (expand M x i).injective ?_⟩
  rw [cellValue, LinearEquiv.apply_symm_apply]
  exact Subtype.ext ht

-- Descend a coordinatewise operation that takes expressions to expressions.
private def descend {x y i j} (op : Cell M x i → Cell M y j)
    (f : ∀ (E : FillSystem M) b, Fiber (E.obj b) x i → Fiber (E.obj b) y j)
    (hf : ∀ t E b, observe M (op t) E b = f E b (observe M t E b)) (v : Piece M x i) :
    Piece M y j :=
  (expand M y j).symm ⟨fun E b ↦ f E b (coord M E b v), by
    obtain ⟨t, rfl⟩ := cell_surj M v
    exact ⟨op t, funext fun E ↦ funext fun b ↦ (hf t E b).trans <|
      congrArg (f E b) (coord_cell M t E b).symm⟩⟩

private theorem coord_descend {x y i j} (op : Cell M x i → Cell M y j) (f hf)
    (v : Piece M x i) (E : FillSystem M) (b : Bool) :
    coord M E b (descend M op f hf v) = f E b (coord M E b v) := by
  change ((expand M y j) ((expand M y j).symm _)).val E b = _
  rw [LinearEquiv.apply_symm_apply]

private def descendLinear {x y i j} (op : Cell M x i → Cell M y j)
    (f : ∀ (E : FillSystem M) b, Fiber (E.obj b) x i →ₗ[k] Fiber (E.obj b) y j)
    (hf : ∀ t E b, observe M (op t) E b = f E b (observe M t E b)) :
    Piece M x i →ₗ[k] Piece M y j where
  toFun := descend M op (fun E b ↦ f E b) hf
  map_add' s t := coord_ext M fun E b ↦ by simp only [coord_descend, map_add]
  map_smul' c t := coord_ext M fun E b ↦ by simp only [coord_descend, map_smul, RingHom.id_apply]

private def differential (x : Cᵒᵖ) (i : ℤ) : Piece M x i →ₗ[k] Piece M x (i + 1) :=
  descendLinear M .diff (fun E b ↦ dAt (E.obj b) x i) (by intros; rfl)

private def action {x y : Cᵒᵖ} {p i j : ℤ} (a : DGHom k p x y) (h : i + p = j) :
    Piece M x i →ₗ[k] Piece M y j :=
  descendLinear M (.apply a h) (fun E b ↦ act (E.obj b) a h) (by intros; rfl)

private theorem coord_d {x i} (E : FillSystem M) (b : Bool) (v : Piece M x i) :
    coord M E b (differential M x i v) = dAt (E.obj b) x i (coord M E b v) :=
  coord_descend M .diff _ (by intros; rfl) v E b

private theorem coord_act {x y i j p} (a : DGHom k p x y) (h : i + p = j)
    (E : FillSystem M) (b : Bool) (v : Piece M x i) :
    coord M E b (action M a h v) = act (E.obj b) a h (coord M E b v) :=
  coord_descend M (.apply a h) _ (by intros; rfl) v E b

private def resolutionComplex (x : Cᵒᵖ) : Cochains k :=
  CochainComplex.of (fun i ↦ ModuleCat.of k (Piece M x i))
    (fun i ↦ ModuleCat.ofHom (differential M x i)) (by
      intro i
      refine ModuleCat.hom_ext (LinearMap.ext fun v ↦ coord_ext M fun E b ↦ ?_)
      change coord M E b (differential M x _ (differential M x _ v)) = coord M E b 0
      rw [coord_d, coord_d, map_zero]
      exact ConcreteCategory.congr_hom ((E.obj b).toEnrichedFunctor.obj x |>.d_comp_d ..) _)

private theorem resolution_d (x : Cᵒᵖ) (i : ℤ) : (resolutionComplex M x).d i (i + 1) =
    ModuleCat.ofHom (differential M x i) :=
  CochainComplex.of_d (fun j ↦ ModuleCat.of k (Piece M x j))
    (fun j ↦ ModuleCat.ofHom (differential M x j)) i

private def homogeneousAction {x y : Cᵒᵖ} (p : ℤ) : DGHom k p x y →ₗ[k]
    Cochain (resolutionComplex M x) (resolutionComplex M y) p where
  toFun a := Cochain.mk fun _ _ h ↦ ModuleCat.ofHom (action M a h)
  map_add' a b := by
    refine Cochain.ext _ _ fun i j h ↦ ModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)
    change Piece M x i at v
    change action M (a + b) h v = action M a h v + action M b h v
    exact coord_ext M fun E c ↦ by rw [map_add, coord_act, coord_act, coord_act,
      MathlibExt.CategoryTheory.DGModuleHomogeneousMaps.act_add]
  map_smul' c a := by
    refine Cochain.ext _ _ fun i j h ↦ ModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)
    change Piece M x i at v
    change action M (c • a) h v = c • action M a h v
    exact coord_ext M fun E b ↦ by rw [map_smul, coord_act, coord_act,
      MathlibExt.CategoryTheory.DGModuleHomogeneousMaps.act_smul]

private def resolution : RightModule k C := by
  refine ⟨EnrichedFunctor.ofDGMap (resolutionComplex M) (fun {_ _} ↦ homogeneousAction M) ?_ ?_ ?_⟩
  · intro x y p a
    rw [dgDifferential_linearHomComplex]
    refine Cochain.ext _ _ fun i j h ↦ ?_
    obtain rfl : j = i + p + 1 := by omega
    rw [δ_v _ _ rfl _ i (i + p + 1) h (i + p) (i + 1) (by omega) rfl, resolution_d, resolution_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun v ↦ coord_ext M fun E b ↦ ?_)
    change Piece M x i at v
    change coord M E b (action M (dgDifferential k p a) h v) = coord M E b
      (differential M y _ (action M a rfl v) + (p + 1).negOnePow •
        action M a (by omega) (differential M x _ v))
    rw [map_add, map_zsmul_unit, coord_d, coord_act, coord_act, coord_act, coord_d]
    exact StablePart.act_d a rfl _
  · intro x
    rw [dgId_linearHomComplex]
    refine Cochain.ext₀ _ _ fun i ↦ ModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)
    change Piece M x i at v
    change action M (dgId k x) (add_zero i) v = v
    exact coord_ext M fun E b ↦ (coord_act M _ _ E b v).trans
      (MathlibExt.CategoryTheory.DGModuleHomogeneousMaps.act_id _)
  · intro x y z p q n a b e
    refine Cochain.ext _ _ fun i j h ↦ ?_
    rw [dgComp_v k _ _ e i (i + p) j rfl (by omega)]
    refine ModuleCat.hom_ext (LinearMap.ext fun v ↦ coord_ext M fun E c ↦ ?_)
    change Piece M x i at v
    change coord M E c (action M (dgComp k a b e) h v) =
      coord M E c ((p * q).negOnePow • action M b (by omega) (action M a rfl v))
    rw [map_zsmul_unit, coord_act, coord_act, coord_act]
    exact StablePart.act_comp a b e rfl _ _

private theorem resolution_act {x y p i j} (a : DGHom k p x y) (h : i + p = j) (v : Piece M x i) :
    act (resolution M) a h v = action M a h v := by
  unfold act resolution
  generalize_proofs
  rw [EnrichedFunctor.dgMap_ofDGMap] <;> first | assumption | rfl

private def coordinateMap (E : FillSystem M) (b : Bool) : resolution M ⟶ E.obj b := by
  let component (x : Cᵒᵖ) : resolutionComplex M x ⟶ (E.obj b).toEnrichedFunctor.obj x :=
    CochainComplex.ofHom (fun _ ↦ ModuleCat.ofHom (coord M E b)) (by
      intro i
      rw [resolution_d]
      exact ModuleCat.hom_ext (LinearMap.ext fun v ↦ (coord_d M E b v).symm))
  refine DGNatTrans.ofDGApp (fun x ↦ Cochain.ofHom (component x)) ?_ ?_
  · intro x
    exact (mem_dgCycles k).mpr ((dgDifferential_linearHomComplex k 0 _).trans (δ_ofHom _))
  · intro x y p a
    refine Cochain.ext _ _ fun i j h ↦ ?_
    rw [dgComp_v k _ _ _ i j j h (add_zero j), dgComp_v k _ _ _ i i j (add_zero i) h]
    simp only [mul_zero, zero_mul, Int.negOnePow_zero, one_smul]
    refine ModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)
    change Piece M x i at v
    exact ((congrArg (coord M E b) (resolution_act M a h v)).trans (coord_act M a h E b v))

private theorem coordinateMap_apply (E : FillSystem M) (b : Bool) {x i} (v : Piece M x i) :
    (moduleComponent (coordinateMap M E b) x).f i v = coord M E b v := by
  change (((coordinateMap M E b).dgApp x : Cochain _ _ 0).v i i (add_zero i)) v = _
  unfold coordinateMap
  generalize_proofs
  rw [DGNatTrans.dgApp_ofDGApp] <;> first | assumption | rfl

private theorem original_eq {x i} (t : Cell M x i) (b : Bool) :
    interpret M (original M) t b = baseValue M t := by
  induction t with
  | zero => rfl
  | add s t hs ht => exact congrArg₂ (· + ·) hs ht
  | scale c t ht => exact congrArg (c • ·) ht
  | diff t ht => exact congrArg (dAt M _ _) ht
  | apply a h t ht => exact congrArg (act M a h) ht
  | fill => rfl

private def baseSystem : FillSystem M where
  toCoordinates := original M
  boundary _ t h _ b := h.trans (original_eq M t b).symm

private def filler {x i} (v : Fiber M x i) (q : Piece M x (i + 1)) : Piece M x i :=
  cellValue M (.fill v (cell_surj M q).choose)

private theorem coord_fill {x i} (v : Fiber M x i) (q : Piece M x (i + 1)) (E : FillSystem M)
    (b : Bool) : coord M E b (filler M v q) = E.fill v (fun c ↦ coord M E c q) b := by
  rw [filler, coord_cell]
  change E.fill v (interpret M E.toCoordinates (cell_surj M q).choose) b = _
  congr 1
  funext c
  rw [← coord_cell, (cell_surj M q).choose_spec]

private theorem filler_boundary {x i} (v : Fiber M x i) (q : Piece M x (i + 1))
    (hv : dAt M x i v = coord M (baseSystem M) false q)
    (hq : differential M x (i + 1) q = 0) : differential M x i (filler M v q) = q := by
  obtain ⟨t, rfl⟩ := cell_surj M q
  apply coord_ext M
  intro E b
  rw [coord_d, coord_fill]
  simp only [coord_cell] at hv ⊢
  refine E.boundary v t hv (fun c ↦ ?_) b
  have hc := congrArg (coord M E c) hq
  rwa [coord_d, coord_cell, map_zero] at hc

private theorem augmentation_trivial :
    IsModuleTrivialFibration (coordinateMap M (baseSystem M) false) := by
  intro x
  constructor
  · rw [quasiIso_iff]
    intro j
    obtain ⟨i, rfl⟩ : ∃ i : ℤ, j = i + 1 := ⟨j - 1, by omega⟩
    rw [quasiIsoAt_iff' _ i _ (i + 1 + 1) (by simp) (by simp)]
    apply quasiIso_of_lifts
    · intro q hq v hv
      change Piece M x (i + 1) at q
      change Fiber M x i at v
      change (resolutionComplex M x).d (i + 1) (i + 1 + 1) q = 0 at hq
      change dAt M x i v = (moduleComponent (coordinateMap M (baseSystem M) false) x).f _ q at hv
      rw [resolution_d] at hq
      rw [coordinateMap_apply] at hv
      refine ⟨filler M v q, ?_⟩
      change (resolutionComplex M x).d i (i + 1) _ = q
      rw [resolution_d]
      exact filler_boundary M v q hv hq
    · intro v hv
      change Fiber M x (i + 1) at v
      change dAt M x _ v = 0 at hv
      refine ⟨filler M v 0, ?_, ?_⟩
      · change (resolutionComplex M x).d _ _ _ = 0
        rw [resolution_d]
        exact filler_boundary M v 0 (hv.trans (map_zero _).symm) (map_zero _)
      · exact (coordinateMap_apply M _ _ _).trans (coord_fill M _ _ _ _)
  · intro i v
    exact ⟨filler M v 0, (coordinateMap_apply M _ _ _).trans (coord_fill M _ _ _ _)⟩

section Lifting

variable {A B : RightModule k C}

private abbrev imageAt {U V : RightModule k C} (f : U ⟶ V) (x : Cᵒᵖ) (i : ℤ) :=
  ((moduleComponent f x).f i).hom

private theorem image_d {U V : RightModule k C} (f : U ⟶ V) {x i} (v : Fiber U x i) :
    imageAt f x (i + 1) (dAt U x i v) = dAt V x i (imageAt f x i v) :=
  ConcreteCategory.congr_hom ((moduleComponent f x).comm i (i + 1)).symm v

-- Choose a preimage; prescribe its differential whenever the two boundary conditions hold.
private theorem exists_filling (p : A ⟶ B) (hp : IsModuleTrivialFibration p) {x i}
    (v : Fiber B x i) (z : Fiber A x (i + 1)) :
    ∃ w, imageAt p x i w = v ∧ (dAt A x (i + 1) z = 0 → dAt B x i v = imageAt p x _ z →
      dAt A x i w = z) := by
  obtain ⟨w, hw⟩ := (hp x).2 i v
  change imageAt p x i w = v at hw
  by_cases h : dAt A x (i + 1) z = 0 ∧ dAt B x i v = imageAt p x _ z
  · have hz : imageAt p x (i + 1) (z - dAt A x i w) = 0 := by
      rw [map_sub, image_d, hw, h.2, sub_self]
    have hd : dAt A x (i + 1) (z - dAt A x i w) = 0 := by
      rw [map_sub, h.1, sub_eq_zero]
      exact (ConcreteCategory.congr_hom ((A.toEnrichedFunctor.obj x).d_comp_d ..) w).symm
    obtain ⟨a, ha, da⟩ := MathlibExt.DGPerfectExtension.kernel_primitive (moduleComponent p x)
      (hp x).1 (hp x).2 i (i + 1) rfl _ hz hd
    refine ⟨a + w, ?_, fun _ _ ↦ ?_⟩
    · change imageAt p x i a = 0 at ha
      rw [map_add, ha, zero_add, hw]
    · change dAt A x i a = _ at da
      rw [map_add, da, sub_add_cancel]
  · exact ⟨w, hw, fun hz hv ↦ (h ⟨hz, hv⟩).elim⟩

private def liftProbe (p : A ⟶ B) (hp : IsModuleTrivialFibration p) (f : resolution M ⟶ B) :
    Coordinates M where
  obj b := bif b then A else resolution M
  fill {x i} v z b := match b with
    | false => filler M v (z false)
    | true => (exists_filling p hp (imageAt f x i (filler M v (z false))) (z true)).choose

private theorem cell_zero {x i} : cellValue M (.zero : Cell M x i) = 0 :=
  coord_ext M fun E b ↦ by rw [coord_cell, map_zero]; rfl

private theorem cell_add {x i} (s t : Cell M x i) :
    cellValue M (.add s t) = cellValue M s + cellValue M t :=
  coord_ext M fun E b ↦ by rw [map_add, coord_cell, coord_cell, coord_cell]; rfl

private theorem cell_scale {x i} (c : k) (t : Cell M x i) :
    cellValue M (.scale c t) = c • cellValue M t :=
  coord_ext M fun E b ↦ by rw [map_smul, coord_cell, coord_cell]; rfl

private theorem cell_diff {x i} (t : Cell M x i) :
    cellValue M (.diff t) = differential M x i (cellValue M t) :=
  coord_ext M fun E b ↦ by rw [coord_d, coord_cell, coord_cell]; rfl

private theorem cell_apply {x y i j p} (a : DGHom k p x y) (h : i + p = j) (t : Cell M x i) :
    cellValue M (.apply a h t) = action M a h (cellValue M t) :=
  coord_ext M fun E b ↦ by rw [coord_act, coord_cell, coord_cell]; rfl

private theorem cell_fill {x i} (v : Fiber M x i) (t : Cell M x (i + 1)) :
    cellValue M (.fill v t) = filler M v (cellValue M t) :=
  coord_ext M fun E b ↦ by simp only [coord_fill, coord_cell]; rfl

private theorem resolution_diff {x i} (q : Piece M x i) :
    dAt (resolution M) x i q = differential M x i q :=
  ConcreteCategory.congr_hom (resolution_d M x i) q

variable (p : A ⟶ B) (hp : IsModuleTrivialFibration p) (f : resolution M ⟶ B)

private theorem probe_left {x i} (t : Cell M x i) :
    interpret M (liftProbe M p hp f) t false = cellValue M t := by
  induction t with
  | zero => exact (cell_zero M).symm
  | add s t hs ht => exact (congrArg₂ (· + ·) hs ht).trans (cell_add M s t).symm
  | scale c t ht => exact (congrArg (c • ·) ht).trans (cell_scale M c t).symm
  | diff t ht => exact (congrArg (dAt (resolution M) _ _) ht).trans <|
      (resolution_diff M _).trans (cell_diff M t).symm
  | apply a h t ht => exact (congrArg (act (resolution M) a h) ht).trans <|
      (resolution_act M a h _).trans (cell_apply M a h t).symm
  | fill v t ht => exact (congrArg (filler M v) ht).trans (cell_fill M v t).symm

private theorem probe_right {x i} (t : Cell M x i) :
    imageAt p x i (interpret M (liftProbe M p hp f) t true) = imageAt f x i (cellValue M t) := by
  induction t with
  | zero => rw [cell_zero]; exact (map_zero (imageAt p _ _)).trans (map_zero _).symm
  | add s t hs ht =>
    rw [cell_add]
    exact (map_add (imageAt p _ _) _ _).trans <|
      (congrArg₂ (· + ·) hs ht).trans (map_add _ _ _).symm
  | scale c t ht =>
    rw [cell_scale]
    exact (map_smul (imageAt p _ _) c _).trans <| (congrArg (c • ·) ht).trans (map_smul _ c _).symm
  | diff t ht =>
    rw [cell_diff, ← resolution_diff]
    exact (image_d p _).trans <| (congrArg (dAt B _ _) ht).trans (image_d f _).symm
  | apply a h t ht =>
    rw [cell_apply, ← resolution_act]
    exact (MathlibExt.CategoryTheory.DGModuleHomogeneousMaps.moduleComponent_act p a h _).trans <|
      (congrArg (act B a h) ht).trans
        (MathlibExt.CategoryTheory.DGModuleHomogeneousMaps.moduleComponent_act f a h _).symm
  | fill v t ht =>
    rw [cell_fill, ← probe_left M p hp f t]
    exact (exists_filling p hp _ _).choose_spec.1

private def liftSystem : FillSystem M where
  toCoordinates := liftProbe M p hp f
  boundary {x i} v t hv hc b := by
    let z := interpret M (liftProbe M p hp f) t
    have hl : z false = cellValue M t := probe_left M p hp f t
    have hr : imageAt p x _ (z true) = imageAt f x _ (cellValue M t) := probe_right M p hp f t
    have hd : differential M x (i + 1) (cellValue M t) = 0 :=
      (resolution_diff M _).symm.trans <| (congrArg (dAt (resolution M) x _) hl.symm).trans
        (hc false)
    have hfill : dAt (resolution M) x i (filler M v (z false)) = cellValue M t :=
      (resolution_diff M _).trans <| (congrArg (fun q ↦ differential M x i (filler M v q)) hl).trans
        (filler_boundary M v _ (hv.trans (coord_cell M t (baseSystem M) false).symm) hd)
    cases b with
    | false => exact hfill.trans hl.symm
    | true =>
      apply (exists_filling p hp (imageAt f x i (filler M v (z false))) (z true)).choose_spec.2
        (hc true)
      exact (image_d f _).symm.trans ((congrArg (imageAt f x _) hfill).trans hr.symm)

end Lifting

private theorem resolution_cofibrant : IsCofibrantModule (resolution M) := by
  intro A B p hp f
  let E := liftSystem M p hp f
  refine ⟨coordinateMap M E true, DGNatTrans.ext_dgApp fun x ↦ Cochain.ext₀ _ _ fun i ↦ ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change Piece M x i at v
  obtain ⟨t, rfl⟩ := cell_surj M v
  change (moduleComponent (coordinateMap M E true ≫ p) x).f i _ = _
  erw [moduleComponent_comp (N := A) (coordinateMap M E true) p x]
  change imageAt p x i ((moduleComponent (coordinateMap M E true) x).f i (cellValue M t)) = _
  rw [coordinateMap_apply, coord_cell]
  exact probe_right M p hp f t

private def replacement : ModuleReplacement M :=
  ⟨resolution M, coordinateMap M (baseSystem M) false, resolution_cofibrant M,
    augmentation_trivial M⟩

end Resolution

open MonoidalCategory MathlibExt.CategoryTheory.DGCalabiYauMapModels

variable {k : Type u} [Field k] {C : DGCat k}

private abbrev transpose (X : (Cᵒᵖ × C)ᵒᵖ) : Cᵒᵖ × C := (op X.unop.2, X.unop.1.unop)

private abbrev exchange (X Y : (Cᵒᵖ × C)ᵒᵖ) (n : ℤ) :
    DGHom k n X Y →ₗ[k] DGHom k n (transpose X) (transpose Y) :=
  ((inverseDualIndexHom C X.unop.1.unop Y.unop.1.unop (op X.unop.2) (op Y.unop.2)).f n).hom

private theorem exchange_tensor {X Y : (Cᵒᵖ × C)ᵒᵖ} {p q n : ℤ}
    (a : DGHom k p Y.unop.1 X.unop.1) (b : DGHom k q Y.unop.2 X.unop.2) (h : p + q = n) :
    exchange X Y n (dgTensorHom k (X := Y.unop) (Y := X.unop) a b h) =
      (p * q).negOnePow • dgTensorHom k (X := transpose X) (Y := transpose Y) b a (by omega) := by
  let K := dgHomComplex k Y.unop.1 X.unop.1
  let L := dgHomComplex k Y.unop.2 X.unop.2
  have e := ConcreteCategory.congr_hom (ι_koszulBraidingHom (ModuleCat k) K L p q n h)
    (TensorProduct.tmul k a b)
  rw [koszulBraidingSummand_def] at e
  simp only [ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_comp, LinearMap.coe_comp,
    Function.comp_apply] at e
  erw [ModuleCat.MonoidalCategory.braiding_hom_apply] at e
  change ((β_ K L).hom.f n).hom _ = _
  rw [braiding_eq_koszulBraiding, koszulBraiding_hom, dgTensorHom_def, dgTensorHom_def]
  exact e

private theorem tensor_units_left {D F : Type u} [DGCategory k D] [DGCategory k F]
    {X Y : D × F} {p q n : ℤ} (s : ℤˣ) (a : DGHom k p X.1 Y.1) (b : DGHom k q X.2 Y.2)
    (h : p + q = n) : dgTensorHom k (X := X) (Y := Y) (s • a) b h =
    s • dgTensorHom k (X := X) (Y := Y) a b h := by
  simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul k, smul_dgTensorHom]

private theorem tensor_units_right {D F : Type u} [DGCategory k D] [DGCategory k F]
    {X Y : D × F} {p q n : ℤ} (s : ℤˣ) (a : DGHom k p X.1 Y.1) (b : DGHom k q X.2 Y.2)
    (h : p + q = n) : dgTensorHom k (X := X) (Y := Y) a (s • b) h =
    s • dgTensorHom k (X := X) (Y := Y) a b h := by
  simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul k, dgTensorHom_smul]

private theorem exchange_composites {x y x' y' x'' y'' : C} {p q p' q' r s n : ℤ}
    (a : DGHom k p x x') (b : DGHom k q y' y) (a' : DGHom k p' x' x'') (b' : DGHom k q' y'' y')
    (h : p + q = r) (h' : p' + q' = s) (e : r + s = n) :
    let X := ((op x, y) : Cᵒᵖ × C)
    let Y := ((op x', y') : Cᵒᵖ × C)
    let Z := ((op x'', y'') : Cᵒᵖ × C)
    let f := dgTensorHom k (X := Y) (Y := X) a b h
    let g := dgTensorHom k (X := Z) (Y := Y) a' b' h'
    exchange (op X) (op Z) n (dgComp k (X := op X) (Y := op Y) (Z := op Z) f g e) =
      dgComp k (exchange (op X) (op Y) r f) (exchange (op Y) (op Z) s g) e := by
  dsimp only
  subst r s
  rw [dgComp_op, dgComp_dgTensorHom, map_zsmul_unit, map_zsmul_unit, exchange_tensor,
    exchange_tensor, exchange_tensor, units_smul_dgComp, dgComp_units_smul, dgComp_dgTensorHom]
  simp only [transpose, dgComp_op, smul_smul, ← Int.negOnePow_add]
  erw [tensor_units_right (X := (op y, x)) (Y := (op y'', x'')),
    tensor_units_left (X := (op y, x)) (Y := (op y'', x''))]
  simp only [smul_smul, ← Int.negOnePow_add]
  have sign : (((p + q) * (p' + q') + (q' * p + (p' + p) * (q' + q))) + p' * p).negOnePow =
      ((p * q + (p' * q' + p * q')) + q * q').negOnePow := by
    rw [Int.negOnePow_eq_iff]
    exact ⟨p * p' + p * q' + q * p', by ring⟩
  rw [sign]
  congr 1
  congr! 1 <;> first | omega | congr! 1

private def swapFunctor (C : DGCat k) : EnrichedFunctor (Cochains k) (Cᵒᵖ × C)ᵒᵖ (Cᵒᵖ × C) := by
  refine EnrichedFunctor.ofDGMap (fun X ↦ transpose (C := C) X) (fun {X Y} ↦ exchange X Y) ?_ ?_ ?_
  · intro X Y p a
    exact (ConcreteCategory.congr_hom ((inverseDualIndexHom C X.unop.1.unop Y.unop.1.unop
      (op X.unop.2) (op Y.unop.2)).comm p (p + 1)) a).symm
  · rintro ⟨⟨⟨x⟩, y⟩⟩
    change exchange (op (op x, y)) (op (op x, y)) 0 (dgId k (op (op x, y))) =
      dgId k ((op y, x) : Cᵒᵖ × C)
    rw [dgId_op, dgId_tensor, exchange_tensor, dgId_tensor]
    simp only [dgId_op, mul_zero, Int.negOnePow_zero, one_smul]
  · rintro ⟨⟨⟨x⟩, y⟩⟩ ⟨⟨⟨x'⟩, y'⟩⟩ ⟨⟨⟨x''⟩, y''⟩⟩ r s n f g e
    induction f using dgTensorHom_induction k (X := (op x', y')) (Y := (op x, y)) with
    | tmul p q h a b =>
      induction g using dgTensorHom_induction k (X := (op x'', y'')) (Y := (op x', y')) with
      | tmul p' q' h' a' b' => exact exchange_composites a b a' b' h h' e
      | add f g hf hg => simp only [dgComp_add, map_add, hf, hg]
    | add f g hf hg => simp only [add_dgComp, map_add, hf, hg]

private theorem swap_map {X Y : (Cᵒᵖ × C)ᵒᵖ} (p : ℤ) (a : DGHom k p X Y) :
    (swapFunctor C).dgMap p a = exchange X Y p a := by
  unfold swapFunctor
  generalize_proofs
  rw [EnrichedFunctor.dgMap_ofDGMap] <;> assumption

private def dualModule (C : DGCat k) (M : DGDerivedModules k (enveloping C C)) :
    RightModule k (enveloping C C) :=
  ⟨((show EnrichedFunctor (Cochains k) (enveloping C C)ᵒᵖ (enveloping C C) from swapFunctor C).comp
    (Cochains k) (dgYoneda k)).comp (Cochains k) (cochainCorepresentable M.obj)⟩

private theorem dual_action (C : DGCat k) (M : DGDerivedModules k (enveloping C C))
    (x x' : C) (y y' : Cᵒᵖ) (p : ℤ)
    (a : DGHom k p (moduleIndex C C x y) (moduleIndex C C x' y')) :
    (dualModule C M).toEnrichedFunctor.dgMap p a = moduleDualAction C M x x' y y' p a := by
  unfold dualModule moduleDualAction
  rw [EnrichedFunctor.comp_dgMap, EnrichedFunctor.comp_dgMap]
  erw [swap_map]
  rfl

-- Preserve the public name of the wanted construction.
/-- A projective enveloping module's actual left dual retains all representable values and actions.
-/
@[nolint defsWithUnderscore]
public noncomputable def dg_module_left_dual (k : Type u) [Field k] (C : DGCat k)
    (M : DGDerivedModules k (enveloping C C)) : ModuleLeftDualModel C M where
  module := dualModule C M
  valueIso _ _ := Iso.refl _
  action_eq x x' y y' p r s h a v := by
    change _ = (moduleDualAction C M x x' y y' p a).v r s h v
    rw [← dual_action]
    rfl
  replacement := replacement (dualModule C M)

end WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted
