/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.RingTheory.Smooth.Basic
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.KrullDimension
import MathlibExt.AlgebraicGeometry.DFLineTests
import MathlibExt.AlgebraicGeometry.DFSectionPullback
import MathlibExt.AlgebraicGeometry.Modules.GeneralSection
public import MathlibExt.AlgebraicGeometry.MoriCone.CurveDegrees
public import MathlibExt.AlgebraicGeometry.MoriCone.LineBundleSections
public import MathlibExt.AlgebraicGeometry.MoriCone.PolynomialTuples
public import MathlibExt.AlgebraicGeometry.NumericalCurveCones

/-!
# B. Projective coordinates

Points and curves are treated through their projective coordinates with respect to a line bundle. A
`System` of a line bundle `L` is a finite list of global sections without common zero. The notions
are

* `Evaluates S x v`: the scalars `v` are projective coordinates of the point `x` in the system `S`.
  Some section that is not zero at `x` has a nonzero coordinate, and `vᵢ·sⱼ - vⱼ·sᵢ` vanishes at `x`
  for all `i` and `j`.
* `Parametrized C`: the curve `C` on `X` has points `p t`, one for each scalar `t`, whose
  coordinates in every system of every line bundle on `X` are the values at `t` of polynomials
  without common zero, with largest degree equal to the degree of the line bundle on `C`. Chapter 3
  proves this for genus zero, chapters 4 and 5 use it.
* `Ratios Y n` (`ProjectiveCharts.lean`): `n` open sets that cover `Y`, with functions `r i j` on
  the `i`-th that behave like quotients of coordinates `xⱼ / xᵢ`; they define a line bundle with
  sections (`Ratios.line`, `Ratios.coordSection`) and can be pulled back.

**Values at closed points.** On a scheme locally of finite type over an algebraically closed field a
function has a value at each closed point (`pointEval`), and after a choice of frames at the closed
points (`Frames`) so has a section (`Frames.values`). A curve has infinitely many closed points
(`infinite_closedPoints_of_isProperCurve`, a case of `infinite_closedPoints`), and a nonzero section
of a line bundle on it has finitely many zeros among them (`Frames.finite_zeros`), so sections of
line bundles on a curve may be treated as functions on an infinite set. A globally generated line
bundle on a quasi-compact scheme has a system (`exists_system`).

**Projective space** (`ProjectiveCharts.lean`). The standard charts form `Ratios`
(`Standard.ratios`). In `Proj` of a graded ring, every neighbourhood of a point contains one that is
given by a homogeneous element of positive degree (`Proj.exists_homogeneous_pos_basicOpen_le`). The
key statement is `projective_charts`: a nonempty projective scheme satisfies `Charts`. That is,
there is one system `S`, the coordinates of an embedding, such that every globally generated line
bundle has a system whose coordinates are, near each point, given by polynomials in the coordinates
of `S`, up to a factor; at all other points the same polynomials give a multiple of the coordinates,
perhaps zero (`ChartLaw`). The reason is that every function on an affine chart of the embedded
scheme is a polynomial in the ratios of the coordinates. One clears denominators and multiplies by a
polynomial that vanishes outside the neighbourhood (`chartLaw_of_represented`).

**Equations with normal vectors** (`NormalVectors.lean`). The hypotheses `ConeEquations`,
`NormalData` and `NormalPresentations` are stated here, since chapters 5 and 7 assume them and
chapter 8 proves them; chapter 5 explains them. `fibre E z` is the space of normal vectors of the
equations `E` at `z`: vectors with one entry for each equation that satisfy, at `z`, all relations
among the equations. `column E z i` is a column of the Jacobian matrix, and `minor v s` the
determinant of the rows `s` of the vectors `v`. If `NormalPresentations K' n` holds and `K'` has at
most the degree of `K` on every curve, then `NormalPresentations K n` holds
(`NormalPresentations.mono`).

The map of the whole proof stands in `MoriCone/ConeTheorem.lean`.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections (app_res)
open MathlibExt.AlgebraicGeometry.ProjectiveLineSystems

universe u

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MoriCone.Internal.ProjectiveCoordinates

open LineBundleSections CurveDegrees PolynomialTuples

/-! ### Systems of sections, coordinates of points, parametrized curves -/

section

open Polynomial CurveVectorBundles NumericalCurveCones

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}

/- A basepoint-free finite system of sections of `L`. -/
structure System (L : LineBundle X.left) where
  /-- The number of sections in the system. -/
  size : ℕ
  /-- The global sections of the line bundle. -/
  s : Fin size → Γ(L.val, ⊤)
  /-- At each point at least one section is nonvanishing. -/
  free : ∀ x : X.left, ∃ i, x ∉ zeroSet (s i)

/- A tuple of scalars gives projective coordinates of a point when some nonvanishing section
has nonzero coordinate there and all pairwise cross differences vanish at the point. -/
def Evaluates {L : LineBundle X.left} (S : System (X := X) L) (p : X.left)
    (v : Fin S.size → k) : Prop :=
  (∃ i, p ∉ zeroSet (S.s i) ∧ v i ≠ 0) ∧ ∀ i j,
    p ∈ zeroSet (globalScalarMap X.hom (v i) • S.s j - globalScalarMap X.hom (v j) • S.s i)

/- Given coordinates `v` and `w` of a point in `S` and `T`, some polynomial map sends `v` to
`w` and takes the `S`-coordinates of any point to a scalar multiple, possibly zero, of its
`T`-coordinates whenever both are given. -/
def ChartLaw {A L : LineBundle X.left} (S : System (X := X) A) (T : System (X := X) L) : Prop :=
  ∀ p v w, Evaluates S p v → Evaluates T p w →
    ∃ f : Fin T.size → MvPolynomial (Fin S.size) k,
      (∀ i, MvPolynomial.eval v (f i) = w i) ∧
      ∀ p' v' w', Evaluates S p' v' → Evaluates T p' w' →
        ∃ c : k, ∀ i, MvPolynomial.eval v' (f i) = c * w' i

/- A system in whose projective coordinates all globally generated lines have local
polynomial representatives. -/
def Charts (X : Over (Spec (.of k))) : Prop :=
  ∃ A : LineBundle X.left, ∃ S : System (X := X) A,
    ∀ L : LineBundle X.left, GloballyGenerated L.val →
      ∃ T : System (X := X) L, ChartLaw S T

/- The source has points `p t`, one for each scalar `t`, such that in every system the coordinates
of their images are the values at `t` of polynomials that generate the unit ideal and whose largest
degree is the degree of the line bundle on `C`. -/
def Parametrized (C : Curve X) : Prop :=
  ∃ p : k → C.source.left, ∀ (L : LineBundle X.left) (S : System (X := X) L),
    ∃ (e : ℕ) (u : Fin S.size → k[X]), curveDegrees C L = e ∧ Primitive u e ∧
      ∀ t, Evaluates S (C.map.left (p t)) (fun i ↦ (u i).eval t)

end

/-! ### A globally generated line bundle has a finite system -/

section

open CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite CurveVectorBundles

section

variable {X : Scheme.{u}} {U V : X.Opens} {M : X.Modules}

private theorem exists_frame_of_generated (hM : IsLineBundle M) (hg : GloballyGenerated M) (x : X) :
    ∃ s : Γ(M, ⊤), x ∉ zeroSet s := by
  by_contra hall
  have h : ∀ s : Γ(M, ⊤), x ∈ zeroSet s := fun s ↦ not_not.mp fun hs ↦ hall ⟨s, hs⟩
  let Y := Spec (X.residueField x)
  let g : Y ⟶ X := X.fromSpecResidueField x
  let adj := pullbackPushforwardAdjunction g
  let P := (Scheme.Modules.pullback g).obj M
  let N := (Scheme.Modules.pushforward g).obj P
  let φ : M ⟶ N := adj.unit.app M
  have hφ : φ = 0 := by
    apply GloballyGenerated.hom_eq_zero hg
    intro s
    obtain ⟨U, hx, e, he⟩ := TestSection.exists_frame hM x
    obtain ⟨a, ha⟩ := exists_coeff he (resM le_top s)
    have h0 : g.app U a = 0 := by
      rw [← basicOpen_eq_bot_iff, ← Scheme.Hom.preimage_basicOpen]
      apply bot_unique
      intro y hy
      have hm : g y ∈ X.basicOpen a := hy
      rw [show g y = x from X.fromSpecResidueField_apply x y] at hm
      exact ((frame_iff he ha x hx).mpr hm (h s)).elim
    have eU : g ⁻¹ᵁ U = ⊤ := top_unique fun y _ ↦ by
      change g y ∈ U
      rwa [show g y = x from X.fromSpecResidueField_apply x y]
    have h1 : φ.app U (resM le_top s) = 0 := by
      rw [ha, Hom.app_smul]
      let z : Γ(P, g ⁻¹ᵁ U) := φ.app U e
      change g.app U a • z = 0
      rw [h0, zero_smul]
    rw [resM, app_res] at h1
    have h2 : resM (show g ⁻¹ᵁ U ≤ ⊤ from le_top) (φ.app ⊤ s : Γ(P, ⊤)) = 0 := h1
    have h3 : ∀ (V : Y.Opens), V = ⊤ → ∀ t : Γ(P, ⊤), resM (le_top : V ≤ ⊤) t = 0 → t = 0 := by
      rintro _ rfl t ht
      rwa [resM_refl] at ht
    exact h3 _ eU _ h2
  have hh : 𝟙 P = 0 := by
    apply (adj.homEquiv M P).injective
    rw [adj.homEquiv_unit, adj.homEquiv_unit, show adj.unit.app M = 0 from hφ,
      zero_comp, zero_comp]
  obtain ⟨s, hs⟩ := GloballyGenerated.exists_section_ne_zero
    (GloballyGenerated.pullback g hg)
    (not_isZero_pullback_of_isLineBundle g hM)
  exact hs (congrArg (fun f ↦ Hom.app f ⊤ s) hh)

end

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}

/- A globally generated line bundle on a quasi-compact scheme over a field admits a finite
basepoint-free system of global sections. -/
theorem exists_system [CompactSpace X.left] (L : LineBundle X.left) (hg : GloballyGenerated L.val) :
    Nonempty (System (X := X) L) := by
  classical
  let V := fun s : Γ(L.val, ⊤) ↦ (zeroSet s)ᶜ
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V
    (fun s ↦ (isClosed_zeroSet s).isOpen_compl) (fun x _ ↦ Set.mem_iUnion.mpr
      (exists_frame_of_generated L.2 hg x))
  let e := Fintype.equivFin t
  refine ⟨⟨_, fun i ↦ (e.symm i).1, fun x ↦ ?_⟩⟩
  obtain ⟨s, hs, hv⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact ⟨e ⟨s, hs⟩, by rw [e.symm_apply_apply]; exact hv⟩

end

/-! ### Evaluation of line bundles at the closed points of a proper curve -/

section

open CategoryTheory.MonoidalCategory Opposite TopologicalSpace

variable {k : Type u} [Field k] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k))

include f in
/-- An integral scheme locally of finite type over a field that is not a point has infinitely many
closed points. -/
theorem _root_.MathlibExt.AlgebraicGeometry.infinite_closedPoints [LocallyOfFiniteType f]
    [IsIntegral Y] (hY : topologicalKrullDim Y ≠ 0) : Infinite (closedPoints Y) := by
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace f
  by_contra! h
  have : DiscreteTopology Y := JacobsonSpace.discreteTopology (Set.toFinite _)
  have : Nonempty (IrreducibleCloseds Y) := ⟨⟨closure {genericPoint Y},
      isIrreducible_singleton.closure, isClosed_closure⟩⟩
  exact hY (le_antisymm (topologicalKrullDim_zero_of_discreteTopology Y) Order.krullDim_nonneg)

include f in
/- An integral proper curve over a field has infinitely many closed points. -/
theorem infinite_closedPoints_of_isProperCurve [IsProperCurve f] [IsIntegral Y] :
    Infinite (closedPoints Y) :=
  infinite_closedPoints f ((IsProperCurve.topologicalKrullDim_eq_one (f := f)).trans_ne one_ne_zero)

/- A choice of a local frame at every closed point. -/
structure Frames (M : Y.Modules) where
  /-- An open neighbourhood chosen for each closed point. -/
  U : closedPoints Y → Y.Opens
  /-- Each closed point belongs to its chosen open. -/
  mem : ∀ x, x.val ∈ U x
  /-- A section on each chosen neighbourhood. -/
  e : ∀ x, Γ(M, U x)
  /-- Each chosen section is a frame on its neighbourhood. -/
  frame : ∀ x, IsFrameOn (e x) (U x)

namespace Frames

variable {M N : Y.Modules}

/- A choice of local frames for a line bundle at every closed point. -/
def ofLine (hM : IsLineBundle M) : Frames M := by
  choose U h e he using fun x : closedPoints Y ↦ TestSection.exists_frame hM x.val
  exact ⟨U, h, e, he⟩

/- The tensor product frames on the intersections of the two chosen neighbourhoods at each
closed point. -/
def tensor (F : Frames M) (G : Frames N) : Frames (M ⊗ N) where
  U x := F.U x ⊓ G.U x
  mem x := ⟨F.mem x, G.mem x⟩
  e x := tensorSections (resM inf_le_left (F.e x)) (resM inf_le_right (G.e x))
  frame x := ((F.frame x).mono inf_le_left |>.map (homOfLE inf_le_left)).tensorSections
    ((G.frame x).mono inf_le_right |>.map (homOfLE inf_le_right))

/- The regular function expressing a global section in the chosen local frame at a closed
point. -/
def coeff (F : Frames M) (s : Γ(M, ⊤)) (x : closedPoints Y) : Γ(Y, F.U x) :=
  coord (F.frame x) le_rfl (resM le_top s)

private theorem coeff_eq (F : Frames M) (s : Γ(M, ⊤)) (x : closedPoints Y) :
    resM (le_top : F.U x ≤ ⊤) s = F.coeff s x • F.e x := by
  have h := (coord (F.frame x) le_rfl).symm_apply_apply (resM le_top s)
  change F.coeff s x • resM le_rfl (F.e x) = _ at h
  rwa [resM_refl, eq_comm] at h

private theorem coeff_tensor (F : Frames M) (G : Frames N) (s : Γ(M, ⊤)) (t : Γ(N, ⊤))
    (x : closedPoints Y) : (F.tensor G).coeff (tensorSections s t) x =
      resR (inf_le_left : F.U x ⊓ G.U x ≤ F.U x) (F.coeff s x) *
        resR inf_le_right (G.coeff t x) := by
  apply smul_frame_injective ((F.tensor G).frame x) le_rfl
  rw [resM_refl, ← coeff_eq]
  let h : F.U x ⊓ G.U x ≤ ⊤ := le_top
  change resM h (tensorSections s t) = _ • tensorSections _ _
  have e : resM h (tensorSections s t) = tensorSections (resM h s) (resM h t) :=
    map_homOfLE_tensorSections h _ _
  rw [e, ← resM_resM (inf_le_left : F.U x ⊓ G.U x ≤ F.U x) le_top s,
    ← resM_resM (inf_le_right : F.U x ⊓ G.U x ≤ G.U x) le_top t, F.coeff_eq, G.coeff_eq,
    resM_smul, resM_smul, tensorSections_smul_left, tensorSections_smul_right, smul_smul]
  rfl

variable [IsAlgClosed k] [LocallyOfFiniteType f]

/- Evaluation at a closed point of a scheme locally of finite type over an algebraically closed
field, taking regular functions on a neighbourhood to the base field. -/
def pointEval (x : closedPoints Y) {U : Y.Opens} (hx : x.val ∈ U) : Γ(Y, U) →+* k :=
  ((pointOfClosedPoint f x.val x.property).appLE U ⊤ (by
    intro y _
    change pointOfClosedPoint f x.val x.property y ∈ U
    rw [pointOfClosedPoint_apply f x.val x.property y]
    exact hx) ≫ (Scheme.ΓSpecIso (.of k)).hom).hom

private theorem pointEval_res (x : closedPoints Y) {U V : Y.Opens} (hx : x.val ∈ V) (h : V ≤ U)
    (a : Γ(Y, U)) : pointEval f x hx (resR h a) = pointEval f x (h hx) a := by
  let g := pointOfClosedPoint f x.val x.property
  have hg : ⊤ ≤ g ⁻¹ᵁ V := fun y _ ↦ by
    change g y ∈ V
    rw [show g y = x.val from pointOfClosedPoint_apply f x.val x.property y]; exact hx
  exact congrArg (Scheme.ΓSpecIso (.of k)).hom.hom
    (ConcreteCategory.congr_hom (g.map_appLE hg (homOfLE h).op) a)

omit [IsAlgClosed k] in
private theorem scalar_pull {f : Y ⟶ Spec (.of k)} (g : Spec (.of k) ⟶ Y)
    (hg : g ≫ f = 𝟙 _) (c : k) :
    (Scheme.ΓSpecIso (.of k)).hom (g.appLE ⊤ ⊤ le_rfl (globalScalarMap f c)) = c := by
  have he : (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ g.appTop ≫
      (Scheme.ΓSpecIso (.of k)).hom = 𝟙 _ := by
    rw [← Category.assoc f.appTop, ← Scheme.Hom.comp_appTop, hg, Scheme.Hom.id_appTop,
      Category.id_comp, Iso.inv_hom_id]
  rw [show g.appLE ⊤ ⊤ le_rfl = g.appTop from g.appLE_eq_app]
  exact congrArg (fun p : CommRingCat.of k ⟶ CommRingCat.of k ↦ p.hom c) he

/- On a scheme locally of finite type over an algebraically closed field, the restriction of a
constant to a neighbourhood of a closed point evaluates there to that constant. -/
theorem pointEval_const (x : closedPoints Y) {U : Y.Opens} (hx : x.val ∈ U) (c : k) :
    pointEval f x hx (resR le_top (globalScalarMap f c)) = c := by
  rw [pointEval_res]
  exact scalar_pull _ (pointOfClosedPoint_comp f x.val x.property) c

/- For a scheme locally of finite type over an algebraically closed field, a function regular
near a closed point evaluates there to a nonzero scalar exactly when the point lies in its basic
open. -/
theorem pointEval_ne (x : closedPoints Y) {U : Y.Opens} (hx : x.val ∈ U) (a : Γ(Y, U)) :
    pointEval f x hx a ≠ 0 ↔ x.val ∈ Y.basicOpen a := by
  let g := pointOfClosedPoint f x.val x.property
  have hg : ⊤ ≤ g ⁻¹ᵁ U := fun y _ ↦ by
    change g y ∈ U
    rw [show g y = x.val from pointOfClosedPoint_apply f x.val x.property y]; exact hx
  change (Scheme.ΓSpecIso (.of k)).hom.hom (g.appLE U ⊤ hg a) ≠ 0 ↔ _
  rw [map_ne_zero_iff _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).hom).1,
    Ne, ← basicOpen_eq_bot_iff, Scheme.basicOpen_appLE, top_inf_eq]
  constructor
  · intro h
    by_contra hn
    apply h
    apply bot_unique
    intro y hy
    change g y ∈ Y.basicOpen a at hy
    rw [show g y = x.val from pointOfClosedPoint_apply f x.val x.property y] at hy
    exact (hn hy).elim
  · intro ha he
    have h : IsLocalRing.closedPoint k ∈ g ⁻¹ᵁ Y.basicOpen a := by
      change g (IsLocalRing.closedPoint k) ∈ Y.basicOpen a
      rw [show g (IsLocalRing.closedPoint k) = x.val from
        pointOfClosedPoint_apply f x.val x.property _]
      exact ha
    rw [he] at h
    exact h

/- The linear map evaluating global sections in chosen local frames at closed points of a
scheme locally of finite type over an algebraically closed field. -/
def values (F : Frames M) : (sectionsFunctor f).obj M →ₗ[k] (closedPoints Y → k) where
  toFun s x := pointEval f x (F.mem x) (F.coeff s x)
  map_add' s t := by
    funext x
    have h (a b : Γ(M, ⊤)) : F.coeff (a + b) x = F.coeff a x + F.coeff b x := by
      unfold coeff
      rw [show resM (le_top : F.U x ≤ ⊤) (a + b) = resM le_top a + resM le_top b from
        map_add _ _ _, map_add]
    exact (congrArg (pointEval f x (F.mem x)) (h s t)).trans (map_add _ _ _)
  map_smul' c s := by
    funext x
    have h (a : Γ(M, ⊤)) : pointEval f x (F.mem x) (F.coeff (globalScalarMap f c • a) x) =
        c * pointEval f x (F.mem x) (F.coeff a x) := by
      unfold coeff
      rw [resM_smul, _root_.map_smul, smul_eq_mul, map_mul, pointEval_const]
    exact h s

/- On a scheme locally of finite type over an algebraically closed field, evaluation in a local
frame at a closed point is nonzero exactly when the point is outside the zero set of the
section. -/
theorem values_ne (F : Frames M) (s : Γ(M, ⊤)) (x : closedPoints Y) :
    F.values f s x ≠ 0 ↔ x.val ∉ zeroSet s := by
  rw [frame_iff (F.frame x) (F.coeff_eq s x) x.val (F.mem x)]
  exact pointEval_ne f x (F.mem x) _

/- On a scheme locally of finite type over an algebraically closed field, evaluation of a
tensor product of global sections in the tensor frames is the pointwise product of their values. -/
theorem values_tensor (F : Frames M) (G : Frames N) (s : Γ(M, ⊤)) (t : Γ(N, ⊤)) :
    (F.tensor G).values f (tensorSections s t) = F.values f s * G.values f t := by
  funext x
  have hx : x.val ∈ F.U x ⊓ G.U x := ⟨F.mem x, G.mem x⟩
  have e := congrArg (pointEval f x (U := F.U x ⊓ G.U x) hx) (coeff_tensor F G s t x)
  exact e.trans ((map_mul (pointEval f x hx) (resR inf_le_left (F.coeff s x))
    (resR inf_le_right (G.coeff t x))).trans (congrArg₂ (· * ·)
      (pointEval_res f x hx inf_le_left (F.coeff s x))
      (pointEval_res f x hx inf_le_right (G.coeff t x))))

end Frames

end

section

open CategoryTheory.Limits CategoryTheory.MonoidalCategory Module CurveCohomologyCalculus

variable {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}} [IsIntegral Y]
  (f : Y ⟶ Spec (.of k)) [IsProperCurve f] {M N : Y.Modules}

namespace Frames

/- On an integral proper curve over an algebraically closed field, a nonzero global section of
a line bundle has zero value at only finitely many closed points in any choice of frames. -/
theorem finite_zeros (F : Frames M) (hM : IsLineBundle M) (s : Γ(M, ⊤)) (hs : s ≠ 0) :
    {x | F.values f s x = 0}.Finite := by
  have hf := (finite_zeroSet_of_isProperCurve f hM hs).preimage
    (Subtype.val_injective.injOn (s := (Subtype.val : closedPoints Y → Y) ⁻¹' zeroSet s))
  exact hf.subset fun x h ↦ not_not.mp (fun hx ↦ (F.values_ne f s x).mpr hx h)

end Frames

end

/-! ### Nonvanishing of sections under pullback -/

section

open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections (localPullback)

variable {X Y : Scheme.{u}} {M : X.Modules} (f : Y ⟶ X)

/- The pullback of a global section. -/
abbrev pullSection (s : Γ(M, ⊤)) : Γ((pullback f).obj M, ⊤) := localPullback f M ⊤ s

/- If a global section is a frame near the image of a point, then its pullback is a frame near the
point. For line bundles: the pullback vanishes only at points above zeros of the section. -/
theorem not_mem_zeroSet_pullSection {s : Γ(M, ⊤)} {y : Y} (h : f y ∉ zeroSet s) :
    y ∉ zeroSet (pullSection f s) :=
  not_not.mpr (((isFrameOn_frameLocus s).pullbackGlobal f).le_frameLocus (not_not.mp h))

end

/-! ### Systems pulled back to a curve -/

section

open NumericalCurveCones

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (.of k))} (C : Curve X)
  {L M : LineBundle X.left}

namespace System

/- Local frames for the pullback of a line bundle at all closed points of the source curve. -/
def frames (L : LineBundle X.left) : Frames ((pullback C.map.left).obj L.val) :=
  Frames.ofLine (L.2.pullback _)

/- The values of a pulled-back global section in the chosen frames at closed points of the
source curve over an algebraically closed field. -/
def ev (L : LineBundle X.left) (s : Γ(L.val, ⊤)) : closedPoints C.source.left → k :=
  (frames C L).values C.source.hom (pullSection C.map.left s)

/- Over an algebraically closed field, the evaluated pullback of a line bundle section at a closed
point is nonzero if the section is nonvanishing at its image. -/
theorem ev_ne {s : Γ(L.val, ⊤)} {x : closedPoints C.source.left}
    (h : C.map.left x.val ∉ zeroSet s) : ev C L s x ≠ 0 :=
  ((frames C L).values_ne C.source.hom _ x).mpr (not_mem_zeroSet_pullSection _ h)

private theorem ev_minor (s t : Γ(L.val, ⊤)) (a b : k) :
    ev C L (globalScalarMap X.hom a • t - globalScalarMap X.hom b • s) =
      a • ev C L t - b • ev C L s := by
  let N := (pullback C.map.left).obj L.val
  let η : L.val ⟶ (pushforward C.map.left).obj N :=
    (pullbackPushforwardAdjunction C.map.left).unit.app L.val
  have he (c : k) : C.map.left.appTop (globalScalarMap X.hom c) =
      globalScalarMap C.source.hom c := by
    have h := Over.w C.map
    rw [← h, globalScalarMap, globalScalarMap, Scheme.Hom.comp_appTop]
    rfl
  have hm (c : k) (z : Γ(L.val, ⊤)) : pullSection C.map.left (globalScalarMap X.hom c • z) =
      globalScalarMap C.source.hom c • pullSection C.map.left z := by
    have h0 := Hom.app_smul η (globalScalarMap X.hom c) z
    change pullSection C.map.left (globalScalarMap X.hom c • z) =
      C.map.left.appTop (globalScalarMap X.hom c) • pullSection C.map.left z at h0
    rwa [he] at h0
  have hd (u v : Γ(L.val, ⊤)) : pullSection C.map.left (u - v) =
      pullSection C.map.left u - pullSection C.map.left v := map_sub (η.app ⊤).hom u v
  let E := (frames C L).values C.source.hom
  let t' : (sectionsFunctor C.source.hom).obj N := pullSection C.map.left t
  let s' : (sectionsFunctor C.source.hom).obj N := pullSection C.map.left s
  unfold ev
  rw [hd, hm, hm]
  exact (map_sub E (a • t') (b • s')).trans
    (congrArg₂ (· - ·) (_root_.map_smul E a t') (_root_.map_smul E b s'))

/- Over an algebraically closed field, if the values of a pulled-back basepoint-free system at
a closed point are a common scalar times `v`, then `v` gives projective coordinates of the
image. -/
theorem evaluates (S : System (X := X) L) (x : closedPoints C.source.left)
    (v : Fin S.size → k) {c : k} (h : ∀ i, ev C L (S.s i) x = c * v i) :
    Evaluates S (C.map.left x.val) v := by
  constructor
  · obtain ⟨i, hi⟩ := S.free (C.map.left x.val)
    refine ⟨i, hi, fun he ↦ ev_ne C hi ?_⟩
    rw [h, he, mul_zero]
  · intro i j
    apply not_not.mp
    intro hn
    apply ev_ne C hn
    rw [ev_minor, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, h, h, smul_eq_mul, smul_eq_mul]
    ring

end System

end

/-! ### Coordinates and residues of functions -/

section

open CurveVectorBundles

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {L : LineBundle X.left}
  {S : System (X := X) L} {U : X.left.Opens} {x : X.left} {v : Fin S.size → k}

/- The inclusion of constants into the residue field. -/
def scalarAt (X : Over (Spec (.of k))) (x : X.left) : k →+* X.left.residueField x :=
  (X.left.Γevaluation x).hom.comp (globalScalarMap X.hom)

/- Given projective coordinates at a point, if section `i` is a frame near the point,
multiplying its coordinate by the residue of the coefficient of section `j` in that frame gives
coordinate `j` in the residue field. -/
theorem Evaluates.ratio (hv : Evaluates S x v) {i : Fin S.size}
    (hi : IsFrameOn (resM (le_top : U ≤ ⊤) (S.s i)) U) (hx : x ∈ U)
    (j : Fin S.size) {a : Γ(X.left, U)}
    (ha : resM (le_top : U ≤ ⊤) (S.s j) = a • resM (le_top : U ≤ ⊤) (S.s i)) :
    scalarAt X x (v i) * (X.left.evaluation U x hx).hom a = scalarAt X x (v j) := by
  let c := globalScalarMap X.hom
  have h : resM (le_top : U ≤ ⊤) (c (v i) • S.s j - c (v j) • S.s i) =
      (resR le_top (c (v i)) * a - resR le_top (c (v j))) • resM le_top (S.s i) := by
    rw [show resM (le_top : U ≤ ⊤) (c (v i) • S.s j - c (v j) • S.s i) =
      resM le_top (c (v i) • S.s j) - resM le_top (c (v j) • S.s i) from map_sub _ _ _,
      resM_smul, resM_smul, ha, smul_smul, sub_smul]
  have he := (X.left.evaluation_eq_zero_iff_notMem_basicOpen x hx _).mpr
    (mt (frame_iff hi h x hx).mpr (not_not.mpr (hv.2 i j)))
  change (X.left.evaluation U x hx).hom (_ - _) = 0 at he
  rw [map_sub, map_mul, eval_res, eval_res, sub_eq_zero] at he
  exact he

/- For projective coordinates at a point, a section nonvanishing at the point has nonzero
coordinate. -/
theorem Evaluates.ne_zero (hv : Evaluates S x v) (i : Fin S.size) (hi : x ∉ zeroSet (S.s i)) :
    v i ≠ 0 := by
  obtain ⟨U, hx, ht⟩ := (not_mem_zeroSet_iff _ x).mp hi
  obtain ⟨j, -, hj⟩ := hv.1
  obtain ⟨a, ha⟩ := exists_coeff ht (resM le_top (S.s j))
  have e := hv.ratio ht hx j ha
  intro h
  rw [h, map_zero, zero_mul] at e
  exact hj ((scalarAt X x).injective (e.symm.trans (map_zero _).symm))

end

end MathlibExt.AlgebraicGeometry.MoriCone.Internal.ProjectiveCoordinates
