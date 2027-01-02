/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.Etale.Kaehler
import MathlibExt.AlgebraicGeometry.CoherentCohomologyFinite.Devissage
public import MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
public import MathlibExt.AlgebraicGeometry.CoherentEuler.Cohomology
import MathlibExt.AlgebraicGeometry.CoherentEuler.Coherent
public import MathlibExt.AlgebraicGeometry.CurveVectorBundles
public import MathlibExt.AlgebraicGeometry.DFLineTests
import MathlibExt.AlgebraicGeometry.DFLocalFrames
public import MathlibExt.AlgebraicGeometry.DFSectionPullback
import MathlibExt.AlgebraicGeometry.FinitePresentationLocal
import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.FractionLines
public import MathlibExt.AlgebraicGeometry.LineBundlePullback
public import MathlibExt.AlgebraicGeometry.Modules.Internal.FrameLocus
public import MathlibExt.AlgebraicGeometry.Modules.InvertibleTensorSections
import MathlibExt.AlgebraicGeometry.Modules.SectionsVanishingAtAllOrders
public import MathlibExt.AlgebraicGeometry.SchemeModulesEpi
public import MathlibExt.AlgebraicGeometry.SchemeModulesIsFrameOn

/-!
# A. Line bundles on curves and their degrees

Almost every chapter uses this one. It treats sections of sheaves of modules on a scheme by hand,
through **frames**: a frame of `M` on an open set `U` is a section of which every section over a
smaller open set is a unique multiple (`IsFrameOn`). A module that has frames near every point is a
line bundle (`isLineBundle_of_isFrameOn`), and whether a section is a frame can be checked near each
point (`isFrameOn_of_local`). `zeroSet s` is the set of points near which the section `s` is not a
frame (only for line bundles does this mean that `s` vanishes there), and `resM`, `resR` are the
restrictions of sections and of functions.

**Sections** (`LineBundleSections.lean`).

* Every line bundle has an inverse (`IsLineBundle.exists_inverse`).
* For line bundles `L` and `M` and a section `s` of `M`, multiplication `L → L ⊗ M` (`mulSection`)
  is injective if `s ≠ 0` and the scheme is integral (`mono_mulSection`). Its cokernel lives on the
  zeros of `s` (`cokernel_section_eq_zero`).
* A line bundle is finitely presented (`IsLineBundle.isFinitePresentation`), as is every vector
  bundle (`IsVectorBundle.isFinitePresentation`); the definition of ampleness asks for this.
* The sections of a finitely presented module over the part of an affine open set where a function
  does not vanish are obtained by localization (`isQC_of_isFinitePresentation`).

**Degrees** (`CurveDegrees.lean`). Let `f` be the structure morphism of an integral proper curve
over a field. The degree of a line bundle is defined by its Euler characteristic, that is, by the
dimensions of its cohomology in degrees zero and one; these are finite by a theorem on vector
bundles in Atlas (`finiteDimensional_cohomology`; for line bundles this is
`hasFiniteCohomology_of_isLineBundle`).

1. If `s` is a nonzero section of `M`, then the Euler characteristic of `L ⊗ M` is that of `L` plus
   the dimension of the global sections of the cokernel of `L → L ⊗ M`, which can be zero
   (`euler_tensor`, a case of a theorem of Atlas on subsheaves of the same rank,
   `bundleDegree_eq_add_finrank_cokernel`), and the first cohomology does not grow
   (`finrank_cohomology_one_tensor_le`). So a line bundle with a nonzero section has nonnegative
   degree (`euler_le_of_section`).
2. The Euler characteristic minus that of the structure sheaf, which is the degree, is additive
   (`euler_add`; this is a theorem of Atlas, `isDegreeAdditive`). Hence the degree along every curve
   is additive (`curveDegrees_tensor`, `curveDegrees_power`, `curveDegrees_inverse`).
3. On a Noetherian scheme an ample line bundle `H` has nonnegative degree on every curve, and the
   degree of any other line bundle is bounded in absolute value by a multiple of that of `H`, with
   the same factor for all curves (`exists_abs_curveDegrees_le`).
4. For every integral combination of line bundles there is one line bundle whose degree on every
   curve is this combination of their degrees (`realize`). Degrees are integers (`integral_degree`),
   and a positive degree is at least one (`positive_degree`).

A curve on `X` is here, as in the statement of the theorem, an integral proper curve with a morphism
to `X` that need not be injective. No ampleness on the curve itself is used.

The map of the whole proof stands in `MoriCone/ConeTheorem.lean`.
-/

open CategoryTheory CategoryTheory.MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections (app_res)
open MathlibExt.AlgebraicGeometry.ModulesCohomology (IsQC)

universe u

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MoriCone.Internal.LineBundleSections

/-! ### Local isomorphism criteria and inverses of line bundles -/

section

open _root_.CategoryTheory.Limits

variable {X : Scheme.{u}}

/- The underlying sheaf of abelian groups. -/
abbrev abSheaf (M : X.Modules) : TopCat.Sheaf Ab X := ⟨M.presheaf, M.isSheaf⟩

/- The coordinate of a section in a frame. -/
def coord {L : X.Modules} {U V : X.Opens} {s : Γ(L, U)} (hs : IsFrameOn s U) (h : V ≤ U) :
    Γ(L, V) ≃ₗ[Γ(X, V)] Γ(X, V) :=
  (LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton _ _ (L.presheaf.map (homOfLE h).op s : Γ(L, V))) (hs h h)).symm

/-- A module with local frames is a line bundle. -/
theorem _root_.MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries.isLineBundle_of_isFrameOn
    {M : X.Modules} (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ s : Γ(M, U), IsFrameOn s U) :
    IsLineBundle M := by
  intro x
  obtain ⟨U, hx, s, hs⟩ := h x
  exact ⟨U, hx, hs.nonempty_pullback_iso_unit U le_rfl le_rfl⟩

/- The function `1` on an open subset is a frame of the structure sheaf. -/
theorem isFrameOn_one (U : X.Opens) :
    IsFrameOn (M := structureModule X) (1 : Γ(X, U)) U := by
  rw [← map_one (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom]
  exact (Scheme.Modules.isFrameOn_one U).map (homOfLE le_top)

/-- Every line bundle has an inverse. -/
theorem _root_.MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries.IsLineBundle.exists_inverse
    {L : X.Modules} (hL : IsLineBundle L) : ∃ D : X.Modules, IsLineBundle D ∧
    Nonempty (MathlibExt.AlgebraicGeometry.SchemeModulesTensor.moduleTensor X L D ≅
      structureModule X) :=
  have hO := isLineBundle_structureModule X
  have := FractionDescent.evaluation_isIso hL hO
  ⟨_, FractionDescent.isLine_quotient hL hO, ⟨asIso (FractionDescent.evaluation L _)⟩⟩

end

/-! ### Restriction of functions and of sections -/

section

variable {X : Scheme.{u}}

/- Restriction of regular functions. -/
abbrev resR {U V : X.Opens} (h : V ≤ U) (a : Γ(X, U)) : Γ(X, V) := X.presheaf.map (homOfLE h).op a

/- Restriction of sections of a module. -/
abbrev resM {M : X.Modules} {U V : X.Opens} (h : V ≤ U) (a : Γ(M, U)) : Γ(M, V) :=
  M.presheaf.map (homOfLE h).op a

/- Restricting a function in two steps is the same as restricting it in one step. -/
theorem resR_resR {U V W : X.Opens} (h : W ≤ V) (h' : V ≤ U) (a : Γ(X, U)) :
    resR h (resR h' a) = resR (h.trans h') a := resO_resO h' h a

/- Restricting a section in two steps is the same as restricting it in one step. -/
theorem resM_resM {M : X.Modules} {U V W : X.Opens} (h : W ≤ V) (h' : V ≤ U) (a : Γ(M, U)) :
    resM h (resM h' a) = resM (h.trans h') a := res_res h h' a

/- The restriction of the product of a function and a section is the product of their restrictions.
-/
theorem resM_smul {M : X.Modules} {U V : X.Opens} (h : V ≤ U) (r : Γ(X, U)) (a : Γ(M, U)) :
    resM h (r • a) = resR h r • resM h a := Scheme.Modules.map_smul M (homOfLE h) r a

/- Restricting a section to its own domain does not change it. -/
theorem resM_refl {M : X.Modules} {U : X.Opens} (a : Γ(M, U)) : resM (le_refl U) a = a :=
  ModulesCohomology.rs_self M _ a

/- Restricting a function to its own domain does not change it. -/
theorem resR_refl {U : X.Opens} (a : Γ(X, U)) : resR (le_refl U) a = a := resO_self _ a

end

/-! ### Multiplication by a section of a line bundle -/

section

open _root_.CategoryTheory.Limits

variable {X : Scheme.{u}}

/- The morphism `L ⟶ L ⊗ M`, `a ↦ a ⊗ s`, defined by a global section `s` of `M`. -/
def mulSection (L : X.Modules) {M : X.Modules} (s : Γ(M, ⊤)) : L ⟶ L ⊗ M :=
  ⟨PresheafOfModules.homMk
    { app := fun U ↦ AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun a : Γ(L, U.unop) ↦
        (tensorSections a (resM (le_top : U.unop ≤ ⊤) s) : Γ(L ⊗ M, U.unop)))
        fun a b ↦ tensorSections_add_left a b _)
      naturality := fun U V i ↦ by
        ext a
        change tensorSections (L.presheaf.map i a) _ = (L ⊗ M).presheaf.map i (tensorSections a _)
        have h := map_tensorSections i.unop a (resM (le_top : U.unop ≤ ⊤) s)
        rw [show i.unop.op = i from rfl] at h
        refine Eq.trans ?_ h.symm
        congr 1
        exact (resM_resM i.unop.le le_top s).symm }
    fun U r a ↦ tensorSections_smul_left r a _⟩

/- Multiplication by `s` sends a section `a` to the tensor product of `a` and the restriction of
`s`. -/
theorem mulSection_app (L : X.Modules) {M : X.Modules} (s : Γ(M, ⊤)) {U : X.Opens} (a : Γ(L, U)) :
    (mulSection L s).app U a = tensorSections a (resM le_top s) := rfl

/- Every section over the domain of a frame is a multiple of the frame. -/
theorem exists_coeff {M : X.Modules} {U : X.Opens} {t : Γ(M, U)} (ht : IsFrameOn t U)
    (a : Γ(M, U)) : ∃ h : Γ(X, U), a = h • t := by
  obtain ⟨h, hh⟩ := (ht le_rfl le_rfl).2 a
  refine ⟨h, ?_⟩
  rw [← hh]
  exact congrArg (h • ·) (resM_refl t)

/- Over an open subset of the domain of a frame, two functions with the same product with the
restriction of the frame are equal. -/
theorem smul_frame_injective {M : X.Modules} {U W : X.Opens} {t : Γ(M, U)} (ht : IsFrameOn t U)
    (hW : W ≤ U) {a b : Γ(X, W)} (h : a • resM hW t = b • resM hW t) : a = b := (ht hW hW).1 h

/- Every section over an open subset of the domain of a frame is a multiple of the restriction of
the frame. -/
theorem exists_coeff_res {M : X.Modules} {U W : X.Opens} {t : Γ(M, U)} (ht : IsFrameOn t U)
    (hW : W ≤ U) (a : Γ(M, W)) : ∃ h : Γ(X, W), a = h • resM hW t := by
  obtain ⟨h, hh⟩ := (ht hW hW).2 a
  exact ⟨h, hh.symm⟩

/- Let `e` and `t` be sections of `L` and `M` over `U` and let `s` restrict to `h • t` on `U`. Over
every open subset of `U`, multiplication by `s` sends `b • e` to `(b * h) • (e ⊗ t)`. -/
theorem mulSection_frame (L : X.Modules) {M : X.Modules} (s : Γ(M, ⊤)) {U W : X.Opens}
    (hW : W ≤ U) (e : Γ(L, U)) (t : Γ(M, U)) (h : Γ(X, U)) (hs : resM le_top s = h • t)
    (b : Γ(X, W)) : (mulSection L s).app W (b • resM hW e) =
      (b * resR hW h) • resM hW (tensorSections e t) := by
  rw [mulSection_app, tensorSections_smul_left, ← resM_resM hW le_top s, hs, resM_smul,
    tensorSections_smul_right, smul_smul]
  congr 1
  exact (map_homOfLE_tensorSections hW e t).symm

/- The points near which a global section is not a frame. For a section of a line bundle these are
the points where it vanishes. -/
def zeroSet {M : X.Modules} (s : Γ(M, ⊤)) : Set X := (frameLocus s : Set X)ᶜ

/- The zero set of a global section is closed. -/
theorem isClosed_zeroSet {M : X.Modules} (s : Γ(M, ⊤)) : IsClosed (zeroSet s) :=
  (frameLocus s).isOpen.isClosed_compl

/- A point is not a zero of a global section exactly when the section is a frame on some
neighbourhood of the point. -/
theorem not_mem_zeroSet_iff {M : X.Modules} (s : Γ(M, ⊤)) (x : X) :
    x ∉ zeroSet s ↔ ∃ U : X.Opens, x ∈ U ∧ IsFrameOn (resM (le_top : U ≤ ⊤) s) U := by
  refine not_not.trans ⟨fun h ↦ ⟨_, h, (isFrameOn_frameLocus s).map (homOfLE le_top)⟩, ?_⟩
  rintro ⟨U, hx, hU⟩
  refine IsFrameOn.le_frameLocus (V := U) (fun W hW hWU ↦ ?_) hx
  simpa only [res_res] using hU hWU hWU

/- A multiple of a frame is a frame where the coefficient is invertible. -/
theorem isFrameOn_smul {M : X.Modules} {U : X.Opens} {s : Γ(M, U)} (hs : IsFrameOn s U)
    (a : Γ(X, U)) : IsFrameOn (a • s) (X.basicOpen a) := by
  intro W hW hWa
  have hu : IsUnit (resR hW a) := by
    have h := (X.toRingedSpace.isUnit_res_basicOpen a).map (X.presheaf.map (homOfLE hWa).op).hom
    change IsUnit (resR hWa (resR (X.basicOpen_le a) a)) at h
    rwa [resR_resR] at h
  change Function.Bijective fun g : Γ(X, W) ↦ g • resM hW (a • s)
  simp only [resM_smul, smul_smul]
  exact (hs hW hW).comp (Units.mulRight_bijective hu.unit)

/- Restriction of a regular function to a smaller open preserves its value in the residue field at
each point of that open. -/
theorem eval_res {U V : X.Opens} (h : V ≤ U) (x : X) (hx : x ∈ V) (a : Γ(X, U)) :
    (X.evaluation V x hx).hom (resR h a) = (X.evaluation U x (h hx)).hom a :=
  CoherentCohomologyFinite.evaluation_res h hx a

/- Where a global section is a function times a local frame, the section is nonvanishing precisely
on the basic open of that function. -/
theorem frame_iff {M : X.Modules} {U : X.Opens} {s : Γ(M, ⊤)} {t : Γ(M, U)} (ht : IsFrameOn t U)
    {a : Γ(X, U)} (ha : resM le_top s = a • t) (x : X) (hx : x ∈ U) :
    x ∉ zeroSet s ↔ x ∈ X.basicOpen a := by
  rw [not_mem_zeroSet_iff]
  constructor
  · rintro ⟨V, hxV, hV⟩
    let W := V ⊓ U
    have hv : W ≤ V := inf_le_left
    have hu : W ≤ U := inf_le_right
    have hw : x ∈ W := ⟨hxV, hx⟩
    obtain ⟨b, hb⟩ := exists_coeff_res hV hv (resM hu t)
    rw [resM_resM, ← resM_resM hu le_top, ha, resM_smul, smul_smul] at hb
    have e : 1 = b * resR hu a := smul_frame_injective ht hu (by rw [one_smul]; exact hb)
    have e' := congrArg (X.evaluation W x hw).hom e
    rw [map_one, map_mul, eval_res] at e'
    apply (X.evaluation_ne_zero_iff_mem_basicOpen x hx a).mp
    intro h
    rw [show (X.evaluation U x hx).hom a = 0 from h, mul_zero] at e'
    exact one_ne_zero e'
  · intro h
    have hs := (isFrameOn_smul ht a).map (homOfLE (X.basicOpen_le a))
    rw [← ha, res_res] at hs
    exact ⟨_, h, hs⟩

/- For a line bundle `L`, the sections of the cokernel of `mulSection L s` over an open subset that
contains no zero of `s` are zero. -/
theorem cokernel_section_eq_zero {L M : X.Modules} (hL : IsLineBundle L) (s : Γ(M, ⊤))
    (W : X.Opens) (hW : ∀ x ∈ zeroSet s, x ∉ W) (q : Γ(cokernel (mulSection L s), W)) : q = 0 := by
  refine TopCat.Presheaf.section_ext (abSheaf _) W q 0 fun x hx ↦ ?_
  obtain ⟨U, hxU, hs⟩ := (not_mem_zeroSet_iff s x).mp fun h ↦ hW x h hx
  obtain ⟨V, hxV, e, he⟩ := TestSection.exists_frame hL x
  obtain ⟨V', hV', hxV', m, hm⟩ := (Hom.epi_iff_locallySurjective
    (cokernel.π (mulSection L s))).mp inferInstance W q x hx
  -- a common neighbourhood
  let D : X.Opens := V' ⊓ (U ⊓ V)
  have hDV' : D ≤ V' := inf_le_left
  have hDU : D ≤ U := inf_le_right.trans inf_le_left
  have hDV : D ≤ V := inf_le_right.trans inf_le_right
  have hxD : x ∈ D := ⟨hxV', hxU, hxV⟩
  have hfr : IsFrameOn (tensorSections (resM hDV e) (resM hDU (resM le_top s))) D :=
    ((he.mono hDV).map (homOfLE hDV)).tensorSections ((hs.mono hDU).map (homOfLE hDU))
  obtain ⟨b, hb⟩ := exists_coeff hfr (resM hDV' m)
  have h1 : resM hDV' m = (mulSection L s).app D (b • resM hDV e) := by
    rw [hb, mulSection_app, tensorSections_smul_left]
    congr 2
    exact resM_resM _ _ _
  have h2 : resM (hDV'.trans hV') q = 0 := by
    rw [← resM_resM hDV' hV']
    have h3 : resM hV' q = (cokernel.π (mulSection L s)).app V' m := hm.symm
    rw [h3, resM, ← app_res]
    change (cokernel.π (mulSection L s)).app D (resM hDV' m) = 0
    rw [h1]
    exact congrArg (fun φ ↦ Hom.app φ D (b • resM hDV e)) (cokernel.condition (mulSection L s))
  have h4 : D ≤ W := hDV'.trans hV'
  change (cokernel (mulSection L s)).presheaf.germ W x hx q =
    (cokernel (mulSection L s)).presheaf.germ W x hx 0
  rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE h4) x hxD, map_zero]
  exact (congrArg _ h2).trans (map_zero _)

section Integral

variable [IsIntegral X]

/- Two nonempty open subsets of an integral scheme have nonempty intersection. -/
theorem nonempty_inf {U V : X.Opens} (hU : (U : Set X).Nonempty) (hV : (V : Set X).Nonempty) :
    Nonempty (U ⊓ V : X.Opens) := by
  obtain ⟨x, hx⟩ := nonempty_preirreducible_inter U.isOpen V.isOpen hU hV
  exact ⟨⟨x, hx⟩⟩

/- A section of a line bundle on an integral scheme vanishes if its restriction to a nonempty open
subset does. -/
theorem eq_zero_of_resM {M : X.Modules} (hM : IsLineBundle M) {U V : X.Opens} (h : V ≤ U)
    (hV : (V : Set X).Nonempty) {s : Γ(M, U)} (hs : resM h s = 0) : s = 0 := by
  obtain ⟨x, hx⟩ := hV
  refine eq_zero_of_germ_eq_zero ((CurveVectorBundles.isVectorBundle_one_iff M).mpr hM) s (h hx) ?_
  rw [← M.presheaf.germ_res_apply (homOfLE h) x hx s]
  exact (congrArg _ hs).trans (map_zero _)

/-- Let `s` be a nonzero global section of a line bundle on an integral scheme. If the restriction
of `s` to a nonempty open subset is `h • t` for a section `t` over this subset, then `h ≠ 0`. -/
private theorem coeff_ne_zero {M : X.Modules} (hM : IsLineBundle M) {s : Γ(M, ⊤)} (hs : s ≠ 0)
    {U : X.Opens} (hU : (U : Set X).Nonempty) {t : Γ(M, U)} {h : Γ(X, U)}
    (hst : resM le_top s = h • t) : h ≠ 0 := by
  rintro rfl
  exact hs (eq_zero_of_resM hM le_top hU (hst.trans (zero_smul _ t)))

/- On an integral scheme, multiplication by a nonzero global section of a line bundle `M` is
injective on the sections of a line bundle `L` over every open subset. -/
theorem mulSection_injective {L M : X.Modules} (hL : IsLineBundle L) (hM : IsLineBundle M)
    {s : Γ(M, ⊤)} (hs : s ≠ 0) (W : X.Opens) : Function.Injective ((mulSection L s).app W) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  refine TopCat.Presheaf.section_ext (abSheaf _) W a 0 fun x hx ↦ ?_
  obtain ⟨V, hxV, e, he⟩ := TestSection.exists_frame hL x
  obtain ⟨V', hxV', t, ht⟩ := TestSection.exists_frame hM x
  let D : X.Opens := W ⊓ (V ⊓ V')
  have hDW : D ≤ W := inf_le_left
  have hDV : D ≤ V := inf_le_right.trans inf_le_left
  have hDV' : D ≤ V' := inf_le_right.trans inf_le_right
  have hxD : x ∈ D := ⟨hx, hxV, hxV'⟩
  have hne : Nonempty D := ⟨⟨x, hxD⟩⟩
  have hdom : IsDomain Γ(X, D) := inferInstance
  have he' : IsFrameOn (resM hDV e) D := (he.mono hDV).map (homOfLE hDV)
  have ht' : IsFrameOn (resM hDV' t) D := (ht.mono hDV').map (homOfLE hDV')
  obtain ⟨b, hb⟩ := exists_coeff he' (resM hDW a)
  obtain ⟨h, hh⟩ := exists_coeff ht' (resM le_top s)
  have hh0 : h ≠ 0 := coeff_ne_zero hM hs ⟨x, hxD⟩ hh
  have h1 : (mulSection L s).app D (resM hDW a) = 0 := by
    rw [resM, app_res, ha, map_zero]
  have h2 := mulSection_frame L s le_rfl (resM hDV e) (resM hDV' t) h hh b
  rw [resM_refl, ← hb, h1, resR_refl, resM_refl] at h2
  have h3 : b * h = 0 := by
    apply smul_frame_injective (he'.tensorSections ht') le_rfl
    rw [resM_refl, ← h2, zero_smul]
  have h4 : resM hDW a = 0 := by
    rw [hb, (mul_eq_zero.mp h3).resolve_right hh0, zero_smul]
  change L.presheaf.germ W x hx a = L.presheaf.germ W x hx 0
  rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE hDW) x hxD, map_zero]
  exact (congrArg _ h4).trans (map_zero _)

/- For line bundles `L` and `M` on an integral scheme and a nonzero global section `s` of `M`,
multiplication by `s` is a monomorphism from `L` to `L ⊗ M`. -/
theorem mono_mulSection {L M : X.Modules} (hL : IsLineBundle L) (hM : IsLineBundle M)
    {s : Γ(M, ⊤)} (hs : s ≠ 0) : Mono (mulSection L s) := by
  refine Preadditive.mono_of_cancel_zero _ fun {P} g hg ↦ ?_
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
  ext a
  apply mulSection_injective hL hM hs U
  have := congrArg (fun φ ↦ Hom.app φ U a) hg
  exact this.trans (map_zero _).symm

/- On an integral scheme, a nonzero global section of a line bundle is a frame near the generic
point. -/
theorem genericPoint_not_mem_zeroSet {M : X.Modules} (hM : IsLineBundle M)
    {s : Γ(M, ⊤)} (hs : s ≠ 0) : genericPoint X ∉ zeroSet s := by
  obtain ⟨V, hxV, t, ht⟩ := TestSection.exists_frame hM (genericPoint X)
  obtain ⟨h, hh⟩ := exists_coeff ht (resM le_top s)
  have hh0 : h ≠ 0 := coeff_ne_zero hM hs ⟨_, hxV⟩ hh
  refine (frame_iff ht hh _ hxV).mpr
    (((genericPoint_spec X).mem_open_set_iff (X.basicOpen h).isOpen).mpr ?_)
  rw [Set.univ_inter]
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  exact hh0 ((basicOpen_eq_bot_iff h).mp (TopologicalSpace.Opens.ext hemp))

end Integral

end

/-! ### Globally generated sheaves of modules -/

section

open _root_.CategoryTheory.Limits CurveVectorBundles

/-- A morphism from a globally generated sheaf of modules that kills the global sections is zero. -/
theorem _root_.MathlibExt.AlgebraicGeometry.CurveVectorBundles.GloballyGenerated.hom_eq_zero
    {X : Scheme.{u}} {M N : X.Modules} (hg : GloballyGenerated M) (φ : M ⟶ N)
    (h : ∀ s, φ.app ⊤ s = 0) : φ = 0 := by
  obtain ⟨σ⟩ := hg
  have : Epi (C := X.Modules) σ.π := σ.epi
  rw [← cancel_epi (C := X.Modules) σ.π]
  apply (SheafOfModules.freeHomEquiv (R := X.ringCatSheaf) N).injective
  funext i
  apply PresheafOfModules.sections_ext
  intro U
  let a := SheafOfModules.freeHomEquiv N (σ.π ≫ φ) i
  let b := SheafOfModules.freeHomEquiv N (σ.π ≫ (0 : M ⟶ N)) i
  have ha := PresheafOfModules.sections_property a (homOfLE (le_top : U.unop ≤ ⊤)).op
  have hb := PresheafOfModules.sections_property b (homOfLE (le_top : U.unop ≤ ⊤)).op
  have hab : a.eval (op ⊤) = b.eval (op ⊤) := by
    exact h ((σ.π.val.app (op ⊤)).hom
      ((SheafOfModules.freeSection (R := X.ringCatSheaf) i).eval (op ⊤)))
  exact ha.symm.trans ((congrArg (N.val.map (homOfLE (le_top : U.unop ≤ ⊤)).op).hom hab).trans hb)

/-- A globally generated sheaf of modules that is not zero has a nonzero global section. -/
theorem
    _root_.MathlibExt.AlgebraicGeometry.CurveVectorBundles.GloballyGenerated.exists_section_ne_zero
    {X : Scheme.{u}} {E : X.Modules} (h : GloballyGenerated E) (hE : ¬ IsZero E) :
    ∃ s : Γ(E, ⊤), s ≠ 0 := by
  by_contra! hall
  exact hE ((IsZero.iff_id_eq_zero E).mpr (GloballyGenerated.hom_eq_zero h (𝟙 E) hall))

/-- Pullbacks of globally generated modules are globally generated. -/
theorem _root_.MathlibExt.AlgebraicGeometry.CurveVectorBundles.GloballyGenerated.pullback
    {X Y : Scheme.{u}} (g : X ⟶ Y) {E : Y.Modules} (h : GloballyGenerated E) :
    GloballyGenerated ((Scheme.Modules.pullback g).obj E) := by
  obtain ⟨σ⟩ := h
  let F : SheafOfModules.{u} Y.ringCatSheaf ⥤ SheafOfModules.{u} X.ringCatSheaf :=
    Scheme.Modules.pullback g
  have : PreservesColimitsOfSize.{u, u} F :=
    (Scheme.Modules.pullbackPushforwardAdjunction g).leftAdjoint_preservesColimits
  exact ⟨σ.map F (pullbackStructureModuleIso g).symm⟩

end

/-! ### Line bundles are finitely presented -/

section

open _root_.CategoryTheory.Limits

section
variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

private theorem isIso_ofEpi_free (I : Type u) {M : SheafOfModules.{u} R}
    (e : SheafOfModules.free (R := R) I ≅ M) :
    IsIso ((SheafOfModules.free.generatingSections (R := R) I).ofEpi e.hom).π := by
  have : IsIso (SheafOfModules.free.generatingSections (R := R) I).π := inferInstance
  rw [SheafOfModules.GeneratingSections.ofEpi_π]
  exact IsIso.comp_isIso' this inferInstance

/-- The presentation of a module isomorphic to a free one, without relations. -/
private def freePresentation (I : Type u) {M : SheafOfModules.{u} R}
    (e : SheafOfModules.free (R := R) I ≅ M) : M.Presentation :=
  have := isIso_ofEpi_free I e
  { generators := (SheafOfModules.free.generatingSections (R := R) I).ofEpi e.hom
    relations.I := ULift Empty
    relations.s j := Empty.rec _ j.down
    relations.epi := IsZero.epi (IsZero.of_iso (isZero_zero _) (Limits.kernel.ofMono _)) _ }

private theorem isFinite_freePresentation (I : Type u) [Finite I] {M : SheafOfModules.{u} R}
    (e : SheafOfModules.free (R := R) I ≅ M) : (freePresentation I e).IsFinite :=
  ⟨⟨inferInstanceAs (Finite I)⟩, ⟨inferInstanceAs (Finite (ULift Empty))⟩⟩
end

/-- A vector bundle of finite rank on a scheme is finitely presented. -/
theorem _root_.MathlibExt.AlgebraicGeometry.CurveVectorBundles.IsVectorBundle.isFinitePresentation
    {X : Scheme.{u}} {E : X.Modules} {r : ℕ} (hE : CurveVectorBundles.IsVectorBundle E r) :
    SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) E := by
  choose U hU e using hE
  exact Scheme.Modules.isFinitePresentation_of_isOpenCover E U
    (top_unique fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hU x⟩)
    (fun x ↦ freePresentation (ULift.{u} (Fin r))
      (Limits.Sigma.whiskerEquiv (f := fun _ : ULift.{u} (Fin r) ↦ structureModule (U x))
        (g := fun _ : Fin r ↦ structureModule (U x)) Equiv.ulift (fun _ ↦ Iso.refl _) ≪≫
        (e x).some.symm ≪≫ ((Scheme.Modules.restrictFunctorIsoPullback (U x).ι).app E).symm))
    fun x ↦ isFinite_freePresentation _ _

-- `IsVectorBundle.isFinitePresentation` for rank one: a line bundle is finitely presented.
theorem
    _root_.MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries.IsLineBundle.isFinitePresentation
    {X : Scheme.{u}} {L : X.Modules} (hL : IsLineBundle L) :
    SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) L :=
  ((CurveVectorBundles.isVectorBundle_one_iff L).mpr hL).isFinitePresentation

end

/-! ### Sections over principal open subsets of affine open subsets -/

/- The sections of a finitely presented sheaf of modules over a principal open subset of an affine
open subset are obtained by localization. -/
theorem isQC_of_isFinitePresentation {X : Scheme.{u}} {F : X.Modules}
    (h : SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) F) : IsQC F := by
  obtain ⟨σ, -⟩ := h.exists_quasicoherentData
  have key (U : X.Opens) (hU : IsAffineOpen U) (f : Γ(X, U)) :=
    (CoherentCohomologyFinite.isLocalizedModule_basicOpen_iff F f).mp
      ((CoherentCohomologyFinite.essImage_tilde_iff_isLocalizedModule F hU).mp
        ((CoherentClosure.isQuasicoherent_iff F).mp σ.isQuasicoherent U hU) f)
  exact ⟨fun U hU f ↦ (key U hU f).1, fun U hU f ↦ (key U hU f).2⟩

/- The sections of a line bundle over a principal open subset of an affine open subset are obtained
by localization. -/
theorem isQC_of_isLineBundle {X : Scheme.{u}} {L : X.Modules} (hL : IsLineBundle L) : IsQC L :=
  isQC_of_isFinitePresentation hL.isFinitePresentation

/-! ### Frames can be checked near each point -/

section

variable {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}

/-- A section that is a frame near every point of its domain is a frame on its domain. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.isFrameOn_of_local {e : Γ(M, U)}
    (h : ∀ x ∈ U, ∃ V : X.Opens, x ∈ V ∧ IsFrameOn e V) : IsFrameOn e U := by
  intro W hWU _
  choose V hxV hV using fun x : W ↦ h x.1 (hWU x.2)
  have hcov : W ≤ ⨆ x : W, W ⊓ V x := fun x hx ↦
    TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hx, hxV ⟨x, hx⟩⟩
  change Function.Bijective fun g : Γ(X, W) ↦ g • resM hWU e
  have hinj : ∀ (x : W) {D : X.Opens} (hD : D ≤ W) (_ : D ≤ V x) {a b : Γ(X, D)},
      a • resM (hD.trans hWU) e = b • resM (hD.trans hWU) e → a = b := fun x D hD hD' a b hab ↦
    (hV x (hD.trans hWU) hD').1 hab
  constructor
  · intro a b hab
    refine X.sheaf.eq_of_locally_eq' (fun x : W ↦ W ⊓ V x) W (fun _ ↦ homOfLE inf_le_left) hcov
      a b fun x ↦ ?_
    change resR inf_le_left a = resR inf_le_left b
    apply hinj x inf_le_left inf_le_right
    rw [← resM_resM inf_le_left hWU, ← resM_smul, ← resM_smul]
    exact congrArg (resM inf_le_left) hab
  · intro m
    choose g hg using fun x : W ↦ (hV x (inf_le_left.trans hWU) inf_le_right).2
      (resM (inf_le_left : W ⊓ V x ≤ W) m)
    change ∀ x, g x • resM (inf_le_left.trans hWU) e = resM inf_le_left m at hg
    have hcomp : TopCat.Presheaf.IsCompatible X.presheaf (fun x : W ↦ W ⊓ V x) g := by
      intro x y
      change resR inf_le_left (g x) = resR inf_le_right (g y)
      apply hinj x (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)
      have h1 := congrArg (resM (inf_le_left : (W ⊓ V x) ⊓ (W ⊓ V y) ≤ W ⊓ V x)) (hg x)
      have h2 := congrArg (resM (inf_le_right : (W ⊓ V x) ⊓ (W ⊓ V y) ≤ W ⊓ V y)) (hg y)
      rw [resM_smul, resM_resM, resM_resM] at h1 h2
      exact h1.trans h2.symm
    obtain ⟨a, ha, -⟩ := X.sheaf.existsUnique_gluing' (fun x : W ↦ W ⊓ V x) W
      (fun _ ↦ homOfLE inf_le_left) hcov g hcomp
    let a' : Γ(X, W) := a
    refine ⟨a', (abSheaf M).eq_of_locally_eq' (fun x : W ↦ W ⊓ V x) W
      (fun _ ↦ homOfLE inf_le_left) hcov _ _ fun x ↦ ?_⟩
    change resM inf_le_left (a' • resM hWU e) = resM inf_le_left m
    rw [resM_smul, resM_resM, ← hg x, show resR inf_le_left a' = g x from ha x]

/- A section one of whose multiples is a frame is itself a frame. -/
theorem isFrameOn_of_smul {e s : Γ(M, U)} {a : Γ(X, U)} (hs : s = a • e) {V : X.Opens}
    (h : IsFrameOn s V) : IsFrameOn e V := by
  intro W hWU hWV
  have hb : Function.Bijective fun g : Γ(X, W) ↦ g • resM hWU s := h hWU hWV
  change Function.Bijective fun g : Γ(X, W) ↦ g • resM hWU e
  obtain ⟨c, hc⟩ := hb.2 (resM hWU e)
  change c • resM hWU s = resM hWU e at hc
  have hac : c * resR hWU a = 1 := by
    apply hb.1
    change (c * resR hWU a) • resM hWU s = (1 : Γ(X, W)) • resM hWU s
    rw [one_smul, mul_comm, mul_smul, hc, ← resM_smul, ← hs]
  have he : (fun g : Γ(X, W) ↦ g • resM hWU e) = (fun g ↦ g • resM hWU s) ∘ fun g ↦ g * c := by
    funext g
    change g • resM hWU e = (g * c) • resM hWU s
    rw [mul_smul, hc]
  rw [he]
  exact hb.comp (Units.mulRight_bijective (IsUnit.of_mul_eq_one _ hac).unit)

end

/-! ### The restriction of tensor products of sections -/

/- The restriction of a tensor product of sections is the tensor product of their restrictions.
This is `Scheme.Modules.map_homOfLE_tensorSections` for `resM`, in the form that `rw` can use. -/
theorem resM_tensorSections {X : Scheme.{u}} {L M : X.Modules} {V W : X.Opens} (h : V ≤ W)
    (s : Γ(L, W)) (t : Γ(M, W)) :
    resM h (tensorSections s t) = tensorSections (resM h s) (resM h t) :=
  map_homOfLE_tensorSections h s t

/-! ### A criterion for global generation -/

section

open TensorProduct CurveVectorBundles

variable {X : Scheme.{u}}

/-- A sheaf of modules on which every morphism that kills the global sections is zero is globally
generated. -/
theorem
    _root_.MathlibExt.AlgebraicGeometry.CurveVectorBundles.globallyGenerated_of_forall_hom_eq_zero
    {E : X.Modules} (h : ∀ (N : X.Modules) (φ : E ⟶ N), (∀ s : Γ(E, ⊤), φ.app ⊤ s = 0) → φ = 0) :
    GloballyGenerated E := by
  let s (x : Γ(E, ⊤)) : SheafOfModules.sections (R := X.ringCatSheaf) E :=
    PresheafOfModules.sectionsMk (fun U ↦ resM (le_top : U.unop ≤ ⊤) x)
      fun U V i ↦ resM_resM i.unop.le le_top x
  refine ⟨⟨Γ(E, ⊤), s, ?_⟩⟩
  have key : Epi (C := X.Modules)
      ((SheafOfModules.freeHomEquiv (R := X.ringCatSheaf) E).symm s) := by
    refine Preadditive.epi_of_cancel_zero (C := X.Modules) _ fun {N} φ hφ ↦ h N φ fun x ↦ ?_
    have h1 := congrArg (fun κ ↦ (SheafOfModules.freeHomEquiv (R := X.ringCatSheaf) N κ x).eval
      (op (⊤ : X.Opens))) hφ
    have h2 : φ.app ⊤ ((SheafOfModules.freeHomEquiv (R := X.ringCatSheaf) E
        ((SheafOfModules.freeHomEquiv (R := X.ringCatSheaf) E).symm s) x).eval
          (op (⊤ : X.Opens))) = 0 := h1
    rw [Equiv.apply_symm_apply] at h2
    have h3 : (s x).eval (op (⊤ : X.Opens)) = x := resM_refl x
    rwa [h3] at h2
  exact key

/- Global generation is invariant under isomorphisms. -/
theorem globallyGenerated_of_iso {E E' : X.Modules} (e : E ≅ E') (h : GloballyGenerated E) :
    GloballyGenerated E' := by
  obtain ⟨σ⟩ := h
  let e' : (E : SheafOfModules X.ringCatSheaf) ⟶ E' := e.hom
  have he : Epi (C := X.Modules) e.hom := inferInstance
  have he' : Epi (C := SheafOfModules X.ringCatSheaf) e' := he
  exact ⟨SheafOfModules.GeneratingSections.ofEpi (R := X.ringCatSheaf) σ e'⟩

end

/-! ### Zeros and frames under morphisms -/

section

variable {Y : Scheme.{u}} {M N : Y.Modules}

/- A morphism from a line bundle cannot remove a zero of a section. -/
theorem zeroSet_subset_zeroSet_app (hM : IsLineBundle M) (g : M ⟶ N) (s : Γ(M, ⊤)) :
    zeroSet s ⊆ zeroSet (g.app ⊤ s) := by
  intro x hx
  by_contra hg
  obtain ⟨U, hxU, t, ht⟩ := TestSection.exists_frame hM x
  obtain ⟨a, ha⟩ := exists_coeff ht (resM (le_top : U ≤ ⊤) s)
  obtain ⟨V, hxV, hv⟩ := (not_mem_zeroSet_iff _ x).mp hg
  let W := V ⊓ U
  have hw : x ∈ W := ⟨hxV, hxU⟩
  have hvw : W ≤ V := inf_le_left
  have huw : W ≤ U := inf_le_right
  obtain ⟨b, hb⟩ := exists_coeff_res hv hvw (g.app W (resM huw t))
  have he : resM hvw (resM le_top (g.app ⊤ s)) =
      (resR huw a * b) • resM hvw (resM le_top (g.app ⊤ s)) := by
    rw [← smul_smul, ← hb, resM_resM, resM, ← app_res]
    change g.app W (resM le_top s) = _
    rw [← resM_resM huw le_top, ha, resM_smul, Hom.app_smul]
  have h₁ : 1 = resR huw a * b := smul_frame_injective hv hvw (by rw [one_smul]; exact he)
  have h₂ := congrArg (Y.evaluation W x hw).hom h₁
  rw [map_one, map_mul, eval_res] at h₂
  have h₃ : (Y.evaluation U x hxU).hom a ≠ 0 := left_ne_zero_of_mul
    (show (Y.evaluation U x hxU).hom a * (Y.evaluation W x hw).hom b ≠ 0 by
      rw [← h₂]; exact one_ne_zero)
  exact (frame_iff ht ha x hxU).mpr ((Y.evaluation_ne_zero_iff_mem_basicOpen x hxU a).mp h₃) hx

/- An isomorphism of sheaves of modules sends a section that is a frame on `V` to a frame on
`V`. -/
theorem isFrameOn_iso (φ : M ≅ N) {U V : Y.Opens} {s : Γ(M, U)}
    (hs : IsFrameOn s V) : IsFrameOn (φ.hom.app U s) V := by
  intro W hWU hWV
  have h : (fun g : Γ(Y, W) ↦ g • resM hWU (φ.hom.app U s)) =
      (φ.hom.app W) ∘ fun g : Γ(Y, W) ↦ g • resM hWU s := by
    funext g
    rw [Function.comp_apply, Hom.app_smul, app_res]
  change Function.Bijective fun g : Γ(Y, W) ↦ g • resM hWU (φ.hom.app U s)
  rw [h]
  exact (ConcreteCategory.bijective_of_isIso (φ.hom.app W)).comp (hs hWU hWV)

end

end MathlibExt.AlgebraicGeometry.MoriCone.Internal.LineBundleSections
