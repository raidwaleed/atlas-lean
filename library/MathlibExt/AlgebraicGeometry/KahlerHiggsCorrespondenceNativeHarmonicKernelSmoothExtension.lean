/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HiggsSmoothRealizationModels
import MathlibExt.AlgebraicGeometry.HarmonicHolomorphicModulesHarmonicHolomorphicFrameKernel
import MathlibExt.AlgebraicGeometry.HiggsSmoothScalarCoordinates
import MathlibExt.AlgebraicGeometry.BarGaugeCoordinateStep
import MathlibExt.AlgebraicGeometry.PluriharmonicHolomorphicFrame

/-!
# Smooth scalar extension of the harmonic kernel

Let `B` be a smooth complex vector bundle of rank `r` on a complex manifold, with a Hermitian metric
`h` and a smooth connection `A` that is pluriharmonic for `h`. Its harmonic kernel is the sheaf of
smooth sections of `B` killed by the `(0,1)`-part of the `h`-unitary part of `A`, a module over the
holomorphic functions. Extending its scalars to the smooth functions gives the sheaf of all smooth
sections of `B`, and each kernel section goes to itself
(`native_harmonic_kernel_smooth_extension`). The manifold need not be Hausdorff, second countable or
compact.

## References

* [C. Simpson, *The Hodge filtration on nonabelian cohomology* (arXiv:alg-geom/9604005v1,
  §2, pp. 9–11) (not read; unverified)][simpson1996hodge]
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

noncomputable section

open CategoryTheory Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry
open MathlibExt.AlgebraicGeometry.HarmonicHorizontalSheaves
open MathlibExt.AlgebraicGeometry.HarmonicHolomorphicSectionKernels
open MathlibExt.AlgebraicGeometry.HarmonicHolomorphicModuleModels
open MathlibExt.AlgebraicGeometry.HarmonicHolomorphicFrameModels
open MathlibExt.AlgebraicGeometry.HolomorphicSmoothScalarModels
open MathlibExt.AlgebraicGeometry.HiggsSmoothRealizationModels
open MathlibExt.AlgebraicGeometry.HiggsPresentationFrames
open scoped Manifold ContDiff

/-! ### Extending a map from local generators -/

section Generators

variable {X : Type} [TopologicalSpace X] {R : Sheaf (Opens.grothendieckTopology X) RingCat.{0}}
  {T N : SheafOfModules.{0} R} {K : Opens X → Type}
  (g : ∀ U, K U → T.val.obj (op U)) (u : ∀ U, K U → N.val.obj (op U))

/- The family `g` generates `T` over `U`, and `u` extends linearly along it there. -/
private def Extends (U : Opens X) : Prop :=
  Submodule.span (R.obj.obj (op U)) (Set.range (g U)) = ⊤ ∧
    ∃ m : T.val.obj (op U) →ₗ[R.obj.obj (op U)] N.val.obj (op U), ∀ k, m (g U k) = u U k

variable {g u}

private def Extends.map {U : Opens X} (h : Extends g u U) :
    T.val.obj (op U) →ₗ[R.obj.obj (op U)] N.val.obj (op U) := h.2.choose

private theorem Extends.map_apply {U : Opens X} (h : Extends g u U) (k : K U) :
    h.map (g U k) = u U k := h.2.choose_spec k

private theorem res_add (P : SheafOfModules.{0} R) {U V : Opens X} (a : V ≤ U)
    (s t : P.val.obj (op U)) : res P a (s + t) = res P a s + res P a t :=
  map_add (P.val.map (homOfLE a).op).hom s t

private theorem res_smul (P : SheafOfModules.{0} R) {U V : Opens X} (a : V ≤ U)
    (f : R.obj.obj (op U)) (s : P.val.obj (op U)) :
    res P a (f • s) = R.obj.map (homOfLE a).op f • res P a s :=
  P.val.map_smul (homOfLE a).op f s

variable (hr : ∀ {U V : Opens X} (a : V ≤ U) (k : K U),
  ∃ l : K V, res T a (g U k) = g V l ∧ res N a (u U k) = u V l)

include hr in
private theorem Extends.res_map {U V : Opens X} (h : Extends g u U) (h' : Extends g u V)
    (a : V ≤ U) (s : T.val.obj (op U)) : res N a (h.map s) = h'.map (res T a s) := by
  have hs : s ∈ Submodule.span (R.obj.obj (op U)) (Set.range (g U)) := h.1 ▸ Submodule.mem_top
  induction hs using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨k, rfl⟩ := hs
    obtain ⟨l, h1, h2⟩ := hr a k
    rw [h.map_apply, h1, h'.map_apply, h2]
  | zero =>
    have hz (P : SheafOfModules.{0} R) : res P a (0 : P.val.obj (op U)) = 0 :=
      map_zero (P.val.map (homOfLE a).op).hom
    rw [map_zero, hz, hz, map_zero]
  | add s t _ _ hs ht => rw [map_add, res_add, res_add, map_add, hs, ht]
  | smul f s _ hs => rw [map_smul, res_smul, res_smul, map_smul, hs]

variable (hc : ∀ x : X, ∃ D : Opens X, x ∈ D ∧ ∀ V ≤ D, Extends g u V)

include hr hc in
private theorem exists_section (U : Opens X) (s : T.val.obj (op U)) :
    ∃ t : N.val.obj (op U), ∀ (V : Opens X) (a : V ≤ U) (h : Extends g u V),
      res N a t = h.map (res T a s) := by
  choose D hx hD using hc
  have hW (x : X) : Extends g u (U ⊓ D x) := hD x _ inf_le_right
  obtain ⟨t, ht⟩ := glue_cover N (fun x : X ↦ U ⊓ D x) (fun _ ↦ inf_le_left)
    (fun x h ↦ Opens.mem_iSup.2 ⟨x, h, hx x⟩) (fun x ↦ (hW x).map (res T inf_le_left s))
    (fun x y ↦ by
      have hxy : Extends g u ((U ⊓ D x) ⊓ (U ⊓ D y)) := hD x _ (inf_le_left.trans inf_le_right)
      rw [(hW x).res_map hr hxy, (hW y).res_map hr hxy, res_res, res_res])
  refine ⟨t, fun V a h ↦ cover_ext N _ _ fun x ↦
    ⟨V ⊓ D x.val, inf_le_left, ⟨x.property, hx _⟩, ?_⟩⟩
  have hV : Extends g u (V ⊓ D x.val) := hD _ _ inf_le_right
  have b : V ⊓ D x.val ≤ U ⊓ D x.val := inf_le_inf_right _ a
  rw [h.res_map hr hV, res_res, res_res, ← res_res N inf_le_left b, ht x.val,
    (hW x.val).res_map hr hV, res_res]

include hc in
private theorem section_ext {U : Opens X} (s t : N.val.obj (op U))
    (h : ∀ (V : Opens X) (a : V ≤ U), Extends g u V → res N a s = res N a t) : s = t :=
  cover_ext N _ _ fun x ↦ by
    obtain ⟨D, hx, hD⟩ := hc x.val
    exact ⟨U ⊓ D, inf_le_left, ⟨x.property, hx⟩, h _ _ (hD _ inf_le_right)⟩

include hr hc in
/- A map on a restriction-stable family of local generators extends to the sheaf of modules. -/
private theorem exists_hom :
    ∃ f : T ⟶ N, ∀ (U : Opens X) (k : K U), (f.val.app (op U)).hom (g U k) = u U k := by
  choose e he using exists_section (g := g) (u := u) hr hc
  refine ⟨⟨PresheafOfModules.homMk
    { app := fun U ↦ AddCommGrpCat.ofHom (AddMonoidHom.mk' (e U.unop) fun s t ↦ ?_)
      naturality := fun U V a ↦ ?_ } fun U f s ↦ ?_⟩, fun U k ↦ ?_⟩
  · refine section_ext hc _ _ fun V a h ↦ ?_
    rw [res_add, he _ _ _ a h, he _ _ _ a h, he _ _ _ a h, res_add, map_add]
  · ext s
    refine section_ext hc _ _ fun W b h ↦ ?_
    change res N b (e V.unop (res T a.unop.le s)) = res N b (res N a.unop.le (e U.unop s))
    rw [he _ _ _ b h, res_res, res_res, he _ _ _ (b.trans a.unop.le) h]
  · refine section_ext hc _ _ fun V a h ↦ ?_
    change res N a (e U.unop (f • s)) = res N a (f • e U.unop s)
    rw [res_smul, he _ _ _ a h, he _ _ _ a h, res_smul, map_smul]
  · refine section_ext hc _ _ fun V a h ↦ ?_
    change res N a (e U (g U k)) = _
    obtain ⟨l, h1, h2⟩ := hr a k
    rw [he _ _ _ a h, h1, h.map_apply, h2]

include hc in
/- Two maps that agree on local generators are equal. -/
private theorem hom_ext_generators {P : SheafOfModules.{0} R} (f f' : T ⟶ P)
    (h : ∀ (U : Opens X) (k : K U),
      (f.val.app (op U)).hom (g U k) = (f'.val.app (op U)).hom (g U k)) : f = f' := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  refine cover_ext P _ _ fun x ↦ ?_
  obtain ⟨D, hx, hD⟩ := hc x.val
  let V := U.unop ⊓ D
  let a : V ≤ U.unop := inf_le_left
  have he : (f.val.app (op V)).hom = (f'.val.app (op V)).hom := by
    refine LinearMap.ext_on (hD V inf_le_right).1 ?_
    rintro _ ⟨k, rfl⟩
    exact h V k
  refine ⟨V, a, ⟨x.property, hx⟩, ?_⟩
  exact (PresheafOfModules.naturality_apply f.val (homOfLE a).op s).symm.trans
    ((LinearMap.congr_fun he _).trans
      (PresheafOfModules.naturality_apply f'.val (homOfLE a).op s))

end Generators

/-! ### Smooth coordinates in a holomorphic frame -/

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M] {r : ℕ}

section Smooth

variable {U : Set M}

private theorem smooth_mul {f g : M → ℂ}
    (hf : ContMDiffOn 𝓘(ℝ, Coordinates n) 𝓘(ℝ, ℂ) ∞ f U)
    (hg : ContMDiffOn 𝓘(ℝ, Coordinates n) 𝓘(ℝ, ℂ) ∞ g U) :
    ContMDiffOn 𝓘(ℝ, Coordinates n) 𝓘(ℝ, ℂ) ∞ (fun x ↦ f x * g x) U :=
  ContMDiffOn.mul hf hg

private theorem smooth_det {Q : M → Matrix (Fin r) (Fin r) ℂ}
    (hQ : ∀ i j, ContMDiffOn 𝓘(ℝ, Coordinates n) 𝓘(ℝ, ℂ) ∞ (fun x ↦ Q x i j) U) :
    ContMDiffOn 𝓘(ℝ, Coordinates n) 𝓘(ℝ, ℂ) ∞ (fun x ↦ (Q x).det) U := by
  simp only [Matrix.det_apply']
  exact contMDiffOn_finsetSum fun σ _ ↦ smooth_mul contMDiffOn_const
    (contMDiffOn_finsetProd fun i _ ↦ hQ _ i)

/- By Cramer's rule, the solution of a smooth invertible linear system is smooth. -/
private theorem smooth_solve {Q : M → Matrix (Fin r) (Fin r) ℂ} {b : M → Fin r → ℂ}
    (hQ : ∀ i j, ContMDiffOn 𝓘(ℝ, Coordinates n) 𝓘(ℝ, ℂ) ∞ (fun x ↦ Q x i j) U)
    (hb : ∀ i, ContMDiffOn 𝓘(ℝ, Coordinates n) 𝓘(ℝ, ℂ) ∞ (fun x ↦ b x i) U)
    (hu : ∀ x ∈ U, IsUnit (Q x)) (j : Fin r) :
    ContMDiffOn 𝓘(ℝ, Coordinates n) 𝓘(ℝ, ℂ) ∞ (fun x ↦ ((Q x)⁻¹.mulVec (b x)) j) U := by
  have hd : ∀ x ∈ U, (Q x).det ≠ 0 := fun x hx ↦
    ((Q x).isUnit_iff_isUnit_det.1 (hu x hx)).ne_zero
  have hi : ContMDiffOn 𝓘(ℝ, Coordinates n) 𝓘(ℝ, ℂ) ∞ (fun x ↦ (Q x).det⁻¹) U := fun x hx ↦
    ((contDiffAt_inv ℝ (hd x hx)).contMDiffAt).comp_contMDiffWithinAt x (smooth_det hQ x hx)
  have hc : ContMDiffOn 𝓘(ℝ, Coordinates n) 𝓘(ℝ, ℂ) ∞
      (fun x ↦ ((Q x).updateCol j (b x)).det) U := by
    refine smooth_det fun i k ↦ ?_
    by_cases hk : k = j
    · subst hk
      simpa using hb i
    · simpa [Matrix.updateCol_ne hk] using hQ i k
  refine (smooth_mul hi hc).congr fun x hx ↦ ?_
  rw [Matrix.nonsing_inv_apply _ ((Q x).isUnit_iff_isUnit_det.1 (hu x hx)), Matrix.smul_mulVec,
    ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply, Matrix.cramer_apply]
  simp

end Smooth

variable {B : SmoothComplexBundle n M r}

private theorem coordinate_apply (i : Fin B.count) {U : Opens M} (s : RoughSection B U) (y : U) :
    coordinateSection B i U s y.val = B.core.coordChange (B.core.indexAt y.val) i y.val (s y) := by
  simp only [coordinateSection, dite_eq_left y.property, VectorBundleCore.localTriv_apply]

private theorem coordinate_injective (i : Fin B.count) {U : Opens M} {s t : RoughSection B U}
    (y : U) (hy : y.val ∈ B.core.baseSet i)
    (h : coordinateSection B i U s y.val = coordinateSection B i U t y.val) : s y = t y := by
  rw [coordinate_apply, coordinate_apply] at h
  have hb (v : B.core.Fiber y.val) : B.core.coordChange i (B.core.indexAt y.val) y.val
      (B.core.coordChange (B.core.indexAt y.val) i y.val v) = v := by
    have hm := B.core.mem_baseSet_at y.val
    exact (B.core.coordChange_comp _ _ _ y.val ⟨⟨hm, hy⟩, hm⟩ v).trans
      (B.core.coordChange_self _ y.val hm v)
  rw [← hb (s y), h, hb]

section Coefficients

variable {h : HermitianMetric B} {A : SmoothConnection B} {x : M}

open scoped Matrix.Norms.Elementwise in
private theorem gauge_entry (F : LocalHolomorphicFrame B h A x) {U : Opens M}
    (a : U ≤ F.domain) (i j : Fin r) :
    ContMDiffOn 𝓘(ℝ, Coordinates n) 𝓘(ℝ, ℂ) ∞ (fun y ↦ F.gauge y i j) U := by
  let L : Matrices r →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun Q ↦ Q i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact L.contMDiff.comp_contMDiffOn (F.smooth.mono a)

variable [SectionCalculus B 0] [SmoothSectionMultiplication B] (F : LocalHolomorphicFrame B h A x)
  {U : Opens M} (a : U ≤ F.domain)

/- The `j`th coordinate of a smooth section in the frame `F`. -/
private def coefficient (j : Fin r) :
    smoothSectionModule B U →ₗ[SmoothScalars (n := n) U] SmoothScalars (n := n) U where
  toFun s := (show C^∞⟮𝓘(ℝ, Coordinates n), U; 𝓘(ℝ, ℂ), ℂ⟯ from
    ⟨fun y ↦ ((F.gauge y.val)⁻¹.mulVec (coordinateSection B F.originalFrame U s.val y.val)) j, by
      have hs := contMDiffOn_pi_module_iff.1 ((s.property F.originalFrame).mono
        fun y hy ↦ ⟨hy, F.inFrame (a hy)⟩ : ContMDiffOn _ _ _ _ (U : Set M))
      have hc := smooth_solve (gauge_entry F a) hs (fun y hy ↦ F.invertible ⟨y, a hy⟩) j
      intro y
      exact (contMDiffAt_subtype_iff (x := y) (f := fun z ↦ ((F.gauge z)⁻¹.mulVec
        (coordinateSection B F.originalFrame U s.val z)) j)).2
          (hc.contMDiffAt (U.isOpen.mem_nhds y.property))⟩)
  map_add' s t := by
    apply ContMDiffMap.ext
    intro y
    change ((F.gauge y.val)⁻¹.mulVec (coordinateSection B _ U (s.val + t.val) y.val)) j =
      ((F.gauge y.val)⁻¹.mulVec (coordinateSection B _ U s.val y.val)) j +
        ((F.gauge y.val)⁻¹.mulVec (coordinateSection B _ U t.val y.val)) j
    rw [coordinate_apply, coordinate_apply, coordinate_apply, ← Pi.add_apply, ← Matrix.mulVec_add]
    exact congrArg (fun v ↦ ((F.gauge y.val)⁻¹.mulVec v) j) (map_add _ (s.val y) (t.val y))
  map_smul' f s := by
    apply ContMDiffMap.ext
    intro y
    let c : C^∞⟮𝓘(ℝ, Coordinates n), U; 𝓘(ℝ, ℂ), ℂ⟯ := f
    change ((F.gauge y.val)⁻¹.mulVec (coordinateSection B _ U (f • s.val) y.val)) j =
      c y * ((F.gauge y.val)⁻¹.mulVec (coordinateSection B _ U s.val y.val)) j
    rw [coordinate_apply, coordinate_apply]
    exact (congrArg (fun v ↦ ((F.gauge y.val)⁻¹.mulVec v) j) (map_smul _ (c y) (s.val y))).trans
      (congrFun (Matrix.mulVec_smul _ (c y) _) j)

private theorem coefficient_ext {s t : smoothSectionModule B U}
    (he : ∀ j, coefficient F a j s = coefficient F a j t) : s = t := by
  apply Subtype.ext
  funext y
  refine coordinate_injective F.originalFrame y (F.inFrame (a y.property)) ?_
  refine Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_nonsing_inv_iff.2
    (F.invertible ⟨y.val, a y.property⟩)) (funext fun j ↦ ?_)
  exact congrArg (fun c : C^∞⟮𝓘(ℝ, Coordinates n), U; 𝓘(ℝ, ℂ), ℂ⟯ ↦ c y) (he j)

end Coefficients

/-! ### Comparison with the bundle sections -/

section Comparison

variable [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]

/- A complex manifold is a real manifold with the same atlas. -/
private theorem isManifold_real : IsManifold 𝓘(ℝ, Coordinates n) ∞ M :=
  isManifold_of_contDiffOn _ _ _ fun _ _ he he' ↦
    ((contDiffGroupoid ∞ 𝓘(ℂ, Coordinates n)).compatible he he').1.restrict_scalars ℝ

variable (h : HermitianMetric B) (A : SmoothConnection B)

open Filter LocalBar in
/- Pluriharmonicity gives a holomorphic frame near every point. The manifold need not be Hausdorff
or second countable. -/
private theorem exists_frame (hh : IsPluriharmonic B h A) (x : M) :
    Nonempty (LocalHolomorphicFrame B h A x) := by
  have := isManifold_real (n := n) (M := M)
  obtain ⟨U, C, hC, hflat, hchart⟩ := chart_system B h A _ hh x (B.core.mem_baseSet_at x)
  open scoped Matrix.Norms.Operator in
  obtain ⟨Q, hQ, hev⟩ := local_gauge _ (PiLp.basisFun 2 ℂ (Fin n)) U C hC hflat
  exact pullback_gauge B h A x _ (B.core.mem_baseSet_at x) C Q hQ
    (hev.mono fun _ hz ↦ ⟨matrix_smooth_iff.2 hz.1, hz.2⟩) hchart

variable [SectionCalculus B (unitaryPart B h A)] [BarMultiplicationCalculus B h A]
  [HolomorphicCoefficientSheaves.SheafCondition (Coordinates n) M] [KernelSheafCondition B h A]
  [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]
  [SectionCalculus B 0] [SmoothSectionMultiplication B] [SmoothBundleSheafCondition B]
  (S : HolomorphicSmoothInclusionSource (n := n) (M := M))

/- A section of the kernel as a smooth section of the bundle. -/
private def smoothOf (U : Opens M) (s : holomorphicKernel B h A U) :
    (smoothBundleModule B).val.obj (op U) :=
  (⟨s.val, s.property.1⟩ : smoothSectionModule B U)

/- The inclusion of the kernel into the smooth sections, linear over holomorphic functions. -/
private def inclusion : (holomorphicModule B h A).val ⟶
    (PresheafOfModules.pushforward (scalarPresheafMap S)).obj (smoothBundleModule B).val where
  app U := ModuleCat.ofHom
    (Y := ((PresheafOfModules.pushforward (scalarPresheafMap S)).obj
      (smoothBundleModule B).val).obj U)
    { toFun := smoothOf h A U.unop
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun f s ↦ Subtype.ext (funext fun y ↦
        congrArg (· • s.val y) (S.normalized U.unop f y).symm) }
  naturality _ := rfl

private def unitMap : (holomorphicModule B h A).val ⟶
    (PresheafOfModules.pushforward (scalarPresheafMap S)).obj
      ((smoothScalarExtension S).obj (holomorphicModule B h A)).val :=
  extensionEquiv S _ _ (𝟙 _)

private theorem sum_coordinates {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (e : V ≃ₗ[R] (Fin r → R)) (s : V) : ∑ j, e s j • e.symm (Pi.single j 1) = s := by
  simpa using (Module.Basis.ofEquivFun e).sum_equivFun s

private theorem extends_of_frame {x : M} (F : LocalHolomorphicFrame B h A x) (V : Opens M)
    (a : V ≤ F.domain) : Extends (smoothOf h A)
      (smoothExtensionSection S (holomorphicModule B h A)) V := by
  have := isManifold_real (n := n) (M := M)
  let C := harmonic_holomorphic_frame_kernel B h A x F
  let e (j : Fin r) : holomorphicKernel B h A V := (C.coordinates V a).symm (Pi.single j 1)
  have hc (s : holomorphicKernel B h A V) (j : Fin r) : coefficient F a j (smoothOf h A V s) =
      S.map.hom.app (op V) (C.coordinates V a s j) := by
    apply ContMDiffMap.ext
    intro y
    exact (C.formula V a s y j).symm.trans (S.normalized V (C.coordinates V a s j) y).symm
  have hce (j k : Fin r) : coefficient F a k (smoothOf h A V (e j)) = if k = j then 1 else 0 := by
    rw [hc, LinearEquiv.apply_symm_apply, Pi.single_apply]
    split_ifs
    · exact map_one _
    · exact map_zero _
  constructor
  · rw [eq_top_iff]
    intro s _
    have hs : s = ∑ j, coefficient F a j s • smoothOf h A V (e j) := by
      refine coefficient_ext F a fun k ↦ ?_
      rw [map_sum]
      simp only [map_smul, hce]
      simp
    rw [hs]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · refine ⟨∑ j, (coefficient F a j).smulRight
      (smoothExtensionSection S (holomorphicModule B h A) V (e j)), fun s ↦ ?_⟩
    have he := congrArg ((unitMap h A S).app (op V)).hom (sum_coordinates (C.coordinates V a) s)
    rw [map_sum] at he
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply]
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) he
    exact (congrArg (· • smoothExtensionSection S (holomorphicModule B h A) V (e j)) (hc s j)).trans
      (map_smul ((unitMap h A S).app (op V)).hom (C.coordinates V a s j) (e j)).symm

private theorem smooth_res {U V : Opens M} (a : V ≤ U) (s : holomorphicKernel B h A U) :
    ∃ t : holomorphicKernel B h A V,
      res (smoothBundleModule B) a (smoothOf h A U s) = smoothOf h A V t ∧
        res ((smoothScalarExtension S).obj (holomorphicModule B h A)) a
          (smoothExtensionSection S (holomorphicModule B h A) U s) =
            smoothExtensionSection S (holomorphicModule B h A) V t :=
  ⟨holomorphicRestriction B h A a s, rfl,
    (PresheafOfModules.naturality_apply (unitMap h A S) (homOfLE a).op s).symm⟩

private theorem exists_iso (hh : IsPluriharmonic B h A) :
    ∃ e : (smoothScalarExtension S).obj (holomorphicModule B h A) ≅ smoothBundleModule B,
      ∀ (U : Opens M) (s : holomorphicKernel B h A U),
        (e.hom.val.app (op U)).hom (smoothExtensionSection S (holomorphicModule B h A) U s) =
          smoothOf h A U s := by
  have hc (x : M) : ∃ D : Opens M, x ∈ D ∧ ∀ V ≤ D, Extends (smoothOf h A)
      (smoothExtensionSection S (holomorphicModule B h A)) V := by
    obtain ⟨F⟩ := exists_frame h A hh x
    exact ⟨F.domain, F.contains, extends_of_frame h A S F⟩
  obtain ⟨g, hg⟩ := exists_hom (smooth_res h A S) hc
  let f : (smoothScalarExtension S).obj (holomorphicModule B h A) ⟶ smoothBundleModule B :=
    (extensionEquiv S _ _).symm (inclusion h A S)
  have hf (U : Opens M) (s : holomorphicKernel B h A U) :
      (f.val.app (op U)).hom (smoothExtensionSection S (holomorphicModule B h A) U s) =
        smoothOf h A U s := by
    rw [← extensionEquiv_apply, Equiv.apply_symm_apply]
    rfl
  refine ⟨⟨f, g, ?_, ?_⟩, hf⟩
  · apply (extensionEquiv S _ _).injective
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    exact (congrArg (g.val.app U).hom (hf U.unop s)).trans (hg U.unop s)
  · exact hom_ext_generators hc _ _ fun U s ↦
      (congrArg (f.val.app (op U)).hom (hg U s)).trans (hf U s)

end Comparison

variable [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
  [HolomorphicCoefficientSheaves.SheafCondition (Coordinates n) M]
  [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]

set_option linter.style.longLine false in
/-- Every actual harmonic-kernel section maps through the native scalar unit to its original smooth section. -/
@[nolint defsWithUnderscore]
public def native_harmonic_kernel_smooth_extension {r : ℕ} (B : SmoothComplexBundle n M r)
    (h : HermitianMetric B) (A : SmoothConnection B)
    [SectionCalculus B (unitaryPart B h A)] [BarMultiplicationCalculus B h A]
    [KernelSheafCondition B h A]
    [SectionCalculus B 0] [SmoothSectionMultiplication B] [SmoothBundleSheafCondition B]
    (S : HolomorphicSmoothInclusionSource (n := n) (M := M))
    (hh : IsPluriharmonic B h A) : KernelSmoothExtensionSource B h A S where
  iso := (exists_iso h A S hh).choose
  normalized U s := congrArg Subtype.val ((exists_iso h A S hh).choose_spec U s)
