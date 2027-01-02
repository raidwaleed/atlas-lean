/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFZariskiFrames
public import MathlibExt.AlgebraicGeometry.MoriCone.ProjectiveCoordinates
public import MathlibExt.AlgebraicGeometry.OrderedAffineCover.Cech
public import MathlibExt.AlgebraicGeometry.ProjSpace.Basic
import MathlibExt.AlgebraicGeometry.RationalDifferentials.LocallyConstant

/-!
# Projective charts

Line bundles given by ratios of coordinates, the standard charts of projective space, and the
coordinates of a projective scheme, which express those of all globally generated line bundles. This
file belongs to part B of the proof of the cone theorem, which is told in
`MoriCone/ProjectiveCoordinates.lean`.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.ProjectiveLineSystems

universe u

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MoriCone.Internal.ProjectiveCharts

open LineBundleSections ProjectiveCoordinates

section

/-! ### Rational functions in the coordinates of a linear system -/

section

open CurveVectorBundles

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {L : LineBundle X.left}
  {S : System (X := X) L} {U : X.left.Opens} {x : X.left} {v : Fin S.size → k}

/-- For projective coordinates at a point, a coordinate is nonzero exactly when the
corresponding section is nonvanishing there. -/
private theorem coord_ne_zero_iff (hv : Evaluates S x v) (i : Fin S.size) :
    v i ≠ 0 ↔ x ∉ zeroSet (S.s i) := by
  refine ⟨fun h ↦ ?_, hv.ne_zero i⟩
  obtain ⟨j, hj, -⟩ := hv.1
  obtain ⟨U, hx, ht⟩ := (not_mem_zeroSet_iff _ x).mp hj
  obtain ⟨a, ha⟩ := exists_coeff ht (resM le_top (S.s i))
  rw [frame_iff ht ha x hx, ← X.left.evaluation_ne_zero_iff_mem_basicOpen x hx]
  intro h0
  have e := hv.ratio ht hx i ha
  rw [show (X.left.evaluation U x hx).hom a = 0 from h0, mul_zero] at e
  exact h ((scalarAt X x).injective (e.symm.trans (map_zero _).symm))

open MvPolynomial

/-- A regular function is represented on an open if a fixed polynomial quotient computes its
residue at each point admitting projective coordinates, with nonzero denominator for every such
tuple. -/
private def Represented (S : System (X := X) L) {U : X.left.Opens} (a : Γ(X.left, U)) : Prop :=
  ∃ f g : MvPolynomial (Fin S.size) k, ∀ x (hx : x ∈ U) v, Evaluates S x v →
    eval v g ≠ 0 ∧ scalarAt X x (eval v f) =
      (X.left.evaluation U x hx).hom a * scalarAt X x (eval v g)

/-- The restriction of a base-field constant to any open is represented in every basepoint-free
system. -/
private theorem represented_const (S : System (X := X) L) (U : X.left.Opens) (c : k) :
    Represented S (resR (le_top : U ≤ ⊤) (globalScalarMap X.hom c)) := by
  refine ⟨C c, 1, fun x hx v _ ↦ ?_⟩
  rw [eval_C, map_one, map_one, mul_one, eval_res]
  exact ⟨one_ne_zero, rfl⟩

/-- The sum of two functions represented on the same open in the same system is represented
there. -/
private theorem Represented.add {a b : Γ(X.left, U)} (ha : Represented S a) (hb : Represented S b) :
    Represented S (a + b) := by
  obtain ⟨f, g, h⟩ := ha
  obtain ⟨f', g', h'⟩ := hb
  refine ⟨f * g' + f' * g, g * g', fun x hx v hv ↦ ?_⟩
  obtain ⟨hg, hf⟩ := h x hx v hv
  obtain ⟨hg', hf'⟩ := h' x hx v hv
  simp only [map_add, map_mul, hf, hf']
  exact ⟨mul_ne_zero hg hg', by ring⟩

/-- The product of two functions represented on the same open in the same system is represented
there. -/
private theorem Represented.mul {a b : Γ(X.left, U)} (ha : Represented S a) (hb : Represented S b) :
    Represented S (a * b) := by
  obtain ⟨f, g, h⟩ := ha
  obtain ⟨f', g', h'⟩ := hb
  refine ⟨f * f', g * g', fun x hx v hv ↦ ?_⟩
  obtain ⟨hg, hf⟩ := h x hx v hv
  obtain ⟨hg', hf'⟩ := h' x hx v hv
  simp only [map_mul, hf, hf']
  exact ⟨mul_ne_zero hg hg', by ring⟩

/-- The functions represented on an open form a subalgebra. -/
private def represented (S : System (X := X) L) (U : X.left.Opens) :
    letI := X.hom.sectionsAlgebra U
    Subalgebra k Γ(X.left, U) :=
  letI := X.hom.sectionsAlgebra U
  { carrier := {a | Represented S a}
    add_mem' := Represented.add
    mul_mem' := Represented.mul
    algebraMap_mem' := represented_const S U }

/-- On an open where a system section is a frame, the coefficient of any other system section in
that frame is represented in the system coordinates. -/
private theorem represented_ratio {i : Fin S.size}
    (hi : IsFrameOn (resM (le_top : U ≤ ⊤) (S.s i)) U)
    (j : Fin S.size) {a : Γ(X.left, U)}
    (ha : resM (le_top : U ≤ ⊤) (S.s j) = a • resM (le_top : U ≤ ⊤) (S.s i)) :
    Represented S a := by
  refine ⟨MvPolynomial.X j, MvPolynomial.X i, fun x hx v hv ↦ ?_⟩
  rw [eval_X, eval_X, mul_comm, hv.ratio hi hx j ha]
  exact ⟨hv.ne_zero i ((not_mem_zeroSet_iff _ _).mpr ⟨U, hx, hi⟩), rfl⟩

/-- If all functions on an affine open are represented in a given system, every regular function
on any principal open inside it is represented in the same system. -/
private theorem represented_basicOpen (hU : IsAffineOpen U)
    (h : ∀ a : Γ(X.left, U), Represented S a)
    (z : Γ(X.left, U)) (a : Γ(X.left, X.left.basicOpen z)) : Represented S a := by
  have := hU.isLocalization_basicOpen z
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj z a
  obtain ⟨f, g, hz⟩ := h z
  obtain ⟨s, t, ht⟩ := h b
  refine ⟨s * g ^ n, t * f ^ n, fun x hx v hv ↦ ?_⟩
  have le := X.left.basicOpen_le z
  obtain ⟨hg, hf⟩ := hz x (le hx) v hv
  obtain ⟨ht', hs⟩ := ht x (le hx) v hv
  have h0 : (X.left.evaluation U x (le hx)).hom z ≠ 0 :=
    (X.left.evaluation_ne_zero_iff_mem_basicOpen x (le hx) z).mpr hx
  have hf0 : eval v f ≠ 0 := by
    intro he
    rw [he, map_zero] at hf
    exact mul_ne_zero h0 ((map_ne_zero_iff _ (scalarAt X x).injective).mpr hg) hf.symm
  have he : a * resR le z ^ n = resR le b := hb
  have he' := congrArg (X.left.evaluation _ x hx).hom he
  rw [map_mul, map_pow, eval_res, eval_res] at he'
  simp only [map_mul, map_pow, hs, hf, ← he']
  exact ⟨mul_ne_zero ht' (pow_ne_zero _ hf0), by ring⟩

end

/-! ### Local polynomial expressions for maps from an embedded scheme -/

section

open CurveVectorBundles MvPolynomial

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {L M : LineBundle X.left}
  {S : System (X := X) L} {T : System (X := X) M} {U : X.left.Opens}

private theorem common_denominator (j : Fin T.size)
    (hj : IsFrameOn (resM (le_top : U ≤ ⊤) (T.s j)) U)
    (hr : ∀ a : Γ(X.left, U), Represented S a) :
    ∃ (f : Fin T.size → MvPolynomial (Fin S.size) k) (g : MvPolynomial (Fin S.size) k),
      ∀ x ∈ U, ∀ v w, Evaluates S x v → Evaluates T x w →
        eval v g ≠ 0 ∧ ∀ i, eval v (f i) * w j = w i * eval v g := by
  choose a ha using fun i ↦ exists_coeff hj (resM le_top (T.s i))
  choose P Q h using fun i ↦ hr (a i)
  refine ⟨fun i ↦ P i * ∏ l ∈ Finset.univ.erase i, Q l, ∏ l, Q l, fun x hx v w hv hw ↦ ?_⟩
  refine ⟨by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (h i x hx v hv).1,
    fun i ↦ ?_⟩
  have hi : eval v (P i) * w j = w i * eval v (Q i) := by
    apply (scalarAt X x).injective
    rw [map_mul, map_mul, (h i x hx v hv).2, ← hw.ratio hj hx i (ha i)]
    ring
  rw [← Finset.mul_prod_erase Finset.univ Q (Finset.mem_univ i), map_mul, map_mul,
    mul_right_comm, hi, mul_assoc]

private theorem test_open (i : Fin S.size) (hi : ∀ x, x ∈ U ↔ x ∉ zeroSet (S.s i))
    {z : Γ(X.left, U)} (hr : Represented S z) :
    ∃ g : MvPolynomial (Fin S.size) k, ∀ x v, Evaluates S x v →
      (eval v g ≠ 0 ↔ x ∈ X.left.basicOpen z) := by
  obtain ⟨f, g, h⟩ := hr
  refine ⟨MvPolynomial.X i * f, fun x v hv ↦ ?_⟩
  rw [map_mul, eval_X, mul_ne_zero_iff, coord_ne_zero_iff hv, ← hi]
  by_cases hx : x ∈ U
  · obtain ⟨hg, hf⟩ := h x hx v hv
    rw [and_iff_right hx, ← map_ne_zero_iff _ (scalarAt X x).injective, hf, mul_ne_zero_iff,
      map_ne_zero_iff _ (scalarAt X x).injective, and_iff_left hg]
    exact X.left.evaluation_ne_zero_iff_mem_basicOpen x hx z
  · exact iff_of_false (fun h ↦ hx h.1) (fun h ↦ hx (X.left.basicOpen_le z h))

/-- A basepoint-free system with affine coordinate patches on which regular functions are
representable in its coordinates has local polynomial expressions for every other system. -/
private theorem chartLaw_of_represented
    (hp : ∀ x : X.left, ∃ (U : X.left.Opens) (i : Fin S.size), x ∈ U ∧ IsAffineOpen U ∧
      (∀ y, y ∈ U ↔ y ∉ zeroSet (S.s i)) ∧ ∀ a : Γ(X.left, U), Represented S a)
    (T : System (X := X) M) : ChartLaw S T := by
  intro x v w hv hw
  obtain ⟨U, i, hxU, hU, hi, hr⟩ := hp x
  obtain ⟨j, hj, hj'⟩ := hw.1
  obtain ⟨V, hxV, hV⟩ := (not_mem_zeroSet_iff _ _).mp hj
  obtain ⟨z, hz, hx⟩ := hU.exists_basicOpen_le (V := V) ⟨x, hxV⟩ hxU
  let D := X.left.basicOpen z
  have hD : IsFrameOn (resM (le_top : D ≤ ⊤) (T.s j)) D := by
    rw [← resM_resM hz le_top]
    exact (hV.mono hz).map (homOfLE hz)
  obtain ⟨t, ht⟩ := test_open i hi (hr z)
  obtain ⟨f, g, hg⟩ := common_denominator j hD (represented_basicOpen hU hr z)
  obtain ⟨hg0, hgf⟩ := hg x hx v w hv hw
  have ht0 := (ht x v hv).mpr hx
  let c := w j / (eval v t * eval v g)
  refine ⟨fun l ↦ C c * t * f l, fun l ↦ ?_, fun y v' w' hv' hw' ↦ ?_⟩
  · rw [map_mul, map_mul, eval_C]
    dsimp only [c]
    field_simp
    rw [mul_comm, hgf, mul_comm]
  · by_cases hy : y ∈ D
    · have hjy := hw'.ne_zero j ((not_mem_zeroSet_iff _ _).mpr ⟨D, hy, hD⟩)
      refine ⟨c * eval v' t * eval v' g / w' j, fun l ↦ ?_⟩
      rw [map_mul, map_mul, eval_C]
      conv_rhs => rw [div_mul_eq_mul_div]
      rw [eq_div_iff hjy, mul_assoc (c * eval v' t), (hg y hy v' w' hv' hw').2 l]
      ring
    · have hz' := not_ne_iff.mp (mt (ht y v' hv').mp hy)
      exact ⟨0, fun l ↦ by rw [map_mul, map_mul, hz', mul_zero, zero_mul, zero_mul]⟩

end

/-! ### The line bundle associated to a system of ratios -/

section

open Opposite

/- Ratios `r i j` of projective coordinates `j` and `i` over the `i`th standard open. -/
structure Ratios (Y : Scheme.{u}) (n : ℕ) where
  /-- The open chart for each coordinate. -/
  U : Fin n → Y.Opens
  /-- The charts cover the scheme. -/
  cover : ∀ x : Y, ∃ i, x ∈ U i
  /-- On chart `i`, the function `r i j` represents coordinate `j` divided by coordinate `i`. -/
  r : ∀ i, Fin n → Γ(Y, U i)
  /-- The ratio of a coordinate to itself equals one. -/
  self : ∀ i, r i i = 1
  /-- The nonvanishing locus of each ratio is the intersection of the two charts. -/
  domain : ∀ i j, Y.basicOpen (r i j) = U i ⊓ U j
  /-- On every common open the ratios multiply according to the transition law. -/
  cocycle : ∀ i j k (V : Y.Opens) (hi : V ≤ U i) (hj : V ≤ U j),
    resR hi (r i k) = resR hi (r i j) * resR hj (r j k)

namespace Ratios

variable {Y : Scheme.{u}} {n : ℕ} (A : Ratios Y n)

/-- The ratios, as transition functions between the charts. -/
private def transitions : Y.FrameTransitions fun i : ULift.{u} (Fin n) ↦ A.U i.down where
  cover x := (A.cover x).elim fun i hi ↦ ⟨⟨i⟩, hi⟩
  change i j _ hi _ := resR hi (A.r i.down j.down)
  res _ _ _ _ hi _ h := resR_resR h hi _
  diag i _ hi := by rw [A.self]; exact map_one _
  trans i j k V hi hj _ := (A.cocycle i.down j.down k.down V hi hj).symm

/- There is a line bundle with global sections, one for each coordinate, such that the `i`th one is
a frame on chart `i`, where the `j`th one is its multiple by `r i j`. -/
theorem exists_line : ∃ (L : LineBundle Y) (x : Fin n → Γ(L.val, ⊤)),
    (∀ i, IsFrameOn (resM (le_top : A.U i ≤ ⊤) (x i)) (A.U i)) ∧
      ∀ i j, resM (le_top : A.U i ≤ ⊤) (x j) = A.r i j • resM (le_top : A.U i ≤ ⊤) (x i) := by
  obtain ⟨L, hL, s, hs, h⟩ := A.transitions.exists_line
  have hglue (j : Fin n) :
      ∃ x : Γ(L, ⊤), ∀ i, resM (le_top : A.U i ≤ ⊤) x = A.r i j • s ⟨i⟩ := by
    have hc : TopCat.Presheaf.IsCompatible (abSheaf L).obj A.U fun i ↦ A.r i j • s ⟨i⟩ := by
      intro i k
      change resM inf_le_left (A.r i j • s ⟨i⟩) = resM inf_le_right (A.r k j • s ⟨k⟩)
      have hk : resM (inf_le_right : A.U i ⊓ A.U k ≤ A.U k) (s ⟨k⟩) =
          resR inf_le_left (A.r i k) • resM inf_le_left (s ⟨i⟩) :=
        h ⟨i⟩ ⟨k⟩ _ inf_le_left inf_le_right
      rw [resM_smul, resM_smul, hk, smul_smul, mul_comm, A.cocycle i k j _ inf_le_left inf_le_right]
    obtain ⟨x, hx, -⟩ := (abSheaf L).existsUnique_gluing' A.U ⊤ (fun _ ↦ homOfLE le_top)
      (fun y _ ↦ TopologicalSpace.Opens.mem_iSup.mpr (A.cover y)) _ hc
    exact ⟨x, hx⟩
  choose x hx using hglue
  have hself (i : Fin n) : resM (le_top : A.U i ≤ ⊤) (x i) = s ⟨i⟩ := by
    rw [hx, A.self, one_smul]
  exact ⟨⟨L, hL⟩, x, fun i ↦ by rw [hself]; exact hs ⟨i⟩, fun i j ↦ by rw [hself, hx]⟩

/- The line bundle with the given coordinate ratios as transition functions. -/
def line : LineBundle Y := A.exists_line.choose

/- The `j`th homogeneous coordinate as a global section of the associated line bundle. -/
def coordSection (j : Fin n) : Γ(A.line.val, ⊤) := A.exists_line.choose_spec.choose j

/- Each coordinate section is a frame on its own chart. -/
theorem isFrameOn_coordSection (i : Fin n) :
    IsFrameOn (resM (le_top : A.U i ≤ ⊤) (A.coordSection i)) (A.U i) :=
  A.exists_line.choose_spec.choose_spec.1 i

/- On chart `i` the section for coordinate `j` is the section for `i` multiplied by the ratio
`r i j`. -/
theorem coordSection_eq_smul (i j : Fin n) : resM (le_top : A.U i ≤ ⊤) (A.coordSection j) =
    A.r i j • resM (le_top : A.U i ≤ ⊤) (A.coordSection i) :=
  A.exists_line.choose_spec.choose_spec.2 i j

/- A point lies on chart `i` exactly when the corresponding coordinate section does not vanish
there. -/
theorem coord_domain (i : Fin n) (x : Y) : x ∈ A.U i ↔ x ∉ zeroSet (A.coordSection i) := by
  obtain ⟨j, hj⟩ := A.cover x
  rw [frame_iff (A.isFrameOn_coordSection j) (A.coordSection_eq_smul j i) x hj, A.domain]
  exact ⟨fun h ↦ ⟨hj, h⟩, fun h ↦ h.2⟩

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}

/- The basepoint-free system of coordinate sections of the line bundle attached to the ratios
on a scheme over a field. -/
def system (A : Ratios X.left n) : System (X := X) A.line :=
  ⟨n, A.coordSection, fun x ↦ by
    obtain ⟨i, hi⟩ := A.cover x
    exact ⟨i, (A.coord_domain i x).mp hi⟩⟩

end Ratios

end

/-! ### Standard ratios on projective space -/

section

open _root_.AlgebraicGeometry.ProjSpace MvPolynomial HomogeneousLocalization

section Pullback

variable {Y Z : Scheme.{u}} (f : Y ⟶ Z)

/- For any morphism of schemes, pulling back a regular function commutes with restriction to a
smaller open. -/
theorem resR_app {U V : Z.Opens} (h : V ≤ U) (a : Γ(Z, U)) :
    resR (show f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U from fun _ hx ↦ h hx) (f.app U a) = f.app V (resR h a) :=
  (ConcreteCategory.congr_hom (f.naturality (homOfLE h).op) a).symm

/- Constant functions pull back to constant functions. -/
theorem app_globalScalarMap {k : Type u} [Field k] (g : Z ⟶ Spec (.of k)) (U : Z.Opens) (c : k) :
    f.app U (resR le_top (globalScalarMap g c)) = resR le_top (globalScalarMap (f ≫ g) c) := by
  rw [← resR_app]
  have h : globalScalarMap (f ≫ g) c = f.app ⊤ (globalScalarMap g c) := by
    rw [globalScalarMap, globalScalarMap, Scheme.Hom.comp_appTop]
    rfl
  rw [h]
  rfl

/-- A product identity among regular functions restricted to a common open remains valid on every
smaller open. -/
private theorem resR_eq_mul_of_le {Z : Scheme.{u}} {U V W D : Z.Opens} (h : W ≤ D) (hu : D ≤ U)
    (hv : D ≤ V) {a b : Γ(Z, U)} {c : Γ(Z, V)}
    (he : resR hu a = resR hu b * resR hv c) :
    resR (h.trans hu) a = resR (h.trans hu) b * resR (h.trans hv) c := by
  rw [← resR_resR h hu, ← resR_resR h hu, ← resR_resR h hv, he]
  exact map_mul (Z.presheaf.map (homOfLE h).op).hom _ _

/- A product identity between functions on the intersection of two open subsets pulls back to every
open subset that is mapped into both. -/
theorem resR_app_eq_mul {U V : Z.Opens} {a b : Γ(Z, U)} {c : Γ(Z, V)}
    (h : resR (inf_le_left : U ⊓ V ≤ U) a =
      resR (inf_le_left : U ⊓ V ≤ U) b * resR (inf_le_right : U ⊓ V ≤ V) c)
    {W : Y.Opens} (hU : W ≤ f ⁻¹ᵁ U) (hV : W ≤ f ⁻¹ᵁ V) :
    resR hU (f.app U a) = resR hU (f.app U b) * resR hV (f.app V c) := by
  have h1 := congrArg (f.app (U ⊓ V)).hom h
  rw [map_mul] at h1
  change f.app _ _ = f.app _ _ * f.app _ _ at h1
  rw [← resR_app, ← resR_app, ← resR_app] at h1
  exact resR_eq_mul_of_le (le_inf hU hV : W ≤ f ⁻¹ᵁ (U ⊓ V)) _ _ h1

/- Pull the coordinate ratios back along a scheme map. -/
def Ratios.pull {n : ℕ} (A : Ratios Z n) : Ratios Y n where
  U i := f ⁻¹ᵁ A.U i
  cover x := A.cover (f x)
  r i j := f.app _ (A.r i j)
  self i := by rw [A.self, map_one]
  domain i j := by rw [← Scheme.Hom.preimage_basicOpen, A.domain]; rfl
  cocycle i j k _ hi hj :=
    resR_app_eq_mul f (A.cocycle i j k _ inf_le_left inf_le_right) hi hj

end Pullback

section Graded

variable {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ)
  [GradedRing 𝒜] {d : ℕ}

/- For `x = g * h` with `h` homogeneous, the section over the basic open set of `x` given by the
image of `a` is the restriction of the section that `a` gives over the basic open set of `g`. -/
theorem restrict_away {g h x : A} (hh : h ∈ 𝒜 d) (hx : x = g * h) (a : Away 𝒜 g) :
    (Proj.awayToSection 𝒜 x).hom (awayMap 𝒜 hh hx a) =
      resR (Proj.basicOpen_mono 𝒜 _ _ ⟨_, hx⟩) ((Proj.awayToSection 𝒜 g).hom a) :=
  congrArg (fun p : CommRingCat.of (Away 𝒜 g) ⟶ Γ(Proj 𝒜, Proj.basicOpen 𝒜 x) ↦ p.hom a)
    (Proj.awayMap_awayToSection 𝒜 (f := g) hh hx)

/- A homogeneous coordinate `f ^ p` of degree `d`, with its chosen denominator `f` of positive
degree and a positive exponent `p`. -/
structure Coord (d : ℕ) where
  /-- The homogeneous form underlying the coordinate. -/
  f : A
  /-- The degree of the form. -/
  e : ℕ
  /-- The exponent of the form in the coordinate. -/
  p : ℕ
  /-- The form belongs to the degree-`e` piece. -/
  mem : f ∈ 𝒜 e
  /-- The degree is positive. -/
  pos : 0 < e
  /-- The exponent is positive. -/
  pos_p : 0 < p
  /-- The weighted degree is `d`. -/
  degree : p * e = d

namespace Coord

variable {𝒜} (a b c : Coord 𝒜 d)

/- The chart determined by a homogeneous coordinate. -/
abbrev chart := Proj.basicOpen 𝒜 a.f

/- The ratio `b ^ q / a ^ p` in the degree-zero localization at `a`. -/
def ratio : Away 𝒜 a.f :=
  Away.mk 𝒜 a.mem a.p (b.f ^ b.p) (by
    rw [show a.p • a.e = b.p • b.e from a.degree.trans b.degree.symm]
    exact SetLike.pow_mem_graded b.p b.mem)

/- The section of the structure sheaf corresponding to the ratio. -/
def sectionRatio : Γ(Proj 𝒜, a.chart) := (Proj.awayToSection 𝒜 a.f).hom (a.ratio b)

private theorem ratio_self : a.ratio a = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [ratio, Away.val_mk, val_one]
  exact Localization.mk_self_mk _ _

private theorem ratio_pow : a.ratio b ^ a.e = Away.isLocalizationElem a.mem b.mem ^ b.p := by
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.val_pow, ratio, Away.isLocalizationElem, Away.val_mk,
    Localization.mk_pow]
  congr 1
  · rw [← pow_mul, ← pow_mul, mul_comm]
  · apply Subtype.ext
    change (a.f ^ a.p) ^ a.e = (a.f ^ b.e) ^ b.p
    rw [← pow_mul, ← pow_mul, a.degree, mul_comm b.e, b.degree]

private theorem transition :
    awayMap 𝒜 a.mem (mul_comm a.f b.f) (b.ratio c) *
      awayMap 𝒜 b.mem (rfl : a.f * b.f = a.f * b.f) (a.ratio b) =
      awayMap 𝒜 b.mem (rfl : a.f * b.f = a.f * b.f) (a.ratio c) := by
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.val_mul, ratio, awayMap_mk, Away.val_mk, Localization.mk_mul]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by push_cast; simp only [mul_pow]; ring⟩

/- For two coordinates of the same weighted degree, the nonvanishing locus of their ratio is the
intersection of their charts. -/
theorem domain : (Proj 𝒜).basicOpen (a.sectionRatio b) = a.chart ⊓ b.chart := by
  let e := Proj.basicOpenIsoSpec 𝒜 a.f a.mem a.pos
  have he : e.hom ≫ Proj.awayι 𝒜 a.f a.mem a.pos = a.chart.ι := e.hom_inv_id_assoc _
  have hr : PrimeSpectrum.basicOpen (Away.isLocalizationElem a.mem b.mem) =
      PrimeSpectrum.basicOpen (a.ratio b) := by
    rw [← PrimeSpectrum.basicOpen_pow _ b.p b.pos_p, ← ratio_pow,
      PrimeSpectrum.basicOpen_pow _ a.e a.pos]
  have h := congrArg (fun V ↦ e.hom ⁻¹ᵁ V)
    (Proj.awayι_preimage_basicOpen 𝒜 a.mem a.pos b.mem b.pos)
  rw [← Scheme.Hom.comp_preimage, he, hr] at h
  have hh : a.chart.ι ⁻¹ᵁ b.chart = a.chart.ι ⁻¹ᵁ (Proj 𝒜).basicOpen (a.sectionRatio b) := by
    rw [← a.chart.toSpecΓ_preimage_basicOpen]
    exact h
  apply le_antisymm
  · intro x hx
    have hx' := (Proj 𝒜).basicOpen_le _ hx
    exact ⟨hx', (SetLike.ext_iff.mp hh ⟨x, hx'⟩).mpr hx⟩
  · intro x hx
    exact (SetLike.ext_iff.mp hh ⟨x, hx.1⟩).mp hx.2

/- For three coordinates of the same weighted degree, `c / a = (b / a) * (c / b)` on every open
subset of the charts of `a` and `b`. -/
theorem cocycle {V : (Proj 𝒜).Opens} (ha : V ≤ a.chart) (hb : V ≤ b.chart) :
    resR ha (a.sectionRatio c) = resR ha (a.sectionRatio b) * resR hb (b.sectionRatio c) := by
  have hD : V ≤ Proj.basicOpen 𝒜 (a.f * b.f) := by
    rw [Proj.basicOpen_mul]
    exact le_inf ha hb
  have h := congrArg (Proj.awayToSection 𝒜 (a.f * b.f)).hom (a.transition b c)
  rw [map_mul, restrict_away, restrict_away, restrict_away] at h
  exact resR_eq_mul_of_le hD _ _ (h.symm.trans (mul_comm _ _))

/- Homogeneous coordinates of common weighted degree on `Proj`, pulled back to a scheme whose image
is contained in the union of their charts. -/
def ratios {Y : Scheme.{u}} {m : ℕ} (f : Y ⟶ Proj 𝒜) (C : Fin m → Coord 𝒜 d)
    (h : ∀ x : Y, ∃ i, f x ∈ (C i).chart) : Ratios Y m where
  U i := f ⁻¹ᵁ (C i).chart
  cover := h
  r i j := f.app _ ((C i).sectionRatio (C j))
  self i := by rw [sectionRatio, ratio_self, map_one, map_one]
  domain i j := by rw [← Scheme.Hom.preimage_basicOpen, domain]; rfl
  cocycle i j l _ hi hj :=
    resR_app_eq_mul f ((C i).cocycle (C j) (C l) inf_le_left inf_le_right) hi hj

end Coord

/- There is a common degree that is larger than each of the given degrees `t i` and a multiple, with
multiplier at least two, of each positive degree `e i`. -/
theorem exists_common_degree {n : ℕ} (e t : Fin n → ℕ) (he : ∀ i, 0 < e i) :
    ∃ (D : ℕ) (m : Fin n → ℕ), 0 < D ∧ (∀ i, t i < D) ∧ (∀ i, 2 ≤ m i) ∧
      ∀ i, m i * e i = D := by
  let L := Finset.univ.sup t + 2
  let P := ∏ i, e i
  have hp : 0 < P := Finset.prod_pos fun i _ ↦ he i
  have hl : 2 ≤ L := Nat.le_add_left _ _
  refine ⟨L * P, fun i ↦ L * ∏ j ∈ Finset.univ.erase i, e j,
    Nat.mul_pos (by omega) hp, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hi := Finset.le_sup (f := t) (Finset.mem_univ i)
    exact lt_of_lt_of_le (show t i < L by unfold L; omega) (Nat.le_mul_of_pos_right _ hp)
  · exact hl.trans (Nat.le_mul_of_pos_right _ (Finset.prod_pos fun j _ ↦ he j))
  · rw [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

end Graded

namespace Standard

attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type u) [Field k] (n : ℕ)

local notation "𝒜" => homogeneousSubmodule (Fin (n + 1)) k
local notation "ℙ" => Proj 𝒜
local notation "P" => MvPolynomial (Fin (n + 1)) k

/- The standard open of projective `n`-space over a field where coordinate `i` does not vanish. -/
abbrev chart (i : Fin (n + 1)) := Proj.basicOpen 𝒜 (X i)

/- The map from the degree-zero localization at coordinate `i` to regular functions on the
corresponding projective chart. -/
abbrev image (i : Fin (n + 1)) := (Proj.awayToSection 𝒜 (X i)).hom

/- Every point of projective space over a field lies in some standard coordinate chart. -/
theorem cover (x : ℙ) : ∃ i, x ∈ chart k n i := by
  apply TopologicalSpace.Opens.mem_iSup.mp
  rw [show (⨆ i, chart k n i) = ⊤ from Proj.iSup_basicOpen_eq_top 𝒜 _ (irrelevant_le_span_X k n)]
  trivial

/-- The coordinate `X i`, of degree one. -/
private def variableCoord (i : Fin (n + 1)) : Coord 𝒜 1 :=
  ⟨X i, 1, 1, X_mem_one k n i, one_pos, one_pos, rfl⟩

private theorem image_ratio (i j : Fin (n + 1)) : image k n i (ratio k n i j) =
    (variableCoord k n i).sectionRatio (variableCoord k n j) :=
  congrArg (image k n i) (by simp only [Coord.ratio, variableCoord, ratio, pow_one])

/- On the `i`th chart of projective space, the nonvanishing locus of the ratio `Xⱼ / Xᵢ` is the
intersection with the `j`th chart. -/
theorem domain (i j : Fin (n + 1)) :
    (ℙ).basicOpen (image k n i (ratio k n i j)) = chart k n i ⊓ chart k n j := by
  rw [image_ratio]
  exact Coord.domain _ _

/- On any open in both charts `i` and `j` of projective space, the coordinate ratio `Xₗ / Xᵢ`
equals the product of `Xⱼ / Xᵢ` and `Xₗ / Xⱼ`. -/
theorem transition (i j l : Fin (n + 1)) (V : (ℙ).Opens)
    (hi : V ≤ chart k n i) (hj : V ≤ chart k n j) :
    resR hi (image k n i (ratio k n i l)) =
      resR hi (image k n i (ratio k n i j)) * resR hj (image k n j (ratio k n j l)) := by
  rw [image_ratio, image_ratio, image_ratio]
  exact (variableCoord k n i).cocycle (variableCoord k n j) (variableCoord k n l) hi hj

/- The standard coordinate charts of projective space over a field with their coordinate
ratios. -/
def ratios : Ratios (ℙ) (n + 1) where
  U := chart k n
  cover := cover k n
  r i j := image k n i (ratio k n i j)
  self i := by rw [ratio_self, map_one]
  domain := domain k n
  cocycle := transition k n

private theorem scalar_restrict {Y : Scheme.{u}} (U : Y.Opens) (f : Y ⟶ Spec (.of k)) :
    (Scheme.ΓSpecIso (.of k)).inv ≫ (U.ι ≫ f).appTop =
      (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫
        Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ U.topIso.inv := by
  rw [Scheme.Hom.comp_appTop, Scheme.Opens.ι_appTop]
  have e : Y.presheaf.map (homOfLE (x := U.ι ''ᵁ ⊤) le_top).op =
      Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ U.topIso.inv := by
    change _ = _ ≫ Y.presheaf.map _
    rw [← Functor.map_comp]
    rfl
  rw [e]

/- The chart map sends a base-field scalar in the degree-zero localization to the restriction
of the corresponding global constant. -/
theorem image_const (i : Fin (n + 1)) (c : k) :
    image k n i (algebraMap k _ c) =
      resR (le_top : chart k n i ≤ ⊤) (globalScalarMap (π k n) c) := by
  let U := chart k n i
  let e := Proj.basicOpenIsoSpec 𝒜 (X i) (X_mem_one k n i) one_pos
  let m : CommRingCat.of k ⟶ CommRingCat.of (Away 𝒜 (X i)) :=
    CommRingCat.ofHom (algebraMap k _)
  have he : U.ι ≫ π k n = Proj.basicOpenToSpec 𝒜 (X i) ≫ Spec.map m := by
    rw [← Proj.basicOpenIsoSpec_hom _ _ (X_mem_one k n i) one_pos]
    change _ = e.hom ≫ _
    have h : Spec.map m = e.inv ≫ U.ι ≫ π k n := by
      rw [← Category.assoc]
      exact (awayι_comp_π k n i).symm
    rw [h, e.hom_inv_id_assoc]
  have h := scalar_restrict k U (π k n)
  rw [he, Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
    Scheme.Hom.appTop, Proj.basicOpenToSpec_app_top, Category.assoc, Iso.inv_hom_id_assoc] at h
  have h' : m ≫ Proj.awayToSection 𝒜 (X i) =
      (Scheme.ΓSpecIso (.of k)).inv ≫ (π k n).appTop ≫
        (ℙ).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op := by
    rw [← cancel_mono U.topIso.inv, Category.assoc, Category.assoc, Category.assoc]
    exact h
  exact congrArg (fun p : CommRingCat.of k ⟶ Γ(ℙ, U) ↦ p.hom c) h'

end Standard

end

/-! ### Projective coordinates from a closed embedding -/

section

open _root_.AlgebraicGeometry.ProjSpace CurveVectorBundles HomogeneousLocalization Standard

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {n : ℕ}

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k

/- Functions on a standard chart of a projective embedding are polynomials in the ratios of the
coordinates: a subalgebra of functions on a smaller open subset that contains these ratios contains
all functions that extend to the chart. -/
theorem res_mem_of_ratios (f : X.left ⟶ Proj 𝒜) [IsClosedImmersion f] (hf : X.hom = f ≫ π k n)
    (i : Fin (n + 1)) {W : X.left.Opens} (hW : W ≤ ((ratios k n).pull f).U i) :
    letI := X.hom.sectionsAlgebra W
    ∀ P : Subalgebra k Γ(X.left, W), (∀ l, resR hW (((ratios k n).pull f).r i l) ∈ P) →
      ∀ y : Γ(X.left, ((ratios k n).pull f).U i), resR hW y ∈ P := by
  intro P hP y
  let _ := X.hom.sectionsAlgebra W
  have haff : IsAffineOpen (chart k n i) :=
    Proj.isAffineOpen_basicOpen _ _ (X_mem_one k n i) one_pos
  obtain ⟨z, rfl⟩ := f.app_surjective _ haff y
  obtain ⟨r, rfl⟩ : ∃ r, image k n i r = z :=
    (ConcreteCategory.bijective_of_isIso
      (Proj.basicOpenIsoAway _ _ (X_mem_one k n i) one_pos).hom).2 z
  let φ : Away 𝒜 (MvPolynomial.X i) →+* Γ(X.left, W) :=
    ((X.left.presheaf.map (homOfLE hW).op).hom.comp (f.app (chart k n i)).hom).comp (image k n i)
  change φ r ∈ P
  have hr : r ∈ Algebra.adjoin k (Set.range (ratio k n i)) := by
    rw [adjoin_range_ratio]; trivial
  induction hr using Algebra.adjoin_induction with
  | mem r hr =>
    obtain ⟨l, rfl⟩ := hr
    exact hP l
  | algebraMap c =>
    have h1 : f.app (chart k n i) (image k n i (algebraMap k _ c)) =
        resR le_top (globalScalarMap X.hom c) := by
      rw [image_const, app_globalScalarMap, ← hf]
    have h2 : φ (algebraMap k _ c) = algebraMap k Γ(X.left, W) c :=
      (congrArg (resR hW) h1).trans (resR_resR _ _ _)
    rw [h2]
    exact P.algebraMap_mem c
  | add x y _ _ hx hy => rw [map_add]; exact P.add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact P.mul_mem hx hy

private theorem projective_system (f : X.left ⟶ Proj 𝒜) [IsClosedImmersion f]
    (hf : X.hom = f ≫ π k n) (M : LineBundle X.left) (T : System (X := X) M) :
    ChartLaw (((ratios k n).pull f).system (X := X)) T := by
  apply chartLaw_of_represented
  intro x
  let A := (ratios k n).pull f
  obtain ⟨i, hi⟩ := A.cover x
  refine ⟨A.U i, i, hi, (Proj.isAffineOpen_basicOpen 𝒜 _ (X_mem_one k n i) one_pos).preimage f,
    A.coord_domain i, fun a ↦ ?_⟩
  have h := res_mem_of_ratios f hf i le_rfl (represented (A.system (X := X)) (A.U i)) (fun l ↦ by
    rw [resR_refl]
    exact represented_ratio (S := A.system (X := X)) (i := i) (A.isFrameOn_coordSection i) l
      (A.coordSection_eq_smul i l)) a
  rwa [resR_refl] at h

/-- A projective morphism to the spectrum of a commutative ring is proper. -/
theorem _root_.MathlibExt.AlgebraicGeometry.ProjectiveSpace.IsProjectiveHom.isProper
    {Y : Scheme.{u}} {R : Type u} [CommRing R] {f : Y ⟶ Spec (.of R)}
    (projective : ProjectiveSpace.IsProjectiveHom f) : IsProper f := by
  obtain ⟨n, i, hi, rfl⟩ := projective
  cases n with
  | zero =>
    have : IsEmpty Y := ⟨fun x ↦ isEmpty_proj_zero.elim (i x)⟩
    infer_instance
  | succ n =>
    have := ProjSpace.isProper_π R n
    exact inferInstanceAs (IsProper (i ≫ ProjSpace.π R n))

/- A nonempty projective scheme over a field admits coordinates giving local polynomial
representatives for systems on every globally generated line bundle. -/
theorem projective_charts [Nonempty X.left] (projective : ProjectiveSpace.IsProjective X) :
    Charts X := by
  have := projective.isProper
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨n, f, hc, hf⟩ := projective
  cases n with
  | zero => exact isEmpty_proj_zero.elim (f (Classical.arbitrary X.left))
  | succ n =>
    refine ⟨_, ((ratios k n).pull f).system, fun L hL ↦ ?_⟩
    obtain ⟨T⟩ := exists_system (X := X) L hL
    exact ⟨T, projective_system f hf _ T⟩

end

end

/-! ### Homogeneous elements and the topology of a projective spectrum -/

section

section Graded

variable {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ)
  [GradedRing 𝒜] {d : ℕ}

/-- The nonvanishing loci of the homogeneous elements of positive degree form a basis of the
topology of a projective spectrum. -/
theorem _root_.AlgebraicGeometry.Proj.exists_homogeneous_pos_basicOpen_le {x : Proj 𝒜}
    {W : (Proj 𝒜).Opens} (hx : x ∈ W) :
    ∃ (d : ℕ) (g : A), 0 < d ∧ g ∈ 𝒜 d ∧ x ∈ Proj.basicOpen 𝒜 g ∧ Proj.basicOpen 𝒜 g ≤ W := by
  obtain ⟨_, ⟨g₀, rfl⟩, hxg₀, hg₀⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Proj.isBasis_basicOpen 𝒜)) hx
  rw [Proj.basicOpen_eq_iSup_proj] at hxg₀
  obtain ⟨e, hxe⟩ := TopologicalSpace.Opens.mem_iSup.mp hxg₀
  obtain ⟨a, ha, hxa⟩ := Set.not_subset.mp x.not_irrelevant_le
  have hxa' : x ∈ Proj.basicOpen 𝒜 a := hxa
  rw [Proj.basicOpen_eq_iSup_proj] at hxa'
  obtain ⟨e', hxe'⟩ := TopologicalSpace.Opens.mem_iSup.mp hxa'
  have he' : 0 < e' := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    subst h0
    have h1 : GradedRing.proj 𝒜 0 a = 0 := (HomogeneousIdeal.mem_irrelevant_iff 𝒜 a).mp ha
    rw [h1, Proj.basicOpen_zero] at hxe'
    exact hxe'
  refine ⟨e + e', GradedRing.proj 𝒜 e g₀ * GradedRing.proj 𝒜 e' a, by omega,
    SetLike.mul_mem_graded (SetLike.coe_mem _) (SetLike.coe_mem _), ?_, ?_⟩
  · rw [Proj.basicOpen_mul]
    exact ⟨hxe, hxe'⟩
  · rw [Proj.basicOpen_mul]
    refine inf_le_left.trans (le_trans ?_ hg₀)
    rw [Proj.basicOpen_eq_iSup_proj 𝒜 g₀]
    exact le_iSup (fun i ↦ Proj.basicOpen 𝒜 (GradedRing.proj 𝒜 i g₀)) e

end Graded

end

/-! ### Coordinate functions under a morphism to projective space -/

section

open HomogeneousLocalization

section GlobalSections

variable {ς : Type*} {A : Type u} [CommRing A] [SetLike ς A] [AddSubgroupClass ς A]
  (𝒢 : ℕ → ς) [GradedRing 𝒢] {r a : A} {n : ℕ}

/- A degree-zero fraction with denominator a power of `r`, viewed as a function on `D₊(r)`, pulls
back along `Proj.awayι` to the same fraction, viewed as a function on the spectrum of the ring of
these fractions. -/
theorem awayι_appLE (hr : r ∈ 𝒢 n) (hn : 0 < n)
    (h : ⊤ ≤ Proj.awayι 𝒢 r hr hn ⁻¹ᵁ Proj.basicOpen 𝒢 r) :
    Proj.awayToSection 𝒢 r ≫ (Proj.awayι 𝒢 r hr hn).appLE (Proj.basicOpen 𝒢 r) ⊤ h =
      (Scheme.ΓSpecIso (.of (Away 𝒢 r))).inv := by
  let i := Proj.basicOpenIsoSpec 𝒢 r hr hn
  have h1 : i.hom.appTop = (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection 𝒢 r ≫
      (Proj.basicOpen 𝒢 r).topIso.inv := by
    change (Proj.basicOpenIsoSpec 𝒢 r hr hn).hom.appTop = _
    rw [Proj.basicOpenIsoSpec_hom]
    exact Proj.basicOpenToSpec_app_top 𝒢 r
  have h2 : (Proj.basicOpen 𝒢 r).ι.appLE (Proj.basicOpen 𝒢 r) ⊤
      (Scheme.Opens.ι_preimage_self _).ge = (Proj.basicOpen 𝒢 r).topIso.inv := by
    rw [Scheme.Opens.ι_appLE]
    rfl
  have h3 : (Proj.awayι 𝒢 r hr hn).appLE (Proj.basicOpen 𝒢 r) ⊤ h =
      (Proj.basicOpen 𝒢 r).topIso.inv ≫ i.inv.appTop := by
    rw [← h2, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    exact (Scheme.Hom.appLE_comp_appLE i.inv (Proj.basicOpen 𝒢 r).ι _ _ _ _ _).symm
  rw [h3, ← Category.assoc, ← (Iso.inv_comp_eq _).mpr h1, Category.assoc,
    ← Scheme.Hom.comp_appTop, i.inv_hom_id, Scheme.Hom.id_appTop]
  exact Category.comp_id _

variable {S : Scheme.{u}} (F : A →+* Γ(S, ⊤))
  (hF : (HomogeneousIdeal.irrelevant 𝒢).toIdeal.map F = ⊤)

/- The ratio of two homogeneous elements of the same positive degree pulls back along the morphism
given by a homomorphism `F` to global functions to the ratio of their images. -/
theorem fromOfGlobalSections_appLE_ratio (hn : 0 < n) (hr : r ∈ 𝒢 n) (ha : a ∈ 𝒢 (1 • n))
    {V : S.Opens} (hV : V ≤ Proj.fromOfGlobalSections 𝒢 F hF ⁻¹ᵁ Proj.basicOpen 𝒢 r) :
    (Proj.fromOfGlobalSections 𝒢 F hF).appLE (Proj.basicOpen 𝒢 r) V hV
        (Proj.awayToSection 𝒢 r (Away.mk 𝒢 hr 1 a ha)) * resR le_top (F r) =
      resR le_top (F a) := by
  let ψ := Proj.fromOfGlobalSections 𝒢 F hF
  let B := S.basicOpen (F r)
  have hB : ψ ⁻¹ᵁ Proj.basicOpen 𝒢 r = B :=
    Proj.fromOfGlobalSections_preimage_basicOpen 𝒢 F hF hn hr
  have hle : Submonoid.powers r ≤ (Submonoid.powers (F r)).comap F := by
    rw [← Submonoid.map_le_iff_le_comap, Submonoid.map_powers]
  let θ : Away 𝒢 r →+* Localization.Away (F r) :=
    (IsLocalization.map (M := .powers r) (T := .powers (F r)) _ F hle).comp
      (algebraMap _ (Localization.Away r))
  let alg := CommRingCat.ofHom (algebraMap Γ(S, ⊤) (Localization.Away (F r)))
  obtain ⟨K, hK, hψ⟩ : ∃ K : B.toScheme ⟶ Spec (.of (Localization.Away (F r))),
      K ≫ Spec.map alg = B.ι ≫ S.toSpecΓ ∧
        B.ι ≫ ψ = (K ≫ Spec.map (CommRingCat.ofHom θ)) ≫ Proj.awayι 𝒢 r hr hn := by
    let U : (Spec Γ(S, ⊤)).Opens := PrimeSpectrum.basicOpen (F r)
    refine ⟨(S.isoOfEq (S.toSpecΓ_preimage_basicOpen (F r))).inv ≫ S.toSpecΓ ∣_ U ≫
      (basicOpenIsoSpecAway _).hom, ?_, ?_⟩
    · have e1 : (S.toSpecΓ ∣_ U) ≫ (basicOpenIsoSpecAway (F r)).hom ≫ Spec.map alg =
          (S.toSpecΓ ⁻¹ᵁ U).ι ≫ S.toSpecΓ :=
        (congrArg (S.toSpecΓ ∣_ U ≫ ·) (basicOpenIsoSpecAway_hom_SpecMap (F r))).trans
          (morphismRestrict_ι S.toSpecΓ U)
      simp only [Category.assoc]
      rw [e1, ← Category.assoc]
      congr 1
      exact Scheme.isoOfEq_inv_ι _ _
    · rw [← Scheme.Hom.resLE_comp_ι ψ hB.ge]
      have h := Proj.fromOfGlobalSections_resLE 𝒢 F hF hn hr
      rw [show ψ.resLE _ _ hB.ge = _ from h, Proj.toBasicOpenOfGlobalSections]
      simp only [Category.assoc]
      rfl
  -- both sides on the open subscheme come from the localization
  let Ξ : CommRingCat.of (Localization.Away (F r)) ⟶ Γ(B, ⊤) :=
    (Scheme.ΓSpecIso _).inv ≫ K.appTop
  have h1 (h : ⊤ ≤ (B.ι ≫ ψ) ⁻¹ᵁ Proj.basicOpen 𝒢 r) :
      Proj.awayToSection 𝒢 r ≫ (B.ι ≫ ψ).appLE (Proj.basicOpen 𝒢 r) ⊤ h =
        CommRingCat.ofHom θ ≫ Ξ := by
    have h' : ⊤ ≤ Proj.awayι 𝒢 r hr hn ⁻¹ᵁ Proj.basicOpen 𝒢 r := by
      rw [← Proj.opensRange_awayι 𝒢 r hr hn, Scheme.Hom.preimage_opensRange]
    simp only [hψ]
    have e := Scheme.Hom.appLE_comp_appLE (K ≫ Spec.map (CommRingCat.ofHom θ))
      (Proj.awayι 𝒢 r hr hn) (Proj.basicOpen 𝒢 r) ⊤ ⊤ h' le_top
    refine (congrArg (_ ≫ ·) e.symm).trans ?_
    rw [← Category.assoc, awayι_appLE]
    change _ ≫ (K ≫ Spec.map (CommRingCat.ofHom θ)).appLE ⊤ (_ ⁻¹ᵁ ⊤) le_rfl = _
    rw [Scheme.Hom.appLE_eq_app]
    change _ ≫ (K ≫ Spec.map (CommRingCat.ofHom θ)).appTop = _
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc]
  have h2 : B.ι.appTop = alg ≫ Ξ := by
    have h := congrArg Scheme.Hom.appTop hK
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop,
      ← Iso.inv_comp_eq, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality] at h
    rw [← h, Category.assoc]
  have h3 : θ (Away.mk 𝒢 hr 1 a ha) * algebraMap _ _ (F r) = algebraMap _ _ (F a) := by
    change IsLocalization.map _ F hle (Away.mk 𝒢 hr 1 a ha).val * _ = _
    rw [Away.val_mk, Localization.mk_eq_mk', IsLocalization.map_mk']
    have h := IsLocalization.mk'_spec (S := Localization.Away (F r)) (F a)
      (⟨F (r ^ 1), hle ⟨1, rfl⟩⟩ : Submonoid.powers (F r))
    rw [show ((⟨F (r ^ 1), hle ⟨1, rfl⟩⟩ : Submonoid.powers (F r)) : Γ(S, ⊤)) = F r from
      congrArg F (pow_one r)] at h
    exact h
  -- the relation over the open where the denominator does not vanish
  have h4 : ψ.appLE (Proj.basicOpen 𝒢 r) B hB.ge
      (Proj.awayToSection 𝒢 r (Away.mk 𝒢 hr 1 a ha)) * resR le_top (F r) = resR le_top (F a) := by
    let j := B.ι.appLE B ⊤ B.ι_preimage_self.ge
    apply (ConcreteCategory.bijective_of_isIso j).1
    have h5 (y : Γ(S, ⊤)) : j (resR le_top y) = Ξ (algebraMap _ _ y) := by
      have e : S.presheaf.map (homOfLE (le_top : B ≤ ⊤)).op ≫ j = alg ≫ Ξ := by
        rw [Scheme.Hom.map_appLE, ← h2]
        exact B.ι.appLE_eq_app
      exact ConcreteCategory.congr_hom e y
    have h6 : j (ψ.appLE (Proj.basicOpen 𝒢 r) B hB.ge
        (Proj.awayToSection 𝒢 r (Away.mk 𝒢 hr 1 a ha))) = Ξ (θ (Away.mk 𝒢 hr 1 a ha)) := by
      have e := h1 (B.ι_preimage_self.ge.trans (B.ι.preimage_mono hB.ge))
      rw [← Scheme.Hom.appLE_comp_appLE _ _ _ B _ hB.ge B.ι_preimage_self.ge] at e
      exact ConcreteCategory.congr_hom e _
    rw [map_mul, h5, h5, h6, ← map_mul, h3]
  have hVB : V ≤ B := hV.trans hB.le
  have h7 := congrArg (resR hVB) h4
  rw [show resR hVB (_ * _) = resR hVB _ * resR hVB _ from map_mul _ _ _, resR_resR,
    resR_resR] at h7
  rw [← h7]
  congr 1
  exact (ConcreteCategory.congr_hom (ψ.appLE_map hB.ge (homOfLE hVB).op) _).symm

end GlobalSections

end

end MathlibExt.AlgebraicGeometry.MoriCone.Internal.ProjectiveCharts
