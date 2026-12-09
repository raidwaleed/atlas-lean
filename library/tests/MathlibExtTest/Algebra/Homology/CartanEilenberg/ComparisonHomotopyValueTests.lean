/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.ComparisonHomotopy
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public meta import Lean.Elab.Tactic.Omega
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.Ring

/-!
# Distinct Cartan–Eilenberg comparisons and their homotopy coordinates

The base complex is the nonzero integer module in degree zero. Its outgoing boundary in that
degree is zero, but we resolve that boundary by a projective complex whose differentials
alternate between the identity and zero. Changing only its boundary-resolution comparison from
the identity to zero gives two distinct comparisons over the same identity of the base complex.

Their compatible comparison homotopy has first boundary component equal to the identity. The
right-to-right term coordinate is consequently one, and the resulting bicomplex maps are
distinct before passage to the homotopy category. Augmentation coordinates also detect the
nonzero scalar comparisons and their composition independently of comparison choices.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace ComparisonHomotopyValueTests

private abbrev C := ModuleCat.{0} ℤ

private abbrev I : C := ModuleCat.of ℤ ℤ

private abbrev intReadout (f : I ⟶ I) (z : ℤ) : ℤ :=
  ModuleCat.Hom.hom f z

private theorem intReadout_id (z : ℤ) : intReadout (𝟙 I) z = z :=
  ModuleCat.id_apply I z

private theorem intReadout_zero (z : ℤ) : intReadout 0 z = 0 :=
  (congrArg (fun f : ℤ →ₗ[ℤ] ℤ => f z) (ModuleCat.hom_zero (M := I) (N := I))).trans
    (LinearMap.zero_apply z)

private theorem intIdentity_ne_zero : (𝟙 I : I ⟶ I) ≠ 0 := by
  intro h
  have he := congrArg (fun f : I ⟶ I => intReadout f 1) h
  exact one_ne_zero ((intReadout_id 1).symm.trans (he.trans (intReadout_zero 1)))

private theorem intIdentity_epi : Epi (𝟙 I : I ⟶ I) :=
  ⟨fun f g h => (Category.id_comp f).symm.trans (h.trans (Category.id_comp g))⟩

private theorem intIdentity_mono : Mono (𝟙 I : I ⟶ I) :=
  ⟨fun f g h => (Category.comp_id f).symm.trans (h.trans (Category.comp_id g))⟩

private def base : ChainComplex C ℕ := (ChainComplex.single₀ C).obj I

private def alternating : ChainComplex C ℕ :=
  ChainComplex.of (fun _ => I)
    (fun n => if n % 2 = 0 then 𝟙 I else 0)
    (fun n => by
      by_cases h : n % 2 = 0
      · have hn : (n + 1) % 2 ≠ 0 := by omega
        simp only [ite_eq_left h, ite_eq_right hn, zero_comp]
      · have hn : (n + 1) % 2 = 0 := by omega
        simp only [ite_eq_right h, ite_eq_left hn, comp_zero])

private theorem alternating_d (n : ℕ) :
    alternating.d (n + 1) n = if n % 2 = 0 then 𝟙 I else 0 := by
  simp only [alternating, ChainComplex.of_d]

private theorem alternating_exact (n : ℕ) : alternating.ExactAt n := by
  rw [HomologicalComplex.exactAt_iff' alternating (n + 1) n (n - 1)
    (by simp) (by cases n <;> simp)]
  let S := alternating.sc' (n + 1) n (n - 1)
  change S.Exact
  cases n with
  | zero =>
      have hf : S.f = 𝟙 I := by
        change alternating.d 1 0 = 𝟙 I
        simpa using alternating_d 0
      haveI hEpi : Epi S.f := by
        rw [hf]
        exact intIdentity_epi
      have hg : S.g = 0 := (cancel_epi S.f).1 (by
        simpa only [comp_zero] using S.zero)
      exact (S.exact_iff_epi hg).2 hEpi
  | succ n =>
      by_cases h : (n + 1) % 2 = 0
      · have hf : S.f = 𝟙 I := by
          change alternating.d ((n + 1) + 1) (n + 1) = 𝟙 I
          rw [alternating_d, ite_eq_left h]
        haveI hEpi : Epi S.f := by
          rw [hf]
          exact intIdentity_epi
        have hg : S.g = 0 := (cancel_epi S.f).1 (by
          simpa only [comp_zero] using S.zero)
        exact (S.exact_iff_epi hg).2 hEpi
      · have hn : n % 2 = 0 := by omega
        have hg : S.g = 𝟙 I := by
          change alternating.d (n + 1) n = 𝟙 I
          rw [alternating_d, ite_eq_left hn]
        haveI hMono : Mono S.g := by
          rw [hg]
          exact intIdentity_mono
        have hf : S.f = 0 := (cancel_mono S.g).1 (by
          simpa only [zero_comp] using S.zero)
        exact (S.exact_iff_mono hf).2 hMono

private def boundaryZeroResolution : ProjectiveResolution (base.boundaryFrom 0) where
  complex := alternating
  projective n := by
    change Projective I
    infer_instance
  hasHomology n := inferInstance
  π := 0
  quasiIso := by
    have hB : IsZero (base.boundaryFrom 0) :=
      (isZero_zero C).of_iso base.boundaryFromZeroIso
    have hSingle : IsZero ((ChainComplex.single₀ C).obj (base.boundaryFrom 0)) :=
      (ChainComplex.single₀ C).map_isZero hB
    refine ⟨fun n => ?_⟩
    have hX : IsZero (((ChainComplex.single₀ C).obj (base.boundaryFrom 0)).X n) :=
      (HomologicalComplex.eval C (ComplexShape.down ℕ) n).map_isZero hSingle
    have ht : ((ChainComplex.single₀ C).obj (base.boundaryFrom 0)).ExactAt n :=
      HomologicalComplex.ExactAt.of_isZero hX
    exact (quasiIsoAt_iff_exactAt'
      (0 : alternating ⟶ (ChainComplex.single₀ C).obj (base.boundaryFrom 0)) n ht).2
        (alternating_exact n)

private def boundaryRes : (j : ℕ) → ProjectiveResolution (base.boundaryFrom j)
  | 0 => boundaryZeroResolution
  | _ + 1 => ProjectiveResolution.of _

private def homologyRes (j : ℕ) : ProjectiveResolution (base.homology j) :=
  ProjectiveResolution.of _

private def P : CartanEilenbergResolution base :=
  CartanEilenbergResolution.ofResolutions base boundaryRes homologyRes

private def fid : CartanEilenbergResolution.Hom P P (𝟙 base) :=
  CartanEilenbergResolution.Hom.id P

private def changedBoundaryHom (j : ℕ) :
    ProjectiveResolution.Hom (P.boundaryResolution j) (P.boundaryResolution j)
      (boundaryFromMap (𝟙 base) j) :=
  match j with
  | 0 =>
    { hom := 0
      hom_f_zero_comp_π_f_zero := by
        let g : base.boundaryFrom 0 ⟶ base.boundaryFrom 0 :=
          ((ChainComplex.single₀ C).map (boundaryFromMap (𝟙 base) 0)).f 0
        have lhs : (0 : I ⟶ I) ≫ (0 : I ⟶ base.boundaryFrom 0) = 0 := zero_comp
        have rhs : (0 : I ⟶ base.boundaryFrom 0) ≫ g = 0 := zero_comp
        exact lhs.trans rhs.symm }
  | j + 1 => fid.boundaryHom (j + 1)

private abbrev changedTermCycles :=
  (fid.cyclesHom 0).toProjectiveResolutionHom.cast
    ((boundaryCyclesHomologyMap_τ₂ (𝟙 base) 0).trans
      (cyclesTermBoundaryMap_τ₁ (𝟙 base) 0).symm)

private abbrev changedTermBoundary :=
  (changedBoundaryHom 0).cast (cyclesTermBoundaryMap_τ₃ (𝟙 base) 0).symm

private def changedTermZero :
    ProjectiveResolution.HorseshoeData.Hom
      (H := P.termHorseshoe 0) (H' := P.termHorseshoe 0)
      (φ := cyclesTermBoundaryMap (𝟙 base) 0)
      (u := changedTermCycles) (w := changedTermBoundary) :=
  Classical.choice (ProjectiveResolution.HorseshoeData.nonempty_hom
    (hS := base.cyclesTermBoundaryShortExact 0)
    (hS' := base.cyclesTermBoundaryShortExact 0)
    (H := P.termHorseshoe 0) (H' := P.termHorseshoe 0)
    -- The two horseshoes supply their intrinsic endpoint specifications.
    (φ := cyclesTermBoundaryMap (𝟙 base) 0)
    (u := changedTermCycles) (w := changedTermBoundary))

private def gid : CartanEilenbergResolution.Hom P P (𝟙 base) where
  boundaryHom := changedBoundaryHom
  homologyHom := fid.homologyHom
  cyclesHom j := fid.cyclesHom j
  termHom
    | 0 => changedTermZero
    | j + 1 => fid.termHom (j + 1)

private def rightLift (n : ℕ) : I ⟶ (P.termResolution 0).complex.X n :=
  biprod.inr ≫ ((P.termSpec 0).middleXIso n).inv

private theorem rightLift_projection (n : ℕ) :
    rightLift n ≫ (P.termHorseshoe 0).p.f n = 𝟙 I := by
  let X : C := (P.cyclesResolution 0).complex.X n
  let Y : C := (P.termResolution 0).complex.X n
  let e : Y ≅ (X ⊞ I) := (P.termSpec 0).middleXIso n
  let p : Y ⟶ I := (P.termHorseshoe 0).p.f n
  let i : I ⟶ (X ⊞ I) := biprod.inr
  let π : (X ⊞ I) ⟶ I := biprod.snd
  have hp : e.inv ≫ p = π := (P.termSpec 0).p_f n
  have hi : i ≫ π = 𝟙 I := biprod.inr_snd
  change (i ≫ e.inv) ≫ p = 𝟙 I
  exact (Category.assoc i e.inv p).trans
    ((congrArg (fun f : (X ⊞ I) ⟶ I => i ≫ f) hp).trans hi)

private theorem changed_term_projection :
    (gid.termHom 0).hom.f 0 ≫ (P.termHorseshoe 0).p.f 0 = 0 := by
  have h := HomologicalComplex.congr_hom (gid.termHom 0).comm_p 0
  simp only [HomologicalComplex.comp_f] at h
  let p : (P.termResolution 0).complex.X 0 ⟶ I := (P.termHorseshoe 0).p.f 0
  change (gid.termHom 0).hom.f 0 ≫ p = p ≫ (0 : I ⟶ I) at h
  exact h.trans (comp_zero (f := p) (Z := I))

private theorem fid_right_projection :
    rightLift 0 ≫ (fid.termHom 0).hom.f 0 ≫ (P.termHorseshoe 0).p.f 0 = 𝟙 I := by
  simp only [fid, CartanEilenbergResolution.Hom.id_termHom_hom]
  simpa only [HomologicalComplex.id_f, Category.id_comp] using rightLift_projection 0

private theorem gid_right_projection :
    rightLift 0 ≫ (gid.termHom 0).hom.f 0 ≫ (P.termHorseshoe 0).p.f 0 = 0 := by
  rw [changed_term_projection, comp_zero]

private theorem fid_boundary_f_zero : (fid.boundaryHom 0).hom.f 0 = 𝟙 I :=
  (congrArg (fun f : alternating ⟶ alternating => f.f 0)
    (CartanEilenbergResolution.Hom.id_boundaryHom_hom P 0)).trans
      (HomologicalComplex.id_f alternating 0)

private theorem gid_boundary_f_zero : (gid.boundaryHom 0).hom.f 0 = (0 : I ⟶ I) :=
  HomologicalComplex.zero_f alternating alternating 0

private theorem comparisons_distinct : fid ≠ gid := by
  intro h
  have e := congrArg (fun F : CartanEilenbergResolution.Hom P P (𝟙 base) =>
    (show I ⟶ I from (F.boundaryHom 0).hom.f 0)) h
  exact intIdentity_ne_zero (fid_boundary_f_zero.symm.trans (e.trans gid_boundary_f_zero))

private def theta :
    CartanEilenbergResolution.Hom.ComparisonHomotopy P P (𝟙 base) fid gid :=
  Classical.choice (CartanEilenbergResolution.Hom.nonempty_comparisonHomotopy
    P P (𝟙 base) fid gid)

private theorem boundary_homotopy_zero_one :
    (theta.boundaryHomotopy 0).hom 0 1 = 𝟙 I := by
  have h := (theta.boundaryHomotopy 0).comm 0
  rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex] at h
  let k : I ⟶ I := (theta.boundaryHomotopy 0).hom 0 1
  let d : I ⟶ I := (P.boundaryResolution 0).complex.d 1 0
  have hd : d = 𝟙 I := by
    change alternating.d 1 0 = 𝟙 I
    simpa using alternating_d 0
  let f : I ⟶ I := (fid.boundaryHom 0).hom.f 0
  let g : I ⟶ I := (gid.boundaryHom 0).hom.f 0
  have hc : f = (0 : I ⟶ I) + (k ≫ d) + g := h
  have hzero : (𝟙 I : I ⟶ I) = (0 : I ⟶ I) + (k ≫ d) + 0 :=
    fid_boundary_f_zero.symm.trans
      (hc.trans (congrArg (fun f : I ⟶ I => 0 + (k ≫ d) + f) gid_boundary_f_zero))
  have hcomp : (𝟙 I : I ⟶ I) = k ≫ d := by
    simpa only [zero_add, add_zero] using hzero
  exact (hcomp.trans ((congrArg (fun f : I ⟶ I => k ≫ f) hd).trans (Category.comp_id k))).symm

private theorem term_homotopy_right_projection :
    rightLift 0 ≫ (theta.termHomotopy 0).hom 0 1 ≫
      (P.termHorseshoe 0).p.f 1 = 𝟙 I := by
  let X₀ : C := (P.termResolution 0).complex.X 0
  let X₁ : C := (P.termResolution 0).complex.X 1
  let k : X₀ ⟶ X₁ := (theta.termHomotopy 0).hom 0 1
  let p₀ : X₀ ⟶ I := (P.termHorseshoe 0).p.f 0
  let p₁ : X₁ ⟶ I := (P.termHorseshoe 0).p.f 1
  let b : I ⟶ I := (theta.boundaryHomotopy 0).hom 0 1
  have hk : k ≫ p₁ = p₀ ≫ b := theta.term_comp_p 0 0 1
  have hb : k ≫ p₁ = p₀ :=
    hk.trans ((congrArg (fun f : I ⟶ I => p₀ ≫ f) boundary_homotopy_zero_one).trans
      (Category.comp_id p₀))
  exact (congrArg (fun f : X₀ ⟶ I => rightLift 0 ≫ f) hb).trans (rightLift_projection 0)

private def bicomplexHomotopy : Homotopy fid.bicomplexHom gid.bicomplexHom :=
  CartanEilenbergResolution.Hom.ComparisonHomotopy.bicomplexHomotopy
    P P (𝟙 base) theta

private theorem bicomplex_right_projection :
    rightLift 0 ≫ (bicomplexHomotopy.hom 0 1).f 0 ≫
      (P.termHorseshoe 0).p.f 1 = 𝟙 I := by
  let X₀ : C := (P.termResolution 0).complex.X 0
  let X₁ : C := (P.termResolution 0).complex.X 1
  let p₁ : X₁ ⟶ I := (P.termHorseshoe 0).p.f 1
  have h : (bicomplexHomotopy.hom 0 1).f 0 = (theta.termHomotopy 0).hom 0 1 :=
    CartanEilenbergResolution.Hom.ComparisonHomotopy.bicomplexHomotopy_hom_f
      P P (𝟙 base) theta 0 1 0
  exact (congrArg (fun k : X₀ ⟶ X₁ => rightLift 0 ≫ k ≫ p₁) h).trans
    term_homotopy_right_projection

private def scalar (n : ℤ) : I ⟶ I :=
  ModuleCat.ofHom (n • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

private def scaleBase (n : ℤ) : base ⟶ base :=
  (ChainComplex.single₀ C).map (scalar n)

private def liftComparison (n : ℤ) : CartanEilenbergResolution.Hom P P (scaleBase n) :=
  Classical.choice (CartanEilenbergResolution.nonempty_hom P P (scaleBase n))

private abbrev augmentation : (P.termResolution 0).complex.X 0 ⟶ I :=
  (P.termResolution 0).π.f 0

private theorem augmentation_surjective : Function.Surjective augmentation :=
  (ModuleCat.epi_iff_surjective augmentation).1
    (epi_of_isColimit_cofork (P.termResolution 0).isColimitCokernelCofork)

private def augmentationPoint : (P.termResolution 0).complex.X 0 :=
  Classical.choose (augmentation_surjective (1 : ℤ))

private theorem augmentationPoint_image : augmentation augmentationPoint = 1 :=
  Classical.choose_spec (augmentation_surjective (1 : ℤ))

private theorem lift_augmentation (n : ℤ) (z : (P.termResolution 0).complex.X 0) :
    augmentation (((liftComparison n).termHom 0).hom.f 0 z) = n * augmentation z := by
  have h := HomologicalComplex.congr_hom (((liftComparison n).termHom 0).augmentation) 0
  simp only [HomologicalComplex.comp_f] at h
  change ((liftComparison n).termHom 0).hom.f 0 ≫ augmentation =
    augmentation ≫ (scaleBase n).f 0 at h
  have he := congrArg (fun f : (P.termResolution 0).complex.X 0 ⟶ I => f z) h
  change augmentation (((liftComparison n).termHom 0).hom.f 0 z) =
    n • augmentation z at he
  simpa only [smul_eq_mul] using he

private theorem scalar_class_nonzero (R : CartanEilenbergResolution base) (n : ℤ)
    (hn : n ≠ 0) (F : CartanEilenbergResolution.Hom R R (scaleBase n)) :
    F.homotopyClass ≠ 0 := by
  intro h
  have hq :
      (HomotopyCategory.quotient (ChainComplex C ℕ) (ComplexShape.down ℕ)).map
        F.bicomplexHom = 0 := h
  obtain ⟨H⟩ := (HomotopyCategory.quotient_map_eq_zero_iff F.bicomplexHom).1 hq
  have hc := H.comm 0
  rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex] at hc
  simp only [zero_add, HomologicalComplex.zero_f_apply, add_zero] at hc
  let X₀ : C := (R.bicomplex.X 0).X 0
  let X₁ : C := (R.bicomplex.X 1).X 0
  let k : X₀ ⟶ X₁ := (H.hom 0 1).f 0
  let d : X₁ ⟶ X₀ := (R.termResolution 0).complex.d 1 0
  let p : X₀ ⟶ I := (R.termResolution 0).π.f 0
  let f : X₀ ⟶ X₀ := (F.termHom 0).hom.f 0
  let m : I ⟶ I := (scaleBase n).f 0
  have hF : (F.bicomplexHom.f 0).f 0 = f :=
    CartanEilenbergResolution.Hom.bicomplexHom_f_f R R (scaleBase n) F 0 0
  have hd : (R.bicomplex.d 1 0).f 0 = d := R.bicomplex_d₁ 0 0
  have hc₀ : ((H.hom 0 1) ≫ R.bicomplex.d 1 0).f 0 = k ≫ (R.bicomplex.d 1 0).f 0 :=
    HomologicalComplex.comp_f _ _ _
  have hm : f = k ≫ d :=
    hF.symm.trans ((HomologicalComplex.congr_hom hc 0).trans
      (hc₀.trans (congrArg (fun t : X₁ ⟶ X₀ => k ≫ t) hd)))
  have hdπ : d ≫ p = 0 := (R.termResolution 0).complex_d_comp_π_f_zero
  have hz : f ≫ p = 0 :=
    (congrArg (fun t : X₀ ⟶ X₀ => t ≫ p) hm).trans
      ((Category.assoc k d p).trans
        ((congrArg (fun t : X₁ ⟶ I => k ≫ t) hdπ).trans (comp_zero (f := k) (Z := I))))
  have ha := HomologicalComplex.congr_hom ((F.termHom 0).augmentation) 0
  simp only [HomologicalComplex.comp_f] at ha
  change f ≫ p = p ≫ m at ha
  have hp : p ≫ m = 0 := ha.symm.trans hz
  haveI : Epi p := epi_of_isColimit_cofork (R.termResolution 0).isColimitCokernelCofork
  have hg : m = 0 :=
    (cancel_epi p).1 (hp.trans (comp_zero (f := p) (Z := I)).symm)
  have hs : m = scalar n := ChainComplex.single₀_map_f_zero (scalar n)
  have he : scalar n = (0 : I ⟶ I) := hs.symm.trans hg
  have hv := congrArg (fun t : I ⟶ I => intReadout t 1) he
  have hscalar : intReadout (scalar n) 1 = n • (1 : ℤ) := by
    simp only [intReadout, scalar, ModuleCat.hom_ofHom, LinearMap.smul_apply, LinearMap.id_apply]
  have hn₀ : n • (1 : ℤ) = 0 := hscalar.symm.trans (hv.trans (intReadout_zero 1))
  exact hn (by simpa only [smul_eq_mul, mul_one] using hn₀)

private def selectedComparison (n : ℤ) :
    CartanEilenbergResolution.Hom (CartanEilenbergResolution.of base)
      (CartanEilenbergResolution.of base) (scaleBase n) :=
  Classical.choice (CartanEilenbergResolution.nonempty_hom
    (CartanEilenbergResolution.of base) (CartanEilenbergResolution.of base) (scaleBase n))

private theorem scaleBase_comp : scaleBase 2 ≫ scaleBase 3 = scaleBase 6 := by
  have h : scalar 2 ≫ scalar 3 = scalar 6 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    rw [ModuleCat.hom_comp, LinearMap.comp_apply]
    change (3 : ℤ) • ((2 : ℤ) • z) = (6 : ℤ) • z
    simp only [smul_eq_mul]
    ring
  exact ((ChainComplex.single₀ C).map_comp (scalar 2) (scalar 3)).symm.trans
    (congrArg (fun f : I ⟶ I => (ChainComplex.single₀ C).map f) h)

-- The base identity is nonzero, and the auxiliary resolution really has a nonzero differential.
example : intReadout ((𝟙 base : base ⟶ base).f 0) 1 = 1 :=
  (congrArg (fun f : I ⟶ I => intReadout f 1) (HomologicalComplex.id_f base 0)).trans
    (intReadout_id 1)

example : intReadout (alternating.d 1 0) 1 = 1 := by
  have hd : alternating.d 1 0 = 𝟙 I := by simpa using alternating_d 0
  exact (congrArg (fun f : I ⟶ I => intReadout f 1) hd).trans (intReadout_id 1)

example : intReadout (alternating.d 2 1) 1 = 0 := by
  have hd : alternating.d 2 1 = (0 : I ⟶ I) := by simpa using alternating_d 1
  exact (congrArg (fun f : I ⟶ I => intReadout f 1) hd).trans (intReadout_zero 1)

example : alternating.ExactAt 0 := alternating_exact 0

example : alternating.ExactAt 1 := alternating_exact 1

-- Both comparisons cover that same base identity, but their actual resolution maps differ.
example : intReadout ((fid.boundaryHom 0).hom.f 0) 1 = 1 :=
  (congrArg (fun f : I ⟶ I => intReadout f 1) fid_boundary_f_zero).trans (intReadout_id 1)

example : intReadout ((gid.boundaryHom 0).hom.f 0) 1 = 0 :=
  (congrArg (fun f : I ⟶ I => intReadout f 1) gid_boundary_f_zero).trans (intReadout_zero 1)

example : fid ≠ gid := comparisons_distinct

example :
    intReadout (rightLift 0 ≫ (fid.termHom 0).hom.f 0 ≫ (P.termHorseshoe 0).p.f 0) 1 = 1 :=
  (congrArg (fun f : I ⟶ I => intReadout f 1) fid_right_projection).trans (intReadout_id 1)

example :
    intReadout (rightLift 0 ≫ (gid.termHom 0).hom.f 0 ≫ (P.termHorseshoe 0).p.f 0) 1 = 0 :=
  (congrArg (fun f : I ⟶ I => intReadout f 1) gid_right_projection).trans (intReadout_zero 1)

example : fid.bicomplexHom ≠ gid.bicomplexHom := by
  intro h
  let X : C := (P.termResolution 0).complex.X 0
  let p : X ⟶ I := (P.termHorseshoe 0).p.f 0
  let read : (P.bicomplex ⟶ P.bicomplex) → (I ⟶ I) :=
    fun F => rightLift 0 ≫ (F.f 0).f 0 ≫ p
  have hf : read fid.bicomplexHom = 𝟙 I :=
    (congrArg (fun f : X ⟶ X => rightLift 0 ≫ f ≫ p)
      (CartanEilenbergResolution.Hom.bicomplexHom_f_f P P (𝟙 base) fid 0 0)).trans
      fid_right_projection
  have hg : read gid.bicomplexHom = 0 :=
    (congrArg (fun f : X ⟶ X => rightLift 0 ≫ f ≫ p)
      (CartanEilenbergResolution.Hom.bicomplexHom_f_f P P (𝟙 base) gid 0 0)).trans
      gid_right_projection
  exact intIdentity_ne_zero (hf.symm.trans ((congrArg read h).trans hg))

-- These coordinates detect the compatible homotopy produced by the new comparison theorem.
example : intReadout ((theta.boundaryHomotopy 0).hom 0 1) 1 = 1 :=
  (congrArg (fun f : I ⟶ I => intReadout f 1) boundary_homotopy_zero_one).trans (intReadout_id 1)

example : intReadout ((theta.boundaryHomotopy 0).hom 0 1) 1 ≠ 0 := by
  have h :
      intReadout ((theta.boundaryHomotopy 0).hom 0 1) 1 =
        intReadout (𝟙 I) 1 :=
    congrArg (fun f : I ⟶ I => intReadout f 1) boundary_homotopy_zero_one
  exact fun hz => one_ne_zero ((intReadout_id 1).symm.trans (h.symm.trans hz))

example :
    intReadout (rightLift 0 ≫ (theta.termHomotopy 0).hom 0 1 ≫
      (P.termHorseshoe 0).p.f 1) 1 = 1 :=
  (congrArg (fun f : I ⟶ I => intReadout f 1) term_homotopy_right_projection).trans
    (intReadout_id 1)

example :
    intReadout (rightLift 0 ≫ (theta.termHomotopy 0).hom 0 1 ≫
      (P.termHorseshoe 0).p.f 1) (-1) = -1 :=
  (congrArg (fun f : I ⟶ I => intReadout f (-1)) term_homotopy_right_projection).trans
    (intReadout_id (-1))

example : (theta.termHomotopy 0).hom 0 1 ≠ 0 := by
  intro h
  let X₀ : C := (P.termResolution 0).complex.X 0
  let X₁ : C := (P.termResolution 0).complex.X 1
  let p : X₁ ⟶ I := (P.termHorseshoe 0).p.f 1
  have hp : (0 : X₀ ⟶ X₁) ≫ p = 0 := zero_comp
  have hz : rightLift 0 ≫ (theta.termHomotopy 0).hom 0 1 ≫ p = 0 :=
    (congrArg (fun k : X₀ ⟶ X₁ => rightLift 0 ≫ k ≫ p) h).trans
      ((congrArg (fun f : X₀ ⟶ I => rightLift 0 ≫ f) hp).trans (comp_zero (Z := I)))
  exact intIdentity_ne_zero (term_homotopy_right_projection.symm.trans hz)

example :
    intReadout (rightLift 0 ≫ (bicomplexHomotopy.hom 0 1).f 0 ≫
      (P.termHorseshoe 0).p.f 1) 1 = 1 :=
  (congrArg (fun f : I ⟶ I => intReadout f 1) bicomplex_right_projection).trans (intReadout_id 1)

-- Equality after quotienting is nonreflexive: the underlying bicomplex maps above are distinct.
example : fid.homotopyClass = gid.homotopyClass :=
  CartanEilenbergResolution.Hom.homotopyClass_eq P P (𝟙 base) fid gid

example : CartanEilenbergResolution.homotopyClassMap P P (𝟙 base) = gid.homotopyClass :=
  CartanEilenbergResolution.homotopyClassMap_eq P P (𝟙 base) gid

-- Independent augmentation lifts detect nonzero scalar comparisons and a genuine composition.
example : augmentation (((liftComparison 2).termHom 0).hom.f 0 augmentationPoint) = 2 := by
  rw [lift_augmentation, augmentationPoint_image, mul_one]

example : augmentation (((liftComparison 3).termHom 0).hom.f 0 augmentationPoint) = 3 := by
  rw [lift_augmentation, augmentationPoint_image, mul_one]

example :
    augmentation (((liftComparison 3).termHom 0).hom.f 0
      (((liftComparison 2).termHom 0).hom.f 0 augmentationPoint)) = 6 := by
  rw [lift_augmentation, lift_augmentation, augmentationPoint_image]
  norm_num

example : augmentation (((liftComparison 2).termHom 0).hom.f 0 augmentationPoint) ≠ 0 := by
  rw [lift_augmentation, augmentationPoint_image]
  norm_num

example :
    CartanEilenbergResolution.homotopyClassMap P P (scaleBase 2) =
      (liftComparison 2).homotopyClass :=
  CartanEilenbergResolution.homotopyClassMap_eq P P (scaleBase 2) (liftComparison 2)

example :
    CartanEilenbergResolution.homotopyClassMap P P (scaleBase 2 ≫ scaleBase 3) =
      CartanEilenbergResolution.homotopyClassMap P P (scaleBase 2) ≫
        CartanEilenbergResolution.homotopyClassMap P P (scaleBase 3) :=
  CartanEilenbergResolution.homotopyClassMap_comp P P (scaleBase 2)
    (R := P) (h := scaleBase 3)

example : (liftComparison 2).homotopyClass ≠ 0 :=
  scalar_class_nonzero P 2 (by norm_num) (liftComparison 2)

-- The actual chosen resolution functor uses the same nonzero comparison class.
example :
    (cartanEilenbergResolutions C).map (scaleBase 2) =
      (selectedComparison 2).homotopyClass :=
  cartanEilenbergResolutions_map (scaleBase 2) (selectedComparison 2)

example : (cartanEilenbergResolutions C).map (scaleBase 2) ≠ 0 := by
  rw [cartanEilenbergResolutions_map (scaleBase 2) (selectedComparison 2)]
  exact scalar_class_nonzero (CartanEilenbergResolution.of base) 2
    (by norm_num) (selectedComparison 2)

example :
    (cartanEilenbergResolutions C).map (scaleBase 2) ≫
      (cartanEilenbergResolutions C).map (scaleBase 3) ≠ 0 := by
  rw [← Functor.map_comp, scaleBase_comp]
  rw [cartanEilenbergResolutions_map (scaleBase 6) (selectedComparison 6)]
  exact scalar_class_nonzero (CartanEilenbergResolution.of base) 6
    (by norm_num) (selectedComparison 6)

example :
    (cartanEilenbergResolutions C).obj base ≅
      (HomotopyCategory.quotient (ChainComplex C ℕ) (ComplexShape.down ℕ)).obj P.bicomplex :=
  cartanEilenbergResolutions_obj_iso base P

private abbrev canonicalResolution := CartanEilenbergResolution.of base

private abbrev choiceComparison := cartanEilenbergResolutions_obj_iso base P

private theorem chosen_transport_nonzero :
    (cartanEilenbergResolutions C).map (scaleBase 2) ≫ choiceComparison.hom ≠ 0 := by
  intro h
  have hz : (cartanEilenbergResolutions C).map (scaleBase 2) = 0 :=
    (cancel_mono choiceComparison.hom).1 (by simpa only [zero_comp] using h)
  rw [cartanEilenbergResolutions_map (scaleBase 2) (selectedComparison 2)] at hz
  exact scalar_class_nonzero canonicalResolution 2 (by norm_num) (selectedComparison 2) hz

private theorem comparison_round_trip :
    (CartanEilenbergResolution.homotopyCategoryIso P canonicalResolution).hom ≫
      (CartanEilenbergResolution.homotopyCategoryIso canonicalResolution P).hom =
        𝟙 ((HomotopyCategory.quotient (ChainComplex C ℕ)
          (ComplexShape.down ℕ)).obj P.bicomplex) := by
  have h := (CartanEilenbergResolution.homotopyCategoryIso_trans P canonicalResolution P).trans
    (CartanEilenbergResolution.homotopyCategoryIso_refl P)
  simpa only [Iso.trans_hom, Iso.refl_hom] using congrArg Iso.hom h

-- Different resolution choices retain the same nonzero scalar class and its composition.
example : CartanEilenbergResolution.homotopyCategoryIso P P = Iso.refl
    ((HomotopyCategory.quotient (ChainComplex C ℕ)
      (ComplexShape.down ℕ)).obj P.bicomplex) :=
  CartanEilenbergResolution.homotopyCategoryIso_refl P

example :
    (CartanEilenbergResolution.homotopyCategoryIso canonicalResolution P).symm =
      CartanEilenbergResolution.homotopyCategoryIso P canonicalResolution :=
  CartanEilenbergResolution.homotopyCategoryIso_symm canonicalResolution P

example :
    CartanEilenbergResolution.homotopyCategoryIso P canonicalResolution ≪≫
        CartanEilenbergResolution.homotopyCategoryIso canonicalResolution P =
      CartanEilenbergResolution.homotopyCategoryIso P P :=
  CartanEilenbergResolution.homotopyCategoryIso_trans P canonicalResolution P

example :
    (CartanEilenbergResolution.homotopyCategoryIso canonicalResolution P).hom ≫
        CartanEilenbergResolution.homotopyClassMap P P (scaleBase 2) =
      CartanEilenbergResolution.homotopyClassMap canonicalResolution canonicalResolution
          (scaleBase 2) ≫
        (CartanEilenbergResolution.homotopyCategoryIso canonicalResolution P).hom :=
  CartanEilenbergResolution.homotopyCategoryIso_naturality
    canonicalResolution P canonicalResolution P (scaleBase 2)

example :
    (cartanEilenbergResolutions C).map (scaleBase 2) ≫ choiceComparison.hom =
      choiceComparison.hom ≫ CartanEilenbergResolution.homotopyClassMap P P (scaleBase 2) :=
  cartanEilenbergResolutions_obj_iso_naturality (scaleBase 2) P P

example : (cartanEilenbergResolutions C).map (scaleBase 2) ≫ choiceComparison.hom ≠ 0 :=
  chosen_transport_nonzero

example :
    choiceComparison.hom ≫ CartanEilenbergResolution.homotopyClassMap P P (scaleBase 2) ≠ 0 := by
  intro h
  have he := cartanEilenbergResolutions_obj_iso_naturality (scaleBase 2) P P
  exact chosen_transport_nonzero (he.trans h)

example :
    (CartanEilenbergResolution.homotopyCategoryIso P canonicalResolution).hom ≫
        (CartanEilenbergResolution.homotopyCategoryIso canonicalResolution P).hom ≫
        CartanEilenbergResolution.homotopyClassMap P P (scaleBase 3) =
      CartanEilenbergResolution.homotopyClassMap P P (scaleBase 3) := by
  rw [← Category.assoc, comparison_round_trip, Category.id_comp]

example :
    (CartanEilenbergResolution.homotopyCategoryIso P canonicalResolution).hom ≫
        (CartanEilenbergResolution.homotopyCategoryIso canonicalResolution P).hom ≫
        CartanEilenbergResolution.homotopyClassMap P P (scaleBase 3) ≠ 0 := by
  rw [← Category.assoc, comparison_round_trip, Category.id_comp,
    CartanEilenbergResolution.homotopyClassMap_eq P P (scaleBase 3) (liftComparison 3)]
  exact scalar_class_nonzero P 3 (by norm_num) (liftComparison 3)

end ComparisonHomotopyValueTests
