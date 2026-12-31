/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import MathlibExt.Geometry.Manifold.Sard
import MathlibExt.MeasureTheory.Measure.ImageNull
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.ContinuousOn

@[expose] public section

open MeasureTheory

namespace MathlibExt.Geometry.Manifold.ParametricSardWanted

/-- **Bad parameter set.** Let $F \colon \mathbb{R}^p \times \mathbb{R}^m \to \mathbb{R}^n$ be a map
and $y \in \mathbb{R}^n$. For $a \in \mathbb{R}^p$ write $F_a = F(a, \cdot)$ for the slice
$\mathbb{R}^m \to \mathbb{R}^n$. The bad parameter set of $F$ at $y$ is the set of
$a \in \mathbb{R}^p$ for which there is $x \in \mathbb{R}^m$ with $F(a, x) = y$ and the derivative
of $F_a$ at $x$ not surjective, that is, the set of $a$ for which $y$ is not a regular value of
$F_a$.

The derivative of a map at a point where it is not differentiable is taken to be zero. -/
def badParameterSet {p m n : ℕ}
    (F : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin p)) :=
  { a | ∃ x : EuclideanSpace ℝ (Fin m), F (a, x) = y ∧
      ¬ Function.Surjective (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin m) => F (a, x)) x) }

/-- Points of the fibre of `F` over `y` where the slice derivative is not surjective. -/
private def fibSing {p m n : ℕ}
    (F : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) :=
  { z | F z = y ∧
      ¬ Function.Surjective (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin m) => F (z.1, x)) z.2) }

/-- The derivative of a slice `x ↦ F (a, x)` is the full derivative composed with the right
inclusion. -/
private theorem slice_fderiv_eq {p m n : ℕ}
    (F : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (a : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin m) => F (a, x)) x =
      (fderiv ℝ F (a, x)).comp (ContinuousLinearMap.inr ℝ _ _) := by
  exact ((hF.differentiable (by simp) (a, x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right a x)).fderiv

/-- The bad parameter set is the projection of the singular fibre set. -/
private theorem badParameterSet_eq_image {p m n : ℕ}
    (F : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    badParameterSet (F := F) (y := y) = Prod.fst '' fibSing F y := by
  ext a
  simp only [badParameterSet, fibSing, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨x, hFx, hnsurj⟩
    exact ⟨(a, x), ⟨hFx, hnsurj⟩, rfl⟩
  · rintro ⟨⟨a', x⟩, ⟨hFx, hnsurj⟩, hfst⟩
    have hfst' : a' = a := hfst
    subst hfst'
    refine ⟨x, hFx, ?_⟩
    simpa using hnsurj

/-- Let `e` be a continuous linear equivalence between products of real normed spaces
whose first component is the continuous linear map `D`. If the first components of
`e.symm (0, w)` cover the first source factor as `w` varies, then `x ↦ D (0, x)` is
surjective. -/
private theorem slice_surj_of_chart_surj {E₁ E₂ F₁ K : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup K] [NormedSpace ℝ K]
    (D : E₁ × E₂ →L[ℝ] F₁) (e : (E₁ × E₂) ≃L[ℝ] (F₁ × K))
    (he : ∀ z, (e z).1 = D z) (hsurj : Function.Surjective fun w : K => (e.symm (0, w)).1) :
    Function.Surjective (D.comp (ContinuousLinearMap.inr ℝ E₁ E₂)) := by
  intro u
  obtain ⟨w, hw⟩ := hsurj (e.symm (u, 0)).1
  let z := e.symm (u, 0) - e.symm (0, w)
  have hz : z.1 = 0 := sub_eq_zero.mpr hw.symm
  refine ⟨z.2, ?_⟩
  change D (0, z.2) = u
  rw [← hz, Prod.mk.eta, ← he]
  simp [z]

/-- Around a point of the fibre, the parameter projection of the singular set is null. -/
private theorem local_null_at {p m n : ℕ}
    (F : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hreg : ∀ a x, F (a, x) = y → Function.Surjective (fderiv ℝ F (a, x)))
    (z0 : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) (hz0 : F z0 = y) :
    ∃ V ∈ nhds z0, volume (Prod.fst '' (V ∩ fibSing F y)) = 0 := by
  have hL0 : Function.Surjective (fderiv ℝ F z0) := hreg z0.1 z0.2 hz0
  let K := (fderiv ℝ F z0).ker
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional K
  let e := (fderiv ℝ F z0).equivProdOfSurjectiveOfIsCompl P (LinearMap.range_eq_top.mpr hL0)
    (LinearMap.range_eq_of_proj hP) (LinearMap.isCompl_of_proj hP)
  have hΦsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun z : EuclideanSpace ℝ (Fin p) ×
      EuclideanSpace ℝ (Fin m) => (F z, P z)) :=
    hF.prodMk P.contDiff
  have hΦ'd : ∀ z, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin p) ×
      EuclideanSpace ℝ (Fin m) => (F z, P z)) ((fderiv ℝ F z).prod P) z := fun z =>
    ((hF.differentiable (by simp) z).hasFDerivAt.prodMk P.hasFDerivAt)
  have hstrict : HasStrictFDerivAt (fun z : EuclideanSpace ℝ (Fin p) ×
      EuclideanSpace ℝ (Fin m) => (F z, P z))
      (e : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m) →L[ℝ]
        EuclideanSpace ℝ (Fin n) × ↥K) z0 :=
    hΦsmooth.contDiffAt.hasStrictFDerivAt (hΦ'd z0) (by simp)
  set Φh : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin n) × ↥K) := hstrict.toOpenPartialHomeomorph _ with hΦhdef
  have hΦh_coe : (Φh : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n) × ↥K) = (fun z => (F z, P z)) :=
    hstrict.toOpenPartialHomeomorph_coe
  have hz0src : z0 ∈ Φh.source := hstrict.mem_toOpenPartialHomeomorph_source
  set O : Set (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) :=
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m) => (F z, P z)) ⁻¹'
      Set.range ((↑) : ((EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ]
        (EuclideanSpace ℝ (Fin n) × ↥K)) → _ →L[ℝ] _) with hOdef
  have hO : IsOpen O :=
    ContinuousLinearEquiv.isOpen.preimage (hΦsmooth.continuous_fderiv (by simp))
  have hz0O : z0 ∈ O := ⟨e, (hΦ'd z0).fderiv.symm⟩
  have hchart (z) (hz : z ∈ O) : ∃ e' : (EuclideanSpace ℝ (Fin p) ×
      EuclideanSpace ℝ (Fin m)) ≃L[ℝ] (EuclideanSpace ℝ (Fin n) × ↥K),
      HasFDerivAt Φh (e' : _ →L[ℝ] _) z := by
    obtain ⟨e', he'⟩ := hz
    refine ⟨e', ?_⟩
    rw [he', (hΦ'd z).fderiv, hΦh_coe]
    exact hΦ'd z
  set V : Set (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) :=
    Φh.source ∩ O with hVdef
  have hV : IsOpen V := Φh.open_source.inter hO
  have hz0V : z0 ∈ V := ⟨hz0src, hz0O⟩
  set c : ↥K → EuclideanSpace ℝ (Fin n) × ↥K := fun k => (y, k) with hcdef
  have hc_cont : Continuous c := continuous_const.prodMk continuous_id
  set Tgt : Set (EuclideanSpace ℝ (Fin n) × ↥K) := Φh.target ∩ Φh.symm ⁻¹' O with hTgtdef
  have hTgt : IsOpen Tgt :=
    Φh.continuousOn_symm.isOpen_inter_preimage Φh.open_target hO
  set U : Set ↥K := c ⁻¹' Tgt with hUdef
  have hU : IsOpen U := hTgt.preimage hc_cont
  set g : ↥K → EuclideanSpace ℝ (Fin p) := Prod.fst ∘ Φh.symm ∘ c with hgdef
  have hg_smooth : ContDiffOn ℝ (⊤ : ℕ∞) g U := by
    intro k hk
    obtain ⟨e', hderiv⟩ := hchart (Φh.symm (y, k)) hk.2
    have hsymm := Φh.contDiffAt_symm (a := (y, k)) hk.1 hderiv hΦsmooth.contDiffAt
    have hc_at : ContDiffAt ℝ (⊤ : ℕ∞) c k := contDiffAt_const.prodMk contDiffAt_id
    exact (hsymm.comp k hc_at).fst.contDiffWithinAt
  have hsub : Prod.fst '' (V ∩ fibSing F y) ⊆
      g '' { k : ↥K | k ∈ U ∧ ¬ Function.Surjective (fderiv ℝ g k) } := by
    rintro _ ⟨z, ⟨⟨hzsrc, hzO⟩, hFz, hslice⟩, rfl⟩
    let k := P z
    have hΦz : Φh z = (y, k) := by
      rw [hΦh_coe]
      exact Prod.ext hFz rfl
    have htgt : (y, k) ∈ Φh.target := hΦz ▸ Φh.map_source hzsrc
    have hψ : Φh.symm (y, k) = z := by rw [← hΦz, Φh.left_inv hzsrc]
    have hkU : k ∈ U := ⟨htgt, show Φh.symm (y, k) ∈ O by rwa [hψ]⟩
    refine ⟨k, ⟨hkU, ?_⟩, congrArg Prod.fst hψ⟩
    obtain ⟨e', hderiv⟩ := hchart z hzO
    have hinv := Φh.hasFDerivAt_symm (f' := e') htgt (by rwa [hψ])
    have hg : HasFDerivAt g _ k := (hinv.comp k (hasFDerivAt_prodMk_right y k)).fst
    intro hsurj
    rw [hg.fderiv] at hsurj
    apply hslice
    rw [slice_fderiv_eq F hF z.1 z.2]
    refine slice_surj_of_chart_surj (fderiv ℝ F z) e' ?_ hsurj
    intro u
    exact congrArg (fun L : _ →L[ℝ] _ => (L u).1) (hderiv.unique (hΦ'd z))
  have hcrit_null : volume
      (g '' { k : ↥K | k ∈ U ∧ ¬ Function.Surjective (fderiv ℝ g k) }) = 0 :=
    MathlibExt.Geometry.Manifold.SardWanted.sard_euclidean_open ↥K
      (EuclideanSpace ℝ (Fin p)) volume U hU g hg_smooth
  have hVnull : volume (Prod.fst '' (V ∩ fibSing F y)) = 0 :=
    measure_mono_null hsub hcrit_null
  exact ⟨V, hV.mem_nhds hz0V, hVnull⟩

/--
**Parametric Sard theorem for smooth families.** Let $p, m, n$ be natural numbers, let
$F \colon \mathbb{R}^p \times \mathbb{R}^m \to \mathbb{R}^n$ be a smooth ($C^\infty$) map
and let $y \in \mathbb{R}^n$. Suppose that the derivative of $F$ is surjective at every point
$(a, x)$ with $F(a, x) = y$. Then the bad parameter set of $F$ at $y$, the set of
$a \in \mathbb{R}^p$ for which some $x \in \mathbb{R}^m$ has $F(a, x) = y$ and the derivative of
the slice $F(a, \cdot) \colon \mathbb{R}^m \to \mathbb{R}^n$ at $x$ is not surjective, has
Lebesgue measure zero.

Proves `Wanted` entry `parametricSard`.

Source: R. Abraham, Bull. Amer. Math. Soc. 69 (1963), 470–475, DOI
10.1090/S0002-9904-1963-10969-6 parametric transversality; V. Guillemin and A. Pollack,
Differential Topology; J. Lee, Intro to Smooth Manifolds, 2nd ed.; Lean states Euclidean
finite-dimensional measure-zero form with `fderiv ℝ F` surjective hypothesis.
-/
theorem parametricSard
    {p m n : ℕ}
    (F : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n))
    (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hreg : ∀ a x, F (a, x) = y → Function.Surjective (fderiv ℝ F (a, x))) :
    volume (badParameterSet (F := F) (y := y)) = 0 := by
  rw [badParameterSet_eq_image]
  exact MathlibExt.MeasureTheory.measure_image_null_of_locally_null
    (fun z0 hz0 => local_null_at F y hF hreg z0 hz0.1)

end MathlibExt.Geometry.Manifold.ParametricSardWanted
