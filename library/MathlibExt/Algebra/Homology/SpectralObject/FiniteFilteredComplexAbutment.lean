/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplex
public import MathlibExt.Algebra.Homology.SpectralObject.FiniteStablePageAbutment

/-!
# Ordinary total homology of finite filtered complex diagrams

For a monomorphic diagram of cochain complexes whose bottom complex is zero,
the full quotient interval is canonically the top complex. Transporting the
spectral image filtration through this comparison gives a filtration on the
ordinary homology of that actual top complex. Its stable finite page terms
are the graded pieces, with the original quotient and boundary maps.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe u v w

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type w} [Preorder I] [OrderBot I] [OrderTop I]
  (F : I ⥤ CochainComplex C ℤ)
  (hMono : ∀ {i j : I} (f : i ⟶ j), Mono (F.map f))
  (hBottom : IsZero (F.obj (⊥ : I)))

/-- **Full interval quotient.** For a monomorphic diagram with zero bottom complex,
the cokernel of its bottom-to-top map is canonically the actual top complex.

Source: derived here. -/
def filteredComplexFullIntervalIso :
    cokernel (F.map (stableIntervalFull : (⊥ : I) ⟶ (⊤ : I))) ≅ F.obj (⊤ : I) :=
  cokernelIsoOfEq (hBottom.eq_zero_of_src _) ≪≫ cokernelZeroIsoTarget

/-- **Ordinary full-interval homology.** The spectral object's abutment is the ordinary
homology $H^n(F_{\top})$ of the actual top complex, through the full quotient comparison.

Source: derived here. -/
def filteredComplexAbutmentIso (n : ℤ) :
    (ofMonicComplexDiagram F hMono).stableIntervalAbutment n ≅
      (F.obj (⊤ : I)).homology n :=
  (HomologicalComplex.homologyFunctor C (.up ℤ) n).mapIso
    (filteredComplexFullIntervalIso F hBottom)

include hBottom in
/-- **Finite filtration on ordinary total homology.** Filter $H^n(F_{\top})$ by the
spectral bottom-to-cut images transported through the canonical full-interval comparison.
Only the actual diagram and its zero bottom are supplied.

Source: derived here. -/
def filteredComplexOrdinaryHomology (n : ℤ) : FilteredObject C I where
  X := (F.obj (⊤ : I)).homology n
  filtration.toMonoOver := by
    let Y : SpectralObject C I := ofMonicComplexDiagram F hMono
    let e : Y.stableIntervalAbutment n ≅ (F.obj (⊤ : I)).homology n :=
      filteredComplexAbutmentIso F hMono hBottom n
    exact (Y.abutmentImageFilteredObject n).filtration.toMonoOver ⋙ (MonoOver.mapIso e).functor

/-- **Ordinary homology filtration term.** The filtration uses the same spectral image
object at each cut; only its embedding into the ordinary total homology is transported.

Source: derived here. -/
@[simp]
theorem filteredComplexOrdinaryHomology_obj (n : ℤ) (i : I) :
    (filteredComplexOrdinaryHomology F hMono hBottom n).filtration.obj i =
      ((ofMonicComplexDiagram F hMono).abutmentImageFilteredObject n).filtration.obj i := rfl

/-- **Ordinary homology inclusion.** The inclusion at $i$ is the spectral image inclusion
followed by the full-interval homology comparison.

Source: derived here. -/
@[simp]
theorem filteredComplexOrdinaryHomology_ι (n : ℤ) (i : I) :
    (filteredComplexOrdinaryHomology F hMono hBottom n).filtration.ι.app i =
      ((ofMonicComplexDiagram F hMono).abutmentImageFilteredObject n).filtration.ι.app i ≫
        (filteredComplexAbutmentIso F hMono hBottom n).hom := rfl

/-- **Stable grade of ordinary total homology.** For $i\le j$, the stable spectral interval
is the cokernel of the adjacent transition in the ordinary total-homology filtration.

Source: derived here. -/
def filteredComplexStableGradeIso (n : ℤ) {i j : I} (h : i ≤ j) :
    (ofMonicComplexDiagram F hMono).stableIntervalObj n h ≅
      FilteredObject.gradedPiece (homOfLE h)
        (filteredComplexOrdinaryHomology F hMono hBottom n) :=
  (ofMonicComplexDiagram F hMono).stableIntervalFiltrationGradeIso n h

/-- **Zero bottom of the ordinary filtration.** The bottom filtration term on
$H^n(F_{\top})$ is zero.

Source: derived here. -/
theorem filteredComplexOrdinaryHomology_bottom_isZero (n : ℤ) :
    IsZero ((filteredComplexOrdinaryHomology F hMono hBottom n).filtration.obj (⊥ : I)) :=
  (ofMonicComplexDiagram F hMono).abutmentImageFilteredObject_bottom_isZero n

/-- **Full top of the ordinary filtration.** The top inclusion is an isomorphism onto
the actual ordinary homology $H^n(F_{\top})$.

Source: derived here. -/
instance filteredComplexOrdinaryHomology_top_isIso (n : ℤ) :
    IsIso ((filteredComplexOrdinaryHomology F hMono hBottom n).filtration.ι.app (⊤ : I)) := by
  let Y : SpectralObject C I := ofMonicComplexDiagram F hMono
  let e : Y.stableIntervalAbutment n ≅ (F.obj (⊤ : I)).homology n :=
    filteredComplexAbutmentIso F hMono hBottom n
  let f : (Y.abutmentImageFilteredObject n).filtration.obj (⊤ : I) ⟶
      Y.stableIntervalAbutment n :=
    (Y.abutmentImageFilteredObject n).filtration.ι.app (⊤ : I)
  have : IsIso f := Y.abutmentImageFilteredObject_top_isIso n
  rw [filteredComplexOrdinaryHomology_ι F hMono hBottom n (⊤ : I)]
  change IsIso (f ≫ e.hom)
  exact (asIso f ≪≫ e).isIso_hom

section FinitePages

variable {l : ℕ} (G : Fin (l + 1) ⥤ CochainComplex C ℤ)
  (hG : ∀ {i j : Fin (l + 1)} (f : i ⟶ j), Mono (G.map f))
  (hG0 : IsZero (G.obj (⊥ : Fin (l + 1))))

/-- **Finite stable page on the actual total homology.** For $r\ge l+2$ and $p+q=n$,
the page term of the finite spectral recipe is a grade of the filtration on $H^n(G_{\top})$.

Source: derived here. -/
def finiteFilteredComplexTotalGradeIso (n r : ℤ) (hr : (l : ℤ) + 2 ≤ r) (q : Fin l) :
    (((ofMonicComplexDiagram G hG).spectralSequence
        (SpectralObject.coreE₂CohomologicalFin l)).page r).X (n - q.val, q) ≅
      FilteredObject.gradedPiece (homOfLE (finitePage_adjacentCut q))
        (filteredComplexOrdinaryHomology G hG hG0 n) := by
  let Y : SpectralObject C (Fin (l + 1)) := ofMonicComplexDiagram G hG
  let S := Y.abutmentImageFilteredObject n
  let T := filteredComplexOrdinaryHomology G hG hG0 n
  let u : q.castSucc ⟶ q.succ := homOfLE (finitePage_adjacentCut q)
  let e := filteredComplexAbutmentIso G hG hG0 n
  let k := S.filtration.toMonoOver.map u
  let A := S.filtration.obj q.castSucc
  let B := S.filtration.obj q.succ
  let f : A ⟶ B := S.filtration.diagram.map u
  let g : A ⟶ B := by
    exact T.filtration.diagram.map u
  have hMap : g = f := by
    change ((Over.map e.hom).map k.hom).left = k.hom.left
    exact Over.map_map_left
  have hGrade : FilteredObject.gradedPiece u S = FilteredObject.gradedPiece u T := by
    change Limits.cokernel f = Limits.cokernel g
    exact congrArg (fun m : A ⟶ B => Limits.cokernel m) hMap.symm
  exact Y.finiteStableTotalDegreeGradeIso n r hr q ≪≫ eqToIso hGrade

/-- **Exact-couple boundary of the quotient model.** The connecting map in the same
spectral object is exactly the homology boundary of its native short exact interval sequence.

Source: derived here. -/
theorem finiteFilteredComplex_boundary
    {i j k : Fin (l + 1)} (f : i ⟶ j) (g : j ⟶ k) (n n' : ℤ) (h : n + 1 = n') :
    (ofMonicComplexDiagram G hG).δ f g n n' h =
      (intervalQuotientSequence_shortExact G hG (mk₂ f g)).δ n n' h :=
  ofMonicComplexDiagram_δ G hG f g n n' h

end FinitePages

end CategoryTheory.Abelian.SpectralObject
