/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AffineUntiltingGeometry
import MathlibExt.AlgebraicGeometry.PerfectoidUntiltPointLift

/-!
# Simultaneous lifting of an overlap in the tilted site

Use one frame on the common target of the two arrows. Its image in a test pair gives
the same distinguished Witt relation for both legs, even if only one source is equipped
with a map to the ground field.
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidRelativeLift

open CategoryTheory WittVector
open MathlibExt.RingTheory.CompleteHuberPairModels
open MathlibExt.RingTheory.CompleteHuberPairModels.Internal
open PerfectoidUntiltModel.Internal PerfectoidUntiltingMaps.Internal
open PerfectoidIntegralTilt.Internal AffineUntiltingGeometry IntegralTiltModels

variable {p : ℕ} [hp : Fact p.Prime] {K P X Y : AffineUntilting p} {C : CharPPerfectoidPair p}

private theorem hom_ext (a b : X ⟶ P) (he : a.tilted = b.tilted) : a = b := by
  have hi : a.integral = b.integral := by
    ext c : 1
    apply integralMap_injective X.tilt
    rw [← (a.sharp c).1, ← (b.sharp c).1, he]
  apply Hom.ext _ _ _ he hi
  apply RingMap.ext
  apply HuberPair.ringHom_ext_of_powerbounded
  intro x hx
  obtain ⟨w, hw⟩ := surjective_fontaineTheta P.pair.frobenius_surjective ⟨x, hx⟩
  have h := (fontaineTheta_map_integral a w).symm
  rw [hi, fontaineTheta_map_integral, hw] at h
  exact congrArg Subtype.val h

private def onIntegral (g : C ⟶ X.tilt.pair) : IntegralRing p X.pair →+* C.powerbounded :=
  (g.hom.comp (TiltModel.integralMap p X.pair X.tilt)).codRestrict C.powerbounded
    fun a ↦ HuberPair.map_mem_powerbounded g (integralMap_mem_powerbounded X.tilt a)

private theorem onIntegral_comp (u : X ⟶ P) (g : C ⟶ X.tilt.pair) :
    (onIntegral (X := X) g).comp u.integral = onIntegral (X := P) (g ≫ u.tilted) := by
  ext a : 1
  exact Subtype.ext (congrArg g.hom (u.sharp a).1.symm)

private theorem common_model (F : Frame P) (f : C ⟶ P.tilt.pair) :
    ∃ B : Presentation C, IsCompatible B.model F (onIntegral (X := P) f) := by
  let g := onIntegral (X := P) f
  have hu : IsUnit ((g F.ϖ : C.powerbounded) : C.ring) :=
    (isUnit_integralMap P.tilt F.isUniformizer.isUnit).map f.hom
  have hn : IsTopologicallyNilpotent ((g F.ϖ : C.powerbounded) : C.ring) :=
    (isTopologicallyNilpotent_integralMap P.tilt F.isUniformizer.nilpotent).map f.continuous
  have hξ : WittVector.map g F.ξ = p + teichmuller p (g F.ϖ) ^ 2 * WittVector.map g F.z := by
    rw [F.ξ_eq, map_add, map_natCast, map_mul, map_pow, map_teichmuller]
  obtain ⟨B, ht, hw⟩ := Presentation.exists_presentation (C := C) _ hu hn _ _ hξ
  exact ⟨B, ht.symm, hw.symm⟩

private theorem compatible (F : Frame P) (f : C ⟶ P.tilt.pair) (B : Presentation C)
    (h : IsCompatible B.model F (onIntegral (X := P) f)) (u : X ⟶ P)
    (g : C ⟶ X.tilt.pair) (e : g ≫ u.tilted = f) :
    IsCompatible B.model (F.map u) (onIntegral (X := X) g) := by
  have eq := (onIntegral_comp u g).trans (congrArg (onIntegral (X := P)) e)
  constructor
  · exact (RingHom.congr_fun eq F.ϖ).trans h.map_ϖ
  · change WittVector.map (onIntegral (X := X) g) (WittVector.map u.integral F.ξ) = _
    rw [← RingHom.comp_apply, ← WittVector.map_comp, eq, h.map_ξ]

private theorem lift_ringMap (g : C ⟶ X.tilt.pair) {B : Presentation C} {F : Frame X}
    (h : IsCompatible B.model F (onIntegral (X := X) g)) :
    ∃ f : RingMap X.pair.toHuberPair B.model.untilt, ∀ a : IntegralRing p X.pair,
      f.hom (sharp p X.pair a) = B.model.sh (onIntegral (X := X) g a) := by
  refine ⟨h.ringMap ?_, h.hom_sharp⟩
  intro a ha
  exact (B.plus _).mpr (g.plus _ ((integralMap_mem_plus X.tilt).mpr ha))

private def liftObject (B : Presentation C)
    (h : (p : B.model.untilt.ring) = 0 ∨ IsUnit (p : B.model.untilt.ring)) : AffineUntilting p :=
  letI := B.model.input h
  { pair := B.model.perfectoid
    input := B.model.input h
    tilt := B.tilt (B.model.toTilt_parameter h)
    points := B.points (B.model.toTilt_parameter h) }

private def liftArrow (B : Presentation C)
    (h : (p : B.model.untilt.ring) = 0 ∨ IsUnit (p : B.model.untilt.ring))
    (g : C ⟶ X.tilt.pair) (f : RingMap X.pair.toHuberPair B.model.untilt)
    (hf : ∀ a : IntegralRing p X.pair, f.hom (sharp p X.pair a) =
      B.model.sh (onIntegral (X := X) g a)) : liftObject B h ⟶ X := by
  let := B.model.input h
  refine ⟨f, g, B.model.toTilt.comp (onIntegral (X := X) g), ?_, ?_⟩
  · ext a : 1
    exact (B.integralMap_toTilt (B.model.toTilt_parameter h) (onIntegral (X := X) g a)).symm
  · intro a
    exact (hf a).trans (B.model.sharp_toTilt (onIntegral (X := X) g a)).symm

/-- Let $u : X \to P$ and $v : Y \to P$ be arrows of affine untilts, and suppose there is
an arrow $X \to K$ to an affine untilt whose ring is a field. Write $T$ for tilting. Given
$g : C \to T(X)$ and $g' : C \to T(Y)$ with $T(u) \circ g = T(v) \circ g'$ in $T(P)$,
there exist an affine untilt $Z$ and arrows $a : Z \to X$, $b : Z \to Y$ and
$i : C \to T(Z)$ such that $u \circ a = v \circ b$, $T(a) \circ i = g$ and
$T(b) \circ i = g'$. -/
public theorem lift_overlap (hK : IsField K.pair.ring) (r : X ⟶ K) (u : X ⟶ P) (v : Y ⟶ P)
    (g : C ⟶ X.tilt.pair) (g' : C ⟶ Y.tilt.pair) (e : g ≫ u.tilted = g' ≫ v.tilted) :
    ∃ (Z : AffineUntilting p) (a : Z ⟶ X) (b : Z ⟶ Y) (i : C ⟶ Z.tilt.pair),
      a ≫ u = b ≫ v ∧ i ≫ a.tilted = g ∧ i ≫ b.tilted = g' := by
  obtain ⟨F⟩ := nonempty_frame P
  obtain ⟨B, hB⟩ := common_model F (g ≫ u.tilted)
  obtain ⟨f, hf⟩ := lift_ringMap g (compatible F _ B hB u g rfl)
  obtain ⟨f', hf'⟩ := lift_ringMap g' (compatible F _ B hB v g' e.symm)
  have h : (p : B.model.untilt.ring) = 0 ∨ IsUnit (p : B.model.untilt.ring) := by
    let k := f.hom.comp r.original.hom
    let _ := hK.toField
    rw [← map_natCast k]
    rcases eq_or_ne (p : K.pair.ring) 0 with hz | hz
    · exact Or.inl (by rw [hz, map_zero])
    · exact Or.inr ((isUnit_iff_ne_zero.mpr hz).map k)
  let a := liftArrow (X := X) B h g f hf
  let b := liftArrow (X := Y) B h g' f' hf'
  refine ⟨liftObject B h, a, b, 𝟙 C, hom_ext _ _ ?_, Category.id_comp g, Category.id_comp g'⟩
  exact e

end MathlibExt.AlgebraicGeometry.PerfectoidRelativeLift
