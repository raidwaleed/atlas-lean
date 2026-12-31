/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Modules.KaehlerDifferential
import MathlibExt.AlgebraicGeometry.MoriCone.CurveDegrees
import MathlibExt.AlgebraicGeometry.MoriCone.Equations.NormalData
import MathlibExt.AlgebraicGeometry.MoriCone.ProjectiveCharts
import MathlibExt.AlgebraicGeometry.MoriCone.Splitting
public import MathlibExt.AlgebraicGeometry.NumericalCurveCones
public import MathlibExt.AlgebraicGeometry.ProjectiveSpace

/-!
# Rational curves of large degree split

Let `X` be a smooth projective variety of dimension `n` over an algebraically closed field of any
characteristic. The theorem `exists_curveClass_eq_sum_of_genus_eq_zero` says that a curve `C` of
genus zero on `X` with `-Ωⁿ·C > n + 1` has the class of a sum of at least two curves of genus zero,
each of positive degree for a given ample line bundle `H`. A curve on `X` is here an integral proper
curve with a morphism to `X`, and its class is its degree on every line bundle.

The theorem and its proof are a part of the proof of the cone theorem that stands by itself. The
chapters have their numbers from the whole proof; its map belongs to the cone theorem, in
`MoriCone/ConeTheorem.lean`.

## How the proof goes

* *Coordinates.* A curve of genus zero is a tuple of polynomials in one variable without common
  zero, and the largest degree of the polynomials is the degree on the curve of the line bundle
  whose sections are the coordinates (`rational_coordinates`, chapter 3). Conversely, every tuple of
  this kind that solves the equations of `X` gives a curve of genus zero on `X` of this degree
  (`realize_degree`, chapter 9).
* *Equations.* `X` is given by homogeneous equations whose normal vectors at every closed point form
  a space of the right dimension, and the determinants made from them are the coordinates of a line
  bundle whose degree on every curve is bounded below in terms of the degrees of `Ωⁿ` and of the
  coordinates (`normal_presentations_omega`, chapter 8).
* *The count.* This bounds the number of conditions that the equations impose on the coefficients of
  the polynomials. When `-Ωⁿ·C > n + 1`, there are more free coefficients than conditions, even if
  the coefficients in degree zero and in the largest degree stay fixed. So the tuple of `C` moves in
  an infinite family; such a family degenerates, and the degree of `C` turns out to be a sum of two
  positive numbers, each of them a sum of degrees of curves of genus zero
  (`NormalData.localEstimate` and `split_family`, chapter 5).
* *From one degree to the class.* So far this concerns the degree for one line bundle. Curves of
  genus zero and bounded degree for `H` have only finitely many classes (`finite_curveDegrees_le`,
  chapter 4), and so the line bundle can be chosen for `C` such that the degree alone tells the
  class of `C` from the other sums of classes of such curves that come into question
  (`NormalPresentations.splits`, chapter 5).

The chapters are told in `RationalCoordinates.lean` (3), `BoundedDegree.lean` (4), `Splitting.lean`
(5), `Equations/NormalData.lean` (8) and `PolynomialMaps/RationalCurves.lean` (9). Besides them the
proof needs what all chapters share, whose main files are `LineBundleSections.lean` (A),
`ProjectiveCoordinates.lean` (B), `PolynomialTuples.lean` (C) and `RationalForms.lean` (D), and from
chapter 2, `LengthBound.lean`, only the notion `Splits`. The rest of the proof of the cone theorem,
chapters 1, 6, 7, 10 and 11, starts from the results of chapters 3, 4, 5 and 8 named here, from
those of chapter 2 and from what all chapters share.
-/

universe u

namespace MathlibExt.AlgebraicGeometry.NumericalCurveCones

open _root_.CategoryTheory _root_.AlgebraicGeometry CoherentCurveLinearSeries CurvePositivity
open ProjectiveLineSystems MoriCone.Internal.Equations MoriCone.Internal.ProjectiveCharts

/-- **Rational curves of large degree split.** Let `X` be a Noetherian integral projective scheme,
smooth of relative dimension `n` over an algebraically closed field of any characteristic, let `ω`
be a line bundle isomorphic to the sheaf `Ωⁿ` of top differential forms, and let `H` be an ample
line bundle. Then the class of every curve `C` of genus zero on `X` with `-ω·C > n + 1` is a sum of
the classes of at least two curves of genus zero, each of positive degree for `H`. -/
public theorem exists_curveClass_eq_sum_of_genus_eq_zero {k : Type u} [Field k] [IsAlgClosed k]
    {X : Over (Spec (.of k))} [IsIntegral X.left] [IsNoetherian X.left] (n : ℕ)
    [SmoothOfRelativeDimension n X.hom] (projective : ProjectiveSpace.IsProjective X)
    (ω H : LineBundle X.left) (e : ω.val ≅ Scheme.Hom.topDifferentials X.hom n)
    (hH : IsAmpleLine H) (C : Curve X) (hC : genus C.source.hom = 0)
    (h : n + 1 < -curveDegrees C ω) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ E : Fin m → Curve X,
      (∀ j, genus (E j).source.hom = 0 ∧ 0 < curveDegrees (E j) H) ∧
      curveClass C = ∑ j, curveClass (E j) := by
  have := projective.isProper
  have h0 : 0 < curveDegrees C H := by
    obtain ⟨N, hN, hb⟩ := (exists_abs_curveDegrees_le H hH).2 ω
    refine ((exists_abs_curveDegrees_le H hH).1 C).lt_of_ne' fun hz ↦ ?_
    have h1 := (abs_le.mp ((hb C).trans_eq (by rw [hz, mul_zero]))).1
    have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  obtain ⟨m, hm, E, hE, hsum⟩ :=
    (normal_presentations_omega n projective ω e).splits hH (projective_charts projective)
      C hC h0 h
  exact ⟨m, hm, E, hE, Subtype.ext (funext fun L ↦ by simp [curveClass, hsum L])⟩

end MathlibExt.AlgebraicGeometry.NumericalCurveCones
