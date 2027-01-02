/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MoriCone.CurveDegrees
public import MathlibExt.AlgebraicGeometry.MoriCone.ProjectiveCoordinates

/-!
# Normal vectors

Homogeneous equations of a projective scheme with enough normal vectors, and the hypotheses on them
that chapters 5 and 7 of the proof of the cone theorem assume and chapter 8 proves. This file
belongs to part B of the proof, which is told in `MoriCone/ProjectiveCoordinates.lean`.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.ProjectiveLineSystems

universe u

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MoriCone.Internal.NormalVectors

open CurveDegrees ProjectiveCoordinates PolynomialTuples

section

/-! ### Equations, normal vectors and their determinants -/

section

open CurveVectorBundles NumericalCurveCones

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (.of k))} (A : LineBundle X.left)
variable {A} {m n d e : ℕ}

/- Equations for the projective coordinates in a system of `A`, solved by the coordinates of all
points of `X`, such that for every solution in polynomials of one variable without common zero, of
largest degree `d > 0`, there is a curve of genus zero on `X` that has degree `d` for `A`. -/
structure ConeEquations (S : System (X := X) A) where
  /-- The equations, polynomials in the projective coordinates. -/
  equations : Set (MvPolynomial (Fin S.size) k)
  /-- All multiples of the projective coordinates of every point of `X` solve the equations. -/
  holds : ∀ x v, Evaluates S x v → ∀ c, Solves equations (RingHom.id k) (fun i ↦ c * v i)
  /-- When all multiples of the values of a primitive tuple of polynomials of degree `d > 0` solve
  the equations, some curve of genus zero on `X` has degree `d` for `A`. -/
  realizes : ∀ (d : ℕ) (p : Fin S.size → Polynomial k), 0 < d → Primitive p d →
    (∀ t c, Solves equations (RingHom.id k) (fun i ↦ c * (p i).eval t)) →
    ∃ C : Curve X, genus C.source.hom = 0 ∧ curveDegrees C A = d

end

section

open MvPolynomial

section

variable {k R : Type*} [Field k] [CommRing R] {m : ℕ}
  (E : Set (MvPolynomial (Fin m) R)) (f : R →+* k) (z : Fin m → k)

/- A vector satisfies the relations among the equations, with coefficients moved by `f`, at `z`: it
is annihilated by the coefficient vectors of the syzygies evaluated at `z`. -/
def Relations [Fintype E] (v : E → k) : Prop :=
  ∀ a : E → MvPolynomial (Fin m) k, (∑ e, a e * MvPolynomial.map f e.val) = 0 →
    ∑ e, eval z (a e) * v e = 0

/- The column with index `i` of the Jacobian at `z`: the values at `z` of the partial derivatives in
the variable `i` of the equations, with coefficients moved by `f`. -/
def gradient (i : Fin m) (e : E) : k := eval z (pderiv i (MvPolynomial.map f e.val))

variable {E f z} [Fintype E]

/- At a common zero, every Jacobian column satisfies the relations among the equations. -/
theorem gradient_relations (hs : ∀ e ∈ E, eval z (MvPolynomial.map f e) = 0) (i : Fin m) :
    Relations E f z (gradient E f z i) := by
  intro a ha
  have h := congrArg (fun p ↦ eval z (pderiv i p)) ha
  simp only [map_sum, map_zero, pderiv_mul, map_add, map_mul, hs _ (Subtype.property _), mul_zero,
    zero_add] at h
  exact h

end

variable {k : Type*} [Field k] {m : ℕ} (E : Set (MvPolynomial (Fin m) k))

/- The subspace of the vectors that satisfy the relations among the equations at `z`. -/
def fibre [Fintype E] (z : Fin m → k) : Submodule k (E → k) where
  carrier := {v | Relations E (RingHom.id k) z v}
  zero_mem' := by simp [Relations]
  add_mem' := by
    intro v u hv hu a ha
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hv a ha, hu a ha, add_zero]
  smul_mem' := by
    intro c v hv a ha
    simp only [Pi.smul_apply, mul_smul_comm, ← Finset.smul_sum, hv a ha, smul_zero]

/- The column with index `i` of the Jacobian of the equations at `z`. -/
abbrev column (z : Fin m → k) (i : Fin m) : E → k := gradient E (RingHom.id k) z i

variable {E} {z : Fin m → k}

/- A vector lies in `fibre E z` exactly when every relation among the equations, evaluated at `z`,
annihilates it. -/
theorem mem_fibre [Fintype E] {v : E → k} : v ∈ fibre E z ↔
    ∀ a : E → MvPolynomial (Fin m) k, (∑ e, a e * e.val) = 0 → ∑ e, eval z (a e) * v e = 0 := by
  change Relations E (RingHom.id k) z v ↔ _
  simp only [Relations, MvPolynomial.map_id]

/- The entry for the equation `e` in the column `i` of the Jacobian at `z` is the value at `z` of
the partial derivative of `e` in the variable `i`. -/
theorem column_apply (i : Fin m) (e : E) : column E z i e = eval z (pderiv i e.val) := by
  rw [column, gradient, MvPolynomial.map_id]

/- At a common zero of the equations, the columns of the Jacobian lie in the fibre of the normal
module. -/
theorem column_mem_fibre [Fintype E] (hz : ∀ e ∈ E, eval z e = 0) (i : Fin m) :
    column E z i ∈ fibre E z :=
  gradient_relations (fun e he ↦ by rw [MvPolynomial.map_id]; exact hz e he) i

end

section

open Polynomial Module

variable {k ι : Type*} [Field k] {m w d r n b : ℕ}

/- The determinant of the square matrix whose columns are the vectors `v j`, restricted to the rows
`s i`. -/
def minor {R : Type*} [CommRing R] (v : Fin r → ι → R) (s : Fin r → ι) : R :=
  (Matrix.of fun i j ↦ v j (s i)).det

end

section

open CurveVectorBundles NumericalCurveCones

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (.of k))}
  {A K : LineBundle X.left} {S : System (X := X) A} {n : ℕ}

/- Normal data for `K` and `n` on cone equations for a system of `A`: the equations are finitely
many and homogeneous of one positive degree `w`, at the points of `X` their normal fibres have
dimension `r = S.size - n - 1` and lie in the span of the columns of the Jacobian, and certain
maximal minors of bases of these fibres are, up to a factor, the coordinates in a system of a line
bundle of degree at least `(r * w - S.size) * deg A - deg K` on every curve. -/
structure NormalData (B : ConeEquations S) (K : LineBundle X.left) (n : ℕ) where
  /-- There are finitely many equations. -/
  [finite : Fintype B.equations]
  /-- The degree of the equations. -/
  w : ℕ
  /-- The degree of the equations is positive. -/
  positive : 0 < w
  /-- The equations are homogeneous of degree `w`. -/
  homogeneous : ∀ e ∈ B.equations, MvPolynomial.IsHomogeneous e w
  /-- The dimension of the normal fibres. -/
  r : ℕ
  /-- The system has `r + n + 1` sections. -/
  codim : r + n + 1 = S.size
  /-- The normal fibre at the projective coordinates of every point has dimension `r`. -/
  rank : ∀ x z, Evaluates S x z → Module.finrank k (fibre B.equations z) = r
  /-- The normal fibre at the projective coordinates of every point is contained in the span of the
  columns of the Jacobian. -/
  columns : ∀ x z, Evaluates S x z →
    fibre B.equations z ≤ Submodule.span k (Set.range (column B.equations z))
  /-- The line bundle of the Plücker coordinates of the normal fibres. -/
  L : LineBundle X.left
  /-- The system of `L` whose coordinates are these Plücker coordinates. -/
  T : System (X := X) L
  /-- The rows of the minor given by each section of `T`. -/
  indices : Fin T.size → Fin r → B.equations
  /-- At every point, the minors with rows `indices i` of `r` vectors of the normal fibre are a
  multiple of the coordinates of the point in `T`, by a nonzero factor when the vectors are linearly
  independent. -/
  plucker : ∀ x z y, Evaluates S x z → Evaluates T x y → ∀ v : Fin r → B.equations → k,
    (∀ j, v j ∈ fibre B.equations z) →
      ∃ c : k, (LinearIndependent k v → c ≠ 0) ∧ ∀ i, minor v (indices i) = c * y i
  /-- On every curve, `L` has degree at least `(r * w - S.size) * deg A - deg K`. -/
  degree : ∀ C : Curve X,
    (r * (w : ℝ) - S.size) * curveDegrees C A - curveDegrees C K ≤ curveDegrees C L

/- There is a line bundle `L` such that, for every globally generated `G`, some system of `L ⊗ G`
has cone equations with normal data for `K` and `n`. -/
def NormalPresentations (K : LineBundle X.left) (n : ℕ) : Prop :=
  ∃ L : LineBundle X.left, ∀ G : LineBundle X.left, GloballyGenerated G.val →
    ∃ S : System (X := X) (tensorLine L G), ∃ B : ConeEquations S, Nonempty (NormalData B K n)

end

end

/-! ### Normal presentations for two line bundles -/

section

open NumericalCurveCones

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (.of k))}
  {K K' : LineBundle X.left} {n : ℕ}

/-- Normal data for a line `K'` are normal data for every line `K` whose degree along every curve is
at least that of `K'`. -/
private def NormalData.mono {A : LineBundle X.left} {S : System (X := X) A} {B : ConeEquations S}
    (D : NormalData B K' n) (h : ∀ C : Curve X, curveDegrees C K' ≤ curveDegrees C K) :
    NormalData B K n :=
  { D with degree := fun C ↦ (sub_le_sub_left (h C) _).trans (D.degree C) }

/- Over an algebraically closed field, if the degree of `K` along every curve is at least that of
`K'`, then `NormalPresentations` for `K'` implies `NormalPresentations` for `K`. -/
theorem NormalPresentations.mono (h : ∀ C : Curve X, curveDegrees C K' ≤ curveDegrees C K)
    (hn : NormalPresentations (X := X) K' n) : NormalPresentations (X := X) K n := by
  obtain ⟨L, hL⟩ := hn
  refine ⟨L, fun G hG ↦ ?_⟩
  obtain ⟨S, B, ⟨D⟩⟩ := hL G hG
  exact ⟨S, B, ⟨D.mono h⟩⟩

end

end MathlibExt.AlgebraicGeometry.MoriCone.Internal.NormalVectors
