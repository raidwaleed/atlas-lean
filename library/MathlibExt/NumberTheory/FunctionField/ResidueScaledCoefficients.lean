/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FunctionField.ResidueDeformation
import MathlibExt.NumberTheory.FiniteFieldLine.FiberMultiplicity

/-!
# Scaled Taylor coefficients on matrix fibers

The low-degree coefficients of the deformation evaluate to scaled Hasse derivatives.
On a fiber the final orbit product in the deformation can be replaced by its fixed value.
-/

open Polynomial Matrix Finset

namespace MetaMathlibExt.PolynomialCharacter

variable {F E K ι : Type*} [Field F] [Fintype F] [Field E] [Field K] [Algebra F E]
    [Fintype ι] [DecidableEq ι]

private noncomputable def increment (D : E[X]) : E[X] →+* E[X][X] :=
  eval₂RingHom (C.comp C) (C X + C D * X)

private lemma increment_coeff (D p : E[X]) (f : E →+* K) (x : K) (l : ℕ) :
    let π := eval₂RingHom f x
    π (((increment D) p).coeff l) =
      (hasseDeriv l (p.map f)).eval x * (π D) ^ l := by
  intro π
  have he : (mapRingHom π).comp (increment D) =
      (compRingHom (C (π D) * X)).comp ((taylorAlgHom x).toRingHom.comp (mapRingHom f)) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [increment, π]
    · simp [increment, π, add_comm]
  have h : ((increment D) p).map π = (taylor x (p.map f)).comp (C (π D) * X) :=
    DFunLike.congr_fun he p
  rw [← coeff_map, h, comp_C_mul_X_coeff, taylor_coeff]

private lemma deformed_indicator (q n : ℕ) (A U V : Matrix ι ι E) (a : E) (D : E[X])
    (B : Matrix ι ι E[X][X])
    (hb : orbitMatrix q (C.mapMatrix (C.mapMatrix A)) (C (X + C a) + C D * X) n =
      B * C.mapMatrix (orbitMatrix q (C.mapMatrix A) (X + C a) n))
    (π : E[X] →+* K) (hx : π.mapMatrix (orbitMatrix q (C.mapMatrix A) (X + C a) n) =
      π.mapMatrix (C.mapMatrix V)) :
    let W := matrixIndicator q (C.mapMatrix U) (orbitMatrix q (C.mapMatrix A) (X + C a) n)
    (increment D W).map π = (matrixIndicator q (C.mapMatrix (C.mapMatrix U))
      (B * C.mapMatrix (C.mapMatrix V))).map π := by
  intro W
  have hC (T : Matrix ι ι E) : (increment D).mapMatrix (C.mapMatrix T) =
      C.mapMatrix (C.mapMatrix T) := by
    apply Matrix.ext
    intro i j
    change increment D (C (T i j)) = C (C (T i j))
    simp [increment]
  have ht : increment D (X + C a) = C (X + C a) + C D * X := by
    simp [increment, add_right_comm]
  let ψ := mapRingHom π
  have hπ (T : Matrix ι ι E[X]) : ψ.mapMatrix (C.mapMatrix T) =
      C.mapMatrix (π.mapMatrix T) := by
    apply Matrix.ext
    intro i j
    exact Polynomial.map_C π
  change ψ (increment D W) = ψ _
  unfold W
  rw [map_matrixIndicator, map_orbitMatrix, hC, hC, ht, hb]
  simp only [map_matrixIndicator, map_mul, hπ, hx]

/-- For any length `n`, take the orbit product at `X+a` of a matrix over a field of size
`q`. On a prescribed matrix fiber in an extension of `E` of size `Q`, the Hasse derivative
of order `l<Q` of `X^i` times a matrix indicator of the product times `X^(Q*j)`, scaled
by the `l`-th power of the first factor's determinant, is represented by a polynomial of
degree at most `i+j+c*l`, with `c` independent of `n` and of the extension. -/
public theorem scaled_coefficients (A : Matrix ι ι F) (a : E) :
    let q := Fintype.card F
    let M := C.mapMatrix ((algebraMap F E).mapMatrix A)
    let t := X + C a
    let D := (M - algebraMap E[X] (Matrix ι ι E[X]) t).det
    ∃ c : ℕ, ∀ (n : ℕ) (U V : Matrix ι ι E) (i j l : ℕ), ∃ p : E[X],
      p.natDegree ≤ i + j + c * l ∧ ∀ (L : Type) [Field L] [Fintype L] (f : E →+* L)
        (x : L), l < Fintype.card L →
        let W := matrixIndicator q (C.mapMatrix U) (orbitMatrix q M t n)
        let π := eval₂RingHom f x
        π.mapMatrix (orbitMatrix q M t n) = π.mapMatrix (C.mapMatrix V) →
          π p = (hasseDeriv l ((X ^ i * W * X ^ (Fintype.card L * j)).map f)).eval x *
            (π D) ^ l := by
  intro q M t D
  obtain ⟨c, hc⟩ := orbit_deformation A t
  refine ⟨c, fun n U V i j l => ?_⟩
  obtain ⟨B, hb, hd⟩ := hc n
  let W' := matrixIndicator q (C.mapMatrix (C.mapMatrix U)) (B * C.mapMatrix (C.mapMatrix V))
  let p := (C X + C D * X) ^ i * W' * C (X ^ j)
  refine ⟨p.coeff l, hd U V i j l, ?_⟩
  intro L instL instFin f x hl W π hx
  have hdw : (increment D W).map π = W'.map π := deformed_indicator q n
    ((algebraMap F E).mapMatrix A) U V a D B hb π hx
  have hX : increment D X = C X + C D * X := by simp [increment]
  have he : p.map π = ((increment D (X ^ i * W)).map π) * C (x ^ j) := by
    unfold p
    simp only [map_mul (increment D), map_pow (increment D), hX, Polynomial.map_mul, map_C, hdw]
    simp [π]
  rw [← coeff_map, he, coeff_mul_C, coeff_map, increment_coeff]
  simp only [Polynomial.map_mul, Polynomial.map_pow, map_X]
  rw [FiniteFieldLine.freeze_pow _ _ hl, mul_right_comm]

end MetaMathlibExt.PolynomialCharacter
