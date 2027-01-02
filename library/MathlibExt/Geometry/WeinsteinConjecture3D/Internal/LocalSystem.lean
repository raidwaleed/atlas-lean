/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.SmoothAlgebra

/-!
# Covariant derivatives in a local trivialization

Let `X 0, X 1, X 2` be smooth vector fields, whose commutators on an open set `V` have structure
functions `c`, and let `A 0, A 1, A 2` be real functions, the values of a connection form on the
fields. The covariant derivatives `P j f = X j f + i A j f` satisfy commutation relations with the
curvature `F`. This file proves the Bochner formula for `|f|²` and the commutator of the rough
Laplacian with a covariant derivative.
-/

@[expose] public section

open Bundle Filter Module Set VectorField
open scoped Manifold ContDiff Topology Bundle ComplexConjugate

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

open MathlibExt.Geometry.WeinsteinConjecture3DWanted.Geometry.WeinsteinConjecture3DProblem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/- The covariant derivative `X j f + i A j f`. -/
noncomputable def Pd (X : Fin 3 → SmoothVectorField I (M := M)) (A : Fin 3 → Sm I M) (j : Fin 3)
    (f : Sm I M) : Sm I M :=
  der (X j) f + Sm.const I M Complex.I * A j * f

/- The squared modulus `|f|²`, as a smooth complex-valued function. -/
noncomputable def Nm (f : Sm I M) : Sm I M := Sm.conj f * f

/- The sum of the second derivatives along the three fields. -/
noncomputable def Lap (X : Fin 3 → SmoothVectorField I (M := M)) (f : Sm I M) : Sm I M :=
  ∑ j, der (X j) (der (X j) f)

/- The rough Laplacian `∑ P j (P j f)`. -/
noncomputable def PLap (X : Fin 3 → SmoothVectorField I (M := M)) (A : Fin 3 → Sm I M)
    (f : Sm I M) : Sm I M :=
  ∑ j, Pd X A j (Pd X A j f)

/- The difference of the two directional derivatives of the coefficients, minus their contraction
with `c`. This gives the curvature when the coefficients come from a connection and `c` describes
the brackets of the fields. -/
noncomputable def Fc (X : Fin 3 → SmoothVectorField I (M := M)) (A : Fin 3 → Sm I M)
    (c : Fin 3 → Fin 3 → Fin 3 → Sm I M) (i j : Fin 3) : Sm I M :=
  der (X i) (A j) - der (X j) (A i) - ∑ k, c i j k * A k

omit [IsManifold I ∞ M] in
/- The value of `Nm f` is the square of the absolute value of `f`. -/
theorem Nm_apply (f : Sm I M) (x : M) : (Nm f).1 x = ((‖f.1 x‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Nm, Sm.mul_apply, Sm.conj_apply]
  rw [Complex.conj_mul']
  push_cast
  rfl

omit [IsManifold I ∞ M] in
/- The value of a finite sum of smooth functions is the sum of the values. -/
theorem Sm.sum_apply {ι : Type*} (s : Finset ι) (f : ι → Sm I M) (x : M) :
    (∑ j ∈ s, f j : Sm I M).1 x = ∑ j ∈ s, (f j).1 x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Sm.add_apply, ih]

variable {X : Fin 3 → SmoothVectorField I (M := M)} {A : Fin 3 → Sm I M}

/- The covariant derivative of `f` along `X j` is the derivative of `f` along `X j` plus
`i A j f`. -/
theorem Pd_apply (j : Fin 3) (f : Sm I M) (x : M) :
    (Pd X A j f).1 x = (der (X j) f).1 x + Complex.I * (A j).1 x * f.1 x := rfl

/- Covariant derivatives are additive. -/
theorem Pd_add (j : Fin 3) (f g : Sm I M) : Pd X A j (f + g) = Pd X A j f + Pd X A j g := by
  simp only [Pd, map_add]
  ring

/- The covariant derivative of a finite sum is the sum of the covariant derivatives. -/
theorem Pd_sum {ι : Type*} (j : Fin 3) (s : Finset ι) (f : ι → Sm I M) :
    Pd X A j (∑ i ∈ s, f i) = ∑ i ∈ s, Pd X A j (f i) := by
  simp only [Pd, map_sum, Finset.mul_sum, Finset.sum_add_distrib]

/- The product rule for the product of a function and a section. -/
theorem Pd_mul (j : Fin 3) (g f : Sm I M) :
    Pd X A j (g * f) = g * Pd X A j f + der (X j) g * f := by
  simp only [Pd, Derivation.leibniz, smul_eq_mul]
  ring

/- Covariant derivatives commute with the multiplication by a constant. -/
theorem Pd_const_mul (j : Fin 3) (z : ℂ) (f : Sm I M) :
    Pd X A j (Sm.const I M z * f) = Sm.const I M z * Pd X A j f := by
  rw [Pd_mul, der_const, zero_mul, add_zero]

/- Covariant derivatives are local: functions that agree on an open set have the same covariant
derivatives there. -/
theorem Pd_congr (j : Fin 3) {f g : Sm I M} {V : Set M} (hV : IsOpen V)
    (h : ∀ x ∈ V, f.1 x = g.1 x) : ∀ x ∈ V, (Pd X A j f).1 x = (Pd X A j g).1 x := by
  intro x hx
  rw [Pd_apply, Pd_apply, der_congr (X j) hV h x hx, h x hx]

section Real

variable (hA : ∀ j, Sm.conj (A j) = A j)

include hA

/- The derivative of the Hermitian product of two sections, by the product rule with covariant
derivatives for real connection coefficients. -/
theorem der_conj_mul (j : Fin 3) (f g : Sm I M) :
    der (X j) (Sm.conj f * g) = Sm.conj (Pd X A j f) * g + Sm.conj f * Pd X A j g := by
  rw [Derivation.leibniz, der_conj]
  apply Subtype.ext
  funext x
  have h : conj ((A j).1 x) = (A j).1 x := congrFun (congrArg Subtype.val (hA j)) x
  simp only [smul_eq_mul, Sm.add_apply, Sm.mul_apply, Sm.conj_apply, Pd_apply, map_add, map_mul, h,
    Complex.conj_I]
  ring

/- The derivative of the square of the absolute value of `f`, in terms of the covariant derivative
of `f` for real connection coefficients. -/
theorem der_Nm (j : Fin 3) (f : Sm I M) :
    der (X j) (Nm f) = Sm.conj (Pd X A j f) * f + Sm.conj f * Pd X A j f :=
  der_conj_mul hA j f f

/- **Bochner formula** for the squared modulus of a section. -/
theorem Lap_Nm (f : Sm I M) :
    Lap X (Nm f) = 2 * ∑ j, Nm (Pd X A j f) +
      (Sm.conj (PLap X A f) * f + Sm.conj f * PLap X A f) := by
  have h : ∀ j, der (X j) (der (X j) (Nm f)) = 2 * Nm (Pd X A j f) +
      (Sm.conj (Pd X A j (Pd X A j f)) * f + Sm.conj f * Pd X A j (Pd X A j f)) := by
    intro j
    rw [der_Nm hA, map_add, der_conj_mul hA, der_conj_mul hA]
    simp only [Nm]
    ring
  have h2 : Sm.conj (PLap X A f) = ∑ j, Sm.conj (Pd X A j (Pd X A j f)) := by
    apply Subtype.ext
    funext x
    simp only [PLap, Sm.conj_apply, Sm.sum_apply, map_sum]
  rw [h2]
  simp only [Lap, h, Finset.sum_add_distrib, PLap, Finset.mul_sum, Finset.sum_mul]

end Real

section Commutator

variable {c : Fin 3 → Fin 3 → Fin 3 → Sm I M} {V : Set M}

/- The fields `X j` have structure functions `c` on `V`. -/
def HasStructure (X : Fin 3 → SmoothVectorField I (M := M))
    (c : Fin 3 → Fin 3 → Fin 3 → Sm I M) (V : Set M) : Prop :=
  ∀ i j, ∀ f : Sm I M, ∀ x ∈ V, (der (X i) (der (X j) f)).1 x - (der (X j) (der (X i) f)).1 x =
    ∑ k, (c i j k).1 x * (der (X k) f).1 x

/- **Commutator of covariant derivatives.** On a set where the fields have structure functions `c`,
the commutator of two covariant derivatives is the combination of covariant derivatives with
coefficients `c` plus `i` times the curvature. -/
theorem Pd_comm (hc : HasStructure X c V) (i j : Fin 3) (f : Sm I M) :
    ∀ x ∈ V, (Pd X A i (Pd X A j f)).1 x - (Pd X A j (Pd X A i f)).1 x =
      ∑ k, (c i j k).1 x * (Pd X A k f).1 x + Complex.I * (Fc X A c i j).1 x * f.1 x := by
  intro x hx
  have h := hc i j f x hx
  simp only [Fin.sum_univ_three] at h ⊢
  simp only [Pd, Fc, map_add, Derivation.leibniz, smul_eq_mul, Sm.add_apply, Sm.mul_apply,
    Sm.sub_apply, Sm.const_apply, der_const, Sm.zero_apply, Fin.sum_univ_three]
  linear_combination h

/- The right-hand side of the formula for the commutator of two covariant derivatives, as an
element of `Sm I M`. -/
private noncomputable def Cm (X : Fin 3 → SmoothVectorField I (M := M)) (A : Fin 3 → Sm I M)
    (c : Fin 3 → Fin 3 → Fin 3 → Sm I M) (i j : Fin 3) (f : Sm I M) : Sm I M :=
  ∑ k, c i j k * Pd X A k f + Sm.const I M Complex.I * Fc X A c i j * f

/- **Commutator of the rough Laplacian with a covariant derivative.** It consists of terms of order
at most two, whose coefficients are the structure functions, the curvature and their first
derivatives. -/
theorem PLap_Pd (hV : IsOpen V) (hc : HasStructure X c V) (j : Fin 3) (f : Sm I M) :
    ∀ x ∈ V, (PLap X A (Pd X A j f)).1 x = (Pd X A j (PLap X A f)).1 x +
      ∑ k, (∑ l, ((der (X k) (c k j l)).1 x * (Pd X A l f).1 x +
          (c k j l).1 x * (Pd X A k (Pd X A l f)).1 x +
          (c k j l).1 x * (Pd X A l (Pd X A k f)).1 x) +
        Complex.I * (der (X k) (Fc X A c k j)).1 x * f.1 x +
        2 * Complex.I * (Fc X A c k j).1 x * (Pd X A k f).1 x) := by
  intro x hx
  have h1 : ∀ k, (Pd X A k (Pd X A k (Pd X A j f))).1 x =
      (Pd X A j (Pd X A k (Pd X A k f))).1 x + (Pd X A k (Cm X A c k j f)).1 x +
        (Cm X A c k j (Pd X A k f)).1 x := by
    intro k
    have e1 : ∀ y ∈ V, (Pd X A k (Pd X A j f)).1 y =
        (Pd X A j (Pd X A k f) + Cm X A c k j f).1 y := by
      intro y hy
      have := Pd_comm (A := A) hc k j f y hy
      simp only [Cm, Sm.add_apply, Sm.sum_apply, Sm.mul_apply, Sm.const_apply]
      linear_combination this
    have e2 := Pd_congr (X := X) (A := A) k hV e1 x hx
    rw [e2, Pd_add, Sm.add_apply]
    have e3 := Pd_comm (A := A) hc k j (Pd X A k f) x hx
    simp only [Cm, Sm.add_apply, Sm.sum_apply, Sm.mul_apply, Sm.const_apply] at e3 ⊢
    linear_combination e3
  have h2 : ∀ k, (Pd X A k (Cm X A c k j f)).1 x + (Cm X A c k j (Pd X A k f)).1 x =
      ∑ l, ((der (X k) (c k j l)).1 x * (Pd X A l f).1 x +
          (c k j l).1 x * (Pd X A k (Pd X A l f)).1 x +
          (c k j l).1 x * (Pd X A l (Pd X A k f)).1 x) +
        Complex.I * (der (X k) (Fc X A c k j)).1 x * f.1 x +
        2 * Complex.I * (Fc X A c k j).1 x * (Pd X A k f).1 x := by
    intro k
    rw [Cm, Pd_add, Pd_sum, mul_assoc, Pd_const_mul]
    simp only [Pd_mul, Cm, Sm.add_apply, Sm.sum_apply, Sm.mul_apply, Sm.const_apply,
      Finset.sum_add_distrib]
    ring
  rw [PLap, Sm.sum_apply, PLap, Pd_sum, Sm.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [h1 k, add_assoc, h2 k]

end Commutator

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
