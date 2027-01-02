/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.LocalSystem

/-!
# Second-order equations for the components of a Seiberg-Witten solution

Combining the two components of the Dirac equation with the commutation relations and the curvature
equations gives second-order equations for the components `u` and `w` of the spinor:
`∑ P j P j u = -r (1 - |u|² - |w|²) u + …` and `∑ P j P j w = r (1 + |u|² + |w|²) w + …`, where the
omitted terms are linear in `u`, `w` and their covariant derivatives, with coefficients that do not
depend on the solution.
-/

@[expose] public section

open Bundle Filter Module Set VectorField
open scoped Manifold ContDiff Topology Bundle ComplexConjugate

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

open MathlibExt.Geometry.WeinsteinConjecture3DWanted.Geometry.WeinsteinConjecture3DProblem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/- The equations of a solution on an open set, in terms of covariant derivatives along the three
fields: two Dirac equations and three curvature equations. -/
structure IsSWOn (X : Fin 3 → SmoothVectorField I (M := M)) (c : Fin 3 → Fin 3 → Fin 3 → Sm I M)
    (c₁ c₂ h₁₂ h₀₁ h₀₂ : Sm I M) (r : ℝ) (V : Set M) (A : Fin 3 → Sm I M) (u w : Sm I M) :
    Prop where
  /- The set `V` is open. -/
  isOpen : IsOpen V
  /- Each connection coefficient is real-valued. -/
  real : ∀ j, Sm.conj (A j) = A j
  /- The commutator of two frame derivatives is the linear combination prescribed by the
  structure coefficients. -/
  structure_eq : HasStructure X c V
  /- The first component of the local Dirac equation holds on `V`. -/
  dirac₁ : ∀ x ∈ V, Complex.I * (Pd X A 0 u).1 x =
    (Pd X A 1 w).1 x - Complex.I * (Pd X A 2 w).1 x + c₁.1 x * w.1 x
  /- The second component of the local Dirac equation holds on `V`. -/
  dirac₂ : ∀ x ∈ V, (Pd X A 1 u).1 x + Complex.I * (Pd X A 2 u).1 x =
    Complex.I * (Pd X A 0 w).1 x + c₂.1 x * w.1 x
  /- The curvature in the two transverse directions satisfies the diagonal spinor equation. -/
  curv₁₂ : ∀ x ∈ V, (Fc X A c 1 2).1 x = -r * (1 - (Nm u).1 x + (Nm w).1 x) + h₁₂.1 x
  /- The first mixed curvature component satisfies the corresponding off-diagonal spinor
  equation. -/
  curv₀₁ : ∀ x ∈ V, (Fc X A c 0 1).1 x =
    r * ((Sm.conj u).1 x * w.1 x + (Sm.conj w).1 x * u.1 x) + h₀₁.1 x
  /- The second mixed curvature component satisfies the corresponding off-diagonal spinor
  equation. -/
  curv₀₂ : ∀ x ∈ V, (Fc X A c 0 2).1 x =
    -Complex.I * r * ((Sm.conj u).1 x * w.1 x - (Sm.conj w).1 x * u.1 x) + h₀₂.1 x

variable {X : Fin 3 → SmoothVectorField I (M := M)} {c : Fin 3 → Fin 3 → Fin 3 → Sm I M}
  {c₁ c₂ h₁₂ h₀₁ h₀₂ : Sm I M} {r : ℝ} {V : Set M} {A : Fin 3 → Sm I M} {u w : Sm I M}

/- The imaginary unit as a smooth function. -/
local notation "𝐢" => Sm.const I M Complex.I

/- Coefficients of the covariant derivatives of `u` in the equation for `u`. -/
noncomputable def coefUU (c : Fin 3 → Fin 3 → Fin 3 → Sm I M) (k : Fin 3) : Sm I M :=
  -(𝐢 * c 1 2 k)

/- Coefficients of the covariant derivatives of `w` in the equation for `u`. -/
noncomputable def coefUW (c : Fin 3 → Fin 3 → Fin 3 → Sm I M) (c₁ c₂ : Sm I M) (k : Fin 3) :
    Sm I M :=
  -(𝐢 * c 0 1 k) - c 0 2 k + ![-(𝐢 * c₁), c₂, -(𝐢 * c₂)] k

/- Coefficient of `w` in the equation for `u`. -/
noncomputable def coefUw (X : Fin 3 → SmoothVectorField I (M := M)) (c₁ c₂ h₀₁ h₀₂ : Sm I M) :
    Sm I M :=
  h₀₁ - 𝐢 * h₀₂ + der (X 1) c₂ - 𝐢 * der (X 2) c₂ - 𝐢 * der (X 0) c₁

/- Coefficients of the covariant derivatives of `u` in the equation for `w`. -/
noncomputable def coefWU (c : Fin 3 → Fin 3 → Fin 3 → Sm I M) (k : Fin 3) : Sm I M :=
  -(𝐢 * c 0 1 k) + c 0 2 k

/- Coefficients of the covariant derivatives of `w` in the equation for `w`. -/
noncomputable def coefWW (c : Fin 3 → Fin 3 → Fin 3 → Sm I M) (c₁ c₂ : Sm I M) (k : Fin 3) :
    Sm I M :=
  𝐢 * c 1 2 k + ![𝐢 * c₂, -c₁, -(𝐢 * c₁)] k

/- Coefficient of `u` in the equation for `w`. -/
noncomputable def coefWu (h₀₁ h₀₂ : Sm I M) : Sm I M := h₀₁ + 𝐢 * h₀₂

/- Coefficient of `w` in the equation for `w`. -/
noncomputable def coefWw (X : Fin 3 → SmoothVectorField I (M := M)) (c₁ c₂ h₁₂ : Sm I M) :
    Sm I M :=
  -h₁₂ - der (X 1) c₁ - 𝐢 * der (X 2) c₁ + 𝐢 * der (X 0) c₂

/- The second-order equation for the first component. -/
theorem IsSWOn.PLap_u (h : IsSWOn X c c₁ c₂ h₁₂ h₀₁ h₀₂ r V A u w) : ∀ x ∈ V,
    (PLap X A u).1 x = -r * (1 - (Nm u).1 x - (Nm w).1 x) * u.1 x +
      ((∑ k, ((coefUU c k).1 x * (Pd X A k u).1 x +
        (coefUW c c₁ c₂ k).1 x * (Pd X A k w).1 x)) +
      h₁₂.1 x * u.1 x + (coefUw X c₁ c₂ h₀₁ h₀₂).1 x * w.1 x) := by
  intro x hx
  have d1 := Pd_congr (X := X) (A := A) 0 h.isOpen (f := 𝐢 * Pd X A 0 u)
    (g := Pd X A 1 w + (-𝐢) * Pd X A 2 w + c₁ * w) (fun y hy ↦ by
      simp only [Sm.add_apply, Sm.mul_apply, Sm.neg_apply, Sm.const_apply]
      linear_combination h.dirac₁ y hy) x hx
  have d2 : ∀ j, _ := fun j ↦ Pd_congr (X := X) (A := A) j h.isOpen
    (f := Pd X A 1 u + 𝐢 * Pd X A 2 u) (g := 𝐢 * Pd X A 0 w + c₂ * w) (fun y hy ↦ by
      simp only [Sm.add_apply, Sm.mul_apply, Sm.const_apply]
      linear_combination h.dirac₂ y hy) x hx
  have d21 := d2 1
  have d22 := d2 2
  have k12 := Pd_comm (A := A) h.structure_eq 1 2 u x hx
  have k01 := Pd_comm (A := A) h.structure_eq 0 1 w x hx
  have k02 := Pd_comm (A := A) h.structure_eq 0 2 w x hx
  rw [h.curv₁₂ x hx] at k12
  rw [h.curv₀₁ x hx] at k01
  rw [h.curv₀₂ x hx] at k02
  have hneg : (-𝐢 : Sm I M) = Sm.const I M (-Complex.I) := rfl
  rw [hneg] at d1
  simp only [Pd_add, Pd_mul, der_const, Sm.zero_apply, Sm.add_apply, Sm.mul_apply,
    Sm.const_apply] at d1 d21 d22
  simp only [PLap, coefUU, coefUW, coefUw, Nm, Fin.sum_univ_three, Sm.add_apply,
    Sm.mul_apply, Sm.sub_apply, Sm.neg_apply, Sm.const_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at k12 k01 k02 ⊢
  linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring_nf))
    d21 - Complex.I * d22 - Complex.I * d1 - Complex.I * k12 - Complex.I * k01 - k02

/- The second-order equation for the second component. -/
theorem IsSWOn.PLap_w (h : IsSWOn X c c₁ c₂ h₁₂ h₀₁ h₀₂ r V A u w) : ∀ x ∈ V,
    (PLap X A w).1 x = r * (1 + (Nm u).1 x + (Nm w).1 x) * w.1 x +
      ((∑ k, ((coefWU c k).1 x * (Pd X A k u).1 x +
        (coefWW c c₁ c₂ k).1 x * (Pd X A k w).1 x)) +
      (coefWu h₀₁ h₀₂).1 x * u.1 x + (coefWw X c₁ c₂ h₁₂).1 x * w.1 x) := by
  intro x hx
  have d1 : ∀ j, _ := fun j ↦ Pd_congr (X := X) (A := A) j h.isOpen (f := 𝐢 * Pd X A 0 u)
    (g := Pd X A 1 w + Sm.const I M (-Complex.I) * Pd X A 2 w + c₁ * w) (fun y hy ↦ by
      simp only [Sm.add_apply, Sm.mul_apply, Sm.const_apply]
      linear_combination h.dirac₁ y hy) x hx
  have d2 := Pd_congr (X := X) (A := A) 0 h.isOpen
    (f := Pd X A 1 u + 𝐢 * Pd X A 2 u) (g := 𝐢 * Pd X A 0 w + c₂ * w) (fun y hy ↦ by
      simp only [Sm.add_apply, Sm.mul_apply, Sm.const_apply]
      linear_combination h.dirac₂ y hy) x hx
  have d11 := d1 1
  have d12 := d1 2
  have k12 := Pd_comm (A := A) h.structure_eq 1 2 w x hx
  have k01 := Pd_comm (A := A) h.structure_eq 0 1 u x hx
  have k02 := Pd_comm (A := A) h.structure_eq 0 2 u x hx
  rw [h.curv₁₂ x hx] at k12
  rw [h.curv₀₁ x hx] at k01
  rw [h.curv₀₂ x hx] at k02
  simp only [Pd_add, Pd_mul, der_const, Sm.zero_apply, Sm.add_apply, Sm.mul_apply,
    Sm.const_apply] at d11 d12 d2
  simp only [PLap, coefWU, coefWW, coefWu, coefWw, Nm, Fin.sum_univ_three,
    Sm.add_apply, Sm.mul_apply, Sm.sub_apply, Sm.neg_apply, Sm.const_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at k12 k01 k02 ⊢
  linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring_nf))
    -d11 - Complex.I * d12 + Complex.I * d2 + Complex.I * k12 - Complex.I * k01 + k02

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
