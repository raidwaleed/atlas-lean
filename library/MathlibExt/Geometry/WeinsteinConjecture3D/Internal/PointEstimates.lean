/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.LocalSystem

/-!
# Pointwise estimates for the second-order system

We isolate the local hypotheses for the a priori estimates, including the second-order equations,
bounds on their coefficients and curvature, and two first-order inequalities. We estimate the
commutator of the rough Laplacian with a covariant derivative, the lower-order terms of the
equations and their first covariant derivatives.
-/

@[expose] public section

open Bundle Filter Module Set VectorField
open scoped Manifold ContDiff Topology Bundle ComplexConjugate

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

open MathlibExt.Geometry.WeinsteinConjecture3DWanted.Geometry.WeinsteinConjecture3DProblem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/- The `ℓ²` norm of the three covariant derivatives of `f` at `x`. -/
noncomputable def n1 (X : Fin 3 → SmoothVectorField I (M := M)) (A : Fin 3 → Sm I M) (f : Sm I M)
    (x : M) : ℝ :=
  √(∑ j, ‖(Pd X A j f).1 x‖ ^ 2)

/- The `ℓ²` norm of the nine second covariant derivatives of `f` at `x`. -/
noncomputable def n2 (X : Fin 3 → SmoothVectorField I (M := M)) (A : Fin 3 → Sm I M) (f : Sm I M)
    (x : M) : ℝ :=
  √(∑ j, ∑ k, ‖(Pd X A k (Pd X A j f)).1 x‖ ^ 2)

variable {X : Fin 3 → SmoothVectorField I (M := M)} {A : Fin 3 → Sm I M}

/- The norm `n1` of the first covariant derivatives is nonnegative. -/
theorem n1_nonneg (f : Sm I M) (x : M) : 0 ≤ n1 X A f x := Real.sqrt_nonneg _

/- The norm `n2` of the second covariant derivatives is nonnegative. -/
theorem n2_nonneg (f : Sm I M) (x : M) : 0 ≤ n2 X A f x := Real.sqrt_nonneg _

/- The square of `n1` is the sum of the squares of the absolute values of the first covariant
derivatives. -/
theorem n1_sq (f : Sm I M) (x : M) : n1 X A f x ^ 2 = ∑ j, ‖(Pd X A j f).1 x‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)

/- The square of `n2` is the sum of the squares of the absolute values of the second covariant
derivatives. -/
theorem n2_sq (f : Sm I M) (x : M) :
    n2 X A f x ^ 2 = ∑ j, ∑ k, ‖(Pd X A k (Pd X A j f)).1 x‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)

/- The absolute value of each first covariant derivative is at most `n1`. -/
theorem norm_Pd_le (j : Fin 3) (f : Sm I M) (x : M) : ‖(Pd X A j f).1 x‖ ≤ n1 X A f x := by
  refine Real.le_sqrt_of_sq_le ?_
  exact Finset.single_le_sum (f := fun j ↦ ‖(Pd X A j f).1 x‖ ^ 2) (fun _ _ ↦ by positivity)
    (Finset.mem_univ j)

private theorem norm_Pd_Pd_le (j k : Fin 3) (f : Sm I M) (x : M) :
    ‖(Pd X A k (Pd X A j f)).1 x‖ ≤ n2 X A f x := by
  refine Real.le_sqrt_of_sq_le ?_
  refine (Finset.single_le_sum (f := fun k ↦ ‖(Pd X A k (Pd X A j f)).1 x‖ ^ 2)
    (fun _ _ ↦ by positivity) (Finset.mem_univ k)).trans ?_
  exact Finset.single_le_sum (f := fun j ↦ ∑ k, ‖(Pd X A k (Pd X A j f)).1 x‖ ^ 2)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ j)

/- Bound for the commutator of the rough Laplacian with a covariant derivative, for structure
functions that are bounded by `B` together with their first derivatives, and for bounds `F` and `F'`
of the curvature and of its first derivatives. -/
theorem norm_PLap_Pd_sub_le {c : Fin 3 → Fin 3 → Fin 3 → Sm I M} {V : Set M} (hV : IsOpen V)
    (hc : HasStructure X c V) {B F F' : ℝ} (hB : ∀ i j k x, ‖(c i j k).1 x‖ ≤ B)
    (hB' : ∀ l i j k x, ‖(der (X l) (c i j k)).1 x‖ ≤ B) (j : Fin 3) (f : Sm I M) {x : M}
    (hx : x ∈ V) (hF : ∀ k, ‖(Fc X A c k j).1 x‖ ≤ F)
    (hF' : ∀ k, ‖(der (X k) (Fc X A c k j)).1 x‖ ≤ F') :
    ‖(PLap X A (Pd X A j f)).1 x - (Pd X A j (PLap X A f)).1 x‖ ≤
      9 * B * n1 X A f x + 18 * B * n2 X A f x + 3 * F' * ‖f.1 x‖ + 6 * F * n1 X A f x := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 0 0 x)
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF 0)
  have hF0' : 0 ≤ F' := (norm_nonneg _).trans (hF' 0)
  have h1 := n1_nonneg (X := X) (A := A) f x
  have h2 := n2_nonneg (X := X) (A := A) f x
  rw [PLap_Pd hV hc j f x hx, add_sub_cancel_left]
  have hk : ∀ k, ‖(∑ l, ((der (X k) (c k j l)).1 x * (Pd X A l f).1 x +
          (c k j l).1 x * (Pd X A k (Pd X A l f)).1 x +
          (c k j l).1 x * (Pd X A l (Pd X A k f)).1 x) +
        Complex.I * (der (X k) (Fc X A c k j)).1 x * f.1 x +
        2 * Complex.I * (Fc X A c k j).1 x * (Pd X A k f).1 x)‖ ≤
      3 * (B * n1 X A f x + B * n2 X A f x + B * n2 X A f x) + F' * ‖f.1 x‖ +
        2 * F * n1 X A f x := by
    intro k
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · refine (norm_sum_le _ _).trans ?_
      have : ∀ l ∈ (Finset.univ : Finset (Fin 3)), ‖(der (X k) (c k j l)).1 x * (Pd X A l f).1 x +
          (c k j l).1 x * (Pd X A k (Pd X A l f)).1 x +
          (c k j l).1 x * (Pd X A l (Pd X A k f)).1 x‖ ≤
          B * n1 X A f x + B * n2 X A f x + B * n2 X A f x := by
        intro l _
        refine (norm_add₃_le).trans (add_le_add_three ?_ ?_ ?_)
        · rw [norm_mul]
          exact mul_le_mul (hB' k k j l x) (norm_Pd_le l f x) (norm_nonneg _) hB0
        · rw [norm_mul]
          exact mul_le_mul (hB k j l x) (norm_Pd_Pd_le l k f x) (norm_nonneg _) hB0
        · rw [norm_mul]
          exact mul_le_mul (hB k j l x) (norm_Pd_Pd_le k l f x) (norm_nonneg _) hB0
      refine (Finset.sum_le_sum this).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      linarith
    · rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
      exact mul_le_mul_of_nonneg_right (hF' k) (norm_nonneg _)
    · rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
      have := mul_le_mul (hF k) (norm_Pd_le (X := X) (A := A) k f x) (norm_nonneg _) hF0
      nlinarith
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ hk k).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith

/- What the a priori estimates use about a solution on an open set `V`: covariant derivatives with
connections `A` on `u` and `A'` on `w` that differ by bounded functions, bounded structure
functions, curvature of size at most `r (1 + |u|² + |w|²) + B`, and the second-order equations for
`u` and `w` with coefficients bounded by `B`. -/
structure EstSystem (X : Fin 3 → SmoothVectorField I (M := M)) (r B : ℝ) (V : Set M)
    (A A' : Fin 3 → Sm I M) (u w : Sm I M) : Prop where
  /- The set `V` is open. -/
  isOpen : IsOpen V
  /- The bound `B` is at least one. -/
  one_le : 1 ≤ B
  /- The connection coefficients `A` are real. -/
  real : ∀ j, Sm.conj (A j) = A j
  /- The connection coefficients `A'` are real. -/
  real' : ∀ j, Sm.conj (A' j) = A' j
  /- The connection coefficients `A` and `A'` differ by at most `B`. -/
  diff : ∀ j x, ‖(A' j).1 x - (A j).1 x‖ ≤ B
  /- The structure functions of the fields are bounded by `B` together with their first
  derivatives. On `V`, the curvatures of the two connections and their first derivatives are bounded
  in terms of `u`, `w` and their first covariant derivatives. -/
  curv : ∃ c : Fin 3 → Fin 3 → Fin 3 → Sm I M, HasStructure X c V ∧
    (∀ i j k x, ‖(c i j k).1 x‖ ≤ B) ∧ (∀ l i j k x, ‖(der (X l) (c i j k)).1 x‖ ≤ B) ∧
    (∀ i j, ∀ x ∈ V, ‖(Fc X A c i j).1 x‖ ≤ r * (1 + ‖u.1 x‖ ^ 2 + ‖w.1 x‖ ^ 2) + B) ∧
    (∀ i j, ∀ x ∈ V, ‖(Fc X A' c i j).1 x‖ ≤ r * (1 + ‖u.1 x‖ ^ 2 + ‖w.1 x‖ ^ 2) + B) ∧
    (∀ l i j, ∀ x ∈ V, ‖(der (X l) (Fc X A c i j)).1 x‖ ≤
      2 * r * (‖u.1 x‖ + ‖w.1 x‖) * (n1 X A u x + n1 X A' w x) +
        2 * r * B * ‖u.1 x‖ * ‖w.1 x‖ + B) ∧
    (∀ l i j, ∀ x ∈ V, ‖(der (X l) (Fc X A' c i j)).1 x‖ ≤
      2 * r * (‖u.1 x‖ + ‖w.1 x‖) * (n1 X A u x + n1 X A' w x) +
        2 * r * B * ‖u.1 x‖ * ‖w.1 x‖ + B)
  /- The second-order equation for `u`: on `V` the rough Laplacian of `u` is
  `-r (1 - |u|² - |w|²) u` plus terms of order at most one in `u` and `w`, with coefficients that
  are bounded by `B` together with their first derivatives. -/
  eq_u : ∃ (e₁ e₂ : Fin 3 → Sm I M) (e₃ e₄ : Sm I M),
    (∀ k x, ‖(e₁ k).1 x‖ ≤ B) ∧ (∀ k x, ‖(e₂ k).1 x‖ ≤ B) ∧ (∀ x, ‖e₃.1 x‖ ≤ B) ∧
    (∀ x, ‖e₄.1 x‖ ≤ B) ∧ (∀ l k x, ‖(der (X l) (e₁ k)).1 x‖ ≤ B) ∧
    (∀ l k x, ‖(der (X l) (e₂ k)).1 x‖ ≤ B) ∧ (∀ l x, ‖(der (X l) e₃).1 x‖ ≤ B) ∧
    (∀ l x, ‖(der (X l) e₄).1 x‖ ≤ B) ∧
    ∀ x ∈ V, (PLap X A u).1 x = (Sm.const I M (-r) * ((1 - Nm u - Nm w) * u) +
      (∑ k, (e₁ k * Pd X A k u + e₂ k * Pd X A' k w) + e₃ * u + e₄ * w)).1 x
  /- The second-order equation for `w`: on `V` the rough Laplacian of `w` is
  `r (1 + |u|² + |w|²) w` plus terms of order at most one in `u` and `w`, with coefficients that are
  bounded by `B` together with their first derivatives. -/
  eq_w : ∃ (e₁ e₂ : Fin 3 → Sm I M) (e₃ e₄ : Sm I M),
    (∀ k x, ‖(e₁ k).1 x‖ ≤ B) ∧ (∀ k x, ‖(e₂ k).1 x‖ ≤ B) ∧ (∀ x, ‖e₃.1 x‖ ≤ B) ∧
    (∀ x, ‖e₄.1 x‖ ≤ B) ∧ (∀ l k x, ‖(der (X l) (e₁ k)).1 x‖ ≤ B) ∧
    (∀ l k x, ‖(der (X l) (e₂ k)).1 x‖ ≤ B) ∧ (∀ l x, ‖(der (X l) e₃).1 x‖ ≤ B) ∧
    (∀ l x, ‖(der (X l) e₄).1 x‖ ≤ B) ∧
    ∀ x ∈ V, (PLap X A' w).1 x = (Sm.const I M r * ((1 + Nm u + Nm w) * w) +
      (∑ k, (e₁ k * Pd X A k u + e₂ k * Pd X A' k w) + e₃ * u + e₄ * w)).1 x
  /- The first component of the Dirac equation bounds the covariant derivative of `u` along the
  field `X 0` by `w` and its first covariant derivatives. -/
  dirac₁ : ∀ x ∈ V, ‖(Pd X A 0 u).1 x‖ ≤ 2 * n1 X A' w x + B * ‖w.1 x‖
  /- The second component of the Dirac equation bounds the covariant derivative of `u` along `X 1`
  plus `i` times the one along `X 2` by `w` and its first covariant derivatives. -/
  dirac₂ : ∀ x ∈ V, ‖(Pd X A 1 u).1 x + Complex.I * (Pd X A 2 u).1 x‖ ≤
    n1 X A' w x + B * ‖w.1 x‖

/- The derivative with one connection in terms of the derivative with another. -/
private theorem Pd_eq_Pd_sub (A A' : Fin 3 → Sm I M) (j : Fin 3) (f : Sm I M) (x : M) :
    (Pd X A j f).1 x = (Pd X A' j f).1 x - Complex.I * ((A' j).1 x - (A j).1 x) * f.1 x := by
  rw [Pd_apply, Pd_apply]
  ring

/- If the connection coefficients `A' j` and `A j` differ by at most `B` at `x`, then the covariant
derivative of `f` at `x` for `A` is at most the one for `A'` plus `B |f x|`, in absolute value. -/
theorem norm_Pd_le_of_diff {A A' : Fin 3 → Sm I M} {B : ℝ} {x : M} (j : Fin 3) (f : Sm I M)
    (h : ‖(A' j).1 x - (A j).1 x‖ ≤ B) :
    ‖(Pd X A j f).1 x‖ ≤ ‖(Pd X A' j f).1 x‖ + B * ‖f.1 x‖ := by
  rw [Pd_eq_Pd_sub A A']
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

/- Bound for the terms of order at most one of the second-order equations, for coefficients bounded
by `B`. -/
theorem norm_lower_le {A A' : Fin 3 → Sm I M} {u w : Sm I M} {B : ℝ} {x : M}
    {e₁ e₂ : Fin 3 → Sm I M} {e₃ e₄ : Sm I M} (h₁ : ∀ k, ‖(e₁ k).1 x‖ ≤ B)
    (h₂ : ∀ k, ‖(e₂ k).1 x‖ ≤ B) (h₃ : ‖e₃.1 x‖ ≤ B) (h₄ : ‖e₄.1 x‖ ≤ B) :
    ‖(∑ k, (e₁ k * Pd X A k u + e₂ k * Pd X A' k w) + e₃ * u + e₄ * w : Sm I M).1 x‖ ≤
      3 * B * (n1 X A u x + n1 X A' w x) + B * (‖u.1 x‖ + ‖w.1 x‖) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans h₃
  simp only [Sm.add_apply, Sm.sum_apply, Sm.mul_apply]
  have hs : ‖∑ k, ((e₁ k).1 x * (Pd X A k u).1 x + (e₂ k).1 x * (Pd X A' k w).1 x)‖ ≤
      3 * (B * n1 X A u x + B * n1 X A' w x) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ ↦ B * n1 X A u x + B * n1 X A' w x)
      fun k _ ↦ ?_).trans ?_
    · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact mul_le_mul (h₁ k) (norm_Pd_le k u x) (norm_nonneg _) hB0
      · rw [norm_mul]
        exact mul_le_mul (h₂ k) (norm_Pd_le k w x) (norm_nonneg _) hB0
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      linarith
  have h3 : ‖e₃.1 x * u.1 x‖ ≤ B * ‖u.1 x‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right h₃ (norm_nonneg _)
  have h4 : ‖e₄.1 x * w.1 x‖ ≤ B * ‖w.1 x‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right h₄ (norm_nonneg _)
  refine (norm_add₃_le).trans ?_
  linarith

/- Bound for the first covariant derivatives of the terms of order at most one of the second-order
equations, for a connection `C` that differs from both connections by at most `B` and for
coefficients that are bounded by `B` together with their first derivatives. -/
theorem norm_Pd_lower_le {A A' : Fin 3 → Sm I M} {u w : Sm I M} {B : ℝ} {x : M} (hB1 : 1 ≤ B)
    {e₁ e₂ : Fin 3 → Sm I M} {e₃ e₄ : Sm I M} (h₁ : ∀ k, ‖(e₁ k).1 x‖ ≤ B)
    (h₂ : ∀ k, ‖(e₂ k).1 x‖ ≤ B) (h₃ : ‖e₃.1 x‖ ≤ B) (h₄ : ‖e₄.1 x‖ ≤ B)
    (h₁' : ∀ l k, ‖(der (X l) (e₁ k)).1 x‖ ≤ B) (h₂' : ∀ l k, ‖(der (X l) (e₂ k)).1 x‖ ≤ B)
    (h₃' : ∀ l, ‖(der (X l) e₃).1 x‖ ≤ B) (h₄' : ∀ l, ‖(der (X l) e₄).1 x‖ ≤ B)
    (C : Fin 3 → Sm I M) (hCA : ∀ j, ‖(A j).1 x - (C j).1 x‖ ≤ B)
    (hCA' : ∀ j, ‖(A' j).1 x - (C j).1 x‖ ≤ B) (j : Fin 3) :
    ‖(Pd X C j (∑ k, (e₁ k * Pd X A k u + e₂ k * Pd X A' k w) + e₃ * u + e₄ * w)).1 x‖ ≤
      3 * B * (n2 X A u x + n2 X A' w x) + 8 * B ^ 2 * (n1 X A u x + n1 X A' w x) +
        2 * B ^ 2 * (‖u.1 x‖ + ‖w.1 x‖) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans h₃
  have p1 := n1_nonneg (X := X) (A := A) u x
  have q1 := n1_nonneg (X := X) (A := A') w x
  have key : ∀ (g f : Sm I M) (D : Fin 3 → Sm I M) (α β : ℝ), ‖g.1 x‖ ≤ B →
      ‖(der (X j) g).1 x‖ ≤ B → ‖(D j).1 x - (C j).1 x‖ ≤ B → ‖(Pd X D j f).1 x‖ ≤ α →
      ‖f.1 x‖ ≤ β → ‖(Pd X C j (g * f)).1 x‖ ≤ B * α + 2 * B ^ 2 * β := by
    intro g f D α β hg hg' hD hα hβ
    have hβ0 : 0 ≤ β := (norm_nonneg _).trans hβ
    rw [Pd_mul, Sm.add_apply, Sm.mul_apply, Sm.mul_apply]
    have h1 := (norm_Pd_le_of_diff (X := X) j f hD).trans
      (add_le_add hα (mul_le_mul_of_nonneg_left hβ hB0))
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h2 := mul_le_mul hg h1 (norm_nonneg _) hB0
    have h3 := mul_le_mul hg' hβ (norm_nonneg _) hB0
    have h4 : B * β ≤ B ^ 2 * β := by nlinarith [mul_nonneg (mul_nonneg hB0 hβ0) (sub_nonneg.2 hB1)]
    nlinarith
  rw [Pd_add, Pd_add, Pd_sum]
  simp only [Sm.add_apply, Sm.sum_apply, Pd_add]
  have hs : ‖∑ k, ((Pd X C j (e₁ k * Pd X A k u)).1 x + (Pd X C j (e₂ k * Pd X A' k w)).1 x)‖ ≤
      3 * ((B * n2 X A u x + 2 * B ^ 2 * n1 X A u x) +
        (B * n2 X A' w x + 2 * B ^ 2 * n1 X A' w x)) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ ↦ (B * n2 X A u x + 2 * B ^ 2 * n1 X A u x) +
        (B * n2 X A' w x + 2 * B ^ 2 * n1 X A' w x)) fun k _ ↦ ?_).trans ?_
    · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact key _ _ A _ _ (h₁ k) (h₁' j k) (hCA j) (norm_Pd_Pd_le k j u x) (norm_Pd_le k u x)
      · exact key _ _ A' _ _ (h₂ k) (h₂' j k) (hCA' j) (norm_Pd_Pd_le k j w x) (norm_Pd_le k w x)
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      linarith
  have h3 := key e₃ u A _ _ h₃ (h₃' j) (hCA j) (norm_Pd_le j u x) le_rfl
  have h4 := key e₄ w A' _ _ h₄ (h₄' j) (hCA' j) (norm_Pd_le j w x) le_rfl
  have h5 : B * n1 X A u x ≤ B ^ 2 * n1 X A u x := by
    nlinarith [mul_nonneg (mul_nonneg hB0 p1) (sub_nonneg.2 hB1)]
  have h6 : B * n1 X A' w x ≤ B ^ 2 * n1 X A' w x := by
    nlinarith [mul_nonneg (mul_nonneg hB0 q1) (sub_nonneg.2 hB1)]
  refine (norm_add₃_le).trans ?_
  nlinarith

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
