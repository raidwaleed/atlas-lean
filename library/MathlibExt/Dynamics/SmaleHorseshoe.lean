/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# The affine Smale horseshoe map

The affine Smale horseshoe on the unit square `S = [0, 1]²` of the plane, its maximal invariant
set `Λ = ⋂_{n ∈ ℤ} Fⁿ(S)`, and the theorem that, for an affine Smale horseshoe `F`, `Λ` is compact
and satisfies `F(Λ) = Λ`.
-/

@[expose] public section

namespace WantedExt.Dynamics.SmaleHorseshoeMapWanted

open Set

/-- The plane `ℝ²`, modelled as `EuclideanSpace ℝ (Fin 2)` with coordinates `x 0` and `x 1`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The unit square `S = [0, 1]²`. -/
def unitSquare : Set Plane :=
  {x | (x : Fin 2 → ℝ) 0 ∈ Icc (0 : ℝ) 1 ∧ (x : Fin 2 → ℝ) 1 ∈ Icc (0 : ℝ) 1}

/-- The horizontal strip `[0, 1] × I` over a set `I ⊆ ℝ` of second coordinates. -/
def horizontalStrip (I : Set ℝ) : Set Plane :=
  {x | (x : Fin 2 → ℝ) 0 ∈ Icc (0 : ℝ) 1 ∧ (x : Fin 2 → ℝ) 1 ∈ I}

/-- The vertical strip `J × [0, 1]` over a set `J ⊆ ℝ` of first coordinates. -/
def verticalStrip (J : Set ℝ) : Set Plane :=
  {x | (x : Fin 2 → ℝ) 0 ∈ J ∧ (x : Fin 2 → ℝ) 1 ∈ Icc (0 : ℝ) 1}

/-- The diagonal map `(x₀, x₁) ↦ (sx * x₀, sy * x₁)` of the plane. -/
def diagMap (sx sy : ℝ) (x : Plane) : Plane :=
  WithLp.toLp 2 ![sx * (x : Fin 2 → ℝ) 0, sy * (x : Fin 2 → ℝ) 1]

/-- `I` is a closed interval of length `len` lying inside `[0, 1]`. -/
def IsSubinterval (I : Set ℝ) (len : ℝ) : Prop :=
  ∃ a b : ℝ, I = Icc a b ∧ b - a = len ∧ Icc a b ⊆ Icc (0 : ℝ) 1

/-- **Affine Smale horseshoe map.** Let `lam > 2` and `0 < mu < 1/2` be real constants, let
`I 0` and `I 1` be disjoint closed intervals of length `1 / lam` inside `[0, 1]`, and let `J 0`
and `J 1` be disjoint closed intervals of length `mu` inside `[0, 1]`. A `C¹` diffeomorphism `F`
of the plane (modelled as an `Equiv.Perm` with `C¹` forward map and `C¹` inverse) is an affine
Smale horseshoe map with horizontal strips `Hᵢ = [0, 1] × I i` and vertical strips
`Vᵢ = J i × [0, 1]` when:

1. `F(H₀) = V₀` and `F` is affine on `H₀` with constant diagonal Jacobian `diag(μ, λ)`: for some
  fixed stretches `sx`, `sy` with `sx = μ` and `sy = λ` (hence `|sx| = μ`, `|sy| = λ` and
  `sx * sy > 0`) and some fixed translation `c`, `F x = c + (sx * x₀, sy * x₁)` for all
  `x ∈ H₀`.
2. `F(H₁) = V₁` and `F` is affine on `H₁` with constant diagonal Jacobian either `diag(μ, λ)`
  or `diag(-μ, -λ)`: for some fixed stretches `sx`, `sy` with
  `(sx = μ ∧ sy = λ) ∨ (sx = -μ ∧ sy = -λ)` (hence `|sx| = μ`, `|sy| = λ` and `sx * sy > 0`)
  and some fixed translation `c`, `F x = c + (sx * x₀, sy * x₁)` for all `x ∈ H₁`. The two
  global sign conventions are orientation preserving on both strips, or both axes reversed on
  `H₁`; both preserve planar orientation since the Jacobian determinant `sx * sy = μ * λ > 0`.
3. every point of `S ∖ (H₀ ∪ H₁)` is mapped strictly outside `S`, `F(S) ∩ S = V₀ ∪ V₁`, and
  `F⁻¹(S) ∩ S = H₀ ∪ H₁`.

Here `F` is a diffeomorphism of the whole plane.

Sources: S. Smale, "Differentiable dynamical systems", Bulletin of the American Mathematical
Society 73 (1967), no. 6, 747–817, Section I.5 (the horseshoe diffeomorphism),
https://doi.org/10.1090/S0002-9904-1967-11798-1; A. Katok and B. Hasselblatt, Introduction to
the Modern Theory of Dynamical Systems, Cambridge University Press, 1995, Section 2.5 (hyperbolic
sets and the linear horseshoe), https://doi.org/10.1017/CBO9780511809187; J. Guckenheimer and
P. Holmes, Nonlinear Oscillations, Dynamical Systems, and Bifurcations of Vector Fields,
Springer, 1983, Section 5.1, https://doi.org/10.1007/978-1-4612-1140-2. -/
def IsAffineSmaleHorseshoe (lam mu : ℝ) (I J : Fin 2 → Set ℝ)
    (F : Equiv.Perm Plane) : Prop :=
  2 < lam ∧
  0 < mu ∧ mu < 1 / 2 ∧
  (∀ i, IsSubinterval (I i) (1 / lam)) ∧
  (∀ i, IsSubinterval (J i) mu) ∧
  Disjoint (I 0) (I 1) ∧ Disjoint (J 0) (J 1) ∧
  ContDiff ℝ 1 ⇑F ∧ ContDiff ℝ 1 ⇑F.symm ∧
  (⇑F '' horizontalStrip (I 0) = verticalStrip (J 0) ∧
    ∃ sx sy : ℝ, ∃ c : Plane, sx = mu ∧ sy = lam ∧ sx * sy > 0 ∧
      ∀ x ∈ horizontalStrip (I 0), ⇑F x = c + diagMap sx sy x) ∧
  (⇑F '' horizontalStrip (I 1) = verticalStrip (J 1) ∧
    ∃ sx sy : ℝ, ∃ c : Plane, ((sx = mu ∧ sy = lam) ∨ (sx = -mu ∧ sy = -lam)) ∧
      sx * sy > 0 ∧
      ∀ x ∈ horizontalStrip (I 1), ⇑F x = c + diagMap sx sy x) ∧
  (∀ x ∈ unitSquare \ (horizontalStrip (I 0) ∪ horizontalStrip (I 1)),
    ⇑F x ∉ unitSquare) ∧
  ((⇑F '' unitSquare) ∩ unitSquare = verticalStrip (J 0) ∪ verticalStrip (J 1)) ∧
  ((⇑F ⁻¹' unitSquare) ∩ unitSquare = horizontalStrip (I 0) ∪ horizontalStrip (I 1))

/-- **Maximal invariant set.** The maximal invariant set of `F` in the unit square `S` is
`Λ = ⋂_{n ∈ ℤ} Fⁿ(S)`. -/
def maximalInvariantSet (F : Equiv.Perm Plane) : Set Plane :=
  ⋂ n : ℤ, ⇑(F ^ n) '' unitSquare

/-- **The maximal invariant set of an affine Smale horseshoe is compact and invariant.** Let `F`
be an affine Smale horseshoe map on `S = [0, 1]²` with expansion `lam`, contraction `mu`,
horizontal intervals `I` and vertical intervals `J`. Then its maximal invariant set
`Λ = ⋂_{n ∈ ℤ} Fⁿ(S)` is compact and `F`-invariant (`F(Λ) = Λ`).

Sources: S. Smale, "Differentiable dynamical systems", Bulletin of the American Mathematical
Society 73 (1967), no. 6, 747–817, Section I.5,
https://doi.org/10.1090/S0002-9904-1967-11798-1; A. Katok and B. Hasselblatt, Introduction to
the Modern Theory of Dynamical Systems, Cambridge University Press, 1995, Section 2.5,
https://doi.org/10.1017/CBO9780511809187; J. Guckenheimer and P. Holmes, Nonlinear
Oscillations, Dynamical Systems, and Bifurcations of Vector Fields, Springer, 1983, Section 5.1,
https://doi.org/10.1007/978-1-4612-1140-2. -/
public theorem maximal_invariant_compact_invariant
    (lam mu : ℝ) (I J : Fin 2 → Set ℝ) (F : Equiv.Perm Plane)
    (_h : IsAffineSmaleHorseshoe lam mu I J F) :
    IsCompact (maximalInvariantSet F) ∧ ⇑F '' maximalInvariantSet F = maximalInvariantSet F := by
  obtain ⟨-, -, -, -, -, -, -, hF, hFs, -⟩ := _h
  -- Every iterate `Fⁿ`, `n : ℤ`, is continuous.
  have hcont : ∀ n : ℤ, Continuous ⇑(F ^ n) := by
    intro n
    induction n using Int.induction_on with
    | zero => simpa using continuous_id
    | succ n ih =>
      rw [zpow_add_one, Equiv.Perm.coe_mul]
      exact ih.comp hF.continuous
    | pred n ih =>
      rw [zpow_sub_one, Equiv.Perm.coe_mul, Equiv.Perm.inv_def]
      exact ih.comp hFs.continuous
  -- The unit square is compact: it is the image of the box `[0, 1]²` of `Fin 2 → ℝ`.
  have hS : IsCompact unitSquare := by
    have hEq : unitSquare = WithLp.toLp 2 '' Icc (0 : Fin 2 → ℝ) 1 := by
      ext x
      constructor
      · rintro ⟨h0, h1⟩
        refine ⟨WithLp.ofLp x, ⟨?_, ?_⟩, by simp⟩ <;> intro i <;> fin_cases i <;>
          simp_all [mem_Icc]
      · rintro ⟨y, ⟨hy0, hy1⟩, rfl⟩
        exact ⟨⟨hy0 0, hy1 0⟩, ⟨hy0 1, hy1 1⟩⟩
    rw [hEq]
    exact isCompact_Icc.image (PiLp.continuous_toLp 2 _)
  refine ⟨?_, ?_⟩
  · -- `Λ` is closed and lies in the `n = 0` term `S`.
    refine hS.of_isClosed_subset
      (isClosed_iInter fun n => (hS.image (hcont n)).isClosed) ?_
    refine (iInter_subset _ (0 : ℤ)).trans ?_
    simp
  · -- `F` commutes with the intersection, and `F (Fⁿ(S)) = F^(1 + n)(S)`.
    unfold maximalInvariantSet
    rw [image_iInter F.bijective]
    simp_rw [image_image, ← Equiv.Perm.mul_apply, ← zpow_one_add]
    exact (Equiv.addLeft (1 : ℤ)).surjective.iInter_comp fun n => ⇑(F ^ n) '' unitSquare

end WantedExt.Dynamics.SmaleHorseshoeMapWanted
