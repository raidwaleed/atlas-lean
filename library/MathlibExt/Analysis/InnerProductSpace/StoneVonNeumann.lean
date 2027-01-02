/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Stone–von Neumann theorem for one-dimensional Weyl systems

A strongly continuous one-dimensional Weyl representation (in units with $\hbar = 1$) on a
complex Hilbert space `H` consists of two strongly continuous one-parameter unitary groups
`U, V : ℝ → (H ≃ₗᵢ[ℂ] H)` obeying the Weyl canonical commutation relation
$$
U(a)\, V(b) = e^{-i a b}\, V(b)\, U(a) \qquad (a, b \in \mathbb{R}).
$$
Rescaling $a \mapsto a / \hbar$ recovers the convention $e^{-iab/\hbar}$ for any $\hbar > 0$.
The Schrödinger wave-mechanics representation acts on $L^2(\mathbb{R}, \mathbb{C})$ by
$(U_S(a)\psi)(x) = e^{i a x}\psi(x)$ and $(V_S(b)\psi)(x) = \psi(x + b)$.

Following von Neumann's 1931 proof, we construct the integrated Gaussian Weyl projection
$$
P_0 v = \frac{1}{2\pi} \iint_{\mathbb{R}^2} e^{-(a^2 + b^2)/4}\, W(a, b)\, v\, da\, db,
$$
where $W(a, b) = e^{iab/2} U(a) V(b)$, prove $P_0^* = P_0$,
$P_0 W(c, d) P_0 = e^{-(c^2 + d^2)/4} P_0$, $P_0^2 = P_0$, and $P_0 \ne 0$ for every nontrivial
Hilbert space $H$ (via iterated 1D Fourier inversion), prove irreducibility of the Schrödinger
representation, and deduce the **Stone–von Neumann theorem**: every irreducible strongly
continuous Weyl representation on a nontrivial complex Hilbert space $H$ is unitarily equivalent
to the Schrödinger representation on $L^2(\mathbb{R}, \mathbb{C})$. In particular, any two
irreducible strongly continuous 1D Weyl representations are unitarily equivalent, establishing
representation-theoretic uniqueness unifying wave and matrix mechanics.

## References

- J. von Neumann, "Die Eindeutigkeit der Schrödingerschen Operatoren", *Mathematische Annalen*
  104 (1931), 570–578.
- B. C. Hall, *Quantum Theory for Mathematicians*, Springer (2013), Chapter 14 (Theorem 14.8).
- G. B. Folland, *Harmonic Analysis in Phase Space*, Princeton University Press (1989),
  Chapter 1 (Theorem 1.50).
- M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Academic Press (1980), Theorem VIII.14.
-/

@[expose] public section

open Complex Filter MeasureTheory SchwartzMap Topology InnerProductSpace
open scoped ComplexConjugate ENNReal InnerProductSpace Real FourierTransform

namespace MathlibExt.Analysis.InnerProductSpace.StoneVonNeumann

/-!

## A. Weyl representations and symmetric Weyl operators

-/

/-- **A strongly continuous 1D Weyl representation** (normalized to $\hbar = 1$) on a complex
Hilbert space `H`: two strongly continuous one-parameter unitary groups
$U, V : \mathbb{R} \to (H \simeq_{\ell i} H)$ satisfying the Weyl canonical commutation relation
$U(a)\,V(b) = e^{-i a b}\,V(b)\,U(a)$ for all $a, b \in \mathbb{R}$. -/
structure WeylRep (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- Position-exponent unitary group $U(a) = e^{iaQ}$. -/
  U : ℝ → (H ≃ₗᵢ[ℂ] H)
  /-- Momentum-exponent unitary group $V(b) = e^{ibP}$. -/
  V : ℝ → (H ≃ₗᵢ[ℂ] H)
  /-- Group identity for `U`. -/
  U_zero : ∀ v, U 0 v = v
  /-- Group law for `U`. -/
  U_add : ∀ a b v, U (a + b) v = U a (U b v)
  /-- Group identity for `V`. -/
  V_zero : ∀ v, V 0 v = v
  /-- Group law for `V`. -/
  V_add : ∀ a b v, V (a + b) v = V a (V b v)
  /-- Strong continuity of `U`. -/
  continuous_U : ∀ v, Continuous (fun a => U a v)
  /-- Strong continuity of `V`. -/
  continuous_V : ∀ v, Continuous (fun b => V b v)
  /-- The Weyl canonical commutation relation: $U(a) V(b) = e^{-iab} V(b) U(a)$. -/
  weyl_ccr : ∀ a b v, U a (V b v) = Complex.exp (-I * (a : ℂ) * (b : ℂ)) • V b (U a v)

/-- **Unitary equivalence of Weyl representations.** A unitary isomorphism
`T : H₁ ≃ₗᵢ[ℂ] H₂` intertwining both unitary groups: $T U_1(a) = U_2(a) T$ and
$T V_1(b) = V_2(b) T$ for all $a, b \in \mathbb{R}$. -/
structure WeylEquiv {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (ρ₁ : WeylRep H₁) (ρ₂ : WeylRep H₂) where
  /-- The underlying unitary isomorphism. -/
  toLinearIsometryEquiv : H₁ ≃ₗᵢ[ℂ] H₂
  /-- Intertwining with `U`. -/
  map_U : ∀ a v, toLinearIsometryEquiv (ρ₁.U a v) = ρ₂.U a (toLinearIsometryEquiv v)
  /-- Intertwining with `V`. -/
  map_V : ∀ b v, toLinearIsometryEquiv (ρ₁.V b v) = ρ₂.V b (toLinearIsometryEquiv v)

/-- Symmetry of unitary equivalence of Weyl representations. -/
noncomputable def WeylEquiv.symm {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {ρ₁ : WeylRep H₁} {ρ₂ : WeylRep H₂} (e : WeylEquiv ρ₁ ρ₂) : WeylEquiv ρ₂ ρ₁ where
  toLinearIsometryEquiv := e.toLinearIsometryEquiv.symm
  map_U a v := by
    apply e.toLinearIsometryEquiv.injective
    rw [e.map_U, e.toLinearIsometryEquiv.apply_symm_apply, e.toLinearIsometryEquiv.apply_symm_apply]
  map_V b v := by
    apply e.toLinearIsometryEquiv.injective
    rw [e.map_V, e.toLinearIsometryEquiv.apply_symm_apply, e.toLinearIsometryEquiv.apply_symm_apply]

/-- Transitivity of unitary equivalence of Weyl representations. -/
noncomputable def WeylEquiv.trans {H₁ H₂ H₃ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]
    {ρ₁ : WeylRep H₁} {ρ₂ : WeylRep H₂} {ρ₃ : WeylRep H₃}
    (e₁ : WeylEquiv ρ₁ ρ₂) (e₂ : WeylEquiv ρ₂ ρ₃) : WeylEquiv ρ₁ ρ₃ where
  toLinearIsometryEquiv := e₁.toLinearIsometryEquiv.trans e₂.toLinearIsometryEquiv
  map_U a v := by simp [e₁.map_U, e₂.map_U]
  map_V b v := by simp [e₁.map_V, e₂.map_V]

namespace WeylRep


/-- Reversed Weyl commutation relation: $V(b) U(a) = e^{iab} U(a) V(b)$. -/
lemma V_U {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (a b : ℝ) (v : H) :
    ρ.V b (ρ.U a v) = Complex.exp (I * (a : ℂ) * (b : ℂ)) • ρ.U a (ρ.V b v) := by
  rw [ρ.weyl_ccr a b v, smul_smul, ← Complex.exp_add]
  have h0 : I * (a : ℂ) * (b : ℂ) + -I * (a : ℂ) * (b : ℂ) = 0 := by ring
  rw [h0, Complex.exp_zero, one_smul]

/-- Inverse of `U a` is `U (-a)`. -/
lemma U_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (a : ℝ) (v : H) : (ρ.U a).symm v = ρ.U (-a) v := by
  apply (ρ.U a).injective
  rw [(ρ.U a).apply_symm_apply, ← ρ.U_add, add_neg_cancel, ρ.U_zero]

/-- Inverse of `V b` is `V (-b)`. -/
lemma V_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (b : ℝ) (v : H) : (ρ.V b).symm v = ρ.V (-b) v := by
  apply (ρ.V b).injective
  rw [(ρ.V b).apply_symm_apply, ← ρ.V_add, add_neg_cancel, ρ.V_zero]

/-- **Symmetric Weyl operator** $W(a, b) = e^{iab/2} U(a) V(b)$ as a unitary operator on `H`. -/
noncomputable def W {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (a b : ℝ) : H ≃ₗᵢ[ℂ] H where
  toFun v := Complex.exp (I * (a : ℂ) * (b : ℂ) / 2) • ρ.U a (ρ.V b v)
  invFun v := Complex.exp (I * ((-a : ℝ) : ℂ) * ((-b : ℝ) : ℂ) / 2) • ρ.U (-a) (ρ.V (-b) v)
  map_add' u v := by simp only [map_add, smul_add]
  map_smul' c v := by
    simp only [RingHom.id_apply, map_smul]
    exact smul_comm _ _ _
  left_inv v := by
    simp only [map_smul, smul_smul]
    rw [ρ.V_U a (-b), map_smul, smul_smul, ← ρ.U_add, neg_add_cancel, ρ.U_zero,
      ← ρ.V_add, neg_add_cancel, ρ.V_zero, ← Complex.exp_add, ← Complex.exp_add]
    have h0 : I * ((-a : ℝ) : ℂ) * ((-b : ℝ) : ℂ) / 2 + I * (a : ℂ) * (b : ℂ) / 2 +
        I * (a : ℂ) * ((-b : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, one_smul]
  right_inv v := by
    simp only [map_smul, smul_smul]
    rw [ρ.V_U (-a) b, map_smul, smul_smul, ← ρ.U_add, add_neg_cancel, ρ.U_zero,
      ← ρ.V_add, add_neg_cancel, ρ.V_zero, ← Complex.exp_add, ← Complex.exp_add]
    have h0 : I * (a : ℂ) * (b : ℂ) / 2 + I * ((-a : ℝ) : ℂ) * ((-b : ℝ) : ℂ) / 2 +
        I * ((-a : ℝ) : ℂ) * (b : ℂ) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, one_smul]
  norm_map' v := by
    change ‖Complex.exp (I * (a : ℂ) * (b : ℂ) / 2) • ρ.U a (ρ.V b v)‖ = ‖v‖
    have h1 : ‖Complex.exp (I * (a : ℂ) * (b : ℂ) / 2)‖ = 1 := by
      have heq : I * (a : ℂ) * (b : ℂ) / 2 = (((a * b / 2 : ℝ) : ℂ) * I) := by push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    rw [norm_smul, h1, one_mul, (ρ.U a).norm_map, (ρ.V b).norm_map]

lemma W_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (a b : ℝ) (v : H) :
    ρ.W a b v = Complex.exp (I * (a : ℂ) * (b : ℂ) / 2) • ρ.U a (ρ.V b v) :=
  rfl

@[simp]
lemma W_zero_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (v : H) : ρ.W 0 0 v = v := by
  simp [W_apply, ρ.V_zero, ρ.U_zero]

@[simp]
lemma W_zero_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (a : ℝ) (v : H) : ρ.W a 0 v = ρ.U a v := by
  simp [W_apply, ρ.V_zero]

@[simp]
lemma W_zero_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (b : ℝ) (v : H) : ρ.W 0 b v = ρ.V b v := by
  simp [W_apply, ρ.U_zero]

/-- **Weyl multiplication law:**
$W(a, b) W(c, d) = e^{i(bc - ad)/2} W(a + c, b + d)$. -/
theorem W_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (a b c d : ℝ) (v : H) :
    ρ.W a b (ρ.W c d v) =
      Complex.exp (I * (((b * c - a * d : ℝ) : ℂ) / 2)) • ρ.W (a + c) (b + d) v := by
  simp only [W_apply, map_smul, smul_smul]
  rw [ρ.V_U c b, map_smul, smul_smul, ← ρ.U_add, ← ρ.V_add,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Inverse of `W a b` is `W (-a) (-b)`. -/
lemma W_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (a b : ℝ) (v : H) : (ρ.W a b).symm v = ρ.W (-a) (-b) v :=
  rfl

/-- Adjoint identity for `W`: $\langle u, W(a, b) v \rangle = \langle W(-a, -b) u, v \rangle$. -/
lemma inner_W_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (a b : ℝ) (u v : H) :
    ⟪u, ρ.W a b v⟫_ℂ = ⟪ρ.W (-a) (-b) u, v⟫_ℂ := by
  rw [← (ρ.W a b).symm.inner_map_map, (ρ.W a b).symm_apply_apply, W_symm]

/-- Adjoint identity moving `W` from the left slot to the right slot. -/
lemma inner_W_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (a b : ℝ) (u v : H) :
    ⟪ρ.W a b u, v⟫_ℂ = ⟪u, ρ.W (-a) (-b) v⟫_ℂ := by
  simpa using (ρ.inner_W_right (-a) (-b) u v).symm

/-- Conjugation identity for `W`:
$W(x, y) W(a, b) W(-x, -y) = e^{i(ay - bx)} W(a, b)$. -/
lemma W_conj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (x y a b : ℝ) (v : H) :
    ρ.W x y (ρ.W a b (ρ.W (-x) (-y) v)) =
      Complex.exp (I * ((a * y - b * x : ℝ) : ℂ)) • ρ.W a b v := by
  rw [ρ.W_mul a b, map_smul, ρ.W_mul, smul_smul, ← Complex.exp_add]
  have ha : x + (a + -x) = a := by ring
  have hb : y + (b + -y) = b := by ring
  rw [ha, hb]
  congr 2
  push_cast
  ring

/-- Joint strong continuity of $(a, b) \mapsto W(a, b) v$. -/
lemma continuous_W {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (v : H) : Continuous (fun p : ℝ × ℝ => ρ.W p.1 p.2 v) := by
  have h : Continuous fun q : H × ℝ => ρ.U q.2 q.1 :=
    continuous_prod_of_continuous_lipschitzWith _ 1 ρ.continuous_U fun a => (ρ.U a).lipschitzWith
  have hexp : Continuous (fun p : ℝ × ℝ => Complex.exp (I * (p.1 : ℂ) * (p.2 : ℂ) / 2)) := by
    fun_prop
  exact hexp.smul (h.comp (((ρ.continuous_V v).comp continuous_snd).prodMk continuous_fst))

/-- **Irreducibility of a Weyl representation.** `ρ` is irreducible if the only closed complex
subspaces of `H` invariant under all Weyl operators `W a b` are `⊥` and `⊤`. -/
def IsIrreducible {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) : Prop :=
  ∀ K : Submodule ℂ H, IsClosed (K : Set H) →
    (∀ a b : ℝ, ∀ v ∈ K, ρ.W a b v ∈ K) → K = ⊥ ∨ K = ⊤

/-!

## B. The von Neumann Gaussian projection $P_0$

-/

/-- Integrability of the real Gaussian weight $e^{-(a^2 + b^2)/4}$ on
$\mathbb{R} \times \mathbb{R}$. -/
private lemma integrable_gaussian_2d :
    Integrable (fun p : ℝ × ℝ => Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4)) (volume.prod volume) := by
  have h1 : Integrable (fun x : ℝ => Real.exp (-(1 / 4 : ℝ) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have heq : (fun p : ℝ × ℝ => Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4)) =
      fun p : ℝ × ℝ => Real.exp (-(1 / 4 : ℝ) * p.1 ^ 2) * Real.exp (-(1 / 4 : ℝ) * p.2 ^ 2) := by
    funext ⟨a, b⟩
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq]
  exact h1.mul_prod h1

private lemma integrable_W_gaussian {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (v : H) :
    Integrable (fun p : ℝ × ℝ => (Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) : ℂ) • ρ.W p.1 p.2 v)
      (volume.prod volume) := by
  refine (integrable_gaussian_2d.mul_const ‖v‖).mono' ?_ ?_
  · have hcont : Continuous
        (fun p : ℝ × ℝ => (Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) : ℂ) • ρ.W p.1 p.2 v) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ =>
        (Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) : ℂ)).smul (ρ.continuous_W v)
    exact hcont.aestronglyMeasurable
  · refine Eventually.of_forall fun p => ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      (ρ.W p.1 p.2).norm_map]

/-- **The von Neumann Gaussian projection** for a Weyl representation `ρ`:
$$
P_0 v = \frac{1}{2\pi} \iint_{\mathbb{R}^2} e^{-(a^2 + b^2)/4}\, W(a, b)\, v\, da\, db.
$$ -/
noncomputable def proj0 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (v : H) : H :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ •
    ∫ p : ℝ × ℝ, (Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) : ℂ) • ρ.W p.1 p.2 v ∂(volume.prod volume)

lemma proj0_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (u v : H) : ρ.proj0 (u + v) = ρ.proj0 u + ρ.proj0 v := by
  unfold proj0
  have h := integral_add (ρ.integrable_W_gaussian u) (ρ.integrable_W_gaussian v)
  simp only [map_add, smul_add] at h ⊢
  rw [h, smul_add]

lemma proj0_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (c : ℂ) (v : H) : ρ.proj0 (c • v) = c • ρ.proj0 v := by
  unfold proj0
  simp only [map_smul, smul_comm _ c]
  rw [integral_smul, smul_comm]

private lemma integrable_inner_W {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (u v : H) :
    Integrable (fun p : ℝ × ℝ => (Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) : ℂ) * ⟪u, ρ.W p.1 p.2 v⟫_ℂ)
      (volume.prod volume) := by
  simpa only [innerSL_apply_apply, inner_smul_right] using
    (innerSL ℂ u).integrable_comp (ρ.integrable_W_gaussian v)

lemma inner_proj0_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (u v : H) :
    ⟪u, ρ.proj0 v⟫_ℂ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ p : ℝ × ℝ, (Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) : ℂ) * ⟪u, ρ.W p.1 p.2 v⟫_ℂ
        ∂(volume.prod volume) := by
  unfold proj0
  rw [inner_smul_right]
  congr 1
  have h := (innerSL ℂ u).integral_comp_comm (ρ.integrable_W_gaussian v)
  simp only [innerSL_apply_apply, inner_smul_right] at h
  exact h.symm

/-- `proj0` is symmetric: $\langle u, P_0 v \rangle = \langle P_0 u, v \rangle$. -/
lemma inner_proj0_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (u v : H) : ⟪ρ.proj0 u, v⟫_ℂ = ⟪u, ρ.proj0 v⟫_ℂ := by
  rw [← inner_conj_symm, ρ.inner_proj0_right v u, ρ.inner_proj0_right u v, map_mul,
    map_inv₀, Complex.conj_ofReal, ← integral_conj, ← integral_neg_eq_self]
  congr 1
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [map_mul, Complex.conj_ofReal, inner_conj_symm, ρ.inner_W_left, Prod.fst_neg,
    Prod.snd_neg, neg_neg, neg_sq]

/-- One-dimensional Gaussian integral: for real $b > 0$ and complex $\beta, \gamma$, the integral
of $e^{-b x^2 + \beta x + \gamma}$ over $\mathbb{R}$ is
$\sqrt{\pi / b}\, e^{\gamma + \beta^2 / (4b)}$. -/
private lemma integral_gaussian_quadratic {b : ℝ} (hb : 0 < b) (β γ : ℂ) :
    ∫ x : ℝ, Complex.exp (-(b : ℂ) * (x : ℂ) ^ 2 + β * x + γ) =
      Real.sqrt (Real.pi / b) * Complex.exp (γ + β ^ 2 / (4 * b)) := by
  rw [integral_cexp_quadratic (by simpa using hb), Real.sqrt_eq_rpow,
    Complex.ofReal_cpow (by positivity)]
  push_cast
  congr 2 <;> ring

/-- **Fundamental von Neumann projection identity:**
$$
P_0 W(c, d) P_0 = e^{-(c^2 + d^2)/4} P_0
$$
for all $c, d \in \mathbb{R}$. -/
theorem proj0_W_proj0 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (c d : ℝ) (v : H) :
    ρ.proj0 (ρ.W c d (ρ.proj0 v)) =
      (Real.exp (-(c ^ 2 + d ^ 2) / 4) : ℂ) • ρ.proj0 v := by
  refine ext_inner_left ℂ fun u => ?_
  let F (p r : ℝ × ℝ) : ℂ :=
    Complex.exp (-(p.1 ^ 2 + p.2 ^ 2 + (r.1 - c - p.1) ^ 2 + (r.2 - d - p.2) ^ 2 : ℝ) / 4 +
      I * (p.2 * (r.1 + c) - p.1 * (r.2 + d) + (d * r.1 - c * r.2) : ℝ) / 2) * ⟪u, ρ.W r.1 r.2 v⟫_ℂ
  -- the outer integrand as an integral over `r`, the inner variable shifted by `(c + p.1, d + p.2)`
  have h1 (p : ℝ × ℝ) : (Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) : ℂ) *
      ⟪u, ρ.W p.1 p.2 (ρ.W c d (ρ.proj0 v))⟫_ℂ =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ r, F p r ∂(volume.prod volume) := by
    rw [ρ.inner_W_right, ρ.inner_W_right, ρ.inner_proj0_right,
      ← integral_sub_right_eq_self _ (c + p.1, d + p.2), mul_left_comm, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (.of_forall fun r => ?_)
    dsimp only [F, Prod.fst_sub, Prod.snd_sub]
    rw [← ρ.inner_W_right, ← ρ.inner_W_right, ρ.W_mul c d, map_smul, ρ.W_mul, smul_smul,
      ← Complex.exp_add, inner_smul_right, show p.1 + (c + (r.1 - (c + p.1))) = r.1 by ring,
      show p.2 + (d + (r.2 - (d + p.2))) = r.2 by ring, ← mul_assoc, ← mul_assoc,
      Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  -- the double integrand is dominated by a convolution integrand of two Gaussians
  have hF : Integrable (Function.uncurry F) ((volume.prod volume).prod (volume.prod volume)) := by
    have h := ((integrable_gaussian_2d.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
      (integrable_gaussian_2d.comp_sub_right (c, d))).mul_const (‖u‖ * ‖v‖)).swap
    refine h.mono' ?_ (.of_forall fun ⟨p, r⟩ => ?_)
    · exact (Continuous.mul (by fun_prop) (continuous_const.inner
        ((ρ.continuous_W v).comp continuous_snd))).aestronglyMeasurable
    · simp only [Function.uncurry, F, norm_mul, Complex.norm_exp, Function.comp_apply, Prod.swap,
        ContinuousLinearMap.mul_apply', ← Real.exp_add]
      gcongr
      · refine le_of_eq ?_
        simp only [Complex.add_re, Complex.neg_re, Complex.div_ofNat_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Prod.fst_sub,
          Prod.snd_sub]
        ring
      · exact (norm_inner_le_norm _ _).trans_eq (by rw [(ρ.W r.1 r.2).norm_map])
  -- the integral over `p` is a product of two Gaussian integrals
  have h2 (r : ℝ × ℝ) : ∫ p, F p r ∂(volume.prod volume) =
      ((2 * Real.pi : ℝ) : ℂ) * (Real.exp (-(c ^ 2 + d ^ 2) / 4) : ℂ) *
        ((Real.exp (-(r.1 ^ 2 + r.2 ^ 2) / 4) : ℂ) * ⟪u, ρ.W r.1 r.2 v⟫_ℂ) := by
    let β₁ : ℂ := ((r.1 - c : ℝ) - I * (r.2 + d : ℝ)) / 2
    let β₂ : ℂ := ((r.2 - d : ℝ) + I * (r.1 + c : ℝ)) / 2
    let γ : ℂ := -((r.1 - c) ^ 2 + (r.2 - d) ^ 2 : ℝ) / 4 + I * (d * r.1 - c * r.2 : ℝ) / 2
    have h (p : ℝ × ℝ) : F p r = Complex.exp (-(1 / 2 : ℝ) * (p.1 : ℂ) ^ 2 + β₁ * p.1 + γ) *
        Complex.exp (-(1 / 2 : ℝ) * (p.2 : ℂ) ^ 2 + β₂ * p.2 + 0) * ⟪u, ρ.W r.1 r.2 v⟫_ℂ := by
      rw [← Complex.exp_add]
      dsimp only [F, β₁, β₂, γ]
      congr 2
      push_cast
      ring
    have h' : (Real.sqrt (Real.pi / (1 / 2)) : ℂ) * (Real.sqrt (Real.pi / (1 / 2)) : ℂ) =
        ((2 * Real.pi : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      congr 1
      ring
    simp only [h]
    rw [integral_mul_const, integral_prod_mul (fun x : ℝ =>
      Complex.exp (-(1 / 2 : ℝ) * (x : ℂ) ^ 2 + β₁ * x + γ)) (fun x : ℝ =>
      Complex.exp (-(1 / 2 : ℝ) * (x : ℂ) ^ 2 + β₂ * x + 0)), integral_gaussian_quadratic
      (by norm_num), integral_gaussian_quadratic (by norm_num), mul_mul_mul_comm, h',
      ← Complex.exp_add, mul_assoc, mul_assoc, Complex.ofReal_exp, Complex.ofReal_exp,
      ← mul_assoc (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
    congr 3
    dsimp only [β₁, β₂, γ]
    push_cast
    linear_combination (((r.2 : ℂ) + d) ^ 2 / 8 + ((r.1 : ℂ) + c) ^ 2 / 8) * I_sq
  rw [ρ.inner_proj0_right, inner_smul_right, ρ.inner_proj0_right]
  simp only [h1]
  rw [integral_const_mul, integral_integral_swap hF]
  simp only [h2]
  rw [integral_const_mul]
  have hpi0 : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp

/-- `proj0` is idempotent: $P_0^2 = P_0$. -/
theorem proj0_idem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (v : H) : ρ.proj0 (ρ.proj0 v) = ρ.proj0 v := by
  have h := ρ.proj0_W_proj0 0 0 v
  simp only [ρ.W_zero_zero, zero_pow two_ne_zero, add_zero, neg_zero, zero_div,
    Real.exp_zero, Complex.ofReal_one, one_smul] at h
  exact h

/-- If $P_0 u = u$ and $P_0 v = v$, then
$\langle u, W(a, b) v \rangle = e^{-(a^2 + b^2)/4} \langle u, v \rangle$ for all real $a, b$. -/
private lemma inner_W_of_proj0_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) {u v : H} (hu : ρ.proj0 u = u) (hv : ρ.proj0 v = v)
    (a b : ℝ) : ⟪u, ρ.W a b v⟫_ℂ = (Real.exp (-(a ^ 2 + b ^ 2) / 4) : ℂ) * ⟪u, v⟫_ℂ := by
  have h := congrArg (inner ℂ u) (ρ.proj0_W_proj0 a b v)
  rwa [hv, ← ρ.inner_proj0_symm, hu, inner_smul_right] at h

/-- A continuous integrable function $f : \mathbb{R} \to \mathbb{C}$ with
$\int_{\mathbb{R}} e^{i t x} f(x)\, dx = 0$ for every real $t$ is zero, by Fourier inversion. -/
private lemma eq_zero_of_integral_exp {f : ℝ → ℂ} (hc : Continuous f) (hf : Integrable f)
    (h : ∀ t : ℝ, ∫ x : ℝ, Complex.exp (I * (t * x : ℝ)) * f x = 0) : f = 0 := by
  have hF : 𝓕 f = 0 := by
    funext ξ
    rw [Real.fourier_eq', Pi.zero_apply, ← h (-2 * Real.pi * ξ)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    congr 2
    push_cast
    ring
  rw [← hc.fourierInv_fourier_eq hf (by rw [hF]; exact integrable_zero _ _ _), hF]
  funext x
  simp [Real.fourierInv_eq]

/-- For every $v \ne 0$ there are real $x, y$ with $P_0 W(x, y) v \ne 0$. -/
private lemma exists_proj0_W_ne_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) {v : H} (hv : v ≠ 0) :
    ∃ x y : ℝ, ρ.proj0 (ρ.W x y v) ≠ 0 := by
  by_contra! h
  let f (p : ℝ × ℝ) : ℂ := (Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) : ℂ) * ⟪v, ρ.W p.1 p.2 v⟫_ℂ
  have hfc : Continuous f :=
    Continuous.mul (by fun_prop) (continuous_const.inner (ρ.continuous_W v))
  have hexp (x : ℝ) : ‖Complex.exp (I * x)‖ = 1 := by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hbound (p : ℝ × ℝ) : ‖f p‖ ≤ Real.exp (-(1 / 4 : ℝ) * p.2 ^ 2) * (‖v‖ * ‖v‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    gcongr
    · nlinarith [sq_nonneg p.1]
    · exact (norm_inner_le_norm _ _).trans_eq (by rw [(ρ.W p.1 p.2).norm_map])
  have hg : Integrable (fun b : ℝ => Real.exp (-(1 / 4 : ℝ) * b ^ 2) * (‖v‖ * ‖v‖)) :=
    (integrable_exp_neg_mul_sq (by norm_num)).mul_const _
  -- inversion in the first variable
  have h1 (t : ℝ) : (fun a : ℝ => ∫ b : ℝ, Complex.exp (I * (t * b : ℝ)) * f (a, b)) = 0 := by
    have hint : Integrable (fun p : ℝ × ℝ => Complex.exp (I * (t * p.2 : ℝ)) * f p)
        (volume.prod volume) :=
      (ρ.integrable_inner_W v v).norm.mono' (by fun_prop) (.of_forall fun p => by
        rw [norm_mul, hexp, one_mul])
    refine eq_zero_of_integral_exp ?_ hint.integral_prod_left fun s => ?_
    · refine continuous_of_dominated (fun a => by fun_prop) (fun a => .of_forall fun b => ?_) hg
        (.of_forall fun b => by fun_prop)
      rw [norm_mul, hexp, one_mul]
      exact hbound (a, b)
    · have h2 := ρ.inner_proj0_right (ρ.W t (-s) v) (ρ.W t (-s) v)
      rw [h, inner_zero_right, eq_comm, mul_eq_zero, or_iff_right (inv_ne_zero
        (Complex.ofReal_ne_zero.mpr (by positivity))), integral_prod _ (ρ.integrable_inner_W _ _)]
        at h2
      rw [← h2]
      refine integral_congr_ae (.of_forall fun a => ?_)
      simp only [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun b => ?_)
      have h3 := ρ.W_conj (-t) s a b v
      rw [neg_neg] at h3
      simp only [f, ρ.inner_W_left, neg_neg, h3, inner_smul_right]
      rw [mul_left_comm (Real.exp _ : ℂ), ← mul_assoc (Complex.exp _), ← Complex.exp_add]
      congr 2
      push_cast
      ring
  -- inversion in the second variable
  have h2 := congrFun (eq_zero_of_integral_exp (f := fun b => f (0, b)) (by fun_prop)
    (hg.mono' (by fun_prop) (.of_forall fun b => hbound (0, b))) fun t => congrFun (h1 t) 0) 0
  exact hv (by simpa [f, ρ.U_zero] using h2)

/-- **Non-vanishing of the von Neumann projection:** if $H$ is nontrivial, then there exists
$v \in H$ with $P_0 v \ne 0$. Proved by iterated 1D Fourier inversion on
$f_{u,v}(a, b) = e^{-(a^2+b^2)/4} \langle u, W(a, b) v \rangle$. -/
theorem exists_proj0_ne_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) [Nontrivial H] : ∃ v : H, ρ.proj0 v ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  obtain ⟨x, y, h⟩ := ρ.exists_proj0_W_ne_zero hv
  exact ⟨_, h⟩

end WeylRep

/-!

## C. The Schrödinger Weyl representation on $L^2(\mathbb{R}, \mathbb{C})$

-/

/-- The one-dimensional wave-mechanics Hilbert space $L^2(\mathbb{R}, \mathbb{C})$. -/
noncomputable abbrev WaveL2 := Lp (α := ℝ) ℂ 2 (volume : Measure ℝ)

lemma memLp_phaseMul (a : ℝ) (ψ : WaveL2) :
    MemLp (fun x : ℝ => Complex.exp (I * (a : ℂ) * (x : ℂ)) * ψ x) 2 volume := by
  refine (Lp.memLp ψ).norm.mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact (by fun_prop : Continuous fun x : ℝ =>
      Complex.exp (I * (a : ℂ) * (x : ℂ))).aestronglyMeasurable.mul (Lp.aestronglyMeasurable ψ)
  · rw [norm_mul]
    have h1 : ‖Complex.exp (I * (a : ℂ) * (x : ℂ))‖ = 1 := by
      have : I * (a : ℂ) * (x : ℂ) = (((a * x : ℝ) : ℂ) * I) := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [h1, one_mul]

/-- The Schrödinger position-exponent unitary $(U_S(a)\psi)(x) = e^{iax}\psi(x)$ on
$L^2(\mathbb{R})$. -/
noncomputable def schrodingerU (a : ℝ) : WaveL2 ≃ₗᵢ[ℂ] WaveL2 where
  toFun ψ := (memLp_phaseMul a ψ).toLp _
  invFun ψ := (memLp_phaseMul (-a) ψ).toLp _
  map_add' φ ψ := by
    refine Lp.ext_iff.mpr ?_
    filter_upwards [(memLp_phaseMul a (φ + ψ)).coeFn_toLp,
      Lp.coeFn_add ((memLp_phaseMul a φ).toLp _) ((memLp_phaseMul a ψ).toLp _),
      (memLp_phaseMul a φ).coeFn_toLp, (memLp_phaseMul a ψ).coeFn_toLp,
      Lp.coeFn_add φ ψ] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
  map_smul' c ψ := by
    refine Lp.ext_iff.mpr ?_
    filter_upwards [(memLp_phaseMul a (c • ψ)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_phaseMul a ψ).toLp _),
      (memLp_phaseMul a ψ).coeFn_toLp, Lp.coeFn_smul c ψ] with x h1 h2 h3 h4
    simp only [RingHom.id_apply]
    rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
  left_inv ψ := by
    refine Lp.ext_iff.mpr ?_
    filter_upwards [(memLp_phaseMul (-a) ((memLp_phaseMul a ψ).toLp _)).coeFn_toLp,
      (memLp_phaseMul a ψ).coeFn_toLp] with x h1 h2
    rw [h1, h2, ← mul_assoc, ← Complex.exp_add]
    have h0 : I * ((-a : ℝ) : ℂ) * (x : ℂ) + I * (a : ℂ) * (x : ℂ) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, one_mul]
  right_inv ψ := by
    refine Lp.ext_iff.mpr ?_
    filter_upwards [(memLp_phaseMul a ((memLp_phaseMul (-a) ψ).toLp _)).coeFn_toLp,
      (memLp_phaseMul (-a) ψ).coeFn_toLp] with x h1 h2
    rw [h1, h2, ← mul_assoc, ← Complex.exp_add]
    have h0 : I * (a : ℂ) * (x : ℂ) + I * ((-a : ℝ) : ℂ) * (x : ℂ) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, one_mul]
  norm_map' ψ := by
    change ‖(memLp_phaseMul a ψ).toLp _‖ = ‖ψ‖
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    rw [eLpNorm_congr_ae (memLp_phaseMul a ψ).coeFn_toLp]
    refine eLpNorm_congr_norm_ae (memLp_phaseMul a ψ).aestronglyMeasurable
      (Lp.aestronglyMeasurable ψ) (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    have h1 : ‖Complex.exp (I * (a : ℂ) * (x : ℂ))‖ = 1 := by
      have : I * (a : ℂ) * (x : ℂ) = (((a * x : ℝ) : ℂ) * I) := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [h1, one_mul]

lemma schrodingerU_ae (a : ℝ) (ψ : WaveL2) :
    (schrodingerU a ψ : ℝ → ℂ) =ᵐ[volume] fun x => Complex.exp (I * (a : ℂ) * (x : ℂ)) * ψ x :=
  (memLp_phaseMul a ψ).coeFn_toLp

/-- The Schrödinger translation unitary $(V_S(b)\psi)(x) = \psi(x + b)$ on $L^2(\mathbb{R})$. -/
noncomputable def schrodingerV (b : ℝ) : WaveL2 ≃ₗᵢ[ℂ] WaveL2 where
  toFun := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ (fun x : ℝ => x + b)
    (measurePreserving_add_right volume b)
  invFun := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ (fun x : ℝ => x + (-b))
    (measurePreserving_add_right volume (-b))
  map_add' φ ψ := (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ (fun x : ℝ => x + b)
    (measurePreserving_add_right volume b)).map_add φ ψ
  map_smul' c ψ := (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ (fun x : ℝ => x + b)
    (measurePreserving_add_right volume b)).map_smul c ψ
  left_inv ψ := by
    refine Lp.ext_iff.mpr ?_
    have h1 := Lp.coeFn_compMeasurePreserving ψ (measurePreserving_add_right volume b)
    have h2 := Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving (fun x : ℝ => x + b) (measurePreserving_add_right volume b) ψ)
      (measurePreserving_add_right volume (-b))
    have h1' := (measurePreserving_add_right volume (-b)).quasiMeasurePreserving.ae_eq_comp h1
    filter_upwards [h2, h1'] with x hx2 hx1
    change (Lp.compMeasurePreserving (fun x : ℝ => x + (-b)) _
      (Lp.compMeasurePreserving (fun x : ℝ => x + b) _ ψ)) x = ψ x
    rw [hx2, hx1]
    simp
  right_inv ψ := by
    refine Lp.ext_iff.mpr ?_
    have h1 := Lp.coeFn_compMeasurePreserving ψ (measurePreserving_add_right volume (-b))
    have h2 := Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving (fun x : ℝ => x + (-b))
        (measurePreserving_add_right volume (-b)) ψ)
      (measurePreserving_add_right volume b)
    have h1' := (measurePreserving_add_right volume b).quasiMeasurePreserving.ae_eq_comp h1
    filter_upwards [h2, h1'] with x hx2 hx1
    change (Lp.compMeasurePreserving (fun x : ℝ => x + b) _
      (Lp.compMeasurePreserving (fun x : ℝ => x + (-b)) _ ψ)) x = ψ x
    rw [hx2, hx1]
    simp
  norm_map' ψ := (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ (fun x : ℝ => x + b)
    (measurePreserving_add_right volume b)).norm_map ψ

lemma schrodingerV_ae (b : ℝ) (ψ : WaveL2) :
    (schrodingerV b ψ : ℝ → ℂ) =ᵐ[volume] fun x => ψ (x + b) :=
  Lp.coeFn_compMeasurePreserving ψ (measurePreserving_add_right volume b)

private lemma norm_sq_WaveL2 (ψ : WaveL2) : ‖ψ‖ ^ 2 = ∫ x : ℝ, ‖ψ x‖ ^ 2 ∂volume := by
  have h : ⟪ψ, ψ⟫_ℂ = ∫ x : ℝ, ⟪ψ x, ψ x⟫_ℂ ∂volume := L2.inner_def ψ ψ
  have h1 : (⟪ψ, ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [← h1, h]
  have hint : Integrable (fun x : ℝ => ⟪ψ x, ψ x⟫_ℂ) volume := L2.integrable_inner ψ ψ
  change Complex.reCLM (∫ x : ℝ, ⟪ψ x, ψ x⟫_ℂ ∂volume) = _
  rw [← Complex.reCLM.integral_comp_comm hint]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change (⟪ψ x, ψ x⟫_ℂ).re = ‖ψ x‖ ^ 2
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

lemma continuous_schrodingerU (ψ : WaveL2) :
    Continuous (fun a : ℝ => schrodingerU a ψ) := by
  refine continuous_iff_continuousAt.2 fun a₀ => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hψ : Integrable (fun x : ℝ => ‖ψ x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ψ)).mp (Lp.memLp ψ)
  let e (a x : ℝ) : ℂ := Complex.exp (I * (a : ℂ) * (x : ℂ))
  have he (a x : ℝ) : ‖e a x‖ = 1 := by
    rw [show e a x = Complex.exp ((a * x : ℝ) * I) by dsimp only [e]; push_cast; ring_nf,
      Complex.norm_exp_ofReal_mul_I]
  have hg : Continuous fun a : ℝ => ∫ x : ℝ, ‖e a x - e a₀ x‖ ^ 2 * ‖ψ x‖ ^ 2 := by
    refine continuous_of_dominated (bound := fun x => 2 ^ 2 * ‖ψ x‖ ^ 2) (fun a => ?_)
      (fun a => .of_forall fun x => ?_) (hψ.const_mul _) (.of_forall fun x => by fun_prop)
    · exact (by fun_prop : Continuous fun x => ‖e a x - e a₀ x‖ ^ 2).aestronglyMeasurable.mul
        hψ.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      gcongr
      exact (norm_sub_le _ _).trans_eq (by rw [he, he, one_add_one_eq_two])
  have h := (hg.tendsto a₀).sqrt
  simp only [sub_self, norm_zero, zero_pow two_ne_zero, zero_mul, integral_zero,
    Real.sqrt_zero] at h
  refine h.congr fun a => ?_
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (norm_nonneg _), ← sq, norm_sq_WaveL2]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (schrodingerU a ψ) (schrodingerU a₀ ψ),
    schrodingerU_ae a ψ, schrodingerU_ae a₀ ψ] with x hs h1 h2
  rw [hs, Pi.sub_apply, h1, h2, ← sub_mul, norm_mul, mul_pow]

lemma continuous_schrodingerV (ψ : WaveL2) :
    Continuous (fun b : ℝ => schrodingerV b ψ) := by
  let g : C(ℝ × ℝ, ℝ) := ⟨fun p => p.2 + p.1, by fun_prop⟩
  exact continuous_const.compMeasurePreservingLp g.curry.continuous
    (fun b => measurePreserving_add_right volume b) (by simp)

/-- **The Schrödinger Weyl representation on $L^2(\mathbb{R}, \mathbb{C})$** (wave mechanics):
$(U_S(a)\psi)(x) = e^{iax}\psi(x)$ and $(V_S(b)\psi)(x) = \psi(x + b)$. -/
noncomputable def schrodingerWeylRep : WeylRep WaveL2 where
  U := schrodingerU
  V := schrodingerV
  U_zero ψ := by
    refine Lp.ext_iff.mpr ?_
    filter_upwards [schrodingerU_ae 0 ψ] with x hx
    simp [hx]
  U_add a b ψ := by
    refine Lp.ext_iff.mpr ?_
    filter_upwards [schrodingerU_ae (a + b) ψ, schrodingerU_ae a (schrodingerU b ψ),
      schrodingerU_ae b ψ] with x h1 h2 h3
    rw [h1, h2, h3, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  V_zero ψ := by
    refine Lp.ext_iff.mpr ?_
    filter_upwards [schrodingerV_ae 0 ψ] with x hx
    simp [hx]
  V_add a b ψ := by
    refine Lp.ext_iff.mpr ?_
    have h3 := (measurePreserving_add_right volume a).quasiMeasurePreserving.ae_eq_comp
      (schrodingerV_ae b ψ)
    filter_upwards [schrodingerV_ae (a + b) ψ, schrodingerV_ae a (schrodingerV b ψ), h3]
      with x h1 h2 h3'
    simp only [Function.comp_apply] at h3'
    rw [h1, h2, h3']
    simp [add_assoc]
  continuous_U := continuous_schrodingerU
  continuous_V := continuous_schrodingerV
  weyl_ccr a b ψ := by
    refine Lp.ext_iff.mpr ?_
    have h4 := (measurePreserving_add_right volume b).quasiMeasurePreserving.ae_eq_comp
      (schrodingerU_ae a ψ)
    filter_upwards [schrodingerU_ae a (schrodingerV b ψ), schrodingerV_ae b ψ,
      Lp.coeFn_smul (Complex.exp (-I * (a : ℂ) * (b : ℂ))) (schrodingerV b (schrodingerU a ψ)),
      schrodingerV_ae b (schrodingerU a ψ), h4] with x h1 h2 h3 h5 h6
    simp only [Function.comp_apply] at h6
    rw [h1, h2, h3, Pi.smul_apply, smul_eq_mul, h5, h6, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- The normalized ground-state Gaussian $\psi_0(x) = \pi^{-1/4} e^{-x^2/2}$ is square-integrable
on $\mathbb{R}$. -/
lemma memLp_groundGaussian :
    MemLp (fun x : ℝ => ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
      (Real.exp (-x ^ 2 / 2) : ℂ)) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop : Continuous fun x : ℝ =>
    ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * (Real.exp (-x ^ 2 / 2) : ℂ)).aestronglyMeasurable]
  have h1 : Integrable (fun x : ℝ => Real.exp (-(1 : ℝ) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq zero_lt_one
  refine (h1.const_mul ((Real.pi ^ (-(1 / 4 : ℝ))) ^ 2)).congr (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, sq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
  congr 2
  ring

/-- The normalized Gaussian ground state $\psi_0 \in L^2(\mathbb{R}, \mathbb{C})$. -/
noncomputable def groundGaussian : WaveL2 :=
  memLp_groundGaussian.toLp _

lemma groundGaussian_ae :
    (groundGaussian : ℝ → ℂ) =ᵐ[volume] fun x =>
      ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * (Real.exp (-x ^ 2 / 2) : ℂ) :=
  memLp_groundGaussian.coeFn_toLp

/-- **Gaussian matrix element of the Schrödinger Weyl operators:**
$\langle \psi_0, W_S(a, b)\psi_0 \rangle = e^{-(a^2 + b^2)/4}$. -/
theorem inner_groundGaussian_W (a b : ℝ) :
    ⟪groundGaussian, schrodingerWeylRep.W a b groundGaussian⟫_ℂ =
      (Real.exp (-(a ^ 2 + b ^ 2) / 4) : ℂ) := by
  let C : ℂ := ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)
  have h1 := (measurePreserving_add_right volume b).quasiMeasurePreserving.ae_eq_comp
    groundGaussian_ae
  have h : ∫ x : ℝ, ⟪groundGaussian x, (schrodingerWeylRep.W a b groundGaussian) x⟫_ℂ =
      ∫ x : ℝ, C * C * Complex.exp (-(1 : ℝ) * (x : ℂ) ^ 2 + (-(b : ℂ) + I * a) * x +
        (-(b : ℂ) ^ 2 / 2 + I * a * b / 2)) := by
    refine integral_congr_ae ?_
    filter_upwards [groundGaussian_ae,
      Lp.coeFn_smul (Complex.exp (I * (a : ℂ) * (b : ℂ) / 2))
        (schrodingerU a (schrodingerV b groundGaussian)),
      schrodingerU_ae a (schrodingerV b groundGaussian),
      schrodingerV_ae b groundGaussian, h1] with x hg0 hsm hU hV hg1
    change ⟪groundGaussian x, (Complex.exp (I * (a : ℂ) * (b : ℂ) / 2) •
      schrodingerU a (schrodingerV b groundGaussian)) x⟫_ℂ = _
    simp only [Function.comp_apply] at hg1
    rw [RCLike.inner_apply', hsm, Pi.smul_apply, smul_eq_mul, hU, hV, hg1, hg0, map_mul,
      Complex.conj_ofReal, Complex.conj_ofReal, mul_left_comm _ (C : ℂ), mul_left_comm _ (C : ℂ),
      mul_mul_mul_comm, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hC : C * C * Real.sqrt (Real.pi / 1) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.sqrt_eq_rpow, div_one,
      ← Real.rpow_add Real.pi_pos, ← Real.rpow_add Real.pi_pos]
    norm_num
  rw [L2.inner_def, h, integral_const_mul, WeylRep.integral_gaussian_quadratic one_pos,
    ← mul_assoc, hC, one_mul, Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination ((a : ℂ) ^ 2 / 4) * I_sq

/-- The ground Gaussian is a unit vector in $L^2(\mathbb{R})$. -/
lemma norm_groundGaussian : ‖groundGaussian‖ = 1 := by
  have h := inner_groundGaussian_W 0 0
  simp only [schrodingerWeylRep.W_zero_zero, zero_pow two_ne_zero, add_zero, neg_zero, zero_div,
    Real.exp_zero, Complex.ofReal_one, inner_self_eq_norm_sq_to_K] at h
  have hsq : ‖groundGaussian‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using h)
  nlinarith [norm_nonneg groundGaussian]

/-- $L^2(\mathbb{R}, \mathbb{C})$ is nontrivial, witnessed by the unit vector `groundGaussian`. -/
lemma nontrivial_waveL2 : Nontrivial WaveL2 :=
  ⟨⟨groundGaussian, 0, fun h => by
    have h1 := norm_groundGaussian
    rw [h, norm_zero] at h1
    norm_num at h1⟩⟩

/-- If $g \in L^2(\mathbb{R}, \mathbb{C})$ satisfies $\langle W_S(a, b)\psi_0, g \rangle = 0$ for
all real $a, b$, then $g = 0$: the Fourier transform of $\psi_0 g$ vanishes, so $\psi_0 g = 0$
almost everywhere. -/
private lemma eq_zero_of_inner_W_groundGaussian {g : WaveL2}
    (hg : ∀ a b, ⟪schrodingerWeylRep.W a b groundGaussian, g⟫_ℂ = 0) : g = 0 := by
  let C : ℂ := ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)
  let f (x : ℝ) : ℂ := C * (Real.exp (-x ^ 2 / 2) : ℂ) * g x
  have hf : Integrable f volume := memLp_groundGaussian.integrable_mul (Lp.memLp g)
  have hFf : 𝓕 f = 0 := by
    funext ξ
    have h := hg (2 * Real.pi * ξ) 0
    rw [schrodingerWeylRep.W_zero_right, L2.inner_def] at h
    rw [Real.fourier_eq', Pi.zero_apply, ← h]
    refine integral_congr_ae ?_
    filter_upwards [schrodingerU_ae (2 * Real.pi * ξ) groundGaussian, groundGaussian_ae]
      with x hU hG
    change _ = ⟪schrodingerU (2 * Real.pi * ξ) groundGaussian x, g x⟫_ℂ
    simp only [RCLike.inner_apply', hU, hG, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      smul_eq_mul, f, C, ← mul_assoc]
    congr 4
    simp only [Complex.conj_I, conj_trivial]
    push_cast
    ring
  have h0 : ∀ᵐ x, f x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable fun φ hφ hφc => ?_
    let ψ : 𝓢(ℝ, ℂ) := (hφc.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hφ)
    have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (e := Real.fourierChar) (μ := volume) (ν := volume) (L := innerₗ ℝ)
      (f := f) (g := (𝓕⁻ ψ : 𝓢(ℝ, ℂ)))
      Real.continuous_fourierChar continuous_inner hf (𝓕⁻ ψ).integrable
    have h1 (x : ℝ) : 𝓕 ((𝓕⁻ ψ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x = φ x := by
      rw [← SchwartzMap.fourier_coe, FourierInvPair.fourier_fourierInv_eq]
      rfl
    rw [show (innerₗ ℝ).flip = innerₗ ℝ from LinearMap.ext₂ fun x y => real_inner_comm x y] at h
    change ∫ ξ, 𝓕 f ξ • _ = ∫ x, f x • 𝓕 ((𝓕⁻ ψ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x at h
    simpa [hFf, h1, mul_comm] using h.symm
  refine (Lp.eq_zero_iff_ae_eq_zero).2 ?_
  filter_upwards [h0] with x hx
  simpa [f, C, Real.pi_pos.ne', Real.rpow_eq_zero_iff_of_nonneg Real.pi_pos.le] using hx

/-- **Cyclicity of the ground Gaussian in the Schrödinger representation:** the Weyl orbit
$\{W_S(a, b)\psi_0 : a, b \in \mathbb{R}\}$ spans a dense subspace of
$L^2(\mathbb{R}, \mathbb{C})$. -/
theorem dense_span_W_groundGaussian :
    (Submodule.span ℂ
      (Set.range fun p : ℝ × ℝ => schrodingerWeylRep.W p.1 p.2 groundGaussian)).topologicalClosure =
      ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  exact fun g hg => eq_zero_of_inner_W_groundGaussian fun a b =>
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self (a, b))) hg

/-- The ground Gaussian is fixed by `schrodingerWeylRep.proj0`. -/
lemma proj0_groundGaussian : schrodingerWeylRep.proj0 groundGaussian = groundGaussian := by
  have h1 : ⟪groundGaussian, schrodingerWeylRep.proj0 groundGaussian⟫_ℂ = 1 := by
    rw [schrodingerWeylRep.inner_proj0_right]
    have h (p : ℝ × ℝ) : (Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) : ℂ) *
        ⟪groundGaussian, schrodingerWeylRep.W p.1 p.2 groundGaussian⟫_ℂ =
          ((Real.exp (-(1 / 2 : ℝ) * p.1 ^ 2) * Real.exp (-(1 / 2 : ℝ) * p.2 ^ 2) : ℝ) : ℂ) := by
      rw [inner_groundGaussian_W, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    simp only [h]
    rw [integral_complex_ofReal, integral_prod_mul (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2))
      (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)), integral_gaussian,
      Real.mul_self_sqrt (by positivity), show Real.pi / (1 / 2) = 2 * Real.pi by ring]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity))
  have h2 : ‖schrodingerWeylRep.proj0 groundGaussian‖ = 1 := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (schrodingerWeylRep.proj0 groundGaussian)
    rw [schrodingerWeylRep.inner_proj0_symm, schrodingerWeylRep.proj0_idem, h1] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
      (Complex.ofReal_injective (by simpa using h.symm))
  exact ((inner_eq_one_iff_of_norm_eq_one norm_groundGaussian h2).1 h1).symm

/-- **Irreducibility of the Schrödinger Weyl representation on $L^2(\mathbb{R}, \mathbb{C})$.** -/
theorem schrodingerWeylRep_isIrreducible : schrodingerWeylRep.IsIrreducible := by
  intro K hK hKinv
  refine or_iff_not_imp_left.2 fun hbot => ?_
  obtain ⟨v, hv, hv0⟩ := K.ne_bot_iff.1 hbot
  -- a nonzero vector of `K` fixed by `P₀`
  obtain ⟨u, huK, hu0, hu⟩ : ∃ u ∈ K, u ≠ 0 ∧ schrodingerWeylRep.proj0 u = u := by
    obtain ⟨x, y, hxy⟩ := schrodingerWeylRep.exists_proj0_W_ne_zero hv0
    refine ⟨_, ?_, hxy, schrodingerWeylRep.proj0_idem _⟩
    rw [← K.orthogonal_orthogonal, Submodule.mem_orthogonal]
    intro w hw
    simp [schrodingerWeylRep.inner_proj0_right,
      Submodule.inner_left_of_mem_orthogonal (hKinv _ _ _ (hKinv x y v hv)) hw]
  -- it is a multiple of the ground Gaussian
  let c := ⟪groundGaussian, u⟫_ℂ
  have hr : u - c • groundGaussian = 0 := by
    refine eq_zero_of_inner_W_groundGaussian fun a b => ?_
    rw [schrodingerWeylRep.inner_W_left, schrodingerWeylRep.inner_W_of_proj0_eq
      proj0_groundGaussian, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
      norm_groundGaussian]
    · simp [c]
    · rw [sub_eq_add_neg, ← neg_smul, schrodingerWeylRep.proj0_add, schrodingerWeylRep.proj0_smul,
        hu, proj0_groundGaussian]
  rw [sub_eq_zero] at hr
  have hc : c ≠ 0 := fun h => hu0 (by rw [hr, h, zero_smul])
  have hG : groundGaussian ∈ K := (K.smul_mem_iff hc).1 (hr ▸ huK)
  rw [eq_top_iff, ← dense_span_W_groundGaussian]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hK
  rintro _ ⟨p, rfl⟩
  exact hKinv _ _ _ hG

/-!

## D. The Stone–von Neumann theorem

-/

/-- **The Stone–von Neumann theorem (1D).** Every irreducible strongly continuous one-dimensional
Weyl representation `ρ` on a nontrivial complex Hilbert space `H` is unitarily equivalent to the
Schrödinger wave-mechanics representation `schrodingerWeylRep` on $L^2(\mathbb{R}, \mathbb{C})$. -/
theorem stone_von_neumann {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] (ρ : WeylRep H) (hirr : ρ.IsIrreducible) :
    Nonempty (WeylEquiv schrodingerWeylRep ρ) := by
  obtain ⟨w, hw⟩ := ρ.exists_proj0_ne_zero
  let v₀ : H := ((‖ρ.proj0 w‖ : ℝ) : ℂ)⁻¹ • ρ.proj0 w
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
  have hv₀ : ρ.proj0 v₀ = v₀ := by rw [ρ.proj0_smul, ρ.proj0_idem]
  let G (p : ℝ × ℝ) : WaveL2 := schrodingerWeylRep.W p.1 p.2 groundGaussian
  let G' (p : ℝ × ℝ) : H := ρ.W p.1 p.2 v₀
  have hinner (p q : ℝ × ℝ) : ⟪G' p, G' q⟫_ℂ = ⟪G p, G q⟫_ℂ := by
    simp only [G, G', WeylRep.inner_W_left, WeylRep.W_mul, inner_smul_right,
      inner_groundGaussian_W, ρ.inner_W_of_proj0_eq hv₀ hv₀, inner_self_eq_norm_sq_to_K, hv₀_norm]
    simp
  let e := Finsupp.linearCombination ℂ G
  let f := Finsupp.linearCombination ℂ G'
  have hG : Dense (Submodule.span ℂ (Set.range G) : Set WaveL2) :=
    Submodule.dense_iff_topologicalClosure_eq_top.2 dense_span_W_groundGaussian
  have he : DenseRange e := by
    rwa [← Finsupp.range_linearCombination] at hG
  have hnorm (x : (ℝ × ℝ) →₀ ℂ) : ‖f x‖ = ‖e x‖ := by
    have h : ⟪f x, f x⟫_ℂ = ⟪e x, e x⟫_ℂ := by
      simp only [f, e, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right, hinner]
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, h]
  let T : WaveL2 →ₗᵢ[ℂ] H := f.extendOfIsometry he hnorm
  have hTG (p : ℝ × ℝ) : T (G p) = G' p := by
    rw [show G p = e (Finsupp.single p 1) by simp [e],
      show G' p = f (Finsupp.single p 1) by simp [f]]
    exact f.extendOfIsometry_eq he hnorm _
  have hTW (a b : ℝ) (ψ : WaveL2) : T (schrodingerWeylRep.W a b ψ) = ρ.W a b (T ψ) := by
    refine DFunLike.congr_fun (ContinuousLinearMap.ext_on
      (f := T.toContinuousLinearMap.comp (schrodingerWeylRep.W a b : WaveL2 →L[ℂ] WaveL2))
      (g := (ρ.W a b : H →L[ℂ] H).comp T.toContinuousLinearMap) hG ?_) ψ
    rintro _ ⟨p, rfl⟩
    change T (schrodingerWeylRep.W a b (G p)) = ρ.W a b (T (G p))
    rw [hTG]
    simp only [G, G', WeylRep.W_mul, map_smul]
    exact congrArg _ (hTG (a + p.1, b + p.2))
  have hT : Function.Surjective T := by
    refine LinearMap.range_eq_top.1 ((hirr T.toLinearMap.range
      T.isometry.isClosedEmbedding.isClosed_range ?_).resolve_left fun h => ?_)
    · rintro a b _ ⟨ψ, rfl⟩
      exact ⟨_, hTW a b ψ⟩
    · have h0 : v₀ ∈ T.toLinearMap.range := ⟨G (0, 0), (hTG _).trans (ρ.W_zero_zero v₀)⟩
      rw [h, Submodule.mem_bot] at h0
      simp [h0] at hv₀_norm
  refine ⟨⟨LinearIsometryEquiv.ofSurjective T hT, fun a ψ => ?_, fun b ψ => ?_⟩⟩
  · simpa using hTW a 0 ψ
  · simpa using hTW 0 b ψ

/-- **Uniqueness of irreducible Weyl representations:** any two irreducible strongly continuous
1D Weyl representations on nontrivial complex Hilbert spaces are unitarily equivalent. -/
theorem weylRep_unique {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
    (ρ₁ : WeylRep H₁) (ρ₂ : WeylRep H₂)
    (h₁ : ρ₁.IsIrreducible) (h₂ : ρ₂.IsIrreducible) :
    Nonempty (WeylEquiv ρ₁ ρ₂) := by
  obtain ⟨e₁⟩ := stone_von_neumann ρ₁ h₁
  obtain ⟨e₂⟩ := stone_von_neumann ρ₂ h₂
  exact ⟨e₁.symm.trans e₂⟩

end MathlibExt.Analysis.InnerProductSpace.StoneVonNeumann
