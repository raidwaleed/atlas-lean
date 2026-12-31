/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RegularSingularConnections
import Mathlib.Algebra.Module.Lattice.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Valuation.Discrete.Basic
import MathlibExt.Analysis.Complex.RationalSingularities
import MathlibExt.Analysis.Matrix.ProductRule
import MathlibExt.Analysis.Meromorphic.LogarithmicDerivativeBound
import MathlibExt.Analysis.Meromorphic.RiemannSphere

/-!
# Horizontal matrices between regular singular connections

Let `A` and `B` be rational matrices with poles in a finite set `S ⊆ ℂ` whose connections are
regular singular at every point of `ℂ` and at infinity. Then every holomorphic matrix function `G`
on `ℂ \ S` with `G' = B G - G A` is given by a unique rational matrix, which is horizontal and has
its poles in `S` (`existsUnique_rational_of_horizontal`).

The algebraic definitions agree with the values of rational functions: the valuation ring at
`a ∈ ℂ` consists of the rational functions without pole at `a` (`mem_finiteLocalRing_iff`), and the
normalized derivation is the complex derivative (`RationalDerivative.hasDerivAt_eval`).
-/

public section

namespace MathlibExt.AlgebraicGeometry.RegularSingularConnections

open Asymptotics Bornology Filter Polynomial Set
open scoped Topology Matrix WithZero

/-! ### Values and derivatives of rational functions -/

/-- The valuation ring of $\mathbb{C}(t)$ at the point $t = a$, for $a \in \mathbb{C}$, consists of
the rational functions whose reduced denominator does not vanish at $a$. -/
theorem mem_finiteLocalRing_iff {a : ℂ} {f : RationalFunctions} :
    f ∈ finiteLocalRing a ↔ f.denom.eval a ≠ 0 := by
  have hmem (p : ℂ[X]) : p ∈ (finitePlace a).asIdeal ↔ p.eval a = 0 :=
    Ideal.mem_span_singleton.trans dvd_iff_isRoot
  have h := (finitePlace a).valuation_div_le_one_iff RationalFunctions f.num f.denom_ne_zero
    fun hd hn ↦ (f.isCoprime_num_denom.map (evalRingHom a)).ne_zero_or_ne_zero.elim
      (· ((hmem _).mp hn)) (· ((hmem _).mp hd))
  rw [ne_eq, ← hmem, ← h]
  simp only [f.num_div_denom]
  rfl

/-- Evaluation at `z` is a ring homomorphism on the local ring at `z`. -/
private noncomputable def evalHom (z : ℂ) : finiteLocalRing z →+* ℂ where
  toFun f := RatFunc.eval (RingHom.id ℂ) z f
  map_zero' := RatFunc.eval_zero _ _
  map_one' := RatFunc.eval_one _ _
  map_add' f g := RatFunc.eval_add _ _ (by simpa using mem_finiteLocalRing_iff.1 f.2)
    (by simpa using mem_finiteLocalRing_iff.1 g.2)
  map_mul' f g := RatFunc.eval_mul _ _ (by simpa using mem_finiteLocalRing_iff.1 f.2)
    (by simpa using mem_finiteLocalRing_iff.1 g.2)

/-- The value of a fraction whose denominator does not vanish. -/
private lemma eval_div (p : ℂ[X]) {q : ℂ[X]} {z : ℂ} (hq : q.eval z ≠ 0) :
    algebraMap ℂ[X] RationalFunctions p / algebraMap ℂ[X] RationalFunctions q ∈ finiteLocalRing z ∧
      RatFunc.eval (RingHom.id ℂ) z
        (algebraMap ℂ[X] RationalFunctions p / algebraMap ℂ[X] RationalFunctions q) =
          p.eval z / q.eval z := by
  have hq₀ : q ≠ 0 := by rintro rfl; simp at hq
  set f := algebraMap ℂ[X] RationalFunctions p / algebraMap ℂ[X] RationalFunctions q
  have hf : f.denom.eval z ≠ 0 := fun h ↦
    hq (eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd p q) h)
  have h := congrArg (eval z) ((RatFunc.num_mul_eq_mul_denom_iff (x := f) hq₀).2 rfl)
  simp only [eval_mul] at h
  exact ⟨mem_finiteLocalRing_iff.2 hf, by
    simpa only [RatFunc.eval, eval₂_id] using (div_eq_div_iff hf hq).2 h⟩

/-- The normalized derivation differentiates polynomials. -/
private lemma derivation_algebraMap (δ : RationalDerivative) (p : ℂ[X]) :
    δ.derivation (algebraMap ℂ[X] RationalFunctions p) =
      algebraMap ℂ[X] RationalFunctions (derivative p) := by
  have h : δ.derivation.compAlgebraMap ℂ[X] = mkDerivation ℂ (1 : RationalFunctions) :=
    derivation_ext (by simp [δ.coordinate])
  simpa [mkDerivation_apply, Algebra.smul_def] using DFunLike.congr_fun h p

/-- **The normalized derivation is the complex derivative.** Let $\delta$ be the $\mathbb{C}$-linear
derivation of $\mathbb{C}(t)$ with $\delta(t) = 1$. If $f \in \mathbb{C}(t)$ has no pole at
$z \in \mathbb{C}$, that is, if $f$ lies in the valuation ring at $z$, then so does $\delta(f)$, and
the function $w \mapsto f(w)$ has complex derivative $\delta(f)(z)$ at $z$. -/
theorem RationalDerivative.hasDerivAt_eval (δ : RationalDerivative) {f : RationalFunctions} {z : ℂ}
    (hf : f ∈ finiteLocalRing z) :
    δ.derivation f ∈ finiteLocalRing z ∧ HasDerivAt (fun w ↦ RatFunc.eval (RingHom.id ℂ) w f)
      (RatFunc.eval (RingHom.id ℂ) z (δ.derivation f)) z := by
  have hz := mem_finiteLocalRing_iff.1 hf
  have hδ : δ.derivation f = algebraMap ℂ[X] RationalFunctions
      (derivative f.num * f.denom - f.num * derivative f.denom) /
        algebraMap ℂ[X] RationalFunctions (f.denom ^ 2) := by
    conv_lhs => rw [← f.num_div_denom]
    simp only [Derivation.leibniz_div, derivation_algebraMap, smul_eq_mul, map_sub, map_mul,
      map_pow]
    ring
  have h := eval_div (derivative f.num * f.denom - f.num * derivative f.denom)
    (q := f.denom ^ 2) (z := z) (by rw [eval_pow]; exact pow_ne_zero 2 hz)
  rw [← hδ] at h
  refine ⟨h.1, ?_⟩
  rw [h.2]
  simpa only [RatFunc.eval, eval₂_id, eval_sub, eval_mul, eval_pow] using
    (f.num.hasDerivAt z).fun_div (f.denom.hasDerivAt z) hz

private lemma eventually_eval_ne_zero {q : ℂ[X]} (hq : q ≠ 0) :
    ∀ᶠ z in cofinite, q.eval z ≠ 0 :=
  q.roots.toFinset.finite_toSet.subset fun z hz ↦ by simpa [hq] using hz

private lemma eventually_mem_finiteLocalRing (f : RationalFunctions) :
    ∀ᶠ z in cofinite, f ∈ finiteLocalRing z :=
  (eventually_eval_ne_zero f.denom_ne_zero).mono fun _ ↦ mem_finiteLocalRing_iff.2

/-! ### Values of rational matrices -/

section Evaluated

variable {l m n : ℕ} {z : ℂ}

private lemma eventually_apply_mem (M : Matrix (Fin m) (Fin n) RationalFunctions) :
    ∀ᶠ z in cofinite, ∀ i j, M i j ∈ finiteLocalRing z :=
  eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ eventually_mem_finiteLocalRing (M i j)

private lemma evaluated_one : evaluated (1 : Matrix (Fin n) (Fin n) RationalFunctions) z = 1 := by
  ext i j
  rcases eq_or_ne i j with rfl | h <;> simp [evaluated, *]

/-- For rational matrices `M` and `N`, the value of `M N` is the product of the values at all but
finitely many points. -/
private lemma evaluated_mul (M : Matrix (Fin l) (Fin m) RationalFunctions)
    (N : Matrix (Fin m) (Fin n) RationalFunctions) :
    ∀ᶠ z in cofinite, evaluated (M * N) z = evaluated M z * evaluated N z := by
  filter_upwards [eventually_apply_mem M, eventually_apply_mem N] with z hM hN
  exact (congrArg (evaluated · z) (Matrix.map_mul (f := (finiteLocalRing z).subtype)
    (L := .of fun i j ↦ ⟨_, hM i j⟩) (M := .of fun i j ↦ ⟨_, hN i j⟩))).symm.trans
      (Matrix.map_mul (f := evalHom z))

/-- For rational matrices `M` and `N`, the value of `M - N` is the difference of the values at all
but finitely many points. -/
private lemma evaluated_sub (M N : Matrix (Fin m) (Fin n) RationalFunctions) :
    ∀ᶠ z in cofinite, evaluated (M - N) z = evaluated M z - evaluated N z := by
  filter_upwards [eventually_apply_mem M, eventually_apply_mem N] with z hM hN
  ext i j
  exact map_sub (evalHom z) ⟨_, hM i j⟩ ⟨_, hN i j⟩

private lemma hasDerivAt_evaluated (δ : RationalDerivative)
    {M : Matrix (Fin m) (Fin n) RationalFunctions} (hM : ∀ i j, M i j ∈ finiteLocalRing z) :
    HasDerivAt (evaluated M) (evaluated (M.map δ.derivation) z) z :=
  hasDerivAt_matrix.2 fun i j ↦ (δ.hasDerivAt_eval (hM i j)).2

/-- Rational matrices with the same values at all but finitely many points are equal. -/
private lemma eq_of_eventually_evaluated_eq {M N : Matrix (Fin m) (Fin n) RationalFunctions}
    (h : ∀ᶠ z in cofinite, evaluated M z = evaluated N z) : M = N := by
  refine sub_eq_zero.1 (Matrix.ext fun i j ↦ by_contra fun hne ↦ ?_)
  obtain ⟨z, hz, hsub, hnum, hden⟩ := (h.and ((evaluated_sub M N).and
    ((eventually_eval_ne_zero (RatFunc.num_ne_zero hne)).and
      (eventually_eval_ne_zero (RatFunc.denom_ne_zero _))))).exists
  rw [hz, sub_self] at hsub
  exact div_ne_zero hnum hden (by simpa [evaluated, RatFunc.eval] using congrFun₂ hsub i j)

end Evaluated

/-! ### Logarithmic gauges -/

/-- Let `τ ≠ 0`. Over the valuation ring of a nontrivial valuation of `ℂ(t)` with values in `ℤᵐ⁰`,
suppose that a finitely generated lattice spans all rational vectors and is stable under
`τ (δ - A)`. Then there are a matrix `P` with invertible determinant and a matrix `C` such that
`τ C` has entries in the valuation ring and `δ P = A P - P C`. -/
private lemma exists_logGauge (v : Valuation RationalFunctions ℤᵐ⁰) [v.IsNontrivial]
    (δ : RationalDerivative) {τ : RationalFunctions} (hτ : τ ≠ 0) {r : ℕ}
    (A : Matrix (Fin r) (Fin r) RationalFunctions)
    (h : ∃ Λ : Submodule v.integer (Fin r → RationalFunctions), Λ.FG ∧
      Submodule.span RationalFunctions (Λ : Set (Fin r → RationalFunctions)) = ⊤ ∧
        ∀ x, x ∈ Λ → τ • connection δ A x ∈ Λ) :
    ∃ P C : Matrix (Fin r) (Fin r) RationalFunctions, IsUnit P.det ∧
      (∀ i j, τ * C i j ∈ v.integer) ∧ P.map δ.derivation = A * P - P * C := by
  obtain ⟨Λ, hfg, hspan, hstab⟩ := h
  have : IsFractionRing v.integer RationalFunctions := (Valuation.integer.integers v).isFractionRing
  have : IsPrincipalIdealRing v.integer := Valuation.valuationSubring_isPrincipalIdealRing v
  have : Submodule.IsLattice RationalFunctions Λ := .of_fg _ hfg
  have hr : Module.finrank v.integer Λ = r := by
    rw [← Submodule.IsLattice.finrank_span_eq_finrank RationalFunctions Λ, hspan, finrank_top,
      Module.finrank_fin_fun]
  obtain ⟨b₀, hb₀⟩ := Submodule.IsLattice.exists_basis_linearIndependent RationalFunctions Λ
  let b := b₀.reindex (finCongr hr)
  have hb : LinearIndependent RationalFunctions fun i ↦ (b i).val := by
    simpa [b, Function.comp_def] using hb₀.comp _ (finCongr hr).symm.injective
  let c (j : Fin r) : Fin r →₀ v.integer := b.repr (-⟨_, hstab _ (b j).2⟩)
  refine ⟨Matrix.of fun i j ↦ (b j).val i, Matrix.of fun i j ↦ τ⁻¹ * (c j i).val,
    (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_col_iff_isUnit.1 hb),
    fun i j ↦ by simp [mul_inv_cancel_left₀ hτ], ?_⟩
  ext i j
  have h := congrArg (fun x : Λ ↦ τ⁻¹ * x.val i) (b.sum_repr (-⟨_, hstab _ (b j).2⟩))
  simp only [Submodule.coe_sum, Finset.sum_apply, Finset.mul_sum] at h
  refine eq_sub_of_add_eq' (eq_sub_iff_add_eq.1 ?_)
  calc _ = ∑ k, τ⁻¹ * (c j k • b k : Λ).val i := Finset.sum_congr rfl fun k _ ↦
        (mul_left_comm _ _ _).trans (congrArg _ (mul_comm _ _))
    _ = τ⁻¹ * -(τ * connection δ A (b j).val i) := h
    _ = _ := by rw [mul_neg, inv_mul_cancel_left₀ hτ]; exact neg_sub _ _

/-- The Leibniz rule for the normalized derivation on matrix products. -/
private lemma map_derivation_mul (δ : RationalDerivative) {l m n : ℕ}
    (M : Matrix (Fin l) (Fin m) RationalFunctions) (N : Matrix (Fin m) (Fin n) RationalFunctions) :
    (M * N).map δ.derivation = M.map δ.derivation * N + M * N.map δ.derivation := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, Derivation.leibniz, Matrix.add_apply,
    smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- If the determinant of `P` is a unit and `δ P = A P - P C`, then `δ P⁻¹ = C P⁻¹ - P⁻¹ A`. -/
private lemma map_derivation_inv {δ : RationalDerivative} {r : ℕ}
    {A P C : Matrix (Fin r) (Fin r) RationalFunctions} (hP : IsUnit P.det)
    (h : P.map δ.derivation = A * P - P * C) :
    P⁻¹.map δ.derivation = C * P⁻¹ - P⁻¹ * A := by
  have hd : P⁻¹.map δ.derivation * P = -(P⁻¹ * P.map δ.derivation) := by
    rw [eq_neg_iff_add_eq_zero, ← map_derivation_mul, P.nonsing_inv_mul hP]
    ext i j
    rcases eq_or_ne i j with rfl | hij <;> simp [*]
  rw [← P.mul_nonsing_inv_cancel_right (P⁻¹.map δ.derivation) hP, hd, h]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, neg_sub,
    P.nonsing_inv_mul_cancel_left _ hP, P.mul_nonsing_inv hP, Matrix.mul_one]

/-- If a rational matrix `P` satisfies `δ P = A P - P C`, then its values satisfy
`P' = A P - P C` at all but finitely many points. -/
private lemma eventually_hasDerivAt_evaluated {δ : RationalDerivative} {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) RationalFunctions} {P : Matrix (Fin m) (Fin n) RationalFunctions}
    {C : Matrix (Fin n) (Fin n) RationalFunctions} (h : P.map δ.derivation = A * P - P * C) :
    ∀ᶠ z in cofinite, HasDerivAt (evaluated P)
      (evaluated A z * evaluated P z - evaluated P z * evaluated C z) z := by
  filter_upwards [eventually_apply_mem P, evaluated_sub (A * P) (P * C), evaluated_mul A P,
    evaluated_mul P C] with z hP h₁ h₂ h₃
  simpa only [h, h₁, h₂, h₃] using hasDerivAt_evaluated δ hP

/-- If `F' = U F - F V` and `G' = V G - G W` at `z`, then `(F G)' = U (F G) - (F G) W` at `z`. -/
private lemma hasDerivAt_mul_of_horizontal {l m n : ℕ} {F : ℂ → Matrix (Fin l) (Fin m) ℂ}
    {G : ℂ → Matrix (Fin m) (Fin n) ℂ} {U : Matrix (Fin l) (Fin l) ℂ}
    {V : Matrix (Fin m) (Fin m) ℂ} {W : Matrix (Fin n) (Fin n) ℂ} {z : ℂ}
    (hF : HasDerivAt F (U * F z - F z * V) z) (hG : HasDerivAt G (V * G z - G z * W) z) :
    HasDerivAt (fun w ↦ F w * G w) (U * (F z * G z) - F z * G z * W) z := by
  convert hF.matrix_mul hG using 1
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

/-! ### Meromorphy of horizontal matrices -/

open scoped Matrix.Norms.Elementwise in
/-- A matrix function that is holomorphic near `b`, `w ≠ b`, and solves there the linear system
`(w - b) K' = d K - K c` with bounded coefficient matrices is meromorphic at `b`. -/
private lemma meromorphicAt_apply_of_logSystem {m n : ℕ} {K K' : ℂ → Matrix (Fin m) (Fin n) ℂ}
    {c : ℂ → Matrix (Fin n) (Fin n) ℂ} {d : ℂ → Matrix (Fin m) (Fin m) ℂ} {b : ℂ}
    (hK : ∀ᶠ w in 𝓝[≠] b, HasDerivAt K (K' w) w)
    (hKK' : ∀ᶠ w in 𝓝[≠] b, (w - b) • K' w = d w * K w - K w * c w)
    (hc : ∀ i j, (fun w ↦ c w i j) =O[𝓝[≠] b] fun _ ↦ (1 : ℝ))
    (hd : ∀ i j, (fun w ↦ d w i j) =O[𝓝[≠] b] fun _ ↦ (1 : ℝ)) (i : Fin m) (j : Fin n) :
    MeromorphicAt (fun w ↦ K w i j) b := by
  have hKO (i j) : (fun w ↦ K w i j) =O[𝓝[≠] b] fun w ↦ ‖K w‖ :=
    .of_norm_le fun w ↦ (K w).norm_apply_le_norm
  have hO : (fun w ↦ (w - b) • K' w) =O[𝓝[≠] b] K := by
    refine (EventuallyEq.isBigO hKK').trans (isBigO_norm_right.1 ?_)
    refine isBigO_pi (E' := fun _ ↦ Fin n → ℂ) |>.2 fun i ↦ isBigO_pi.2 fun j ↦ ?_
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    refine (IsBigO.fun_sum fun k _ ↦ ?_).sub (IsBigO.fun_sum fun k _ ↦ ?_)
    · simpa using (hd i k).mul (hKO k j)
    · simpa using (hKO i k).mul (hc k j)
  obtain ⟨k, hk⟩ := MeromorphicAt.of_isBigO_sub_smul_deriv hK hO
  let L := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)
  exact ⟨k, (L.analyticAt _).comp hk⟩

/-- Let `G' = B G - G A` off a finite set, and let `σ` be holomorphic near `b`, `w ≠ b`, with
`(w - b) σ' = τ ∘ σ`, avoiding each finite set near `b`. Suppose that `f ∘ σ` is meromorphic at `b`
for every rational function `f` and bounded near `b` for every `f` in the ring `O`. If there are
invertible `P` and `Q` with `δ P = A P - P C` and `δ Q = B Q - Q D` such that `τ C` and `τ D` have
entries in `O`, then every entry of `G ∘ σ` is meromorphic at `b`. -/
private lemma meromorphicAt_comp_of_logGauge {δ : RationalDerivative} {τ : RationalFunctions}
    {O : Subring RationalFunctions} {r s : ℕ} {A : Matrix (Fin r) (Fin r) RationalFunctions}
    {B : Matrix (Fin s) (Fin s) RationalFunctions}
    (hA : ∃ P C : Matrix (Fin r) (Fin r) RationalFunctions, IsUnit P.det ∧
      (∀ i j, τ * C i j ∈ O) ∧ P.map δ.derivation = A * P - P * C)
    (hB : ∃ Q D : Matrix (Fin s) (Fin s) RationalFunctions, IsUnit Q.det ∧
      (∀ i j, τ * D i j ∈ O) ∧ Q.map δ.derivation = B * Q - Q * D)
    {σ σ' : ℂ → ℂ} {b : ℂ} (hσ : Tendsto σ (𝓝[≠] b) cofinite)
    (hσ' : ∀ᶠ w in 𝓝[≠] b, HasDerivAt σ (σ' w) w ∧
      (w - b) * σ' w = RatFunc.eval (RingHom.id ℂ) (σ w) τ)
    (hm : ∀ f : RationalFunctions,
      MeromorphicAt (fun w ↦ RatFunc.eval (RingHom.id ℂ) (σ w) f) b)
    (hO : ∀ f ∈ O, (fun w ↦ RatFunc.eval (RingHom.id ℂ) (σ w) f) =O[𝓝[≠] b] fun _ ↦ (1 : ℝ))
    {G : ℂ → Matrix (Fin s) (Fin r) ℂ}
    (hG : ∀ᶠ z in cofinite, HasDerivAt G (evaluated B z * G z - G z * evaluated A z) z)
    (i : Fin s) (j : Fin r) : MeromorphicAt (fun w ↦ G (σ w) i j) b := by
  obtain ⟨P, C, hP, hC, hPC⟩ := hA
  obtain ⟨Q, D, hQ, hD, hQD⟩ := hB
  -- The matrix `H = Q⁻¹ G P` satisfies `H' = D H - H C`.
  let H : ℂ → Matrix (Fin s) (Fin r) ℂ := fun z ↦ evaluated Q⁻¹ z * (G z * evaluated P z)
  have hH : ∀ᶠ z in cofinite, HasDerivAt H (evaluated D z * H z - H z * evaluated C z) z := by
    filter_upwards [hG, eventually_hasDerivAt_evaluated hPC,
      eventually_hasDerivAt_evaluated (map_derivation_inv hQ hQD)] with z hG hP hQ
    exact hasDerivAt_mul_of_horizontal hQ (hasDerivAt_mul_of_horizontal hG hP)
  have hGH : ∀ᶠ z in cofinite, evaluated Q z * H z * evaluated P⁻¹ z = G z := by
    filter_upwards [evaluated_mul P P⁻¹, evaluated_mul Q Q⁻¹] with z h₁ h₂
    rw [P.mul_nonsing_inv hP, evaluated_one] at h₁
    rw [Q.mul_nonsing_inv hQ, evaluated_one] at h₂
    simp only [H, Matrix.mul_assoc, ← h₁, Matrix.mul_one]
    rw [← Matrix.mul_assoc, ← h₂, Matrix.one_mul]
  have hbdd {n : ℕ} {E : Matrix (Fin n) (Fin n) RationalFunctions} (hE : ∀ i j, τ * E i j ∈ O)
      (i j) : (fun w ↦ (RatFunc.eval (RingHom.id ℂ) (σ w) τ • evaluated E (σ w)) i j)
        =O[𝓝[≠] b] fun _ ↦ (1 : ℝ) := by
    refine (hO _ (hE i j)).congr' ?_ .rfl
    filter_upwards [hσ.eventually (eventually_mem_finiteLocalRing τ),
      hσ.eventually (eventually_apply_mem E)] with w hτ hE
    exact map_mul (evalHom (σ w)) ⟨τ, hτ⟩ ⟨_, hE i j⟩
  have hHm (i j) : MeromorphicAt (fun w ↦ H (σ w) i j) b := by
    refine meromorphicAt_apply_of_logSystem (K' := fun w ↦ σ' w •
      (evaluated D (σ w) * H (σ w) - H (σ w) * evaluated C (σ w))) ?_ ?_ (hbdd hC) (hbdd hD) i j
    · filter_upwards [hσ.eventually hH, hσ'] with w hw hσw
      exact hasDerivAt_matrix.2 fun i j ↦ (hasDerivAt_matrix.1 hw i j).scomp w hσw.1
    · filter_upwards [hσ'] with w hσw
      rw [smul_smul, hσw.2, smul_sub, Matrix.smul_mul, Matrix.mul_smul]
  have hsum : MeromorphicAt
      (fun w ↦ (evaluated Q (σ w) * H (σ w) * evaluated P⁻¹ (σ w)) i j) b := by
    simp only [Matrix.mul_apply]
    exact .fun_sum fun k _ ↦ (MeromorphicAt.fun_sum fun l _ ↦ (hm _).mul (hHm l k)).mul (hm _)
  exact hsum.congr ((hσ.eventually hGH).mono fun w hw ↦ congrFun₂ hw i j)

/-- A rational function in the local ring at infinity is bounded near infinity. -/
private lemma isBigO_one_eval_inv_of_mem_infinityLocalRing {f : RationalFunctions}
    (hf : f ∈ infinityLocalRing) :
    (fun w ↦ RatFunc.eval (RingHom.id ℂ) w⁻¹ f) =O[𝓝[≠] 0] fun _ ↦ (1 : ℝ) := by
  classical
  rcases eq_or_ne f 0 with rfl | hf₀
  · simp only [RatFunc.eval_zero]
    exact isBigO_zero _ _
  have hv : RatFunc.inftyValuation ℂ f ≤ 1 := by convert! hf
  rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_ne_zero ℂ hf₀, ← WithZero.exp_zero,
    WithZero.exp_le_exp, RatFunc.intDegree] at hv
  have hdeg : (0 : ℤ) ≤ f.denom.natDegree - f.num.natDegree := by omega
  obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg
    (meromorphicAt_eval_div_comp_inv f.num f.denom) (by
      rw [meromorphicOrderAt_eval_div_comp_inv (RatFunc.num_ne_zero hf₀) f.denom_ne_zero]
      exact WithTop.coe_nonneg.mpr hdeg)
  simpa only [RatFunc.eval, eval₂_id] using hc.isBigO_one ℝ

/-- **Horizontal matrices between regular singular connections are rational.** Let
$S \subset \mathbb{C}$ be finite, let $\delta$ be the $\mathbb{C}$-linear derivation of
$\mathbb{C}(t)$ with $\delta(t) = 1$, and let $A$ and $B$ be square matrices of rational functions
with poles in $S$, of sizes $r$ and $s$. Suppose that the connections $\delta - A$ and $\delta - B$
are regular singular at every $a \in \mathbb{C}$ and at infinity: over the valuation ring at $a$,
there is a finitely generated module of rational vectors that spans all rational vectors over
$\mathbb{C}(t)$ and is stable under $(t - a)$ times the connection, and likewise at infinity with
$-t$ in place of $t - a$. Let $G$ be a function from $\mathbb{C}$ to the complex $s \times r$
matrices with
$$G'(z) = B(z)\,G(z) - G(z)\,A(z)$$
at every $z \in \mathbb{C} \setminus S$, where $G'$ is the complex derivative. Then there is exactly
one $s \times r$ matrix $R$ of rational functions with poles in $S$ that is horizontal,
$\delta(R) = B R - R A$, and satisfies $R(z) = G(z)$ for all $z \in \mathbb{C} \setminus S$. -/
theorem existsUnique_rational_of_horizontal (δ : RationalDerivative) (S : Finset ℂ) {r s : ℕ}
    {A : Matrix (Fin r) (Fin r) RationalFunctions} {B : Matrix (Fin s) (Fin s) RationalFunctions}
    (hA : PolesWithin S A) (hB : PolesWithin S B)
    (hAreg : ∀ a, RegularSingularAt δ A a) (hBreg : ∀ a, RegularSingularAt δ B a)
    (hAinf : RegularSingularAtInfinity δ A) (hBinf : RegularSingularAtInfinity δ B)
    {G : ℂ → Matrix (Fin s) (Fin r) ℂ}
    (hG : ∀ z, z ∉ S → HasDerivAt G (evaluatedAt hB z * G z - G z * evaluatedAt hA z) z) :
    ∃! R : Matrix (Fin s) (Fin r) RationalFunctions, ∃ hR : PolesWithin S R,
      HorizontalMatrix δ A B R ∧ ∀ z, z ∉ S → evaluatedAt hR z = G z := by
  have hS : ∀ᶠ z in cofinite, z ∉ S := S.finite_toSet.eventually_cofinite_notMem
  -- `G` is meromorphic at every point of `ℂ` and at infinity.
  have hfin (a : ℂ) (i : Fin s) (j : Fin r) : MeromorphicAt (fun w ↦ G w i j) a := by
    have hτ : (RatFunc.X - RatFunc.C a : RationalFunctions) ≠ 0 := by
      simpa using RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero a)
    refine meromorphicAt_comp_of_logGauge (exists_logGauge _ δ hτ A (hAreg a))
      (exists_logGauge _ δ hτ B (hBreg a)) (σ := id) (σ' := fun _ ↦ 1) (nhdsNE_le_cofinite a)
      (.of_forall fun w ↦ ⟨hasDerivAt_id w, ?_⟩) (fun f ↦ ?_) (fun f hf ↦ ((δ.hasDerivAt_eval
        hf).2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ) (hS.mono hG) i j
    · rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub, RatFunc.eval_algebraMap]
      simp
    · simpa only [RatFunc.eval, eval₂_id] using!
        meromorphicOn_univ_eval_div f.num f.denom a (mem_univ a)
  have hinf (i : Fin s) (j : Fin r) : MeromorphicAt (fun w ↦ G w⁻¹ i j) 0 := by
    have hτ : (-RatFunc.X : RationalFunctions) ≠ 0 := neg_ne_zero.2 RatFunc.X_ne_zero
    refine meromorphicAt_comp_of_logGauge (exists_logGauge _ δ hτ A hAinf)
      (exists_logGauge _ δ hτ B hBinf) (σ' := fun w ↦ -(w ^ 2)⁻¹)
      (tendsto_inv₀_nhdsNE_zero.mono_right (le_cofinite ℂ)) ?_ (fun f ↦ ?_)
      (fun _ ↦ isBigO_one_eval_inv_of_mem_infinityLocalRing) (hS.mono hG) i j
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have hw₀ : w ≠ 0 := hw
      refine ⟨hasDerivAt_inv hw₀, ?_⟩
      rw [← RatFunc.algebraMap_X, ← map_neg, RatFunc.eval_algebraMap]
      simp only [Algebra.algebraMap_self, RingHom.id_apply, eval₂_neg, eval₂_X, sub_zero]
      field_simp
    · simpa only [RatFunc.eval, eval₂_id] using meromorphicAt_eval_div_comp_inv f.num f.denom
  -- Hence its entries are values of rational functions without poles off `S`.
  choose p q hq hpq _ using fun i j ↦ MeromorphicOn.exists_polynomial_eventuallyEq_div
    (f := fun w ↦ G w i j) (fun a _ ↦ hfin a i j) (hinf i j)
  let R : Matrix (Fin s) (Fin r) RationalFunctions := Matrix.of fun i j ↦
    algebraMap ℂ[X] RationalFunctions (p i j) / algebraMap ℂ[X] RationalFunctions (q i j)
  have hR (z : ℂ) (hz : z ∉ S) (i j) : (R i j).denom.eval z ≠ 0 ∧ evaluated R z i j = G z i j := by
    have ht : Tendsto (fun w ↦ evaluated R w i j) (𝓝[≠] z) (𝓝 (G z i j)) := by
      refine Tendsto.congr' ?_ ((hasDerivAt_matrix.1 (hG z hz) i j).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)
      filter_upwards [hpq i j z, nhdsNE_le_cofinite z (eventually_eval_ne_zero (hq i j))]
        with w hw hqw
      exact hw.trans (eval_div (p i j) hqw).2.symm
    rcases (R i j).analyticAt_eval_or_pole z with ⟨h, han⟩ | ⟨-, hpole⟩
    · exact ⟨h, tendsto_nhds_unique (han.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ht⟩
    · exact (ht.not_tendsto (Metric.disjoint_nhds_cobounded _) hpole).elim
  have hRG (z : ℂ) (hz : z ∉ S) : evaluated R z = G z := by ext i j; exact (hR z hz i j).2
  -- The horizontal equation holds since both sides have the same values off `S`.
  suffices h : R.map δ.derivation = B * R - R * A from
    ⟨R, ⟨fun z hz i j ↦ (hR z hz i j).1, fun i j ↦ congrFun₂ h i j, hRG⟩,
      fun R' ⟨_, _, hR'⟩ ↦ eq_of_eventually_evaluated_eq (hS.mono fun z hz ↦
        (hR' z hz).trans (hRG z hz).symm)⟩
  refine eq_of_eventually_evaluated_eq ?_
  filter_upwards [hS, evaluated_sub (B * R) (R * A), evaluated_mul B R, evaluated_mul R A]
    with z hz h₁ h₂ h₃
  rw [h₁, h₂, h₃, hRG z hz]
  ext i j
  refine (δ.hasDerivAt_eval (mem_finiteLocalRing_iff.2 (hR z hz i j).1)).2.unique
    ((hasDerivAt_matrix.1 (hG z hz) i j).congr_of_eventuallyEq ?_)
  filter_upwards [S.finite_toSet.isClosed.isOpen_compl.mem_nhds hz] with w hw
  exact (hR w hw i j).2

end MathlibExt.AlgebraicGeometry.RegularSingularConnections
