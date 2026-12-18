/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import MathlibExt.Analysis.Convex.NewtonPolygon

/-! # Leading terms from a Newton face -/

namespace WantedExt.Combinatorics.NewtonFaceLeadingTermWanted

open Filter Set
open scoped Topology

/-- Let $Q(x,Y)=\sum_{i,j}q_{ij}x^iY^j$ be a nonzero complex polynomial after shifting, with
repeated monomials combined. Suppose $Q(x,Y(x))=0$ for all sufficiently small positive real $x$,
and $Y(x)/x^s\to b$ as $x\to0^+$, with $s>0$ and $b\ne0$. This limit is the convention for
$Y(x)=b x^s(1+o(1))$; the real power is taken on the positive ray.

The least support weight $w=\min_{q_{ij}\ne0}(i+s j)$ is a lower bound on the weight over the
Newton polygon. At least two distinct support exponents have weight $w$. The restriction of
$Q$ to the face $\{(i,j)\text{ in the polygon}:i+s j=w\}$ evaluated at $(1,b)$ is zero, i.e.
$\sum_{i+s j=w}q_{ij}b^j=0$. The hypothesis $s>0$ describes a leading term tending to zero
after shifting; the cancellation argument itself also works for other real exponents.

Source: Newton's polygon method as reported in P. Flajolet and R. Sedgewick,
*Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, §VII.7.1, discussion
following (81), pp. 498–500, <https://ac.cs.princeton.edu/home/AC.pdf>; see the authors'
[errata](https://ac.cs.princeton.edu/errata/) for p. 499, line 10. The source does not prove
the general right-limit formulation for a function given only on the positive ray. -/
public theorem leading_term_from_newton_face
    (Q : MvPolynomial (Fin 2) ℂ) (hQ : Q ≠ 0) (Y : ℝ → ℂ) (b : ℂ) (hb : b ≠ 0)
    (s : ℝ) (_hs : 0 < s)
    (hroot : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), Q.eval ![Complex.ofReal x, Y x] = 0)
    (hlead : Tendsto (fun x : ℝ ↦ Y x / (Real.rpow x s : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 b)) :
    let weight : (Fin 2 → ℝ) → ℝ := fun p ↦ p 0 + s * p 1
    let supportWeight : (Fin 2 →₀ ℕ) → ℝ := fun e ↦ weight (fun i ↦ (e i : ℝ))
    ∃ w : ℝ,
      IsLeast (supportWeight '' (Q.support : Set (Fin 2 →₀ ℕ))) w ∧
      (∀ p ∈ NewtonPolygon.newtonPolygon Q, w ≤ weight p) ∧
      (∃ e₁ ∈ Q.support, ∃ e₂ ∈ Q.support,
        e₁ ≠ e₂ ∧ supportWeight e₁ = w ∧ supportWeight e₂ = w) ∧
      (NewtonPolygon.edgeRestriction Q {p ∈ NewtonPolygon.newtonPolygon Q | weight p = w}).eval
        ![(1 : ℂ), b] = 0 := by
  intro weight supportWeight
  have hsupp : Q.support.Nonempty := MvPolynomial.support_nonempty.2 hQ
  obtain ⟨e₀, he₀, hmin⟩ := Finset.exists_min_image Q.support supportWeight hsupp
  set w : ℝ := supportWeight e₀
  have hleast : IsLeast (supportWeight '' (Q.support : Set (Fin 2 →₀ ℕ))) w :=
    ⟨⟨e₀, he₀, rfl⟩, by rintro _ ⟨e, he, rfl⟩; exact hmin e he⟩
  have hpoly : ∀ p ∈ NewtonPolygon.newtonPolygon Q, w ≤ weight p := by
    have hconv : Convex ℝ {p : Fin 2 → ℝ | w ≤ weight p} := by
      intro x hx y hy a b ha hb hab
      change w ≤ weight (a • x + b • y)
      simp only [weight, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hlin : a * x 0 + b * y 0 + s * (a * x 1 + b * y 1) =
          a * (x 0 + s * x 1) + b * (y 0 + s * y 1) := by ring
      change w ≤ x 0 + s * x 1 at hx
      change w ≤ y 0 + s * y 1 at hy
      have h1 := mul_le_mul_of_nonneg_left hx ha
      have h2 := mul_le_mul_of_nonneg_left hy hb
      have h3 : a * w + b * w = w := by linear_combination w * hab
      rw [hlin]
      linarith
    have hsub : NewtonPolygon.newtonSupport Q ⊆ {p : Fin 2 → ℝ | w ≤ weight p} := by
      rintro _ ⟨e, he, rfl⟩
      exact hmin e he
    exact convexHull_min hsub hconv
  have hface_eval :
      (NewtonPolygon.edgeRestriction Q {p ∈ NewtonPolygon.newtonPolygon Q | weight p = w}).eval
        ![(1 : ℂ), b] =
      ∑ e ∈ Q.support, if supportWeight e = w then Q.coeff e * b ^ (e 1) else 0 := by
    unfold NewtonPolygon.edgeRestriction
    rw [MvPolynomial.eval_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hep : NewtonPolygon.exponentToReal e ∈ NewtonPolygon.newtonPolygon Q :=
      NewtonPolygon.newtonSupport_subset_newtonPolygon Q ⟨e, he, rfl⟩
    have hiff : NewtonPolygon.exponentToReal e ∈
        {p ∈ NewtonPolygon.newtonPolygon Q | weight p = w} ↔ supportWeight e = w := by
      simp only [Set.mem_ofPred_eq, hep, true_and]
      rfl
    split_ifs with h1 h2 h2
    · simp only [MvPolynomial.eval_monomial]
      rw [Finsupp.prod_of_support_subset e (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Fin.prod_univ_two]
      simp
    · exact absurd (hiff.1 h1) h2
    · exact absurd (hiff.2 h2) h1
    · simp
  have hlim_sum : Tendsto (fun x : ℝ => Q.eval ![Complex.ofReal x, Y x] / (Real.rpow x w : ℂ))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑ e ∈ Q.support, if supportWeight e = w then Q.coeff e * b ^ (e 1) else 0)) := by
    have hrew : ∀ x : ℝ, 0 < x →
        Q.eval ![Complex.ofReal x, Y x] / (Real.rpow x w : ℂ) =
        ∑ e ∈ Q.support, Q.coeff e * (Y x / (Real.rpow x s : ℂ)) ^ (e 1) *
          (Real.rpow x (supportWeight e - w) : ℂ) := by
      intro x hx
      rw [MvPolynomial.eval_eq', div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← div_eq_mul_inv]
      have hxs : (Real.rpow x s : ℂ) ≠ 0 := by
        exact_mod_cast (Real.rpow_pos_of_pos hx s).ne'
      have hxw : (Real.rpow x w : ℂ) ≠ 0 := by
        exact_mod_cast (Real.rpow_pos_of_pos hx w).ne'
      have hpow : (Real.rpow x (e 0 : ℝ) : ℂ) * (Real.rpow x s : ℂ) ^ (e 1) /
          (Real.rpow x w : ℂ) = (Real.rpow x (supportWeight e - w) : ℂ) := by
        have h1 : Real.rpow x (e 0 : ℝ) * Real.rpow x s ^ (e 1) / Real.rpow x w =
            Real.rpow x (supportWeight e - w) := by
          change x ^ (e 0 : ℝ) * (x ^ s) ^ (e 1) / x ^ w = x ^ (supportWeight e - w)
          rw [← Real.rpow_natCast (x ^ s) (e 1), ← Real.rpow_mul hx.le s (e 1 : ℝ),
            ← Real.rpow_add hx, ← Real.rpow_sub hx]
        have h2 := congrArg Complex.ofReal h1
        simpa [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow] using h2
      have hxe0 : (Complex.ofReal x) ^ (e 0) = (Real.rpow x (e 0 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow]
        exact congrArg Complex.ofReal (Real.rpow_natCast x (e 0)).symm
      rw [hxe0, ← hpow, div_pow]
      field_simp
    have hterm : ∀ e ∈ Q.support,
        Tendsto (fun x : ℝ => Q.coeff e * (Y x / (Real.rpow x s : ℂ)) ^ (e 1) *
            (Real.rpow x (supportWeight e - w) : ℂ)) (𝓝[>] (0 : ℝ))
          (𝓝 (if supportWeight e = w then Q.coeff e * b ^ (e 1) else 0)) := by
      intro e he
      by_cases hew : supportWeight e = w
      · rw [ite_eq_left hew]
        have h1 : Tendsto (fun x : ℝ => Q.coeff e * (Y x / (Real.rpow x s : ℂ)) ^ (e 1) *
            (Real.rpow x (supportWeight e - w) : ℂ)) (𝓝[>] (0 : ℝ))
            (𝓝 (Q.coeff e * b ^ (e 1) * 1)) := by
          refine ((tendsto_const_nhds.mul (hlead.pow (e 1))).mul ?_)
          have hzero : (fun x : ℝ => (Real.rpow x (supportWeight e - w) : ℂ)) = fun _ => 1 := by
            ext x
            simp [hew]
          rw [hzero]
          exact tendsto_const_nhds
        simpa using h1
      · rw [ite_eq_right hew]
        have hpos : 0 < supportWeight e - w :=
          sub_pos.2 (lt_of_le_of_ne (hmin e he) (Ne.symm hew))
        have hrpow0 : Tendsto (fun x : ℝ => Real.rpow x (supportWeight e - w))
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have hca := (Real.continuousAt_rpow_const 0 (supportWeight e - w)
            (Or.inr hpos.le)).tendsto
          rw [Real.zero_rpow hpos.ne'] at hca
          exact hca.mono_left nhdsWithin_le_nhds
        have h1 : Tendsto (fun x : ℝ => Q.coeff e * (Y x / (Real.rpow x s : ℂ)) ^ (e 1) *
            (Real.rpow x (supportWeight e - w) : ℂ)) (𝓝[>] (0 : ℝ))
            (𝓝 (Q.coeff e * b ^ (e 1) * 0)) :=
          (tendsto_const_nhds.mul (hlead.pow (e 1))).mul
            (Complex.continuous_ofReal.continuousAt.tendsto.comp hrpow0)
        simpa using h1
    have hsum_tend : ∀ F : Finset (Fin 2 →₀ ℕ), F ⊆ Q.support →
        Tendsto (fun x : ℝ => ∑ e ∈ F, Q.coeff e * (Y x / (Real.rpow x s : ℂ)) ^ (e 1) *
            (Real.rpow x (supportWeight e - w) : ℂ)) (𝓝[>] (0 : ℝ))
          (𝓝 (∑ e ∈ F, if supportWeight e = w then Q.coeff e * b ^ (e 1) else 0)) := by
      intro F hF
      classical
      induction F using Finset.induction_on with
      | empty => simp
      | @insert a F ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hterm a (hF (Finset.mem_insert_self a F))).add
          (ih (hF.trans' (Finset.subset_insert a F)))
    refine (hsum_tend Q.support Finset.Subset.rfl).congr' ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hrew x hx).symm
  have hlim_zero : Tendsto (fun x : ℝ => Q.eval ![Complex.ofReal x, Y x] / (Real.rpow x w : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hroot] with x hx
    simp [hx]
  have hsum0 : ∑ e ∈ Q.support, (if supportWeight e = w then Q.coeff e * b ^ (e 1) else 0) = 0 :=
    tendsto_nhds_unique hlim_sum hlim_zero
  have htwo : ∃ e₁ ∈ Q.support, ∃ e₂ ∈ Q.support,
      e₁ ≠ e₂ ∧ supportWeight e₁ = w ∧ supportWeight e₂ = w := by
    by_contra hno
    push Not at hno
    have huniq : ∀ e ∈ Q.support, e ≠ e₀ → supportWeight e ≠ w := fun e he hne hw =>
      hno e₀ he₀ e he hne.symm rfl hw
    have hsingle : ∑ e ∈ Q.support,
        (if supportWeight e = w then Q.coeff e * b ^ (e 1) else 0) =
        Q.coeff e₀ * b ^ (e₀ 1) := by
      rw [Finset.sum_eq_single e₀]
      · simp [w]
      · intro e he hne
        rw [ite_eq_right (huniq e he hne)]
      · intro hnot
        exact absurd he₀ hnot
    rw [hsingle] at hsum0
    rcases mul_eq_zero.1 hsum0 with hc | hbp
    · exact MvPolynomial.mem_support_iff.1 he₀ hc
    · exact pow_ne_zero _ hb hbp
  exact ⟨w, hleast, hpoly, htwo, hface_eval.trans hsum0⟩

end WantedExt.Combinatorics.NewtonFaceLeadingTermWanted
