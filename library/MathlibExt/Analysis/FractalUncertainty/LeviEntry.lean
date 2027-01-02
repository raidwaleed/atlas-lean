/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.TwistedPartials
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The matrix of commutators on a test vector

Resolve a complex vector into real and imaginary components in a real orthonormal basis.
Pairing the two first-order operators in the order dictated by the formal adjoint gives
the real Hessian trace on the corresponding complex line.
-/

open Complex
open scoped ContDiff ComplexConjugate

namespace FractalUncertainty

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type} [Fintype ι] {Φ : E × E → ℝ}

private noncomputable def pairVec (v : E) (a : ℂ) : E × E :=
  a.re • (v, (0 : E)) + a.im • ((0 : E), v)

private lemma rotate_pairVec (v : E) (a : ℂ) :
    turn (pairVec v a) = (-a.im) • (v, (0 : E)) + a.re • ((0 : E), v) := by
  ext <;> simp [turn, pairVec]

private lemma entry_real (hΦ : ContDiff ℝ ∞ Φ) (z : E × E) (v w : E) (a b : ℂ) :
    (conj a * (leviEntry Φ v w z * b)).re =
      second Φ z (pairVec v a) (pairVec w b) +
        second Φ z (turn (pairVec v a)) (turn (pairVec w b)) := by
  rw [leviEntry_eq hΦ, rotate_pairVec, rotate_pairVec]
  simp only [pairVec, second, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    mul_re, mul_im, ofReal_re, ofReal_im, conj_re, conj_im, add_re, add_im, sub_re, sub_im,
    I_re, I_im]
  ring

omit [InnerProductSpace ℝ E] in
private lemma turn_sum (u : ι → E × E) : turn (∑ i, u i) = ∑ i, turn (u i) := by
  ext <;> simp [turn, Prod.fst_sum, Prod.snd_sum]

private lemma second_sum (Φ : E × E → ℝ) (z : E × E) (u : ι → E × E) :
    second Φ z (∑ i, u i) (∑ i, u i) = ∑ i, ∑ j, second Φ z (u i) (u j) := by
  simp only [second, map_sum, sum_apply]
  exact Finset.sum_comm

private lemma pairVec_norm (e : OrthonormalBasis ι ℝ E) (a : ι → ℂ) :
    radiusSq (∑ i, pairVec (e i) (a i)) = ∑ i, ‖a i‖ ^ 2 := by
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ (a i).re
  let w : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ (a i).im
  have hu : ∑ i, pairVec (e i) (a i) = (e.repr.symm v, e.repr.symm w) := by
    rw [← e.sum_repr_symm, ← e.sum_repr_symm]
    ext <;> simp [pairVec, Prod.fst_sum, Prod.snd_sum, v, w]
  rw [hu, radiusSq]
  simp only [LinearIsometryEquiv.norm_map, EuclideanSpace.real_norm_sq_eq,
    ← Finset.sum_add_distrib, Complex.sq_norm, Complex.normSq_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [v, w, sq]

/-- For smooth `Φ`, a lower bound `c` on the complex line trace per squared length
also bounds the real part of the Levi matrix pairing from below by `c` times the squared
norm of the complex coefficient vector in any real orthonormal basis. -/
public theorem leviEntry_lower (hΦ : ContDiff ℝ ∞ Φ) (z : E × E) {c : ℝ}
    (hc : ∀ v, c * radiusSq v ≤ tracePair Φ z v) (e : OrthonormalBasis ι ℝ E) (a : ι → ℂ) :
    c * (∑ i, ‖a i‖ ^ 2) ≤ (∑ i, ∑ j, conj (a i) * (leviEntry Φ (e i) (e j) z * a j)).re := by
  have h := hc (∑ i, pairVec (e i) (a i))
  rw [pairVec_norm e a, tracePair, turn_sum, second_sum, second_sum] at h
  simpa only [re_sum, entry_real hΦ, Finset.sum_add_distrib] using h

end FractalUncertainty
