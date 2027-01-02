/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.LogPotential
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Ring

/-!
# First-order operators in real coordinates

Use the real product space with its product norm. In these coordinates the two complex
operators have coefficients `I` and `-I` on the imaginary derivative. We conjugate by a
half-density to work in ordinary, rather than weighted, square-integrable spaces.
-/

open Complex
open scoped ContDiff ComplexConjugate

namespace FractalUncertainty

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For `v` a real direction, differentiate in the real copy of `v` and add `c` times
the derivative in the imaginary copy. At `c = I` this is twice the antiholomorphic partial. -/
@[expose] public noncomputable def partialPair (c : ℂ) (v : E) (f : E × E → ℂ) (z : E × E) : ℂ :=
  fderiv ℝ f z (v, 0) + c * fderiv ℝ f z (0, v)

/-- The first-order operator with scalar coefficient `b` on the potential derivative.
For real `b` it is conjugation of `partialPair` by the exponential of `b * Φ`. -/
@[expose] public noncomputable def twisted (Φ : E × E → ℝ) (b c : ℂ) (v : E)
    (f : E × E → ℂ) (z : E × E) : ℂ :=
  partialPair c v f z + b * partialPair c v (fun w ↦ (Φ w : ℂ)) z * f z

/-- Twice the antiholomorphic partial conjugated by multiplication by `exp(Φ/2)`. -/
@[expose] public noncomputable def forward (Φ : E × E → ℝ) := twisted Φ (1 / 2) I

/-- The negative formal adjoint of `forward` for Lebesgue measure. -/
@[expose] public noncomputable def backward (Φ : E × E → ℝ) := twisted Φ (-1 / 2) (-I)

variable {Φ : E × E → ℝ} {f g : E × E → ℂ} {c b : ℂ} {v : E}

/-- Each partial with constant coefficients preserves smoothness. -/
public lemma smooth_partialPair (hf : ContDiff ℝ ∞ f) (c : ℂ) (v : E) :
    ContDiff ℝ ∞ (partialPair c v f) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact (hd.clm_apply contDiff_const).add (contDiff_const.mul (hd.clm_apply contDiff_const))

/-- A smooth potential gives a twisted operator preserving smoothness. -/
public lemma smooth_twisted (hΦ : ContDiff ℝ ∞ Φ) (hf : ContDiff ℝ ∞ f) (b c : ℂ) (v : E) :
    ContDiff ℝ ∞ (twisted Φ b c v f) := by
  have hr : ContDiff ℝ ∞ (fun w ↦ (Φ w : ℂ)) := ofRealCLM.contDiff.comp hΦ
  exact (smooth_partialPair hf c v).add ((contDiff_const.mul (smooth_partialPair hr c v)).mul hf)

/-- Constant-coefficient partials do not enlarge compact support. -/
public lemma compact_partialPair (hf : HasCompactSupport f) (c : ℂ) (v : E) :
    HasCompactSupport (partialPair c v f) := by
  have hc : HasCompactSupport (fun z ↦ c * fderiv ℝ f z (0, v)) :=
    (hf.fderiv_apply ℝ (0, v)).mul_left (f := fun _ ↦ c)
  exact (hf.fderiv_apply ℝ (v, 0)).add hc

/-- Every twisted operator preserves compact support. -/
public lemma compact_twisted (hf : HasCompactSupport f) (Φ : E × E → ℝ) (b c : ℂ) (v : E) :
    HasCompactSupport (twisted Φ b c v f) :=
  (compact_partialPair hf c v).add
    (hf.mul_left (f := fun z ↦ b * partialPair c v (fun w ↦ (Φ w : ℂ)) z))

/-- The constant-coefficient partial of a product of smooth functions. -/
public lemma partialPair_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (c : ℂ) (v : E) (z : E × E) :
    partialPair c v (fun x ↦ f x * g x) z =
      f z * partialPair c v g z + partialPair c v f z * g z := by
  simp only [partialPair, fderiv_fun_mul (hf.differentiable (by simp) z)
    (hg.differentiable (by simp) z), add_apply, smul_apply, smul_eq_mul]
  ring

/-- For a smooth function, conjugation of a partial conjugates both coefficient and input. -/
public lemma partialPair_conj (hf : ContDiff ℝ ∞ f) (c : ℂ) (v : E) (z : E × E) :
    partialPair (conj c) v (fun x ↦ conj (f x)) z = conj (partialPair c v f z) := by
  have hd (w : E × E) : fderiv ℝ (fun x ↦ conj (f x)) z w = conj (fderiv ℝ f z w) := by
    have h := conjCLE.hasFDerivAt.comp z (hf.differentiable (by simp) z).hasFDerivAt
    exact congrArg (fun L : E × E →L[ℝ] ℂ ↦ L w) h.fderiv
  simp only [partialPair, hd, map_mul, map_add]

private lemma partialPair_deriv (hf : ContDiff ℝ ∞ f) (c : ℂ) (v : E) (z w : E × E) :
    fderiv ℝ (partialPair c v f) z w = fderiv ℝ (fderiv ℝ f) z w (v, 0) +
      c * fderiv ℝ (fderiv ℝ f) z w (0, v) := by
  have hd := (hf.fderiv_right (m := 1) (by simp)).differentiable_one z
  have he (u : E × E) := hd.hasFDerivAt.clm_apply (hasFDerivAt_const u z)
  have h := ((he (v, 0)).fun_add ((he (0, v)).const_mul c)).fderiv
  unfold partialPair
  rw [h]
  simp

/-- Mixed constant-coefficient partials commute on smooth functions. -/
public lemma partialPair_comm (hf : ContDiff ℝ ∞ f) (c d : ℂ) (v w : E) (z : E × E) :
    partialPair c v (partialPair d w f) z = partialPair d w (partialPair c v f) z := by
  have hs := (hf.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)
  unfold partialPair at *
  have he := partialPair_deriv hf
  unfold partialPair at he
  rw [he, he, he, he, hs.eq (v, 0) (w, 0), hs.eq (v, 0) (0, w),
    hs.eq (0, v) (w, 0), hs.eq (0, v) (0, w)]
  ring

private lemma partialPair_twisted (hΦ : ContDiff ℝ ∞ Φ) (hf : ContDiff ℝ ∞ f)
    (b c d : ℂ) (v w : E) (z : E × E) :
    partialPair c v (twisted Φ b d w f) z = partialPair c v (partialPair d w f) z +
      b * (partialPair d w (fun x ↦ (Φ x : ℂ)) z * partialPair c v f z +
        partialPair c v (partialPair d w (fun x ↦ (Φ x : ℂ))) z * f z) := by
  let a := partialPair d w (fun x ↦ (Φ x : ℂ))
  have ha : ContDiff ℝ ∞ a := smooth_partialPair (ofRealCLM.contDiff.comp hΦ) d w
  have hb : ContDiff ℝ ∞ (fun x ↦ b * a x) := contDiff_const.mul ha
  have he : partialPair c v (fun x ↦ b * a x) z = b * partialPair c v a z := by
    simp only [partialPair, fderiv_const_mul (ha.differentiable (by simp) z), smul_apply,
      smul_eq_mul]
    ring
  have hd := (smooth_partialPair hf d w).differentiable (by simp) z
  have hp := (hb.mul hf).differentiable (by simp) z
  have hs : partialPair c v (twisted Φ b d w f) z = partialPair c v (partialPair d w f) z +
      partialPair c v (fun x ↦ b * a x * f x) z := by
    unfold twisted
    change partialPair c v (fun x ↦ partialPair d w f x + b * a x * f x) z = _
    have e := fderiv_fun_add hd hp
    unfold partialPair at e ⊢
    rw [e]
    simp only [add_apply]
    ring
  rw [hs, partialPair_mul hb hf, he]
  unfold a
  ring

/-- For a smooth potential and smooth input, the commutator of two twists by that
potential is multiplication by a mixed second derivative times the difference of the
two twisting coefficients. -/
public theorem twisted_comm (hΦ : ContDiff ℝ ∞ Φ) (hf : ContDiff ℝ ∞ f)
    (a b c d : ℂ) (v w : E) (z : E × E) :
    twisted Φ a c v (twisted Φ b d w f) z - twisted Φ b d w (twisted Φ a c v f) z =
      (b - a) * partialPair c v (partialPair d w (fun x ↦ (Φ x : ℂ))) z * f z := by
  have hr : ContDiff ℝ ∞ (fun x ↦ (Φ x : ℂ)) := ofRealCLM.contDiff.comp hΦ
  have expand (u : E) (f : E × E → ℂ) (r s : ℂ) : twisted Φ r s u f z =
      partialPair s u f z + r * partialPair s u (fun x ↦ (Φ x : ℂ)) z * f z := rfl
  rw [expand v (twisted Φ b d w f) a c, expand w (twisted Φ a c v f) b d,
    partialPair_twisted hΦ hf, partialPair_twisted hΦ hf, partialPair_comm hf c d v w,
    partialPair_comm hr d c w v, expand v f a c, expand w f b d]
  ring

/-- For a smooth potential the twisted forward derivatives commute on smooth functions. -/
public lemma forward_comm (hΦ : ContDiff ℝ ∞ Φ) (hf : ContDiff ℝ ∞ f) (v w : E) (z : E × E) :
    forward Φ v (forward Φ w f) z = forward Φ w (forward Φ v f) z := by
  apply sub_eq_zero.mp
  simpa only [sub_self, zero_mul, forward] using twisted_comm hΦ hf (1 / 2) (1 / 2) I I v w z

/-- An entry of four times the Levi form, evaluated on two real coordinate directions. -/
@[expose] public noncomputable def leviEntry (Φ : E × E → ℝ) (v w : E) (z : E × E) : ℂ :=
  partialPair I v (partialPair (-I) w (fun x ↦ (Φ x : ℂ))) z

/-- The backward-forward commutator for a smooth potential and smooth input is
multiplication by the corresponding entry of four times the Levi form. -/
public lemma backward_forward (hΦ : ContDiff ℝ ∞ Φ) (hf : ContDiff ℝ ∞ f)
    (v w : E) (z : E × E) :
    backward Φ w (forward Φ v f) z - forward Φ v (backward Φ w f) z = leviEntry Φ v w z * f z := by
  have hr : ContDiff ℝ ∞ (fun x ↦ (Φ x : ℂ)) := ofRealCLM.contDiff.comp hΦ
  unfold backward forward leviEntry
  rw [twisted_comm hΦ hf, partialPair_comm hr (-I) I w v]
  ring

/-- The first derivative of a real-valued smooth function coerced to the complex numbers. -/
public lemma partialPair_real (hΦ : ContDiff ℝ ∞ Φ) (c : ℂ) (v : E) (z : E × E) :
    partialPair c v (fun x ↦ (Φ x : ℂ)) z =
      (fderiv ℝ Φ z (v, 0) : ℂ) + c * (fderiv ℝ Φ z (0, v) : ℂ) := by
  have he : fderiv ℝ (fun x ↦ (Φ x : ℂ)) z = _ :=
    (ofRealCLM.hasFDerivAt.comp z (hΦ.differentiable (by simp) z).hasFDerivAt).fderiv
  rw [partialPair, he]
  rfl

/-- For a smooth potential, the real and imaginary parts of a Levi entry are combinations
of the four Hessian blocks. -/
public lemma leviEntry_eq (hΦ : ContDiff ℝ ∞ Φ) (v w : E) (z : E × E) :
    leviEntry Φ v w z = (second Φ z (v, 0) (w, 0) : ℂ) + second Φ z (0, v) (0, w) +
      I * ((second Φ z (0, v) (w, 0) : ℂ) - second Φ z (v, 0) (0, w)) := by
  let F := fun x ↦ (Φ x : ℂ)
  have hr : ContDiff ℝ ∞ F := ofRealCLM.contDiff.comp hΦ
  have hd : ContDiff ℝ ∞ (fderiv ℝ Φ) := hΦ.fderiv_right (by simp)
  have he (a b : E × E) : fderiv ℝ (fderiv ℝ F) z a b = (second Φ z a b : ℂ) := by
    have h₁ (x : E × E) : fderiv ℝ F x b = (fderiv ℝ Φ x b : ℂ) := by
      have h := ofRealCLM.hasFDerivAt.comp x (hΦ.differentiable (by simp) x).hasFDerivAt
      exact congrArg (fun A : E × E →L[ℝ] ℂ ↦ A b) h.fderiv
    have h₂ : fderiv ℝ (fun x ↦ fderiv ℝ F x b) z a = fderiv ℝ (fderiv ℝ F) z a b := by
      rw [fderiv_clm_apply ((hr.fderiv_right (m := 1) (by simp)).differentiable_one z)
        (differentiableAt_const b)]
      simp
    have ht : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ Φ x b) := hd.clm_apply contDiff_const
    rw [← h₂, second_eq (hΦ.contDiffAt.of_le (by simp))]
    simp_rw [h₁]
    have h := ofRealCLM.hasFDerivAt.comp z (ht.differentiable (by simp) z).hasFDerivAt
    exact congrArg (fun A : E × E →L[ℝ] ℂ ↦ A a) h.fderiv
  change partialPair I v (partialPair (-I) w F) z = _
  rw [partialPair, partialPair_deriv hr, partialPair_deriv hr, he, he, he, he]
  ring_nf
  rw [I_sq]
  ring

end FractalUncertainty
