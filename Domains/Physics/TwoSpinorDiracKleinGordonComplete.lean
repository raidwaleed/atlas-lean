/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Physlib.Relativity.Fermions.Weyl.Metric

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Two-spinor form of the Dirac equation -/

open Matrix

namespace WantedExt.Physics

/-- First partial derivative of a complex field `φ` on Minkowski space `Fin 4 → ℝ` along
coordinate `i`, as the one-dimensional derivative of `φ` restricted to the coordinate line
through `x`. -/
@[expose]
public noncomputable def firstPartial (i : Fin 4) (φ : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) : ℂ :=
  deriv (fun s => φ (Function.update x i s)) (x i)

/-- Second partial derivative of a complex field `φ` on Minkowski space `Fin 4 → ℝ` along
coordinate `i`, as the iterated one-dimensional derivative of `φ` restricted to the coordinate
line through `x`. -/
@[expose]
public noncomputable def secondPartial (i : Fin 4) (φ : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) : ℂ :=
  deriv (fun t => deriv (fun s => φ (Function.update x i s)) t) (x i)

/-- The d'Alembertian `□ = ∂₀² - ∂₁² - ∂₂² - ∂₃²` on Minkowski space `Fin 4 → ℝ`, with
coordinate `0` as time, encoding the signature `(+, -, -, -)`. -/
@[expose] public noncomputable def dalambertian (φ : (Fin 4 → ℝ) → ℂ) : (Fin 4 → ℝ) → ℂ :=
  fun x => secondPartial 0 φ x - secondPartial 1 φ x - secondPartial 2 φ x - secondPartial 3 φ x

/-- The identity matrix followed by the three Pauli matrices, `σ₀ = I` and
`σ₁, σ₂, σ₃` the Pauli matrices, as the unnormalized spinor symbols. -/
@[expose] public noncomputable def pauliMatrix4 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- The normalized Infeld–van der Waerden symbols `σₐ/√2`. -/
@[expose] public noncomputable def sigmaSymbol (a : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • pauliMatrix4 a

/-- The lowered spinor coordinate derivative `∇_{AA'} = σ_{AA'}^a ∂ₐ` applied to a scalar
field, with the normalized symbols `sigmaSymbol`. -/
@[expose]
public noncomputable def nablaDown (A A' : Fin 2) (φ : (Fin 4 → ℝ) → ℂ) : (Fin 4 → ℝ) → ℂ :=
  fun x => ∑ a : Fin 4, sigmaSymbol a A A' * firstPartial a φ x

/-- The raised spinor coordinate derivative `∇^{AA'} = ε^{AB} ε^{A'B'} ∇_{BB'}` applied to a
scalar field, where the spinor metric `ε^{AB} = ε^{A'B'}` has `ε^{01} = -ε^{10} = 1` and
`ε^{00} = ε^{11} = 0`. -/
@[expose] public noncomputable def nablaUp (A A' : Fin 2) (φ : (Fin 4 → ℝ) → ℂ) : (Fin 4 → ℝ) → ℂ :=
  fun x => ∑ B : Fin 2, ∑ B' : Fin 2,
    Fermion.metricRaw A B * Fermion.metricRaw A' B' * nablaDown B B' φ x

/-- The Dirac operator `∇^{AA'} α_A` contracting the unprimed index of a two-component
spinor field. -/
@[expose]
public noncomputable def diracUp (α : Fin 2 → (Fin 4 → ℝ) → ℂ) : Fin 2 → (Fin 4 → ℝ) → ℂ :=
  fun A' x => ∑ A : Fin 2, nablaUp A A' (α A) x

/-- The Dirac operator `∇_{AA'} β^{A'}` contracting the primed index of a two-component
spinor field. -/
@[expose]
public noncomputable def diracDown (β : Fin 2 → (Fin 4 → ℝ) → ℂ) : Fin 2 → (Fin 4 → ℝ) → ℂ :=
  fun A x => ∑ A' : Fin 2, nablaDown A A' (β A') x

section Helpers

private lemma hasDerivAt_update (x : Fin 4 → ℝ) (i : Fin 4) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Function.update x i s) (Pi.single i (1 : ℝ)) t := by
  have h : (fun s : ℝ => Function.update x i s) =
      fun s => Function.update x i 0 + s • Pi.single i (1 : ℝ) := by
    funext s j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [h]
  simpa using ((hasDerivAt_id t).smul_const (Pi.single i (1 : ℝ))).const_add
    (Function.update x i 0)

private lemma firstPartial_eq_fderiv {φ : (Fin 4 → ℝ) → ℂ} (hφ : Differentiable ℝ φ)
    (i : Fin 4) (x : Fin 4 → ℝ) :
    firstPartial i φ x = fderiv ℝ φ x (Pi.single i 1) := by
  have hu := hasDerivAt_update x i (x i)
  have hupd : Function.update x i (x i) = x := Function.update_eq_self i x
  have hfd : HasFDerivAt φ (fderiv ℝ φ (Function.update x i (x i)))
      (Function.update x i (x i)) := (hφ _).hasFDerivAt
  have hcomp := hfd.comp_hasDerivAt (x i) hu
  rw [hupd] at hcomp
  exact hcomp.deriv

private lemma contDiff_firstPartial {φ : (Fin 4 → ℝ) → ℂ} (hφ : ContDiff ℝ 2 φ) (i : Fin 4) :
    ContDiff ℝ 1 (firstPartial i φ) := by
  have heq : firstPartial i φ = fun x => fderiv ℝ φ x (Pi.single i 1) := by
    funext x
    exact firstPartial_eq_fderiv (hφ.differentiable (by norm_num)) i x
  rw [heq]
  exact (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private lemma secondPartial_eq_firstPartial (φ : (Fin 4 → ℝ) → ℂ) (i : Fin 4) (x : Fin 4 → ℝ) :
    secondPartial i φ x = firstPartial i (firstPartial i φ) x := by
  simp only [secondPartial, firstPartial, Function.update_idem, Function.update_self]

private lemma firstPartial_comm {φ : (Fin 4 → ℝ) → ℂ} (hφ : ContDiff ℝ 2 φ)
    (i j : Fin 4) (x : Fin 4 → ℝ) :
    firstPartial i (firstPartial j φ) x = firstPartial j (firstPartial i φ) x := by
  have hdiff1 : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hdiff_fd : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have heq : ∀ k, firstPartial k φ = fun z => fderiv ℝ φ z (Pi.single k 1) := fun k => by
    funext z; exact firstPartial_eq_fderiv hdiff1 k z
  have hstep : ∀ a b : Fin 4,
      firstPartial a (firstPartial b φ) x =
        fderiv ℝ (fderiv ℝ φ) x (Pi.single a 1) (Pi.single b 1) := by
    intro a b
    have h1 : firstPartial a (firstPartial b φ) x =
        fderiv ℝ (fun z => fderiv ℝ φ z (Pi.single b 1)) x (Pi.single a 1) := by
      rw [firstPartial_eq_fderiv ((contDiff_firstPartial hφ b).differentiable one_ne_zero) a x,
        heq b]
    rw [h1]
    have hclm := (hdiff_fd x).hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single b (1 : ℝ)) x)
    have happ := congrArg (fun L => L (Pi.single a 1)) hclm.fderiv
    simpa using happ
  rw [hstep i j, hstep j i]
  exact (hφ.contDiffAt.isSymmSndFDerivAt (by simp)).eq (Pi.single i 1) (Pi.single j 1)

private lemma firstPartial_const_mul (c : ℂ) (φ : (Fin 4 → ℝ) → ℂ) (i : Fin 4) (x : Fin 4 → ℝ) :
    firstPartial i (fun z => c * φ z) x = c * firstPartial i φ x := by
  simp only [firstPartial]
  exact deriv_const_mul_field c

private lemma firstPartial_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin 4 → ℝ) → ℂ)
    (hf : ∀ k ∈ s, Differentiable ℝ (f k)) (i : Fin 4) (x : Fin 4 → ℝ) :
    firstPartial i (fun z => ∑ k ∈ s, f k z) x = ∑ k ∈ s, firstPartial i (f k) x := by
  have hsum_diff : Differentiable ℝ (fun z => ∑ k ∈ s, f k z) := by
    intro z
    exact DifferentiableAt.fun_sum fun k hk => hf k hk z
  rw [firstPartial_eq_fderiv hsum_diff i x]
  have hfd : HasFDerivAt (fun z => ∑ k ∈ s, f k z)
      (∑ k ∈ s, fderiv ℝ (f k) x) x :=
    HasFDerivAt.fun_sum fun k hk => (hf k hk x).hasFDerivAt
  rw [hfd.fderiv, sum_apply]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [firstPartial_eq_fderiv (hf k hk) i x]

private lemma firstPartial_smul (c : ℂ) (φ : (Fin 4 → ℝ) → ℂ) (i : Fin 4) (x : Fin 4 → ℝ) :
    firstPartial i (c • φ) x = c * firstPartial i φ x :=
  firstPartial_const_mul c φ i x

private lemma diracDown_smul (c : ℂ) (β : Fin 2 → (Fin 4 → ℝ) → ℂ) :
    diracDown (c • β) = c • diracDown β := by
  funext A x
  simp only [diracDown, nablaDown, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A' _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [firstPartial_smul]
  ring

private lemma diracUp_smul (c : ℂ) (α : Fin 2 → (Fin 4 → ℝ) → ℂ) :
    diracUp (c • α) = c • diracUp α := by
  funext A' x
  simp only [diracUp, nablaUp, nablaDown, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  refine Finset.sum_congr rfl fun B _ => ?_
  refine Finset.sum_congr rfl fun B' _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [firstPartial_smul]
  ring

private noncomputable def etaCoeff (a : Fin 4) : ℂ :=
  if a = 0 then 1 else -1

private noncomputable def pauliUp (a : Fin 4) (A A' : Fin 2) : ℂ :=
  ∑ B : Fin 2, ∑ B' : Fin 2,
    Fermion.metricRaw A B * Fermion.metricRaw A' B' * pauliMatrix4 a B B'

private noncomputable def sigmaUp (a : Fin 4) (A A' : Fin 2) : ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * pauliUp a A A'

private lemma nablaUp_eq_sum (A A' : Fin 2) (φ : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) :
    nablaUp A A' φ x = ∑ a : Fin 4, sigmaUp a A A' * firstPartial a φ x := by
  simp only [nablaUp, nablaDown, sigmaUp, pauliUp, sigmaSymbol, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul]
  have h1 : ∀ B : Fin 2,
      (∑ B' : Fin 2, ∑ a : Fin 4,
        Fermion.metricRaw A B * Fermion.metricRaw A' B' *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * pauliMatrix4 a B B' * firstPartial a φ x)) =
      ∑ a : Fin 4, ∑ B' : Fin 2,
        Fermion.metricRaw A B * Fermion.metricRaw A' B' *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * pauliMatrix4 a B B' * firstPartial a φ x) :=
    fun _ => Finset.sum_comm
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun B _ => ?_
  refine Finset.sum_congr rfl fun B' _ => ?_
  ring

private lemma differentiable_nablaUp {φ : (Fin 4 → ℝ) → ℂ} (hφ : ContDiff ℝ 2 φ)
    (A A' : Fin 2) : Differentiable ℝ (nablaUp A A' φ) := by
  have heq : nablaUp A A' φ = fun x => ∑ a : Fin 4, sigmaUp a A A' * firstPartial a φ x := by
    funext x; exact nablaUp_eq_sum A A' φ x
  rw [heq]
  intro x
  refine DifferentiableAt.fun_sum fun a _ => ?_
  exact (differentiableAt_const _).mul
    ((contDiff_firstPartial hφ a).differentiable one_ne_zero x)

private lemma differentiable_nablaDown {φ : (Fin 4 → ℝ) → ℂ} (hφ : ContDiff ℝ 2 φ)
    (A A' : Fin 2) : Differentiable ℝ (nablaDown A A' φ) := by
  intro x
  refine DifferentiableAt.fun_sum fun a _ => ?_
  exact (differentiableAt_const _).mul
    ((contDiff_firstPartial hφ a).differentiable one_ne_zero x)

private lemma pauli_downUp_symm (A B : Fin 2) (a b : Fin 4) :
    ∑ A' : Fin 2, (pauliMatrix4 a A A' * pauliUp b B A' +
      pauliMatrix4 b A A' * pauliUp a B A') =
      if A = B ∧ a = b then 2 * etaCoeff a else 0 := by
  fin_cases A <;> fin_cases B <;> fin_cases a <;> fin_cases b <;>
    simp [pauliUp, pauliMatrix4, Fermion.metricRaw, etaCoeff, Fin.sum_univ_two] <;>
    ring_nf

private lemma pauli_upDown_symm (A' B' : Fin 2) (a b : Fin 4) :
    ∑ A : Fin 2, (pauliUp a A A' * pauliMatrix4 b A B' +
      pauliUp b A A' * pauliMatrix4 a A B') =
      if A' = B' ∧ a = b then 2 * etaCoeff a else 0 := by
  fin_cases A' <;> fin_cases B' <;> fin_cases a <;> fin_cases b <;>
    simp [pauliUp, pauliMatrix4, Fermion.metricRaw, etaCoeff, Fin.sum_univ_two] <;>
    ring_nf

private lemma inv_sqrt_two_sq :
    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = (2 : ℂ)⁻¹ := by
  have h : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← Complex.ofReal_mul, h]
  norm_num

private lemma sigma_downUp_symm (A B : Fin 2) (a b : Fin 4) :
    ∑ A' : Fin 2, (sigmaSymbol a A A' * sigmaUp b B A' +
      sigmaSymbol b A A' * sigmaUp a B A') =
      if A = B ∧ a = b then etaCoeff a else 0 := by
  have hfac : ∑ A' : Fin 2, (sigmaSymbol a A A' * sigmaUp b B A' +
      sigmaSymbol b A A' * sigmaUp a B A') =
      (2 : ℂ)⁻¹ * ∑ A' : Fin 2, (pauliMatrix4 a A A' * pauliUp b B A' +
        pauliMatrix4 b A A' * pauliUp a B A') := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A' _ => ?_
    simp only [sigmaSymbol, sigmaUp, Matrix.smul_apply, smul_eq_mul]
    rw [← inv_sqrt_two_sq]
    ring
  rw [hfac, pauli_downUp_symm]
  split_ifs <;> ring

private lemma sigma_upDown_symm (A' B' : Fin 2) (a b : Fin 4) :
    ∑ A : Fin 2, (sigmaUp a A A' * sigmaSymbol b A B' +
      sigmaUp b A A' * sigmaSymbol a A B') =
      if A' = B' ∧ a = b then etaCoeff a else 0 := by
  have hfac : ∑ A : Fin 2, (sigmaUp a A A' * sigmaSymbol b A B' +
      sigmaUp b A A' * sigmaSymbol a A B') =
      (2 : ℂ)⁻¹ * ∑ A : Fin 2, (pauliUp a A A' * pauliMatrix4 b A B' +
        pauliUp b A A' * pauliMatrix4 a A B') := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [sigmaSymbol, sigmaUp, Matrix.smul_apply, smul_eq_mul]
    rw [← inv_sqrt_two_sq]
    ring
  rw [hfac, pauli_upDown_symm]
  split_ifs <;> ring

private lemma two_mul_diracDown_diracUp {α : Fin 2 → (Fin 4 → ℝ) → ℂ}
    (hα : ∀ A, ContDiff ℝ 2 (α A)) (A : Fin 2) (x : Fin 4 → ℝ) :
    2 * diracDown (diracUp α) A x = dalambertian (α A) x := by
  have hexpand : diracDown (diracUp α) A x =
      ∑ B : Fin 2, ∑ a : Fin 4, ∑ b : Fin 4,
        (∑ A' : Fin 2, sigmaSymbol a A A' * sigmaUp b B A') *
          firstPartial a (firstPartial b (α B)) x := by
    simp only [diracDown, nablaDown]
    have h1 : ∀ A' : Fin 2, ∀ a : Fin 4,
        firstPartial a (fun z => ∑ B : Fin 2, nablaUp B A' (α B) z) x =
          ∑ B : Fin 2, ∑ b : Fin 4, sigmaUp b B A' * firstPartial a (firstPartial b (α B)) x := by
      intro A' a
      rw [firstPartial_sum Finset.univ (fun B => nablaUp B A' (α B))
        (fun B _ => differentiable_nablaUp (hα B) B A') a x]
      refine Finset.sum_congr rfl fun B _ => ?_
      have hnu : nablaUp B A' (α B) =
          fun z => ∑ b : Fin 4, sigmaUp b B A' * firstPartial b (α B) z := by
        funext z; exact nablaUp_eq_sum B A' (α B) z
      rw [hnu, firstPartial_sum Finset.univ
        (fun b z => sigmaUp b B A' * firstPartial b (α B) z)
        (fun b _ z => (differentiableAt_const _).mul
          ((contDiff_firstPartial (hα B) b).differentiable one_ne_zero z)) a x]
      refine Finset.sum_congr rfl fun b _ => ?_
      exact firstPartial_const_mul _ _ a x
    change ∑ A' : Fin 2, ∑ a : Fin 4, sigmaSymbol a A A' *
      firstPartial a (fun z => ∑ B : Fin 2, nablaUp B A' (α B) z) x = _
    simp_rw [h1]
    have hmul : ∀ A' : Fin 2,
        (∑ a : Fin 4, sigmaSymbol a A A' *
          ∑ B : Fin 2, ∑ b : Fin 4, sigmaUp b B A' * firstPartial a (firstPartial b (α B)) x) =
        ∑ B : Fin 2, ∑ a : Fin 4, ∑ b : Fin 4,
          sigmaSymbol a A A' * sigmaUp b B A' * firstPartial a (firstPartial b (α B)) x := by
      intro A'
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun B _ => ?_
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    simp_rw [hmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
  rw [hexpand, two_mul]
  have hswap : (∑ B : Fin 2, ∑ a : Fin 4, ∑ b : Fin 4,
      (∑ A' : Fin 2, sigmaSymbol a A A' * sigmaUp b B A') *
        firstPartial a (firstPartial b (α B)) x) =
      ∑ B : Fin 2, ∑ a : Fin 4, ∑ b : Fin 4,
        (∑ A' : Fin 2, sigmaSymbol b A A' * sigmaUp a B A') *
          firstPartial a (firstPartial b (α B)) x := by
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [firstPartial_comm (hα B) b a x]
  conv_lhs => rhs; rw [hswap]
  simp_rw [← Finset.sum_add_distrib, ← add_mul, ← Finset.sum_add_distrib, sigma_downUp_symm]
  simp only [dalambertian, secondPartial_eq_firstPartial, etaCoeff,
    Fin.sum_univ_four, Fin.sum_univ_two]
  fin_cases A <;> simp <;> ring

private lemma two_mul_diracUp_diracDown {β : Fin 2 → (Fin 4 → ℝ) → ℂ}
    (hβ : ∀ A', ContDiff ℝ 2 (β A')) (A' : Fin 2) (x : Fin 4 → ℝ) :
    2 * diracUp (diracDown β) A' x = dalambertian (β A') x := by
  have hexpand : diracUp (diracDown β) A' x =
      ∑ B' : Fin 2, ∑ a : Fin 4, ∑ b : Fin 4,
        (∑ A : Fin 2, sigmaUp a A A' * sigmaSymbol b A B') *
          firstPartial a (firstPartial b (β B')) x := by
    simp only [diracUp, nablaUp_eq_sum]
    have h1 : ∀ A : Fin 2, ∀ a : Fin 4,
        firstPartial a (fun z => ∑ B' : Fin 2, nablaDown A B' (β B') z) x =
          ∑ B' : Fin 2, ∑ b : Fin 4,
            sigmaSymbol b A B' * firstPartial a (firstPartial b (β B')) x := by
      intro A a
      rw [firstPartial_sum Finset.univ (fun B' => nablaDown A B' (β B'))
        (fun B' _ => differentiable_nablaDown (hβ B') A B') a x]
      refine Finset.sum_congr rfl fun B' _ => ?_
      have hnd : nablaDown A B' (β B') =
          fun z => ∑ b : Fin 4, sigmaSymbol b A B' * firstPartial b (β B') z := rfl
      rw [hnd, firstPartial_sum Finset.univ
        (fun b z => sigmaSymbol b A B' * firstPartial b (β B') z)
        (fun b _ z => (differentiableAt_const _).mul
          ((contDiff_firstPartial (hβ B') b).differentiable one_ne_zero z)) a x]
      refine Finset.sum_congr rfl fun b _ => ?_
      exact firstPartial_const_mul _ _ a x
    change ∑ A : Fin 2, ∑ a : Fin 4, sigmaUp a A A' *
      firstPartial a (fun z => ∑ B' : Fin 2, nablaDown A B' (β B') z) x = _
    simp_rw [h1]
    have hmul : ∀ A : Fin 2,
        (∑ a : Fin 4, sigmaUp a A A' *
          ∑ B' : Fin 2, ∑ b : Fin 4,
            sigmaSymbol b A B' * firstPartial a (firstPartial b (β B')) x) =
        ∑ B' : Fin 2, ∑ a : Fin 4, ∑ b : Fin 4,
          sigmaUp a A A' * sigmaSymbol b A B' * firstPartial a (firstPartial b (β B')) x := by
      intro A
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun B' _ => ?_
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    simp_rw [hmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
  rw [hexpand, two_mul]
  have hswap : (∑ B' : Fin 2, ∑ a : Fin 4, ∑ b : Fin 4,
      (∑ A : Fin 2, sigmaUp a A A' * sigmaSymbol b A B') *
        firstPartial a (firstPartial b (β B')) x) =
      ∑ B' : Fin 2, ∑ a : Fin 4, ∑ b : Fin 4,
        (∑ A : Fin 2, sigmaUp b A A' * sigmaSymbol a A B') *
          firstPartial a (firstPartial b (β B')) x := by
    refine Finset.sum_congr rfl fun B' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [firstPartial_comm (hβ B') b a x]
  conv_lhs => rhs; rw [hswap]
  simp_rw [← Finset.sum_add_distrib, ← add_mul, ← Finset.sum_add_distrib, sigma_upDown_symm]
  simp only [dalambertian, secondPartial_eq_firstPartial, etaCoeff,
    Fin.sum_univ_four, Fin.sum_univ_two]
  fin_cases A' <;> simp <;> ring

end Helpers

/-- Let `μ > 0`. If two-component spinor fields satisfy the Dirac equations
`∇^{AA'} α_A = μ β^{A'}` and `∇_{AA'} β^{A'} = -μ α_A` in flat spacetime, then each
component satisfies the Klein–Gordon equation with mass `m = √2 μ`.

Minkowski space is `Fin 4 → ℝ` with coordinate `0` as time, of signature `(+, -, -, -)`.
`diracUp` is the spinor derivative contracting the unprimed index (`∇^{AA'}`) and `diracDown`
the one contracting the primed index (`∇_{AA'}`); both index spaces are `Fin 2`. They are the
normalized sigma-matrix contractions of the coordinate derivatives: the symbols are
`σₐ/√2` with `σ₀ = I` and `σ₁, σ₂, σ₃` the Pauli matrices, and index raising uses the
spinor metric, so that `∇_{AA'} ∇^{BA'} = ½ δ_A{}^B □` and
`∇^{AB'} ∇_{AA'} = ½ δ_{A'}{}^{B'} □`. The operators are plain functions on fields, with no
linearity claimed outside the `C^2` fields of the hypotheses. The Dirac equations then give
`(□ + 2μ²) α_A = 0` and `(□ + 2μ²) β^{A'} = 0`, hence with `m = √2 μ` both satisfy
`(□ + m²) φ = 0`.

Sources: R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 1*, Cambridge University
Press, 1984, Chapter 4. R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 2*,
Cambridge University Press, 1986. H. K. Dreiner, H. E. Haber and S. P. Martin, "Two-component
spinor techniques and Feynman rules for quantum field theory and supersymmetry", Physics
Reports 494 (2010), 1–196, Section 3.2, eq. (3.2.18), and Section 3.1. -/
public theorem two_spinor_dirac_klein_gordon
    (μ : ℝ) (hμ : 0 < μ)
    (α β : Fin 2 → (Fin 4 → ℝ) → ℂ)
    (hα : ∀ A, ContDiff ℝ 2 (α A))
    (hβ : ∀ A', ContDiff ℝ 2 (β A'))
    (hDirac1 : diracUp α = (μ : ℂ) • β)
    (hDirac2 : diracDown β = (-(μ : ℂ)) • α) :
    (∀ A, dalambertian (α A) + (2 * (μ : ℂ) ^ 2) • (α A) = 0) ∧
    (∀ A', dalambertian (β A') + (2 * (μ : ℂ) ^ 2) • (β A') = 0) ∧
    ∀ m : ℝ, m = Real.sqrt 2 * μ →
      (∀ A, dalambertian (α A) + (m : ℂ) ^ 2 • (α A) = 0) ∧
      (∀ A', dalambertian (β A') + (m : ℂ) ^ 2 • (β A') = 0) := by
  have _ := hμ
  have hα_kg : ∀ A, dalambertian (α A) + (2 * (μ : ℂ) ^ 2) • (α A) = 0 := by
    intro A
    funext x
    have hcomp : diracDown (diracUp α) A x = -(μ : ℂ) ^ 2 * α A x := by
      rw [hDirac1, diracDown_smul, hDirac2]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have hdal := two_mul_diracDown_diracUp hα A x
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    rw [← hdal, hcomp]
    ring
  have hβ_kg : ∀ A', dalambertian (β A') + (2 * (μ : ℂ) ^ 2) • (β A') = 0 := by
    intro A'
    funext x
    have hcomp : diracUp (diracDown β) A' x = -(μ : ℂ) ^ 2 * β A' x := by
      rw [hDirac2, diracUp_smul, hDirac1]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have hdal := two_mul_diracUp_diracDown hβ A' x
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    rw [← hdal, hcomp]
    ring
  refine ⟨hα_kg, hβ_kg, fun m hm => ?_⟩
  have hm_sq : (m : ℂ) ^ 2 = 2 * (μ : ℂ) ^ 2 := by
    have hreal : m ^ 2 = 2 * μ ^ 2 := by
      rw [hm, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact_mod_cast hreal
  rw [hm_sq]
  exact ⟨hα_kg, hβ_kg⟩

end WantedExt.Physics
