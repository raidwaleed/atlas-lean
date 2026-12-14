/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conservation of the energy function of a time-independent Lagrangian

This module proves Arnold's / Noether's theorem on the time derivative and conservation of the
energy function $h(t, x, v) = \partial_v L(t, x, v)\,v - L(t, x, v)$ along solutions of the
Euler–Lagrange equations for a $C^2$ Lagrangian $L(t, x, v)$ on $I \times U \times \mathbb{R}^n$:

1. Along any $C^2$ solution $q : I \to U$ of the Euler–Lagrange equations,
   $\frac{d}{dt}\,h(t, q(t), q'(t)) = -\partial_t L(t, q(t), q'(t))$.
2. If $\partial_t L = 0$ on $I \times U \times \mathbb{R}^n$, then $h(t, q(t), q'(t))$ is constant
   along $q$ on the interval $I$.
3. For a natural mechanical Lagrangian $L(t, x, v) = \frac{1}{2}\,v \cdot (G(x)\,v) - V(x)$ with
   symmetric $G(x)$, the energy function equals kinetic plus potential energy:
   $h(t, x, v) = \frac{1}{2}\,v \cdot (G(x)\,v) + V(x)$.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Springer, 1989, Chapter 4.
* E. Noether, *Invariant variation problems*, Transport Theory and Statistical Physics 1 (1971),
  186–207.
-/

open Set Matrix

namespace WantedExt.Physics

section Helpers

private lemma hasFDerivAt_quadForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    HasFDerivAt (fun w : Fin n → ℝ => w ⬝ᵥ M *ᵥ w)
      (∑ i : Fin n,
        (v i • (∑ j : Fin n,
          M i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) +
        (∑ j : Fin n, M i j * v j) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)) v := by
  have hfun : (fun w : Fin n → ℝ => w ⬝ᵥ M *ᵥ w) =
      fun w => ∑ i : Fin n, w i * (∑ j : Fin n, M i j * w j) := by
    ext w
    simp [dotProduct, Matrix.mulVec]
  rw [hfun]
  refine HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => ?_
  have h1 : HasFDerivAt (fun w : Fin n → ℝ => w i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) v :=
    hasFDerivAt_apply i v
  have h2 : HasFDerivAt (fun w : Fin n → ℝ => ∑ j : Fin n, M i j * w j)
      (∑ j : Fin n, M i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) v :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (hasFDerivAt_apply j v).const_mul (M i j)
  exact h1.mul h2

private lemma fderiv_quadForm_apply_self {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    fderiv ℝ (fun w : Fin n → ℝ => 1 / 2 * (w ⬝ᵥ M *ᵥ w)) v v = v ⬝ᵥ M *ᵥ v := by
  have hq := (hasFDerivAt_quadForm M v).const_mul (1 / 2 : ℝ)
  rw [hq.fderiv]
  simp only [smul_apply, sum_apply, add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    dotProduct, Matrix.mulVec]
  rw [Finset.sum_add_distrib]
  have hcomm : ∀ i : Fin n,
      (∑ j : Fin n, M i j * v j) * v i = v i * ∑ j : Fin n, M i j * v j := fun i => mul_comm _ _
  simp_rw [hcomm]
  ring

end Helpers

/-- Take the configuration space `ℝⁿ`, written `Fin n → ℝ`, an open interval `I ⊆ ℝ`, an open set
`U ⊆ ℝⁿ`, and a Lagrangian `L : ℝ → ℝⁿ → ℝⁿ → ℝ` of arguments `(t, x, v)` that is `C²` on
`I × U × ℝⁿ`. Write `∂ᵥL t x v` for the derivative `fderiv ℝ (fun w => L t x w) v` in `v`,
`∂ₓL t x v` for the derivative `fderiv ℝ (fun y => L t y v) x` in `x`, and `∂ₜL t x v` for
`deriv (fun s => L s x v) t`, and let the energy function be `h t x v = ∂ᵥL t x v v - L t x v`.
A solution is a `C²` curve `q` on `I` with values in `U` that satisfies the Euler–Lagrange equations
`d/dt ∂ᵥL t (q t) (q' t) = ∂ₓL t (q t) (q' t)` at every `t ∈ I`, as equalities of linear forms,
with `q' = deriv q`. Then:

1. along every solution, `t ↦ h t (q t) (q' t)` has derivative `-∂ₜL t (q t) (q' t)` at every
   `t ∈ I`;
2. if `∂ₜL = 0` on `I × U × ℝⁿ`, then `h t (q t) (q' t)` is the same for all `t ∈ I`;
3. for a natural Lagrangian `L t x v = (1 / 2) * v ⬝ᵥ (G x *ᵥ v) - V x`, with `G x` a
   symmetric matrix for every `x`, `h t x v = (1 / 2) * v ⬝ᵥ (G x *ᵥ v) + V x`, kinetic plus
   potential energy.

Source: V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd edition, Springer, 1989,
Chapter 4; E. Noether, "Invariant variation problems", English translation by M. A. Tavel,
Transport Theory and Statistical Physics 1 (1971), 186–207. -/
public theorem energy_function_derivative {n : ℕ}
    (I : Set ℝ) (U : Set (Fin n → ℝ)) (hI : IsOpen I ∧ I.OrdConnected ∧ I.Nonempty)
    (hU : IsOpen U) (L : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (hL : ContDiffOn ℝ 2 (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => L p.1 p.2.1 p.2.2)
      (I ×ˢ U ×ˢ univ)) (q : ℝ → Fin n → ℝ) (hq : ContDiffOn ℝ 2 q I) (hqU : ∀ t ∈ I, q t ∈ U)
    (hEL : ∀ t ∈ I,
      deriv (fun s => fderiv ℝ (fun w => L s (q s) w) (deriv q s)) t =
        fderiv ℝ (fun y => L t y (deriv q t)) (q t)) :
    let h : (ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) → ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ :=
      fun L t x v => fderiv ℝ (fun w => L t x w) v v - L t x v
    (∀ t ∈ I, HasDerivAt (fun s => h L s (q s) (deriv q s))
      (-deriv (fun s => L s (q t) (deriv q t)) t) t) ∧
    ((∀ t ∈ I, ∀ x ∈ U, ∀ v, deriv (fun s => L s x v) t = 0) →
      ∀ s ∈ I, ∀ t ∈ I, h L s (q s) (deriv q s) = h L t (q t) (deriv q t)) ∧
    ∀ (G : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (V : (Fin n → ℝ) → ℝ),
      (∀ x, (G x).IsSymm) →
      ∀ (t : ℝ) (x v : Fin n → ℝ),
        h (fun _ x v => 1 / 2 * (v ⬝ᵥ G x *ᵥ v) - V x) t x v = 1 / 2 * (v ⬝ᵥ G x *ᵥ v) + V x := by
  intro h
  let L_unc : ℝ × (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun p => L p.1 p.2.1 p.2.2
  have hOpenDom : IsOpen (I ×ˢ U ×ˢ (univ : Set (Fin n → ℝ))) :=
    hI.1.prod (hU.prod isOpen_univ)
  -- Continuous linear injections into `ℝ × (Fin n → ℝ) × (Fin n → ℝ)`.
  let inl₂ : (Fin n → ℝ) →L[ℝ] ℝ × (Fin n → ℝ) × (Fin n → ℝ) :=
    (0 : (Fin n → ℝ) →L[ℝ] ℝ).prod
      ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod (0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))
  let inl₃ : (Fin n → ℝ) →L[ℝ] ℝ × (Fin n → ℝ) × (Fin n → ℝ) :=
    (0 : (Fin n → ℝ) →L[ℝ] ℝ).prod
      ((0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).prod (ContinuousLinearMap.id ℝ (Fin n → ℝ)))
  -- Part 1: time derivative of the energy function along a solution `q`.
  have hPart1 : ∀ t ∈ I, HasDerivAt (fun s => h L s (q s) (deriv q s))
      (-deriv (fun s => L s (q t) (deriv q t)) t) t := by
    intro t ht
    have hq_at : ContDiffAt ℝ 2 q t := hq.contDiffAt (hI.1.mem_nhds ht)
    have hq_diff : DifferentiableAt ℝ q t := hq_at.differentiableAt (by norm_num)
    have hq_hasDeriv : HasDerivAt q (deriv q t) t := hq_diff.hasDerivAt
    have hq'_on : ContDiffOn ℝ 1 (deriv q) I := hq.deriv_of_isOpen hI.1 (by norm_num)
    have hq'_at : ContDiffAt ℝ 1 (deriv q) t := hq'_on.contDiffAt (hI.1.mem_nhds ht)
    have hq'_diff : DifferentiableAt ℝ (deriv q) t := hq'_at.differentiableAt (by norm_num)
    have hq'_hasDeriv : HasDerivAt (deriv q) (deriv (deriv q) t) t := hq'_diff.hasDerivAt
    let γ : ℝ → ℝ × (Fin n → ℝ) × (Fin n → ℝ) := fun s => (s, q s, deriv q s)
    have hγ_mem : γ t ∈ I ×ˢ U ×ˢ (univ : Set (Fin n → ℝ)) := ⟨ht, hqU t ht, mem_univ _⟩
    have hL_at : ContDiffAt ℝ 2 L_unc (γ t) := hL.contDiffAt (hOpenDom.mem_nhds hγ_mem)
    have hL_diff : DifferentiableAt ℝ L_unc (γ t) := hL_at.differentiableAt (by norm_num)
    have hL_fderiv : HasFDerivAt L_unc (fderiv ℝ L_unc (γ t)) (γ t) := hL_diff.hasFDerivAt
    have hγ_hasDeriv : HasDerivAt γ (1, deriv q t, deriv (deriv q) t) t :=
      (hasDerivAt_id t).prodMk (hq_hasDeriv.prodMk hq'_hasDeriv)
    -- Derivative of `s ↦ L s (q s) (deriv q s)` via the chain rule.
    have hL_comp : HasDerivAt (fun s => L s (q s) (deriv q s))
        (fderiv ℝ L_unc (γ t) (1, deriv q t, deriv (deriv q) t)) t :=
      hL_fderiv.comp_hasDerivAt t hγ_hasDeriv
    -- Identify the three partial derivatives from `fderiv ℝ L_unc (γ t)`.
    have hdt : deriv (fun s => L s (q t) (deriv q t)) t = fderiv ℝ L_unc (γ t) (1, 0, 0) := by
      have h1 : HasDerivAt (fun s => (s, q t, deriv q t)) (1, 0, 0) t :=
        (hasDerivAt_id t).prodMk
          ((hasDerivAt_const t (q t)).prodMk (hasDerivAt_const t (deriv q t)))
      exact (HasFDerivAt.comp_hasDerivAt t (f := fun s => (s, q t, deriv q t)) hL_fderiv h1).deriv
    have hdx : fderiv ℝ (fun y => L t y (deriv q t)) (q t) =
        (fderiv ℝ L_unc (γ t)).comp inl₂ := by
      have h2 : HasFDerivAt (fun y : Fin n → ℝ => (t, y, deriv q t)) inl₂ (q t) :=
        (hasFDerivAt_const t (q t)).prodMk
          ((hasFDerivAt_id (q t)).prodMk (hasFDerivAt_const (deriv q t) (q t)))
      exact (hL_fderiv.comp (q t) h2).fderiv
    have hdv_all : ∀ s ∈ I, fderiv ℝ (fun w => L s (q s) w) (deriv q s) =
        (fderiv ℝ L_unc (γ s)).comp inl₃ := by
      intro s hs
      have hLs_diff : DifferentiableAt ℝ L_unc (γ s) :=
        (hL.contDiffAt (hOpenDom.mem_nhds ⟨hs, hqU s hs, mem_univ _⟩)).differentiableAt
          (by norm_num)
      have h3 : HasFDerivAt (fun w : Fin n → ℝ => (s, q s, w)) inl₃ (deriv q s) :=
        (hasFDerivAt_const s (deriv q s)).prodMk
          ((hasFDerivAt_const (q s) (deriv q s)).prodMk (hasFDerivAt_id (deriv q s)))
      exact (hLs_diff.hasFDerivAt.comp (deriv q s) h3).fderiv
    -- Differentiability of the canonical momentum `p(s) = ∂ᵥL(s, q(s), q'(s))` at `t`.
    have hp_diff : DifferentiableAt ℝ (fun s => fderiv ℝ (fun w => L s (q s) w) (deriv q s)) t := by
      have hfderiv_cont : ContDiffAt ℝ 1 (fderiv ℝ L_unc) (γ t) :=
        hL_at.fderiv_right (by norm_num)
      have hcomp_diff : DifferentiableAt ℝ (fun s => (fderiv ℝ L_unc (γ s)).comp inl₃) t := by
        have h1 : DifferentiableAt ℝ (fun s => fderiv ℝ L_unc (γ s)) t :=
          (hfderiv_cont.differentiableAt (by norm_num)).comp t hγ_hasDeriv.differentiableAt
        exact (ContinuousLinearMap.compL ℝ (Fin n → ℝ) (ℝ × (Fin n → ℝ) × (Fin n → ℝ)) ℝ).flip
          inl₃ |>.differentiableAt.comp t h1
      have hev : (fun s => fderiv ℝ (fun w => L s (q s) w) (deriv q s)) =ᶠ[nhds t]
          (fun s => (fderiv ℝ L_unc (γ s)).comp inl₃) :=
        Filter.eventually_of_mem (hI.1.mem_nhds ht) hdv_all
      exact hcomp_diff.congr_of_eventuallyEq hev
    have hp_hasDeriv : HasDerivAt (fun s => fderiv ℝ (fun w => L s (q s) w) (deriv q s))
        (fderiv ℝ (fun y => L t y (deriv q t)) (q t)) t := by
      rw [← hEL t ht]
      exact hp_diff.hasDerivAt
    -- Product rule for `s ↦ (∂ᵥL s (q s) (q' s)) (q' s)`.
    have hterm1 : HasDerivAt (fun s => fderiv ℝ (fun w => L s (q s) w) (deriv q s) (deriv q s))
        (fderiv ℝ (fun y => L t y (deriv q t)) (q t) (deriv q t) +
          fderiv ℝ (fun w => L t (q t) w) (deriv q t) (deriv (deriv q) t)) t :=
      hp_hasDeriv.clm_apply hq'_hasDeriv
    -- Subtract the two derivatives and simplify via linearity of `fderiv ℝ L_unc (γ t)`.
    have hsub := hterm1.fun_sub hL_comp
    have hsplit : fderiv ℝ L_unc (γ t) (1, deriv q t, deriv (deriv q) t) =
        deriv (fun s => L s (q t) (deriv q t)) t +
        fderiv ℝ (fun y => L t y (deriv q t)) (q t) (deriv q t) +
        fderiv ℝ (fun w => L t (q t) w) (deriv q t) (deriv (deriv q) t) := by
      have hvec : ((1 : ℝ), deriv q t, deriv (deriv q) t) =
          ((1 : ℝ), (0 : Fin n → ℝ), (0 : Fin n → ℝ)) +
          inl₂ (deriv q t) + inl₃ (deriv (deriv q) t) := by
        ext <;> simp [inl₂, inl₃]
      rw [hvec, map_add, map_add, hdt, hdx, hdv_all t ht]
      rfl
    have hval :
        fderiv ℝ (fun y => L t y (deriv q t)) (q t) (deriv q t) +
          fderiv ℝ (fun w => L t (q t) w) (deriv q t) (deriv (deriv q) t) -
          fderiv ℝ L_unc (γ t) (1, deriv q t, deriv (deriv q) t) =
        -deriv (fun s => L s (q t) (deriv q t)) t := by
      rw [hsplit]
      ring
    simpa only [h, hval] using hsub
  -- Part 2: conservation when `∂ₜL = 0`.
  have hPart2 : (∀ t ∈ I, ∀ x ∈ U, ∀ v, deriv (fun s => L s x v) t = 0) →
      ∀ s ∈ I, ∀ t ∈ I, h L s (q s) (deriv q s) = h L t (q t) (deriv q t) := by
    intro hzero s hs t ht
    have hconv : Convex ℝ I := hI.2.1.convex
    have hderiv_zero : ∀ u ∈ I, HasDerivAt (fun r => h L r (q r) (deriv q r)) 0 u := fun u hu => by
      have h1 := hPart1 u hu
      rw [hzero u hu (q u) (hqU u hu) (deriv q u), neg_zero] at h1
      exact h1
    exact hconv.is_const_of_fderivWithin_eq_zero
      (fun u hu => (hderiv_zero u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [(hderiv_zero u hu).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (hI.1.uniqueDiffWithinAt hu)]
        ext
        simp) hs ht
  -- Part 3: natural mechanical Lagrangian `L = T - V` yields `h = T + V`.
  have hPart3 : ∀ (G : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (V : (Fin n → ℝ) → ℝ),
      (∀ x, (G x).IsSymm) →
      ∀ (t : ℝ) (x v : Fin n → ℝ),
        h (fun _ x v => 1 / 2 * (v ⬝ᵥ G x *ᵥ v) - V x) t x v =
          1 / 2 * (v ⬝ᵥ G x *ᵥ v) + V x := by
    intro G V _ _ x v
    simp only [h]
    have hsub_const : fderiv ℝ (fun w : Fin n → ℝ => 1 / 2 * (w ⬝ᵥ G x *ᵥ w) - V x) v =
        fderiv ℝ (fun w : Fin n → ℝ => 1 / 2 * (w ⬝ᵥ G x *ᵥ w)) v :=
      fderiv_sub_const (V x)
    rw [hsub_const, fderiv_quadForm_apply_self (G x) v]
    ring
  exact ⟨hPart1, hPart2, hPart3⟩

end WantedExt.Physics
