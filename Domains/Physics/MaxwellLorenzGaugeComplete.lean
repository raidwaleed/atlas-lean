/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Physlib.SpaceAndTime.Space.Derivatives.Curl
public import Physlib.SpaceAndTime.Time.Derivatives

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Maxwell's equations in the Lorenz gauge -/

namespace WantedExt.Physics

section Helpers

private lemma time_deriv_neg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Time → E) (t : Time) :
    Time.deriv (fun s => -f s) t = -Time.deriv f t := by
  change fderiv ℝ (-f) t 1 = -fderiv ℝ f t 1
  rw [fderiv_neg]
  rfl

private lemma time_deriv_const_mul (k : ℝ) {f : Time → ℝ} {t : Time}
    (hf : DifferentiableAt ℝ f t) :
    Time.deriv (fun s => k * f s) t = k * Time.deriv f t := by
  change fderiv ℝ (k • f) t 1 = k * fderiv ℝ f t 1
  rw [fderiv_const_smul hf]
  rfl

private lemma time_deriv_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Time → E} {t : Time}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    Time.deriv (fun s => f s + g s) t = Time.deriv f t + Time.deriv g t := by
  change fderiv ℝ (f + g) t 1 = fderiv ℝ f t 1 + fderiv ℝ g t 1
  rw [fderiv_add hf hg]
  rfl

private lemma time_deriv_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Time → E} {t : Time}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    Time.deriv (fun s => f s - g s) t = Time.deriv f t - Time.deriv g t := by
  change fderiv ℝ (f - g) t 1 = fderiv ℝ f t 1 - fderiv ℝ g t 1
  rw [fderiv_sub hf hg]
  rfl

private lemma contDiff_space_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : WithTop ℕ∞} {f : Time → Space 3 → E}
    (hf : ContDiff ℝ k (fun p : Time × Space 3 => f p.1 p.2)) (t : Time) :
    ContDiff ℝ k (f t) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

private lemma contDiff_time_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : WithTop ℕ∞} {f : Time → Space 3 → E}
    (hf : ContDiff ℝ k (fun p : Time × Space 3 => f p.1 p.2)) (x : Space 3) :
    ContDiff ℝ k (fun s => f s x) :=
  hf.comp (contDiff_id.prodMk contDiff_const)

private lemma time_deriv_eq_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Time → Space 3 → E}
    (hf : ContDiff ℝ 1 (fun p : Time × Space 3 => f p.1 p.2)) (t : Time) (x : Space 3) :
    Time.deriv (fun s => f s x) t =
      fderiv ℝ (fun p : Time × Space 3 => f p.1 p.2) (t, x) (1, 0) := by
  have hdiff : DifferentiableAt ℝ (fun p : Time × Space 3 => f p.1 p.2) (t, x) :=
    (hf.differentiable (by decide)).differentiableAt
  have hin : HasFDerivAt (fun s : Time => (s, x)) (ContinuousLinearMap.inl ℝ Time (Space 3)) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
  have hcomp := hdiff.hasFDerivAt.comp t hin
  change fderiv ℝ ((fun p : Time × Space 3 => f p.1 p.2) ∘ fun s => (s, x)) t 1 = _
  rw [hcomp.fderiv]
  rfl

private lemma space_deriv_eq_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Time → Space 3 → E}
    (hf : ContDiff ℝ 1 (fun p : Time × Space 3 => f p.1 p.2))
    (i : Fin 3) (t : Time) (x : Space 3) :
    Space.deriv i (f t) x =
      fderiv ℝ (fun p : Time × Space 3 => f p.1 p.2) (t, x) (0, Space.basis i) := by
  have hdiff : DifferentiableAt ℝ (fun p : Time × Space 3 => f p.1 p.2) (t, x) :=
    (hf.differentiable (by decide)).differentiableAt
  have hin : HasFDerivAt (fun y : Space 3 => (t, y))
      (ContinuousLinearMap.inr ℝ Time (Space 3)) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hcomp := hdiff.hasFDerivAt.comp x hin
  change fderiv ℝ ((fun p : Time × Space 3 => f p.1 p.2) ∘ Prod.mk t) x (Space.basis i) = _
  rw [hcomp.fderiv]
  rfl

private lemma contDiff_time_deriv_joint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : Time → Space 3 → E}
    (hf : ContDiff ℝ (n + 1 : ℕ) (fun p : Time × Space 3 => f p.1 p.2)) :
    ContDiff ℝ n (fun p : Time × Space 3 => Time.deriv (fun s => f s p.2) p.1) := by
  have h1 : ContDiff ℝ 1 (fun p : Time × Space 3 => f p.1 p.2) :=
    hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
  have hfun : (fun p : Time × Space 3 => Time.deriv (fun s => f s p.2) p.1) =
      fun p : Time × Space 3 =>
        fderiv ℝ (fun q : Time × Space 3 => f q.1 q.2) p (1, 0) := by
    funext ⟨t, x⟩; exact time_deriv_eq_fderiv h1 t x
  rw [hfun]
  have hfderiv : ContDiff ℝ n (fderiv ℝ (fun q : Time × Space 3 => f q.1 q.2)) :=
    hf.fderiv_right (by exact_mod_cast le_rfl)
  exact (ContinuousLinearMap.apply ℝ E ((1 : Time), (0 : Space 3))).contDiff.comp hfderiv

private lemma contDiff_space_deriv_joint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : Time → Space 3 → E}
    (hf : ContDiff ℝ (n + 1 : ℕ) (fun p : Time × Space 3 => f p.1 p.2)) (i : Fin 3) :
    ContDiff ℝ n (fun p : Time × Space 3 => Space.deriv i (f p.1) p.2) := by
  have h1 : ContDiff ℝ 1 (fun p : Time × Space 3 => f p.1 p.2) :=
    hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
  have hfun : (fun p : Time × Space 3 => Space.deriv i (f p.1) p.2) =
      fun p : Time × Space 3 =>
        fderiv ℝ (fun q : Time × Space 3 => f q.1 q.2) p (0, Space.basis i) := by
    funext ⟨t, x⟩; exact space_deriv_eq_fderiv h1 i t x
  rw [hfun]
  have hfderiv : ContDiff ℝ n (fderiv ℝ (fun q : Time × Space 3 => f q.1 q.2)) :=
    hf.fderiv_right (by exact_mod_cast le_rfl)
  exact (ContinuousLinearMap.apply ℝ E ((0 : Time), Space.basis i)).contDiff.comp hfderiv

private lemma space_deriv_time_deriv_comm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Time → Space 3 → E}
    (hf : ContDiff ℝ 2 (fun p : Time × Space 3 => f p.1 p.2))
    (i : Fin 3) (t : Time) (x : Space 3) :
    Space.deriv i (fun y => Time.deriv (fun s => f s y) t) x =
      Time.deriv (fun s => Space.deriv i (f s) x) t := by
  have h1 : ContDiff ℝ 1 (fun p : Time × Space 3 => f p.1 p.2) := hf.of_le (by decide)
  have ht_fun : (fun y : Space 3 => Time.deriv (fun s => f s y) t) =
      fun y : Space 3 => fderiv ℝ (fun p : Time × Space 3 => f p.1 p.2) (t, y) (1, 0) := by
    funext y; exact time_deriv_eq_fderiv h1 t y
  have hs_fun : (fun s : Time => Space.deriv i (f s) x) =
      fun s : Time => fderiv ℝ (fun p : Time × Space 3 => f p.1 p.2) (s, x) (0, Space.basis i) := by
    funext s; exact space_deriv_eq_fderiv h1 i s x
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (fun p : Time × Space 3 => f p.1 p.2)) (t, x) :=
    ((hf.fderiv_right (m := 1) (by decide)).differentiable (by decide)).differentiableAt
  have hL : Space.deriv i (fun y => Time.deriv (fun s => f s y) t) x =
      fderiv ℝ (fderiv ℝ (fun p : Time × Space 3 => f p.1 p.2)) (t, x)
        (0, Space.basis i) (1, 0) := by
    rw [ht_fun]
    have hin : HasFDerivAt (fun y : Space 3 => (t, y))
        (ContinuousLinearMap.inr ℝ Time (Space 3)) x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    have hcomp := ((ContinuousLinearMap.apply ℝ E ((1 : Time), (0 : Space 3))).hasFDerivAt.comp
      (t, x) hfd_diff.hasFDerivAt).comp x hin
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ E ((1 : Time), (0 : Space 3)) ∘
      fderiv ℝ (fun p : Time × Space 3 => f p.1 p.2)) ∘ Prod.mk t) x (Space.basis i) = _
    rw [hcomp.fderiv]
    rfl
  have hR : Time.deriv (fun s => Space.deriv i (f s) x) t =
      fderiv ℝ (fderiv ℝ (fun p : Time × Space 3 => f p.1 p.2)) (t, x)
        (1, 0) (0, Space.basis i) := by
    rw [hs_fun]
    have hin : HasFDerivAt (fun s : Time => (s, x))
        (ContinuousLinearMap.inl ℝ Time (Space 3)) t :=
      (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
    have hcomp := ((ContinuousLinearMap.apply ℝ E ((0 : Time), Space.basis i)).hasFDerivAt.comp
      (t, x) hfd_diff.hasFDerivAt).comp t hin
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ E ((0 : Time), Space.basis i) ∘
      fderiv ℝ (fun p : Time × Space 3 => f p.1 p.2)) ∘ fun s => (s, x)) t 1 = _
    rw [hcomp.fderiv]
    rfl
  rw [hL, hR]
  have hsymm := (hf.contDiffAt (x := (t, x))).isSymmSndFDerivAt (n := 2) (by simp)
  exact hsymm.eq ((0 : Time), Space.basis i) ((1 : Time), (0 : Space 3))

private lemma grad_time_deriv_comm {f : Time → Space 3 → ℝ}
    (hf : ContDiff ℝ 2 (fun p : Time × Space 3 => f p.1 p.2)) (t : Time) (x : Space 3) :
    Space.grad (fun y => Time.deriv (fun s => f s y) t) x =
      Time.deriv (fun s => Space.grad (f s) x) t := by
  have hgrad_diff : Differentiable ℝ (fun s => Space.grad (f s) x) := by
    have h1 : ∀ i : Fin 3, Differentiable ℝ (fun s => Space.deriv i (f s) x) := fun i =>
      (contDiff_time_slice (contDiff_space_deriv_joint (n := 1) hf i) x).differentiable (by decide)
    have hfun : (fun s => Space.grad (f s) x) =
        fun s => WithLp.toLp 2 (fun i => Space.deriv i (f s) x) := by
      funext s; ext i; exact Space.grad_apply (f s) x i
    rw [hfun]
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.differentiable.comp
      (differentiable_pi.mpr h1)
  ext i
  rw [Space.grad_apply, ← Time.deriv_euclid hgrad_diff]
  have hcomp : (fun s => Space.grad (f s) x i) = fun s => Space.deriv i (f s) x := by
    funext s; exact Space.grad_apply (f s) x i
  rw [hcomp]
  exact space_deriv_time_deriv_comm hf i t x

private lemma div_time_deriv_comm {V : Time → Space 3 → EuclideanSpace ℝ (Fin 3)}
    (hV : ContDiff ℝ 2 (fun p : Time × Space 3 => V p.1 p.2)) (t : Time) (x : Space 3) :
    Space.div (fun y => Time.deriv (fun s => V s y) t) x =
      Time.deriv (fun s => Space.div (V s) x) t := by
  have hcoord_cd : ∀ i : Fin 3, ContDiff ℝ 2 (fun p : Time × Space 3 => V p.1 p.2 i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hV
  have hterm_diff : ∀ i : Fin 3,
      Differentiable ℝ (fun s => Space.deriv i (fun y => V s y i) x) := fun i =>
    (contDiff_time_slice (k := (1 : ℕ))
      (contDiff_space_deriv_joint (n := 1) (f := fun s y => V s y i) (hcoord_cd i) i)
      x).differentiable (by decide)
  have hdiv_t : Space.div (fun y => Time.deriv (fun s => V s y) t) x =
      ∑ i : Fin 3, Space.deriv i (fun y => Time.deriv (fun s => V s y i) t) x := by
    unfold Space.div
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; funext y
    exact (Time.deriv_euclid
      ((contDiff_time_slice hV y).differentiable (by decide)) t).symm
  have hdiv_s : (fun s => Space.div (V s) x) =
      fun s => ∑ i : Fin 3, Space.deriv i (fun y => V s y i) x := by
    funext s; rfl
  rw [hdiv_t, hdiv_s]
  simp only [Fin.sum_univ_three]
  rw [time_deriv_add ((hterm_diff 0).differentiableAt.fun_add (hterm_diff 1).differentiableAt)
      (hterm_diff 2).differentiableAt,
    time_deriv_add (hterm_diff 0).differentiableAt (hterm_diff 1).differentiableAt,
    space_deriv_time_deriv_comm (hcoord_cd 0) 0 t x,
    space_deriv_time_deriv_comm (hcoord_cd 1) 1 t x,
    space_deriv_time_deriv_comm (hcoord_cd 2) 2 t x]

private lemma curl_time_deriv_comm {V : Time → Space 3 → EuclideanSpace ℝ (Fin 3)}
    (hV : ContDiff ℝ 2 (fun p : Time × Space 3 => V p.1 p.2)) (t : Time) (x : Space 3) :
    Space.curl (fun y => Time.deriv (fun s => V s y) t) x =
      Time.deriv (fun s => Space.curl (V s) x) t := by
  have hcoord_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun p : Time × Space 3 => V p.1 p.2 j) := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hV
  have hterm_diff : ∀ i j : Fin 3,
      Differentiable ℝ (fun s => Space.deriv i (fun y => V s y j) x) := fun i j =>
    (contDiff_time_slice (k := (1 : ℕ))
      (contDiff_space_deriv_joint (n := 1) (f := fun s y => V s y j) (hcoord_cd j) i)
      x).differentiable (by decide)
  have hcurl_diff : Differentiable ℝ (fun s => Space.curl (V s) x) := by
    have hfun : (fun s => Space.curl (V s) x) = fun s => WithLp.toLp 2
        ![Space.deriv 1 (fun y => V s y 2) x - Space.deriv 2 (fun y => V s y 1) x,
          Space.deriv 2 (fun y => V s y 0) x - Space.deriv 0 (fun y => V s y 2) x,
          Space.deriv 0 (fun y => V s y 1) x - Space.deriv 1 (fun y => V s y 0) x] := by
      funext s; ext i; fin_cases i <;> rfl
    rw [hfun]
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.differentiable.comp (differentiable_pi.mpr ?_)
    intro i; fin_cases i
    · exact (hterm_diff 1 2).sub (hterm_diff 2 1)
    · exact (hterm_diff 2 0).sub (hterm_diff 0 2)
    · exact (hterm_diff 0 1).sub (hterm_diff 1 0)
  have heuclid : ∀ j : Fin 3,
      (fun y => Time.deriv (fun s => V s y) t j) =
        fun y => Time.deriv (fun s => V s y j) t := fun j => by
    funext y
    exact (Time.deriv_euclid ((contDiff_time_slice hV y).differentiable (by decide)) t).symm
  ext i
  rw [← Time.deriv_euclid hcurl_diff]
  fin_cases i
  · change Space.deriv 1 (fun y => Time.deriv (fun s => V s y) t 2) x -
        Space.deriv 2 (fun y => Time.deriv (fun s => V s y) t 1) x =
      Time.deriv (fun s =>
        Space.deriv 1 (fun y => V s y 2) x - Space.deriv 2 (fun y => V s y 1) x) t
    rw [heuclid 2, heuclid 1,
      time_deriv_sub ((hterm_diff 1 2).differentiableAt) ((hterm_diff 2 1).differentiableAt),
      space_deriv_time_deriv_comm (hcoord_cd 2) 1 t x,
      space_deriv_time_deriv_comm (hcoord_cd 1) 2 t x]
  · change Space.deriv 2 (fun y => Time.deriv (fun s => V s y) t 0) x -
        Space.deriv 0 (fun y => Time.deriv (fun s => V s y) t 2) x =
      Time.deriv (fun s =>
        Space.deriv 2 (fun y => V s y 0) x - Space.deriv 0 (fun y => V s y 2) x) t
    rw [heuclid 0, heuclid 2,
      time_deriv_sub ((hterm_diff 2 0).differentiableAt) ((hterm_diff 0 2).differentiableAt),
      space_deriv_time_deriv_comm (hcoord_cd 0) 2 t x,
      space_deriv_time_deriv_comm (hcoord_cd 2) 0 t x]
  · change Space.deriv 0 (fun y => Time.deriv (fun s => V s y) t 1) x -
        Space.deriv 1 (fun y => Time.deriv (fun s => V s y) t 0) x =
      Time.deriv (fun s =>
        Space.deriv 0 (fun y => V s y 1) x - Space.deriv 1 (fun y => V s y 0) x) t
    rw [heuclid 1, heuclid 0,
      time_deriv_sub ((hterm_diff 0 1).differentiableAt) ((hterm_diff 1 0).differentiableAt),
      space_deriv_time_deriv_comm (hcoord_cd 1) 0 t x,
      space_deriv_time_deriv_comm (hcoord_cd 0) 1 t x]

private lemma contDiff_grad_joint {n : ℕ} {f : Time → Space 3 → ℝ}
    (hf : ContDiff ℝ (n + 1 : ℕ) (fun p : Time × Space 3 => f p.1 p.2)) :
    ContDiff ℝ n (fun p : Time × Space 3 => Space.grad (f p.1) p.2) := by
  have hfun : (fun p : Time × Space 3 => Space.grad (f p.1) p.2) =
      fun p : Time × Space 3 => WithLp.toLp 2 (fun i => Space.deriv i (f p.1) p.2) := by
    funext ⟨t, x⟩; ext i; exact Space.grad_apply (f t) x i
  rw [hfun]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.contDiff.comp
    (contDiff_pi.mpr fun i => contDiff_space_deriv_joint hf i)

end Helpers

/-- For positive `c` and `ε₀`, jointly `C²` scalar and vector potentials define
`E = -∇φ - ∂ₜA` and `B = ∇ × A`. These fields satisfy both homogeneous Maxwell equations
without a gauge assumption. Under the everywhere Lorenz condition
`div A + c⁻² ∂ₜφ = 0`, Gauss's law and the Ampère–Maxwell law are respectively equivalent,
at every point, to the scalar and vector inhomogeneous wave equations for the potentials.
The charge density `ρ` and current density `j` are arbitrary functions.

Every jointly `C³` scalar function `ψ` gives transformed potentials
`φ' = φ - ∂ₜψ` and `A' = A + ∇ψ` with the same electric and magnetic fields.
Starting with potentials in the Lorenz gauge, the transformed potentials are in that gauge
everywhere if and only if `Δψ - c⁻² ∂ₜ²ψ = 0` everywhere.

Here `Time` is identified with `ℝ` by `Time.toRealCLE`, and `Space 3` with `ℝ³` by its
Euclidean coordinates. The `ContDiff` hypotheses are on the product `Time × Space 3`,
so regularity is joint in time and space; spatial vectors lie in `EuclideanSpace ℝ (Fin 3)`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Volume II, New Millennium Edition, Basic Books, 2010, Section 18-6, Eqs. (18.16)–(18.26),
[free online edition](https://www.feynmanlectures.caltech.edu/II_18.html). Section 18-6 gives the
gauge transformation (18.20) and the Lorenz condition (18.23); it does not state the residual-gauge
equivalence, which follows by substituting the former into the latter. -/
public theorem maxwell_lorenzGauge_waveEquations
    (c ε₀ : ℝ) (hc : 0 < c) (hε₀ : 0 < ε₀)
    (φ : Time → Space 3 → ℝ)
    (A : Time → Space 3 → EuclideanSpace ℝ (Fin 3))
    (hφ : ContDiff ℝ 2 (fun p : Time × Space 3 => φ p.1 p.2))
    (hA : ContDiff ℝ 2 (fun p : Time × Space 3 => A p.1 p.2))
    (ρ : Time → Space 3 → ℝ)
    (j : Time → Space 3 → EuclideanSpace ℝ (Fin 3)) :
    let E : Time → Space 3 → EuclideanSpace ℝ (Fin 3) := fun t x =>
      -Space.grad (φ t) x - Time.deriv (fun s => A s x) t
    let B : Time → Space 3 → EuclideanSpace ℝ (Fin 3) := fun t x => Space.curl (A t) x
    let Lorenz : (Time → Space 3 → ℝ) →
        (Time → Space 3 → EuclideanSpace ℝ (Fin 3)) → Prop := fun f V =>
      ∀ t x, Space.div (V t) x + (c ^ 2)⁻¹ * Time.deriv (fun s => f s x) t = 0
    (∀ t x, Space.div (B t) x = 0) ∧
    (∀ t x, Space.curl (E t) x = -Time.deriv (fun s => B s x) t) ∧
    (Lorenz φ A → ∀ t x,
      (Space.div (E t) x = ρ t x / ε₀ ↔
        Space.laplacian (φ t) x - (c ^ 2)⁻¹ *
          Time.deriv (Time.deriv (fun s => φ s x)) t = -(ρ t x / ε₀)) ∧
      ((c ^ 2) • Space.curl (B t) x - Time.deriv (fun s => E s x) t =
          ε₀⁻¹ • j t x ↔
        Space.laplacianVec (A t) x - (c ^ 2)⁻¹ •
          Time.deriv (Time.deriv (fun s => A s x)) t =
            -(ε₀ * c ^ 2)⁻¹ • j t x)) ∧
    ∀ (ψ : Time → Space 3 → ℝ),
      ContDiff ℝ 3 (fun p : Time × Space 3 => ψ p.1 p.2) →
      let φ' : Time → Space 3 → ℝ := fun t x => φ t x - Time.deriv (fun s => ψ s x) t
      let A' : Time → Space 3 → EuclideanSpace ℝ (Fin 3) := fun t x =>
        A t x + Space.grad (ψ t) x
      (∀ t x, -Space.grad (φ' t) x - Time.deriv (fun s => A' s x) t = E t x) ∧
      (∀ t x, Space.curl (A' t) x = B t x) ∧
      (Lorenz φ A → (Lorenz φ' A' ↔
        ∀ t x, Space.laplacian (ψ t) x - (c ^ 2)⁻¹ *
          Time.deriv (Time.deriv (fun s => ψ s x)) t = 0)) := by
  intro E B Lorenz
  have hφ_grad_diff : ∀ t, Differentiable ℝ (Space.grad (φ t)) := fun t =>
    (contDiff_space_slice (k := (1 : ℕ)) (f := fun s y => Space.grad (φ s) y)
      (contDiff_grad_joint (n := 1) hφ) t).differentiable (by decide)
  have hA_dt_diff : ∀ t, Differentiable ℝ (fun y => Time.deriv (fun s => A s y) t) := fun t =>
    (contDiff_space_slice (k := (1 : ℕ)) (f := fun s y => Time.deriv (fun u => A u y) s)
      (contDiff_time_deriv_joint (n := 1) hA) t).differentiable (by decide)
  have hφ_grad_time_diff : ∀ x, Differentiable ℝ (fun s => Space.grad (φ s) x) := fun x =>
    (contDiff_time_slice (k := (1 : ℕ)) (f := fun s y => Space.grad (φ s) y)
      (contDiff_grad_joint (n := 1) hφ) x).differentiable (by decide)
  have hA_dt_time_diff : ∀ x, Differentiable ℝ (fun s => Time.deriv (fun u => A u x) s) := fun x =>
    (contDiff_time_slice (k := (1 : ℕ)) (f := fun s y => Time.deriv (fun u => A u y) s)
      (contDiff_time_deriv_joint (n := 1) hA) x).differentiable (by decide)
  have hφ_dt_space_diff : ∀ t, Differentiable ℝ (fun y => Time.deriv (fun s => φ s y) t) := fun t =>
    (contDiff_space_slice (k := (1 : ℕ)) (f := fun s y => Time.deriv (fun u => φ u y) s)
      (contDiff_time_deriv_joint (n := 1) hφ) t).differentiable (by decide)
  have hφ_dt_time_diff : ∀ x, Differentiable ℝ (fun s => Time.deriv (fun u => φ u x) s) := fun x =>
    (contDiff_time_slice (k := (1 : ℕ)) (f := fun s y => Time.deriv (fun u => φ u y) s)
      (contDiff_time_deriv_joint (n := 1) hφ) x).differentiable (by decide)
  have hA_div_space_diff : ∀ t, Differentiable ℝ (Space.div (A t)) := fun t => by
    have hterm : ∀ i : Fin 3, Differentiable ℝ (fun y => Space.deriv i (fun z => A t z i) y) :=
      fun i => by
        have hcoord : ContDiff ℝ 2 (fun p : Time × Space 3 => A p.1 p.2 i) :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hA
        exact (contDiff_space_slice (k := (1 : ℕ))
          (f := fun s y => Space.deriv i (fun z => A s z i) y)
          (contDiff_space_deriv_joint (n := 1) (f := fun s y => A s y i) hcoord i) t).differentiable
          (by decide)
    have hfun : Space.div (A t) = fun y =>
        Space.deriv 0 (fun z => A t z 0) y + Space.deriv 1 (fun z => A t z 1) y +
          Space.deriv 2 (fun z => A t z 2) y := by
      funext y; simp [Space.div, Fin.sum_univ_three]
    rw [hfun]
    exact ((hterm 0).add (hterm 1)).add (hterm 2)
  refine ⟨?_, ?_, ?_, ?_⟩
  -- 1. `div B = 0`
  · intro t x
    have h := Space.div_of_curl_eq_zero (A t) (contDiff_space_slice hA t)
    exact congrFun h x
  -- 2. `curl E = -∂ₜ B`
  · intro t x
    have hE_eq : E t = (fun y => -Space.grad (φ t) y) -
        (fun y => Time.deriv (fun s => A s y) t) := rfl
    have hcurl_sub := Space.curl_sub (fun y => -Space.grad (φ t) y)
      (fun y => Time.deriv (fun s => A s y) t)
      (hφ_grad_diff t).neg (hA_dt_diff t)
    have hcurl_neg := Space.curl_neg (Space.grad (φ t)) (hφ_grad_diff t)
    have hcurl_grad := Space.curl_of_grad_eq_zero (φ t) (contDiff_space_slice hφ t)
    have hstep : Space.curl (E t) x =
        -Space.curl (fun y => Time.deriv (fun s => A s y) t) x := by
      have h1 := congrFun hcurl_sub x
      rw [Pi.sub_apply] at h1
      have h2 := congrFun hcurl_neg x
      rw [Pi.neg_apply] at h2
      have h3 := congrFun hcurl_grad x
      change Space.curl ((fun y => -Space.grad (φ t) y) -
        (fun y => Time.deriv (fun s => A s y) t)) x = _
      rw [h1]
      change Space.curl (-(Space.grad (φ t))) x - _ = _
      rw [h2, h3]
      simp
    rw [hstep, curl_time_deriv_comm hA t x]
  -- 3. Under Lorenz gauge: Gauss's law ↔ scalar wave eq, Ampère–Maxwell ↔ vector wave eq
  · intro hLor t x
    constructor
    · -- Gauss's law ↔ scalar wave equation
      have hdiv_E : Space.div (E t) x =
          -Space.laplacian (φ t) x +
            (c ^ 2)⁻¹ * Time.deriv (Time.deriv (fun s => φ s x)) t := by
        have hE_eq : E t = fun y => -Space.grad (φ t) y + (-Time.deriv (fun s => A s y) t) := by
          funext y; dsimp [E]; abel
        have hdiv_add := Space.div_add (fun y => -Space.grad (φ t) y)
          (fun y => -Time.deriv (fun s => A s y) t)
          (hφ_grad_diff t).neg (hA_dt_diff t).neg
        have hdiv_neg1 : Space.div (fun y => -Space.grad (φ t) y) x =
            -Space.laplacian (φ t) x := by
          have h := Space.div_smul (Space.grad (φ t)) (-1 : ℝ) (hφ_grad_diff t)
          have h1 : (fun y => -Space.grad (φ t) y) = (-1 : ℝ) • Space.grad (φ t) := by
            funext y; simp
          rw [h1, h]
          change (-1 : ℝ) * Space.laplacian (φ t) x = -Space.laplacian (φ t) x
          ring
        have hdiv_neg2 : Space.div (fun y => -Time.deriv (fun s => A s y) t) x =
            -Space.div (fun y => Time.deriv (fun s => A s y) t) x := by
          have h := Space.div_smul (fun y => Time.deriv (fun s => A s y) t) (-1 : ℝ) (hA_dt_diff t)
          have h1 : (fun y => -Time.deriv (fun s => A s y) t) =
              (-1 : ℝ) • (fun y => Time.deriv (fun s => A s y) t) := by
            funext y; simp
          rw [h1, h]
          simp
        have hdiv_A_eq : (fun s => Space.div (A s) x) =
            fun s => -((c ^ 2)⁻¹ * Time.deriv (fun u => φ u x) s) := by
          funext s
          linarith [hLor s x]
        have hdt_div_A : Time.deriv (fun s => Space.div (A s) x) t =
            -((c ^ 2)⁻¹ * Time.deriv (Time.deriv (fun s => φ s x)) t) := by
          rw [hdiv_A_eq, time_deriv_neg,
            time_deriv_const_mul (c ^ 2)⁻¹ (hφ_dt_time_diff x).differentiableAt]
        have hsum := congrFun hdiv_add x
        rw [Pi.add_apply] at hsum
        have hE_eq' : E t = (fun y => -Space.grad (φ t) y) +
            (fun y => -Time.deriv (fun s => A s y) t) := hE_eq
        rw [hE_eq', hsum, hdiv_neg1, hdiv_neg2, div_time_deriv_comm hA t x, hdt_div_A]
        ring
      rw [hdiv_E]
      constructor <;> intro h <;> linarith
    · -- Ampère–Maxwell law ↔ vector wave equation
      have hcurl_B : Space.curl (B t) x =
          Space.grad (Space.div (A t)) x - Space.laplacianVec (A t) x := by
        have h := Space.curl_of_curl (A t) (contDiff_space_slice hA t)
        exact congrFun h x
      have hdt_E : Time.deriv (fun s => E s x) t =
          -Space.grad (fun y => Time.deriv (fun s => φ s y) t) x -
            Time.deriv (Time.deriv (fun s => A s x)) t := by
        have hE_fun : (fun s => E s x) =
            fun s => -Space.grad (φ s) x - Time.deriv (fun u => A u x) s := rfl
        rw [hE_fun, time_deriv_sub ((hφ_grad_time_diff x).differentiableAt.fun_neg)
          (hA_dt_time_diff x).differentiableAt, time_deriv_neg, grad_time_deriv_comm hφ t x]
      have hgrad_lor : Space.grad (Space.div (A t)) x +
          (c ^ 2)⁻¹ • Space.grad (fun y => Time.deriv (fun s => φ s y) t) x = 0 := by
        have hzero : Space.div (A t) +
            (c ^ 2)⁻¹ • (fun y => Time.deriv (fun s => φ s y) t) = fun _ => (0 : ℝ) := by
          funext y; exact hLor t y
        have hgrad0 : Space.grad (Space.div (A t) +
            (c ^ 2)⁻¹ • (fun y => Time.deriv (fun s => φ s y) t)) x = 0 := by
          rw [hzero, Space.grad_const]; rfl
        have hadd := Space.grad_add (Space.div (A t))
          ((c ^ 2)⁻¹ • fun y => Time.deriv (fun s => φ s y) t)
          (hA_div_space_diff t) ((hφ_dt_space_diff t).const_smul _)
        have hsmul := Space.grad_smul (fun y => Time.deriv (fun s => φ s y) t) (c ^ 2)⁻¹
          (hφ_dt_space_diff t)
        rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply] at hgrad0
        exact hgrad0
      have hlhs : (c ^ 2) • Space.curl (B t) x - Time.deriv (fun s => E s x) t =
          -(c ^ 2) • (Space.laplacianVec (A t) x -
            (c ^ 2)⁻¹ • Time.deriv (Time.deriv (fun s => A s x)) t) := by
        have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
        have hgrad_cancel : (c ^ 2) • Space.grad (Space.div (A t)) x +
            Space.grad (fun y => Time.deriv (fun s => φ s y) t) x = 0 := by
          have h := congrArg ((c ^ 2) • ·) hgrad_lor
          simp only [smul_add, smul_smul, mul_inv_cancel₀ hc2, one_smul, smul_zero] at h
          exact h
        rw [hcurl_B, hdt_E]
        ext i
        have hci := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) hgrad_cancel
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hci
        simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
        have hinv : c ^ 2 * (c ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hc2
        linear_combination hci -
          (Time.deriv (Time.deriv (fun s => A s x)) t i) * hinv
      rw [hlhs]
      have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
      have hε : ε₀ ≠ 0 := hε₀.ne'
      constructor
      · intro h
        have h' := congrArg ((-(c ^ 2)⁻¹) • ·) h
        simp only [smul_smul] at h'
        have h1 : -(c ^ 2)⁻¹ * -(c ^ 2) = 1 := by field_simp [hc2]
        have h2 : -(c ^ 2)⁻¹ * ε₀⁻¹ = -(ε₀ * c ^ 2)⁻¹ := by field_simp [hc2, hε]
        rw [h1, one_smul, h2] at h'
        exact h'
      · intro h
        have h' := congrArg ((-(c ^ 2)) • ·) h
        simp only [smul_smul] at h'
        have h2 : -(c ^ 2) * -(ε₀ * c ^ 2)⁻¹ = ε₀⁻¹ := by field_simp [hc2, hε]
        rw [h2] at h'
        exact h'
  -- 4. Gauge invariance and residual Lorenz gauge condition
  · intro ψ hψ φ' A'
    have hψ2 : ContDiff ℝ 2 (fun p : Time × Space 3 => ψ p.1 p.2) := hψ.of_le (by decide)
    have hψ_dt_diff : ∀ t, Differentiable ℝ (fun y => Time.deriv (fun s => ψ s y) t) := fun t =>
      (contDiff_space_slice (k := (2 : ℕ)) (f := fun s y => Time.deriv (fun u => ψ u y) s)
        (contDiff_time_deriv_joint (n := 2) hψ) t).differentiable (by decide)
    have hψ_grad_space_diff : ∀ t, Differentiable ℝ (Space.grad (ψ t)) := fun t =>
      (contDiff_space_slice (k := (2 : ℕ)) (f := fun s y => Space.grad (ψ s) y)
        (contDiff_grad_joint (n := 2) hψ) t).differentiable (by decide)
    have hψ_grad_time_diff : ∀ x, Differentiable ℝ (fun s => Space.grad (ψ s) x) := fun x =>
      (contDiff_time_slice (k := (2 : ℕ)) (f := fun s y => Space.grad (ψ s) y)
        (contDiff_grad_joint (n := 2) hψ) x).differentiable (by decide)
    have hψ_dt_time_diff : ∀ x, Differentiable ℝ (fun s => Time.deriv (fun u => ψ u x) s) :=
      fun x =>
        (contDiff_time_slice (k := (2 : ℕ)) (f := fun s y => Time.deriv (fun u => ψ u y) s)
          (contDiff_time_deriv_joint (n := 2) hψ) x).differentiable (by decide)
    have hφ_space_diff : ∀ t, Differentiable ℝ (φ t) := fun t =>
      (contDiff_space_slice hφ t).differentiable (by decide)
    have hA_space_diff : ∀ t, Differentiable ℝ (A t) := fun t =>
      (contDiff_space_slice hA t).differentiable (by decide)
    have hA_time_diff : ∀ x, Differentiable ℝ (fun s => A s x) := fun x =>
      (contDiff_time_slice hA x).differentiable (by decide)
    have hφ_time_diff : ∀ x, Differentiable ℝ (fun s => φ s x) := fun x =>
      (contDiff_time_slice hφ x).differentiable (by decide)
    refine ⟨?_, ?_, ?_⟩
    · -- E invariance
      intro t x
      have hφ'_grad : Space.grad (φ' t) x =
          Space.grad (φ t) x - Space.grad (fun y => Time.deriv (fun s => ψ s y) t) x := by
        have hfun : φ' t = φ t + (fun y => -Time.deriv (fun s => ψ s y) t) := by
          funext y; dsimp [φ']; ring
        rw [hfun]
        have hadd := Space.grad_add (φ t) (fun y => -Time.deriv (fun s => ψ s y) t)
          (hφ_space_diff t) (hψ_dt_diff t).neg
        have hneg := Space.grad_neg (fun y => Time.deriv (fun s => ψ s y) t)
        have h1 := congrFun hadd x
        rw [Pi.add_apply] at h1
        rw [h1]
        have h2 := congrFun hneg x
        rw [Pi.neg_apply] at h2
        change Space.grad (φ t) x + Space.grad (-(fun y => Time.deriv (fun s => ψ s y) t)) x = _
        rw [h2, sub_eq_add_neg]
      have hA'_dt : Time.deriv (fun s => A' s x) t =
          Time.deriv (fun s => A s x) t + Time.deriv (fun s => Space.grad (ψ s) x) t :=
        time_deriv_add (hA_time_diff x).differentiableAt (hψ_grad_time_diff x).differentiableAt
      rw [hφ'_grad, hA'_dt, grad_time_deriv_comm hψ2 t x]
      dsimp [E]
      abel
    · -- B invariance
      intro t x
      have hadd := Space.curl_add (A t) (Space.grad (ψ t))
        (hA_space_diff t) (hψ_grad_space_diff t)
      have hcurl_grad := Space.curl_of_grad_eq_zero (ψ t) (contDiff_space_slice hψ2 t)
      have h1 := congrFun hadd x
      rw [Pi.add_apply] at h1
      change Space.curl (A t + Space.grad (ψ t)) x = Space.curl (A t) x
      rw [h1, hcurl_grad]
      simp
    · -- Residual Lorenz gauge equivalence
      intro hLor
      have hshift : ∀ t x,
          Space.div (A' t) x + (c ^ 2)⁻¹ * Time.deriv (fun s => φ' s x) t =
            (Space.div (A t) x + (c ^ 2)⁻¹ * Time.deriv (fun s => φ s x) t) +
            (Space.laplacian (ψ t) x -
              (c ^ 2)⁻¹ * Time.deriv (Time.deriv (fun s => ψ s x)) t) := by
        intro t x
        have hdiv_A' : Space.div (A' t) x = Space.div (A t) x + Space.laplacian (ψ t) x := by
          have hadd := Space.div_add (A t) (Space.grad (ψ t))
            (hA_space_diff t) (hψ_grad_space_diff t)
          exact congrFun hadd x
        have hdt_φ' : Time.deriv (fun s => φ' s x) t =
            Time.deriv (fun s => φ s x) t - Time.deriv (Time.deriv (fun s => ψ s x)) t := by
          exact time_deriv_sub (hφ_time_diff x).differentiableAt
            (hψ_dt_time_diff x).differentiableAt
        rw [hdiv_A', hdt_φ']
        ring
      constructor
      · intro hLor' t x
        have h1 := hLor t x
        have h2 := hLor' t x
        linarith [hshift t x]
      · intro hwave t x
        have h1 := hLor t x
        have h2 := hwave t x
        linarith [hshift t x]

end WantedExt.Physics
