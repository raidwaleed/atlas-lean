/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.LarmorTheoremComplete
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for `Domains.Physics.LarmorTheoremComplete`

Positive nonzero test for an electron (`q = -2`, `m = 1`, `B = (0, 0, 3)`) with isotropic linear
force `F(x) = x` on `univ` and `rRot(t) = (1, 0, 0)`, verifying the Larmor angular velocity
`ωL = (0, 0, 3)`, frequency `‖ωL‖ = 3`, correction magnitude `‖correction B (1, 0, 0)‖ = 9`, and
vanishing on the field axis `correction B (0, 0, 1) = 0`; plus a genuine negative boundary test
showing that dropping ONLY `hq : q ≠ 0` (setting `q = 0`, `m = 1`, `B = (0, 0, 1)`) falsifies the
stated equivalence `correction B x = 0 ↔ B = 0 ∨ x ∈ Submodule.span ℝ {B}` at `x = (1, 0, 0)`.
-/

open Set
open scoped Matrix InnerProductSpace

namespace DomainsTest.Physics.LarmorTheoremComplete

open WantedExt.Physics

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private noncomputable def e1 : E3 := EuclideanSpace.single 0 1
private noncomputable def e3 : E3 := EuclideanSpace.single 2 1

/-- Positive nonzero test: electron (`q = -2`, `m = 1`, `B = 3 e₃`) with `F(x) = x` on `univ`
and `rRot(t) = e₁`, exercising `larmor_theorem` and verifying `ωL = 3 e₃`, `‖ωL‖ = 3`,
`‖correction B e₁‖ = 9`, and `correction B e₃ = 0`. -/
example :
    let q : ℝ := -2
    let m : ℝ := 1
    let B : E3 := (3 : ℝ) • e3
    let ωL : E3 := -(q / (2 * m)) • B
    let cross : E3 → E3 → E3 := fun x y =>
      (EuclideanSpace.equiv (Fin 3) ℝ).symm
        (crossProduct ((EuclideanSpace.equiv (Fin 3) ℝ) x)
          ((EuclideanSpace.equiv (Fin 3) ℝ) y))
    let correction : E3 → E3 → E3 := fun b x =>
      let ω := -(q / (2 * m)) • b
      m • cross ω (cross ω x)
    ωL = (3 : ℝ) • e3 ∧ ‖ωL‖ = 3 ∧ ‖correction B e1‖ = 9 ∧ correction B e3 = 0 := by
  intro q m B ωL cross correction
  have hres := larmor_theorem (q := q) (m := m) (by norm_num) (by norm_num) B Set.univ isOpen_univ
    (fun _ _ _ => Set.mem_univ _) id continuousOn_id
    (fun _ _ _ => rfl) Set.univ isOpen_univ
    (fun _ => e1) (fun _ _ => Set.mem_univ _) (differentiableOn_const e1)
    (by
      have : deriv (fun _ : ℝ => e1) = 0 := by ext t; simp
      rw [this]
      exact differentiableOn_const 0)
  obtain ⟨_, _, _, _, hProps, _, _, hNorm, hElec⟩ := hres
  have he3_norm : ‖e3‖ = 1 := by simp [e3, EuclideanSpace.single]
  have he1_norm : ‖e1‖ = 1 := by simp [e1, EuclideanSpace.single]
  have hB_norm : ‖B‖ = 3 := by
    simp [B, norm_smul, he3_norm]
  have hω_eq : ωL = (3 : ℝ) • e3 := by
    have h : ωL = ((2 : ℝ) / (2 * m)) • B := hElec 2 (by norm_num) (by norm_num)
    rw [h]
    simp [B, m, smul_smul]
  have hω_norm : ‖ωL‖ = 3 := by
    rw [hNorm, hB_norm]
    norm_num [q, m]
  have he1_orth : e1 ∈ (Submodule.span ℝ {B})ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨c, rfl⟩
    simp [B, e1, e3, PiLp.inner_apply]
  have hperp_e1 : e1 - (Submodule.span ℝ {B}).orthogonalProjectionOnto e1 = e1 := by
    have hz' : (Submodule.span ℝ {B}).orthogonalProjectionOnto e1 = 0 :=
      Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr he1_orth
    simp [hz']
  have hcorr_norm : ‖correction B e1‖ = 9 := by
    have h : ‖correction B e1‖ =
        q ^ 2 * ‖B‖ ^ 2 * ‖e1 - (Submodule.span ℝ {B}).orthogonalProjectionOnto e1‖ / (4 * m) :=
      (hProps e1).2.1
    rw [h, hperp_e1, he1_norm, hB_norm]
    norm_num [q, m]
  have hcorr_e3 : correction B e3 = 0 := by
    rw [(hProps e3).2.2.2.1]
    right
    rw [Submodule.mem_span_singleton]
    refine ⟨(1 / 3 : ℝ), ?_⟩
    simp [B, smul_smul]
  exact ⟨hω_eq, hω_norm, hcorr_norm, hcorr_e3⟩

/-- Genuine negative boundary test: dropping ONLY `hq : q ≠ 0` (setting `q = 0`, `m = 1`,
`B = e₃ ≠ 0`, `U = univ`, `F = 0`, `I = univ`, `rRot = 0`) satisfies all other hypotheses of
`larmor_theorem`, yet `correction B e₁ = 0` while `B ≠ 0` and `e₁ ∉ span ℝ {B}`, falsifying
`correction B x = 0 ↔ B = 0 ∨ x ∈ Submodule.span ℝ {B}`. -/
example :
    let q : ℝ := 0
    let m : ℝ := 1
    let B : E3 := e3
    let cross : E3 → E3 → E3 := fun x y =>
      (EuclideanSpace.equiv (Fin 3) ℝ).symm
        (crossProduct ((EuclideanSpace.equiv (Fin 3) ℝ) x)
          ((EuclideanSpace.equiv (Fin 3) ℝ) y))
    let correction : E3 → E3 → E3 := fun b x =>
      let ω := -(q / (2 * m)) • b
      m • cross ω (cross ω x)
    0 < m ∧
    ¬ (correction B e1 = 0 ↔ B = 0 ∨ e1 ∈ Submodule.span ℝ {B}) := by
  intro q m B cross correction
  refine ⟨by norm_num [m], fun hiff => ?_⟩
  have hcorr : correction B e1 = 0 := by
    simp [correction, cross, q]
  rcases hiff.mp hcorr with hB | hmem
  · have h2 := congrArg (fun v : E3 => v 2) hB
    simp [B, e3] at h2
  · rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    have h0 := congrArg (fun v : E3 => v 0) hc
    simp [B, e1, e3] at h0

end DomainsTest.Physics.LarmorTheoremComplete
