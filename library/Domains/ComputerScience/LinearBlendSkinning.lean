/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Physics.Mechanics.HomogeneousRigidMotions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linear blend skinning and the collapse of blended rotations

Blend a finite family of joint transformations in homogeneous coordinates. The weighted sum
acts by the weighted sum of the transformed vectors. A normalized blend has the affine last row,
but averaging the identity with a half-turn about the first axis collapses the other two axes.
-/

@[expose] public section

namespace Domains.ComputerScience

open Matrix

local notation "Rot" => specialOrthogonalGroup (Fin 3) ℝ
local notation "HomMat" => Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℝ

/-- **Linear blend skinning and collapse under a half-turn.** For $p$ rigid transformations
$C_j = [R_j,t_j;0,1]$ with $R_j\in\mathrm{SO}(3)$ and $t_j\in\mathbb R^3$, a list of $n$
joint indices $j_i$ and real weights $w_i$, return $M=\sum_i w_i C_{j_i}$. For every homogeneous
vector $v$, $Mv=\sum_i w_i(C_{j_i}v)$ and the spatial block is $\sum_i w_i R_{j_i}$. When
$\sum_i w_i=1$ the last row is $(0,0,0,1)$. The identity and the half-turn
$Q=\mathrm{diag}(1,-1,-1)$ about the first axis, with zero translations and weights $1/2$ each,
have mean spatial block $\mathrm{diag}(1,0,0)$ of determinant zero. Their mean sends every
$(x,y,z,1)$ to $(x,0,0,1)$.

Sources: L. Kavan, S. Collins, J. Žára and C. O'Sullivan, *Geometric skinning with approximate
dual quaternion blending* (not read; unverified), 2008, §2.2, Eqs. (1)–(2) and Fig. 4;
L. Kavan, *Real-time Skeletal Animation* (not read; unverified), 2007, §2.2.1 and Ch. 3. -/
noncomputable def linearBlendSkinning {p n : ℕ} (R : Fin p → Rot) (t : Fin p → Fin 3 → ℝ)
    (j : Fin n → Fin p) (w : Fin n → ℝ) :
    let C (r : Rot) (b : Fin 3 → ℝ) : HomMat := fromBlocks r.val (replicateCol Unit b) 0 1
    let H (x : Fin 3 → ℝ) := Sum.elim x (fun _ : Unit => (1 : ℝ))
    { M : HomMat // M = ∑ i, w i • C (R (j i)) (t (j i)) ∧
      (∀ v, M *ᵥ v = ∑ i, w i • (C (R (j i)) (t (j i)) *ᵥ v)) ∧
      M.submatrix Sum.inl Sum.inl = ∑ i, w i • (R (j i)).val ∧
      ((∑ i, w i) = 1 → M (Sum.inr ()) = Sum.elim (fun _ => 0) (fun _ => 1)) ∧
      ∃ Q : Rot, Q.val = diagonal ![1, -1, -1] ∧
        let B := (1 / 2 : ℝ) • C 1 0 + (1 / 2 : ℝ) • C Q 0
        B.submatrix Sum.inl Sum.inl = diagonal ![1, 0, 0] ∧
        (B.submatrix Sum.inl Sum.inl).det = 0 ∧
        ∀ x : Fin 3 → ℝ, B *ᵥ H x = H ![x 0, 0, 0] } := by
  intro C H
  have halfTurn : diagonal ![(1 : ℝ), -1, -1] ∈ Rot := by
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff, diagonal_transpose,
      diagonal_mul_diagonal]
    constructor
    · have h : (fun i : Fin 3 => ![(1 : ℝ), -1, -1] i * ![(1 : ℝ), -1, -1] i) = fun _ => 1 := by
        funext i; fin_cases i <;> norm_num
      rw [h, diagonal_one]
    · norm_num [Fin.prod_univ_succ]
  refine ⟨_, rfl, ?_, ?_, ?_, ⟨_, halfTurn⟩, rfl, ?_⟩
  · intro v; simp only [sum_mulVec, smul_mulVec]
  · ext a b; simp [C, Matrix.sum_apply]
  · intro hw
    funext a
    rcases a with a | ⟨⟩ <;> simp [C, Matrix.sum_apply, hw]
  · intro B
    have block : B.submatrix Sum.inl Sum.inl = diagonal ![(1 : ℝ), 0, 0] := by
      ext a b
      fin_cases a <;> fin_cases b <;> norm_num [B, C, diagonal_apply, Matrix.one_apply]
    refine ⟨block, by rw [block]; norm_num [Fin.prod_univ_succ], ?_⟩
    intro x
    rw [add_mulVec, smul_mulVec, smul_mulVec]
    funext a
    rcases a with a | ⟨⟩
    · fin_cases a <;>
        simp [C, H, fromBlocks_mulVec, Function.comp_def, mulVec, dotProduct, diagonal_apply]
      ring
    · norm_num [C, H, fromBlocks_mulVec, Function.comp_def]

end Domains.ComputerScience
