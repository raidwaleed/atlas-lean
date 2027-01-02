/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.GroupTheory.Descent

/-!
# Descent for an integral quadratic height

A finite quotient by multiplication suffices to prove finiteness of the height balls
before applying the descent theorem for abelian groups.
-/

namespace IntegralHeightDescent

variable {M : Type*} [AddCommGroup M]

private lemma finite_balls (Q : M → ℕ) (b : ℤ) (hzero : ∀ x, Q x = 0 ↔ x = 0)
    (hpar : ∀ x y, Q (x + y) + Q (x - y) = 2 * Q x + 2 * Q y)
    (hscale : ∀ x, 9 * Q x ≤ Q (b • x))
    (hfin : Finite (M ⧸ (zsmulAddGroupHom (α := M) b).range)) (H : ℕ) :
    {x | Q x ≤ H}.Finite := by
  induction H with
  | zero =>
    exact (Set.finite_singleton (0 : M)).subset fun x hx =>
      (hzero x).mp (Nat.eq_zero_of_le_zero hx)
  | succ H ih =>
    let q := QuotientAddGroup.mk' (zsmulAddGroupHom (α := M) b).range
    refine Set.Finite.of_finite_fibers q (Set.toFinite _) ?_
    -- Choose the representative inside the ball, so its height also contributes at most H + 1.
    rintro _ ⟨y, hy, rfl⟩
    refine (ih.image fun z => b • z + y).subset ?_
    rintro x ⟨hx, hxy⟩
    obtain ⟨z, hz⟩ := QuotientAddGroup.eq_iff_sub_mem.mp (show q x = q y from hxy)
    change b • z = x - y at hz
    refine ⟨z, ?_, eq_sub_iff_add_eq.mp hz⟩
    have h := hscale z
    rw [hz] at h
    change Q y ≤ H + 1 at hy
    change Q x ≤ H + 1 at hx
    change Q z ≤ H
    have := hpar x y
    omega

/-- **Descent for an integral quadratic height.** Let $Q$ be a nonnegative integer-valued
function on an abelian group $M$ that vanishes exactly at zero. Suppose that
$Q(x+y)+Q(x-y)=2Q(x)+2Q(y)$ and $Q(nx)=n^2Q(x)$ for all $x,y$ and every integer $n$.
If $M/bM$ is finite for an integer $b \ge 3$, then the set of elements of height at most
$H$ is finite for every nonnegative integer $H$, and $M$ is free abelian of finite rank.

The descent is derived here. Background on the polarized setting: D. Mumford,
*Abelian Varieties*, 1970 (not read; unverified), and J. S. Milne, *Abelian varieties*,
in *Arithmetic Geometry*, 1986 (not read; unverified). -/
public theorem finite_balls_and_free (Q : M → ℕ) (b : ℤ) (hb : 3 ≤ b)
    (hzero : ∀ x, Q x = 0 ↔ x = 0)
    (hpar : ∀ x y, Q (x + y) + Q (x - y) = 2 * Q x + 2 * Q y)
    (hmul : ∀ (n : ℤ) x, Q (n • x) = n.natAbs ^ 2 * Q x)
    (hfin : Finite (M ⧸ (zsmulAddGroupHom (α := M) b).range)) :
    (∀ H : ℕ, {x | Q x ≤ H}.Finite) ∧ Module.Finite ℤ M ∧ Module.Free ℤ M := by
  have hscale (x : M) : 9 * Q x ≤ Q (b • x) := by
    rw [hmul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show 3 ≤ b.natAbs by omega) 2)
  have hballs := finite_balls Q b hzero hpar hscale hfin
  have hn (x : M) : b.toNat • x = b • x := by
    rw [← natCast_zsmul, Int.toNat_of_nonneg (by omega)]
  have hindex : (nsmulAddMonoidHom (α := M) b.toNat).range.FiniteIndex := by
    have heq : nsmulAddMonoidHom (α := M) b.toNat = zsmulAddGroupHom b :=
      AddMonoidHom.ext hn
    rw [heq]
    exact AddSubgroup.finiteIndex_of_finite_quotient
  have : Northcott (fun x => (Q x : ℝ)) := by
    constructor
    intro B
    obtain ⟨N, hN⟩ := exists_nat_gt B
    exact (hballs N).subset fun x hx => Nat.cast_le.mp (le_trans hx hN.le)
  have hfg : Module.Finite ℤ M := by
    apply Module.Finite.iff_addGroup_fg.mpr
    refine AddCommGroup.fg_of_descent (h := fun x => (Q x : ℝ)) (a := 2) (b := 9)
      (c := fun g => 2 * Q g) (c₀ := 0) (by norm_num) (by norm_num) hindex ?_ ?_
    · intro g x
      have h := hpar (g + x) g
      rw [add_sub_cancel_left] at h
      exact_mod_cast (show Q x ≤ 2 * Q (g + x) + 2 * Q g by omega)
    · intro x
      rw [sub_zero, hn]
      exact_mod_cast hscale x
  have : Module.IsTorsionFree ℤ M := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro n x hnx
    have h := (hzero _).mpr hnx
    rw [hmul] at h
    simpa [mul_eq_zero, hzero] using h
  exact ⟨hballs, hfg, Module.free_of_finite_type_torsion_free'⟩

end IntegralHeightDescent
