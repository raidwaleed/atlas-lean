/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Presentations of the dihedral group

We use the universal property of `PresentedGroup` to construct the rotation–reflection and
two-reflection presentations of `DihedralGroup n`. The inverse of the first map sends `r i` to
the power of the rotation generator indexed by `i : ZMod n`, and `sr i` to the reflection
generator times that power. The two presentations are related by a change of generators.
-/

noncomputable section

namespace DihedralGroup

variable (n : ℕ)

/-- The relators `a^n`, `b^2` and `b*a*b*a`, with `a` indexed by `false` and `b` by `true`. -/
@[expose] public def rotationReflectionRelators : Set (FreeGroup Bool) :=
  {FreeGroup.of false ^ n, FreeGroup.of true ^ 2,
    FreeGroup.of true * FreeGroup.of false * FreeGroup.of true * FreeGroup.of false}

/-- The relators `x^2`, `y^2` and `(x*y)^n`, with `x` indexed by `false` and `y` by `true`. -/
@[expose] public def reflectionRelators : Set (FreeGroup Bool) :=
  {FreeGroup.of false ^ 2, FreeGroup.of true ^ 2, (FreeGroup.of false * FreeGroup.of true) ^ n}

local notation "Rₙ" => PresentedGroup (rotationReflectionRelators n)
local notation "Sₙ" => PresentedGroup (reflectionRelators n)
local notation "aₙ" => PresentedGroup.of (rels := rotationReflectionRelators n) false
local notation "bₙ" => PresentedGroup.of (rels := rotationReflectionRelators n) true
local notation "xₙ" => PresentedGroup.of (rels := reflectionRelators n) false
local notation "yₙ" => PresentedGroup.of (rels := reflectionRelators n) true

private lemma a_pow : aₙ ^ n = 1 := by
  have h := PresentedGroup.one_of_mem (rels := rotationReflectionRelators n)
    (x := FreeGroup.of false ^ n) (by simp [rotationReflectionRelators])
  simpa only [map_pow, PresentedGroup.of] using h

private lemma b_sq : bₙ ^ 2 = 1 := by
  have h := PresentedGroup.one_of_mem (rels := rotationReflectionRelators n)
    (x := FreeGroup.of true ^ 2) (by simp [rotationReflectionRelators])
  simpa only [map_pow, PresentedGroup.of] using h

private lemma b_mul_b : bₙ * bₙ = 1 := by
  simpa only [sq] using b_sq n

private lemma baba_eq_one : bₙ * aₙ * bₙ * aₙ = 1 := by
  have h := PresentedGroup.one_of_mem (rels := rotationReflectionRelators n)
    (x := FreeGroup.of true * FreeGroup.of false * FreeGroup.of true * FreeGroup.of false)
    (by simp [rotationReflectionRelators])
  simpa only [map_mul, PresentedGroup.of] using h

private def rotationReflectionHom : Rₙ →* DihedralGroup n :=
  PresentedGroup.toGroup (f := fun
    | false => r 1
    | true => sr 0) (by
    intro w hw
    simp only [rotationReflectionRelators, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · simpa only [map_pow, FreeGroup.lift_apply_of] using (r_one_pow_n (n := n))
    · simpa only [map_pow, map_mul, FreeGroup.lift_apply_of, sq] using
        sr_mul_self (0 : ZMod n)
    · simp only [map_mul, FreeGroup.lift_apply_of, sr_mul_r, zero_add, sr_mul_sr,
        r_mul_r, sub_add_cancel, r_zero])

private lemma rotationReflectionHom_a : rotationReflectionHom n aₙ = r 1 := by
  simp only [rotationReflectionHom, PresentedGroup.toGroup.of]

private lemma rotationReflectionHom_b : rotationReflectionHom n bₙ = sr 0 := by
  simp only [rotationReflectionHom, PresentedGroup.toGroup.of]

private def intPowers : ℤ →+ Additive Rₙ where
  toFun k := Additive.ofMul (aₙ ^ k)
  map_zero' := by
    change aₙ ^ (0 : ℤ) = 1
    exact zpow_zero _
  map_add' i j := by
    change aₙ ^ (i + j) = aₙ ^ i * aₙ ^ j
    exact zpow_add _ _ _

private def rotHom : ZMod n →+ Additive Rₙ :=
  ZMod.lift n ⟨intPowers n, by
    change aₙ ^ (n : ℤ) = 1
    simpa only [zpow_natCast] using a_pow n⟩

private def rot (i : ZMod n) : Rₙ := (rotHom n i).toMul

private lemma rot_intCast (k : ℤ) : rot n (k : ZMod n) = aₙ ^ k := by
  unfold rot rotHom
  exact congrArg (fun z : Additive Rₙ => z.toMul) (ZMod.lift_coe n _ k)

private lemma rot_zero : rot n 0 = 1 :=
  congrArg (fun z : Additive Rₙ => z.toMul) ((rotHom n).map_zero)

private lemma rot_one : rot n 1 = aₙ := by
  simpa only [Int.cast_one, zpow_one] using rot_intCast n 1

private lemma rot_add (i j : ZMod n) : rot n (i + j) = rot n i * rot n j :=
  congrArg (fun z : Additive Rₙ => z.toMul) ((rotHom n).map_add i j)

-- Conjugation by the involution `b` reverses the rotation exponent.
private lemma rot_mul_b (i : ZMod n) : rot n i * bₙ = bₙ * rot n (-i) := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
  rw [← Int.cast_neg, rot_intCast, rot_intCast]
  have ha : (MulAut.conj bₙ).symm aₙ = aₙ⁻¹ := by
    rw [MulAut.conj_symm_apply, inv_eq_of_mul_eq_one_right (b_mul_b n)]
    exact eq_inv_of_mul_eq_one_left (baba_eq_one n)
  rw [← inv_mul_eq_iff_eq_mul, ← mul_assoc, ← MulAut.conj_symm_apply, map_zpow, ha,
    inv_zpow, zpow_neg]

private def dihedralToRotationReflection : DihedralGroup n →* Rₙ where
  toFun
    | r i => rot n i
    | sr i => bₙ * rot n i
  map_one' := rot_zero n
  map_mul' := by
    rintro (i | i) (j | j)
    · exact rot_add n i j
    · change bₙ * rot n (j - i) = rot n i * (bₙ * rot n j)
      rw [sub_eq_add_neg, add_comm j, rot_add, ← mul_assoc, ← rot_mul_b, mul_assoc]
    · change bₙ * rot n (i + j) = (bₙ * rot n i) * rot n j
      rw [rot_add, mul_assoc]
    · change rot n (j - i) = (bₙ * rot n i) * (bₙ * rot n j)
      rw [sub_eq_add_neg, add_comm j, rot_add, ← mul_assoc, mul_assoc bₙ (rot n i),
        rot_mul_b, ← mul_assoc bₙ bₙ, b_mul_b, one_mul]

private lemma rotationReflectionHom_rot (i : ZMod n) :
    rotationReflectionHom n (rot n i) = r i := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
  rw [rot_intCast, map_zpow, rotationReflectionHom_a, r_one_zpow]

/-- The isomorphism from the rotation–reflection presentation to `DihedralGroup n`, sending
`a` to `r 1` and `b` to `sr 0`. -/
public def rotationReflectionEquiv : Rₙ ≃* DihedralGroup n :=
  MonoidHom.toMulEquiv (rotationReflectionHom n) (dihedralToRotationReflection n)
    (by
      apply PresentedGroup.ext
      intro g
      cases g
      · change dihedralToRotationReflection n (rotationReflectionHom n aₙ) = aₙ
        rw [rotationReflectionHom_a]
        exact rot_one n
      · change dihedralToRotationReflection n (rotationReflectionHom n bₙ) = bₙ
        rw [rotationReflectionHom_b]
        change bₙ * rot n 0 = bₙ
        rw [rot_zero, mul_one])
    (by
      apply MonoidHom.ext
      rintro (i | i)
      · exact rotationReflectionHom_rot n i
      · change rotationReflectionHom n (bₙ * rot n i) = sr i
        rw [map_mul, rotationReflectionHom_b, rotationReflectionHom_rot, sr_mul_r, zero_add])

private lemma x_sq : xₙ ^ 2 = 1 := by
  have h := PresentedGroup.one_of_mem (rels := reflectionRelators n)
    (x := FreeGroup.of false ^ 2) (by simp [reflectionRelators])
  simpa only [map_pow, PresentedGroup.of] using h

private lemma y_sq : yₙ ^ 2 = 1 := by
  have h := PresentedGroup.one_of_mem (rels := reflectionRelators n)
    (x := FreeGroup.of true ^ 2) (by simp [reflectionRelators])
  simpa only [map_pow, PresentedGroup.of] using h

private lemma xy_pow : (xₙ * yₙ) ^ n = 1 := by
  have h := PresentedGroup.one_of_mem (rels := reflectionRelators n)
    (x := (FreeGroup.of false * FreeGroup.of true) ^ n) (by simp [reflectionRelators])
  simpa only [map_pow, map_mul, PresentedGroup.of] using h

private def rotationReflectionToReflection : Rₙ →* Sₙ :=
  PresentedGroup.toGroup (f := fun
    | false => xₙ * yₙ
    | true => xₙ) (by
    intro w hw
    simp only [rotationReflectionRelators, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · simpa only [map_pow, FreeGroup.lift_apply_of] using xy_pow n
    · simpa only [map_pow, FreeGroup.lift_apply_of] using x_sq n
    · simp only [map_mul, FreeGroup.lift_apply_of]
      have hx : xₙ * (xₙ * yₙ) = yₙ := by rw [← mul_assoc, ← sq, x_sq, one_mul]
      rw [mul_assoc _ xₙ, hx, ← sq, y_sq])

private def reflectionToRotationReflection : Sₙ →* Rₙ :=
  PresentedGroup.toGroup (f := fun
    | false => bₙ
    | true => bₙ * aₙ) (by
    intro w hw
    simp only [reflectionRelators, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · simpa only [map_pow, FreeGroup.lift_apply_of] using b_sq n
    · simpa only [map_pow, map_mul, FreeGroup.lift_apply_of, sq, mul_assoc] using baba_eq_one n
    · simp only [map_pow, map_mul, FreeGroup.lift_apply_of]
      rw [← mul_assoc, b_mul_b, one_mul, a_pow])

private lemma rotationReflectionToReflection_a : rotationReflectionToReflection n aₙ = xₙ * yₙ :=
  by simp only [rotationReflectionToReflection, PresentedGroup.toGroup.of]

private lemma rotationReflectionToReflection_b : rotationReflectionToReflection n bₙ = xₙ := by
  simp only [rotationReflectionToReflection, PresentedGroup.toGroup.of]

private lemma reflectionToRotationReflection_x : reflectionToRotationReflection n xₙ = bₙ := by
  simp only [reflectionToRotationReflection, PresentedGroup.toGroup.of]

private lemma reflectionToRotationReflection_y : reflectionToRotationReflection n yₙ = bₙ * aₙ :=
  by simp only [reflectionToRotationReflection, PresentedGroup.toGroup.of]

private def changeGenerators : Sₙ ≃* Rₙ := by
  refine MonoidHom.toMulEquiv (reflectionToRotationReflection n) (rotationReflectionToReflection n)
    ?_ ?_
  all_goals
    apply PresentedGroup.ext
    rintro (_ | _) <;> simp only [MonoidHom.comp_apply, MonoidHom.id_apply,
      reflectionToRotationReflection_x, reflectionToRotationReflection_y, map_mul,
      rotationReflectionToReflection_a, rotationReflectionToReflection_b, ← mul_assoc,
      ← sq, x_sq, b_sq, one_mul]

/-- The isomorphism from the two-reflection presentation to `DihedralGroup n`, sending `x` to
`sr 0` and `y` to `sr 1`. -/
public def reflectionEquiv : Sₙ ≃* DihedralGroup n :=
  (changeGenerators n).trans (rotationReflectionEquiv n)

private lemma reflectionEquiv_x : reflectionEquiv n xₙ = sr 0 := by
  change rotationReflectionHom n (reflectionToRotationReflection n xₙ) = sr 0
  rw [reflectionToRotationReflection_x, rotationReflectionHom_b]

private lemma reflectionEquiv_y : reflectionEquiv n yₙ = sr 1 := by
  change rotationReflectionHom n (reflectionToRotationReflection n yₙ) = sr 1
  rw [reflectionToRotationReflection_y, map_mul, rotationReflectionHom_b,
    rotationReflectionHom_a, sr_mul_r, zero_add]

private lemma normalForms_injective : Function.Injective
    (Sum.elim (fun i : Fin n => aₙ ^ i.val) (fun i : Fin n => aₙ ^ i.val * bₙ)) := by
  have cast_injective : Function.Injective (fun i : Fin n => (i.val : ZMod n)) := by
    intro i j hij
    apply Fin.ext
    have h := congrArg ZMod.val hij
    rwa [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at h
  intro u v huv
  have h := congrArg (rotationReflectionHom n) huv
  rcases u with i | i <;> rcases v with j | j <;>
    simp only [Sum.elim_inl, Sum.elim_inr, map_mul, map_pow, rotationReflectionHom_a,
      rotationReflectionHom_b, r_one_pow, r_mul_sr, zero_sub, r.injEq, sr.injEq,
      neg_inj] at h
  · exact congrArg Sum.inl (cast_injective h)
  · cases h
  · cases h
  · exact congrArg Sum.inr (cast_injective h)

/-- For any natural number `n`, the rotation–reflection isomorphism sends `a` to `r 1` and `b` to
`sr 0`, and the two-reflection isomorphism sends `x` to `sr 0` and `y` to `sr 1`. The `2n`
representatives `a^i` and `a^i * b` for `0 ≤ i < n` are pairwise distinct in the first
presented group, expressed by a single injection from `Fin n ⊕ Fin n`.

Milne and Löh state these presentations for `n ≥ 3`; the statement for every `n : ℕ` is proved
here.

See J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf), v4.01,
Example 2.9 (PDF p. 36). For the first presentation, see also Clara Löh,
[*Geometric Group Theory*](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf),
Example 1.2.20 (PDF p. 33). -/
public theorem presentations :
    rotationReflectionEquiv n aₙ = r 1 ∧ rotationReflectionEquiv n bₙ = sr 0 ∧
    reflectionEquiv n xₙ = sr 0 ∧ reflectionEquiv n yₙ = sr 1 ∧
    Function.Injective
      (Sum.elim (fun i : Fin n => aₙ ^ i.val) (fun i : Fin n => aₙ ^ i.val * bₙ)) :=
  ⟨rotationReflectionHom_a n, rotationReflectionHom_b n, reflectionEquiv_x n,
    reflectionEquiv_y n, normalForms_injective n⟩

end DihedralGroup
