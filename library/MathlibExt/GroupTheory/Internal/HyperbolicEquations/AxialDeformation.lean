/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.LinearAlgebra.FreeModule.PID
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.DiagonalShrink

/-!
# Deformation of actions on the real line
-/

@[expose] public section

open Filter Set Metric Topology

namespace MathlibExt.GroupTheory.Shortening.Internal

-- For a finitely generated additive subgroup `L` of `ℝ` and positive real numbers `a n` tending
-- to zero, there are homomorphisms `m n : L → ℤ` such that `x + a n * m n x` tends to zero for
-- each `x ∈ L`.
theorem exists_rounding (L : Submodule ℤ ℝ) [Module.Finite ℤ L] {a : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (ht : Tendsto a atTop (𝓝 0)) :
    ∃ m : ℕ → L →ₗ[ℤ] ℤ, ∀ x : L, Tendsto (fun n => (x : ℝ) + a n * m n x) atTop (𝓝 0) := by
  let b := Module.Free.chooseBasis ℤ L
  let m (n : ℕ) := b.constr ℤ (fun i => -⌊(b i : ℝ) / a n⌋)
  refine ⟨m, fun x => ?_⟩
  have hx : x ∈ Submodule.span ℤ (range b) := b.span_eq ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_ ?_
    · intro n
      simp only [m, Module.Basis.constr_basis, Int.cast_neg]
      linarith [(le_div_iff₀ (ha n)).mp (Int.floor_le ((b i : ℝ) / a n))]
    · intro n
      simp only [m, Module.Basis.constr_basis, Int.cast_neg]
      linarith [(div_lt_iff₀ (ha n)).mp (Int.lt_floor_add_one ((b i : ℝ) / a n))]
  | zero => simp
  | add x y _ _ hx hy =>
    have h := hx.add hy
    rw [add_zero] at h
    refine h.congr fun n => ?_
    rw [map_add, Int.cast_add, Submodule.coe_add]; ring
  | smul c x _ hx =>
    have h := hx.const_mul (c : ℝ)
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    rw [map_smul, Submodule.coe_smul_of_tower, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring

variable {G : Type*} [Group G] {L : Submodule ℤ ℝ}

-- Coordinates for an action of `G` on the real line by isometries. An element `g` acts by
-- `x ↦ offset g + x` if `flip g` is false, and by `x ↦ offset g - x` otherwise. The offsets lie
-- in an additive subgroup `L` of `ℝ`.
structure LineCoordinates (G : Type*) [Group G] (L : Submodule ℤ ℝ) where
  -- Whether the element reverses the orientation.
  flip : G → Bool
  -- The image of zero.
  offset : G → L
  -- The orientation character of a product.
  flip_mul : ∀ g h, flip (g * h) = (flip g ^^ flip h)
  -- The displacement cocycle.
  offset_mul : ∀ g h, offset (g * h) = offset g + if flip g then -offset h else offset h

namespace LineCoordinates

variable (D : LineCoordinates G L)

-- An element acts by translation and is conjugated to its inverse by orientation-reversing
-- elements, while it commutes with all orientation-preserving ones.
def Twist (z : G) : Prop := D.flip z = false ∧
  ∀ g : G, g * z * g⁻¹ = if D.flip g then z⁻¹ else z

-- A subgroup fixes the point `r` of the line in the given coordinates.
def Fixes (A : Subgroup G) (r : ℝ) : Prop :=
  ∀ g ∈ A, (D.offset g : ℝ) = if D.flip g then 2 * r else 0

-- In line coordinates, the identity has zero offset and preserves orientation.
theorem one : D.offset 1 = 0 ∧ D.flip 1 = false := by
  have hf : D.flip 1 = false := by simpa using D.flip_mul 1 1
  exact ⟨by simpa [hf] using D.offset_mul 1 1, hf⟩

-- Positive and zero powers of an orientation-preserving element translate by the corresponding
-- multiples of its offset.
theorem offset_pow {z : G} (hz : D.flip z = false) (n : ℕ) :
    D.flip (z ^ n) = false ∧ D.offset (z ^ n) = n • D.offset z := by
  induction n with
  | zero => simp [D.one.1, D.one.2]
  | succ n ih => simp [pow_succ, D.flip_mul, D.offset_mul, ih.1, ih.2, hz, add_smul]

-- The inverse preserves orientation exactly when the original element does.
theorem flip_inv (z : G) : D.flip z⁻¹ = D.flip z := by
  have h := D.flip_mul z z⁻¹
  rw [mul_inv_cancel, D.one.2] at h
  cases h₁ : D.flip z <;> cases h₂ : D.flip z⁻¹ <;> simp_all

-- The offset of an inverse is given by the negative offset with sign determined by orientation.
theorem offset_inv (z : G) : D.offset z⁻¹ = if D.flip z then D.offset z else -D.offset z := by
  have h := D.offset_mul z⁻¹ z
  rw [inv_mul_cancel, D.one.1, D.flip_inv] at h
  cases hf : D.flip z <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
    exact (eq_neg_of_add_eq_zero_left h.symm) |>.trans (by simp)

-- All integer powers of a translation act by translations with the corresponding offsets.
private theorem offset_zpow {z : G} (hz : D.flip z = false) (n : ℤ) :
    D.flip (z ^ n) = false ∧ D.offset (z ^ n) = n • D.offset z := by
  cases n with
  | ofNat n => simpa using D.offset_pow hz n
  | negSucc n =>
    have h := D.offset_pow hz (n + 1)
    simp [zpow_negSucc, D.flip_inv, D.offset_inv, h.1, h.2, negSucc_zsmul]

variable {D}

-- For a twist and an integer, conjugation preserves the indicated power or inverts it according
-- to the orientation character.
theorem Twist.conj_zpow {z : G} (hz : D.Twist z) (g : G) (n : ℤ) :
    g * z ^ n * g⁻¹ = z ^ (if D.flip g then -n else n) := by
  have h := map_zpow (MulAut.conj g) z n
  rw [MulAut.conj_apply, MulAut.conj_apply, hz.2 g] at h
  split <;> simp_all [zpow_neg]

-- For a twist `z` and an integral linear form `m` on the offsets, the assignment
-- `g ↦ z^(2 m(offset g)) g` defines an endomorphism.
def Twist.deform {z : G} (hz : D.Twist z) (m : L →ₗ[ℤ] ℤ) : G →* G :=
  MonoidHom.mk' (fun g => z ^ (2 * m (D.offset g)) * g) (by
    intro g h
    have hconj := mul_inv_eq_iff_eq_mul.mp (hz.conj_zpow g (2 * m (D.offset h)))
    rw [D.offset_mul]
    calc
      _ = z ^ (2 * m (D.offset g)) * (g * z ^ (2 * m (D.offset h))) * h := by
        rw [hconj, ← mul_assoc _ _ g, ← zpow_add, mul_assoc]
        cases D.flip g <;> simp [mul_add]
      _ = _ := by group)

-- The new offset under the indicated deformation is the old offset plus the prescribed even
-- multiple of the twist's offset.
theorem Twist.offset_deform {z : G} (hz : D.Twist z) (m : L →ₗ[ℤ] ℤ) (g : G) :
    (D.offset (hz.deform m g) : ℝ) =
      (D.offset g : ℝ) + (2 * (D.offset z : ℝ)) * m (D.offset g) := by
  change (D.offset (z ^ (2 * m (D.offset g)) * g) : ℝ) = _
  have h := D.offset_zpow hz.1 (2 * m (D.offset g))
  rw [D.offset_mul, h.1, h.2]
  simp only [Bool.false_eq_true, ↓reduceIte, Submodule.coe_add, Submodule.coe_smul_of_tower,
    zsmul_eq_mul, Int.cast_mul, Int.cast_ofNat]
  ring

-- On any subgroup with a fixed point, all orientation-preserving elements have zero offset,
-- and all orientation-reversing elements have the same offset.
theorem Fixes.exists_offset {A : Subgroup G} {r : ℝ} (h : D.Fixes A r) :
    ∃ y : L, ∀ g ∈ A, D.offset g = if D.flip g then y else 0 := by
  by_cases he : ∃ a ∈ A, D.flip a = true
  · obtain ⟨a, ha, he⟩ := he
    refine ⟨D.offset a, fun g hg => Subtype.ext ?_⟩
    have hh := h a ha
    rw [he, ite_eq_left rfl] at hh
    rw [h g hg]
    split <;> simp [hh]
  · push Not at he
    refine ⟨0, fun g hg => Subtype.ext ?_⟩
    rw [h g hg, ite_eq_right (he g hg), ite_eq_right (he g hg)]
    rfl

end LineCoordinates

end MathlibExt.GroupTheory.Shortening.Internal
