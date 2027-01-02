/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FinitelyPresentedGroup
import Mathlib.Tactic.Group

/-!
# Descent of a homomorphism on the kernel and lifts of quotient generators
-/

@[expose] public section

open Set

namespace MathlibExt.GroupTheory.Shortening.Internal

variable {A F Q U : Type*} [Group A] [Group F] [Group Q] [Group U]
  {q : A →* Q} {p : F →* A} {f : q.ker →* U} {b : F →* U}

-- A word in the generators acts compatibly by conjugation on the image of the kernel.
def Intertwines (q : A →* Q) (p : F →* A) (f : q.ker →* U) (b : F →* U) (w : F) : Prop :=
  ∀ x : q.ker, ∀ y : q.ker, p w * x.val * (p w)⁻¹ = y.val →
    b w * f x * (b w)⁻¹ = f y

private theorem conjugate_mem (q : A →* Q) (g : A) (x : q.ker) : g * x.val * g⁻¹ ∈ q.ker := by
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp x.property,
    mul_one, mul_inv_cancel]

-- It suffices to verify compatibility of conjugation on a generating set.
theorem intertwines_closure {S : Set F} (hs : Subgroup.closure S = ⊤)
    (h : ∀ w ∈ S, Intertwines q p f b w) (w : F) : Intertwines q p f b w := by
  have hw : w ∈ Subgroup.closure S := hs.symm ▸ Subgroup.mem_top _
  induction hw using Subgroup.closure_induction with
  | mem _ hm => exact h _ hm
  | one =>
    intro x y he
    have hxy : x = y := Subtype.ext (by simpa using he)
    simp [hxy]
  | mul u v _ _ hu hv =>
    intro x y he
    let z : q.ker := ⟨_, conjugate_mem q (p v) x⟩
    have hz : p u * z.val * (p u)⁻¹ = y.val := by
      rw [← he, map_mul]; unfold z; dsimp only; group
    rw [map_mul, ← hu z y hz, ← hv x z rfl]; group
  | inv u _ hu =>
    intro x y he
    have hz : p u * y.val * (p u)⁻¹ = x.val := by rw [← he, map_inv]; group
    rw [map_inv, ← hu y x hz]; group

-- Agreement with a homomorphism on a word mapping trivially in the quotient.
def Matches (q : A →* Q) (p : F →* A) (f : q.ker →* U) (b : F →* U) (w : F) : Prop :=
  ∃ x : q.ker, p w = x.val ∧ b w = f x

-- Compatible homomorphisms agreeing on the relators agree on their normal closure.
theorem matches_normal {S : Set F} (hs : Subgroup.normalClosure S = (q.comp p).ker)
    (h : ∀ w, Intertwines q p f b w) (hr : ∀ w ∈ S, Matches q p f b w) :
    ∀ w ∈ (q.comp p).ker, Matches q p f b w := by
  let M : Subgroup F := {
    carrier := {w | Matches q p f b w}
    one_mem' := ⟨1, map_one p, (map_one b).trans (map_one f).symm⟩
    mul_mem' := by
      rintro u v ⟨x, hx, hu⟩ ⟨y, hy, hv⟩
      exact ⟨x * y, by rw [map_mul, hx, hy]; rfl, by rw [map_mul, hu, hv, map_mul]⟩
    inv_mem' := by
      rintro u ⟨x, hx, hu⟩
      exact ⟨x⁻¹, by rw [map_inv, hx]; rfl, by rw [map_inv, hu, map_inv]⟩ }
  have : M.Normal := by
    constructor
    rintro w ⟨x, hx, hw⟩ u
    let z : q.ker := ⟨_, conjugate_mem q (p u) x⟩
    refine ⟨z, by rw [map_mul, map_mul, map_inv, hx], ?_⟩
    rw [map_mul, map_mul, map_inv, hw]; exact h u x z rfl
  have hle : (q.comp p).ker ≤ M := hs.ge.trans (Subgroup.normalClosure_le_normal hr)
  exact fun _ hw => hle hw

-- Compatible maps on the kernel and on a generating group for the quotient descend to `A`.
theorem descend_kernel (hs : Function.Surjective (q.comp p)) (h : ∀ w, Intertwines q p f b w)
    (hr : ∀ w ∈ (q.comp p).ker, Matches q p f b w) :
    ∃ a : A →* U, (∀ x : q.ker, a x = f x) ∧ ∀ w : F, a (p w) = b w := by
  choose t ht using fun x : A => hs (q x)
  let d (x : A) : q.ker := ⟨x * (p (t x))⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, show q (p (t x)) = q x from ht x, mul_inv_cancel]⟩
  let a (x : A) := f (d x) * b (t x)
  have ha (x : q.ker) (w : F) : a (x.val * p w) = f x * b w := by
    let y := x.val * p w
    have hm : t y * w⁻¹ ∈ (q.comp p).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, ht, show q y = q (p w) by
        unfold y; rw [map_mul, MonoidHom.mem_ker.mp x.2, one_mul]]
      exact mul_inv_cancel _
    obtain ⟨k, hk, hh⟩ := hr _ hm
    have he : d y * k = x := by
      apply Subtype.ext
      rw [Subgroup.coe_mul, ← hk, map_mul, map_inv]
      change y * (p (t y))⁻¹ * (p (t y) * (p w)⁻¹) = x.val
      unfold y; group
    rw [map_mul, map_inv, mul_inv_eq_iff_eq_mul] at hh
    change f (d y) * b (t y) = _
    rw [hh, ← mul_assoc, ← map_mul, he]
  have ham (u v : A) : a (u * v) = a u * a v := by
    let z : q.ker := ⟨_, conjugate_mem q (p (t u)) (d v)⟩
    have he : u * v = (d u * z).val * p (t u * t v) := by
      rw [Subgroup.coe_mul, map_mul]
      change u * v = u * (p (t u))⁻¹ * (p (t u) * (v * (p (t v))⁻¹) * (p (t u))⁻¹) * _
      group
    rw [he, ha, map_mul, map_mul, ← h (t u) (d v) z rfl]
    unfold a; group
  refine ⟨MonoidHom.mk' a ham, fun x => ?_, fun w => ?_⟩
  · change a x.val = f x
    simpa only [map_one, mul_one] using ha x 1
  · change a (p w) = b w
    simpa only [Subgroup.coe_one, map_one, one_mul] using ha 1 w

end MathlibExt.GroupTheory.Shortening.Internal
