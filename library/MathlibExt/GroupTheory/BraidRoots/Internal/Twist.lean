/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidRoots.Internal.Crossing
public import Mathlib.Algebra.Group.End

/-!
# The automorphisms of a free group given by the braid generators

The automorphism `tw` of a free group that belongs to a braid generator, its inverse, and the first
letters of its images.
-/

public section

namespace MathlibExt.GroupTheory.BraidRoots.Internal

open FreeGroupCharacteristicQuotientRankKourovka17Problem62Wanted renaming invLetter → bar

open FreeGroup hiding map_one map_mul map_inv

/-- The endomorphism `x_i ↦ x_i x_j x_i⁻¹`, `x_j ↦ x_i`. -/
private def twHom {n : ℕ} (i j : Fin n) : Fr n →* Fr n :=
  FreeGroup.lift fun k => if k = i then of i * of j * (of i)⁻¹ else if k = j then of i else of k

/-- The endomorphism `x_i ↦ x_j`, `x_j ↦ x_j⁻¹ x_i x_j`. -/
private def twInv {n : ℕ} (i j : Fin n) : Fr n →* Fr n :=
  FreeGroup.lift fun k => if k = i then of j else if k = j then (of j)⁻¹ * of i * of j else of k

/-- For `i ≠ j`, the automorphism `x_i ↦ x_i x_j x_i⁻¹`, `x_j ↦ x_i` fixing the other generators.
-/
def tw {n : ℕ} {i j : Fin n} (h : i ≠ j) : Fr n ≃* Fr n :=
  MonoidHom.toMulEquiv (twHom i j) (twInv i j)
    (by
      ext k
      by_cases h₁ : k = i
      · subst h₁; simp [twHom, twInv, h.symm, mul_assoc]
      · by_cases h₂ : k = j
        · subst h₂; simp [twHom, twInv, h₁]
        · simp [twHom, twInv, h₁, h₂])
    (by
      ext k
      by_cases h₁ : k = i
      · subst h₁; simp [twHom, twInv, h.symm]
      · by_cases h₂ : k = j
        · subst h₂; simp [twHom, twInv, h₁, mul_assoc]
        · simp [twHom, twInv, h₁, h₂])

/-- For `i ≠ j`, the twist maps `x_i` to `x_i x_j x_i⁻¹` and `x_j` to `x_i` and fixes the other
generators. -/
theorem tw_of {n : ℕ} {i j : Fin n} (h : i ≠ j) (k : Fin n) :
    tw h (of k) = if k = i then of i * of j * (of i)⁻¹ else if k = j then of i else of k := by
  change twHom i j (of k) = _
  simp [twHom]

/-- The positive letter is the generator. -/
theorem el_true {n : ℕ} (k : Fin n) : el (k, true) = (of k : Fr n) :=
  FreeGroup.mk_eq_of k

/-- The negative letter is the inverse generator. -/
theorem el_false {n : ℕ} (k : Fin n) : el (k, false) = (of k : Fr n)⁻¹ :=
  FreeGroup.mk_eq_inv_of k

/-- For distinct `i, j : Fin n` and either sign, the twist sends `x_i^{±1}` to
`x_i x_j^{±1} x_i⁻¹` and `x_j^{±1}` to `x_i^{±1}`, and fixes all other letters. -/
private theorem tw_el {n : ℕ} {i j : Fin n} (h : i ≠ j) (k : Fin n) (e : Bool) :
    tw h (el (k, e)) = if k = i then el (i, true) * (el (j, e) * el (i, false)) else
      if k = j then el (i, e) else el (k, e) := by
  cases e <;> simp only [el_true, el_false, map_inv, tw_of] <;> split_ifs <;> simp [mul_assoc]

/-- How the first letter of `a` limits the first letters of `b`; it holds for `b = tw h a`. -/
@[expose] def TwTable {n : ℕ} (i j : Fin n) (a b : Fr n) : Prop :=
  (hc a = cd (i, true) → hc b = cd (i, true) ∧ hc (el (i, false) * b) = cd (j, true)) ∧
  (hc a = cd (i, false) → hc b = cd (i, true) ∧ hc (el (i, false) * b) = cd (j, false)) ∧
  (hc a = cd (j, true) → hc b = cd (i, true) ∧ hc (el (i, false) * b) ≠ cd (j, true) ∧
    hc (el (i, false) * b) ≠ cd (j, false)) ∧
  (hc a = cd (j, false) → hc b = cd (i, false) ∨ hc b = cd (j, true) ∨ hc b = cd (j, false)) ∧
  (hc a ≠ cd (i, true) → hc a ≠ cd (i, false) → hc a ≠ cd (j, true) → hc a ≠ cd (j, false) →
    hc b = hc a)

/-- The first letter of an image under the generator automorphism. -/
theorem tw_table {n : ℕ} {i j : Fin n} (h : i ≠ j) (a : Fr n) : TwTable i j a (tw h a) := by
  have hv : i.val ≠ j.val := fun e => h (Fin.ext e)
  -- induction on the length of the word
  suffices H : ∀ (l : ℕ) (a : Fr n), a.toWord.length = l → TwTable i j a (tw h a) from H _ a rfl
  intro l
  induction l with
  | zero =>
    intro a ha
    obtain rfl : a = 1 := toWord_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero ha)
    unfold TwTable
    simp [hc_one, cd]
  | succ l ih =>
    intro a ha
    rcases word_cases a with rfl | ⟨⟨k, e⟩, b, rfl, hw, hb⟩
    · simp at ha
    obtain ⟨I₁, I₂, I₃, I₄, I₅⟩ := ih b (by rw [hw] at ha; simpa using ha)
    have cancel (w : Fr n) : el (i, false) * (el (i, true) * w) = w := el_bar_mul (i, false) w
    unfold TwTable
    rw [hc_el_mul hb, map_mul, tw_el]
    generalize tw h b = b' at *
    -- the heads of the products that can occur in the image
    have h₁ := hc_el_mul (c := (i, false)) (b := b')
    have h₂ := hc_el_mul (c := (i, true)) (b := b')
    have h₃ := hc_el_mul (c := (j, e)) (b := el (i, false) * b')
    have h₄ := hc_el_mul (c := (i, true)) (b := el (j, e) * (el (i, false) * b'))
    have h₅ := hc_el_mul (c := (k, e)) (b := b')
    simp only [cd, bar, Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]
      at I₁ I₂ I₃ I₄ I₅ hb h₁ h₂ h₃ h₄ h₅ ⊢
    -- Tabulate the head codes of the tail, its image and the image prefixed by `x_i⁻¹`.
    -- In the last two cases the prefix survives because the image does not start with `x_i`.
    generalize hc b = x, hy : hc b' = y, hz : hc (el (i, false) * b') = z at *
    have T : x = 2 * i.val + 1 ∧ y = 2 * i.val + 1 ∧ z = 2 * j.val + 1 ∨
        x = 2 * i.val + 2 ∧ y = 2 * i.val + 1 ∧ z = 2 * j.val + 2 ∨
        x = 2 * j.val + 1 ∧ y = 2 * i.val + 1 ∧ z ≠ 2 * j.val + 1 ∧ z ≠ 2 * j.val + 2 ∨
        x = 2 * j.val + 2 ∧ z = 2 * i.val + 2 ∧
          (y = 2 * i.val + 2 ∨ y = 2 * j.val + 1 ∨ y = 2 * j.val + 2) ∨
        z = 2 * i.val + 2 ∧ y = x ∧
          x ≠ 2 * i.val + 1 ∧ x ≠ 2 * i.val + 2 ∧ x ≠ 2 * j.val + 1 ∧ x ≠ 2 * j.val + 2 := by
      by_cases p₁ : x = 2 * i.val + 1
      · exact .inl ⟨p₁, I₁ p₁⟩
      by_cases p₂ : x = 2 * i.val + 2
      · exact .inr (.inl ⟨p₂, I₂ p₂⟩)
      by_cases p₃ : x = 2 * j.val + 1
      · exact .inr (.inr (.inl ⟨p₃, I₃ p₃⟩))
      by_cases p₄ : x = 2 * j.val + 2
      · exact .inr (.inr (.inr (.inl ⟨p₄, h₁ (by have := I₄ p₄; omega), I₄ p₄⟩)))
      have p₅ := I₅ p₁ p₂ p₃ p₄
      exact .inr (.inr (.inr (.inr ⟨h₁ (p₅ ▸ p₁), p₅, p₁, p₂, p₃, p₄⟩)))
    clear I₁ I₂ I₃ I₄ I₅ h₁
    cases e <;> simp only [Fin.ext_iff, Bool.not_true, Bool.not_false, ite_true, ite_false,
      Bool.false_eq_true] at hb h₃ h₅ ⊢ <;> split_ifs <;> try simp only [mul_assoc, cancel]
    all_goals omega

end MathlibExt.GroupTheory.BraidRoots.Internal
