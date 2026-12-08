/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Local convexity of the growth function (Kourovka Notebook Problem 5.2)

Kourovka Notebook, Archive of Solved Problems, Problem 5.2 (V. V. Belyaev, N. F. Sesekin): is it
true that the growth function f of any infinite finitely generated group satisfies f(n) ≤ (f(n-1) +
f(n+1))/2 for all sufficiently large n (for a fixed finite system of generators)?
-/

module

public import MathlibExt.GroupTheory.GroupGrowth
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.GroupTheory.GrowthFunctionLocalConvexityKourovka5Problem2Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 5.2 (V. V.
Belyaev, N. F. Sesekin). UnsolvedMath record UM-00700286 (`KOU-5.2`), dataset
ulamai/UnsolvedMath
v1.8.0, CC BY 4.0.

The growth function of a finite generating family `P : Group.Generators G ι` is MathlibExt's
`Group.Generators.growth`: the number of elements of word length at most `n` over the generators and
their inverses. The inequality is stated without division as `2 f(n) ≤ f(n - 1) + f(n + 1)`.
-/

/-- Kourovka 5.2 (V. V. Belyaev, N. F. Sesekin): the growth function `f(n)` of an infinite
finitely generated group `G` with respect to a fixed finite generating family `P` (the number of
elements of word length at most `n`, `Group.Generators.growth`) satisfies
`f(n) ≤ (f(n - 1) + f(n + 1)) / 2` for all sufficiently large `n`. -/
def growthFunctionLocallyConvex : Prop :=
  ∀ (G : Type) [Group G] [Infinite G] (ι : Type) [Finite ι] (P : Group.Generators G ι),
    ∃ N : ℕ, ∀ n ≥ N, 2 * P.growth n ≤ P.growth (n - 1) + P.growth (n + 1)

section Counterexample

/-- The triangle group `Δ(3, 3, 3) = ⟨a, b | a³ = b³ = (ab)³ = 1⟩ ≅ ℤ² ⋊ C₃`, represented
explicitly as triples `(x, y, c) ∈ ℤ × ℤ × Fin 3` with order-3 rotation
`R(x, y) = (-y, x - y)`. -/
@[ext]
private structure TriGroup where
  x : ℤ
  y : ℤ
  c : Fin 3
  deriving DecidableEq

private def rotX (c : Fin 3) (x y : ℤ) : ℤ :=
  match c.1 with
  | 0 => x
  | 1 => -y
  | _ => y - x

private def rotY (c : Fin 3) (x y : ℤ) : ℤ :=
  match c.1 with
  | 0 => y
  | 1 => x - y
  | _ => -x

private def triMul (g h : TriGroup) : TriGroup :=
  ⟨g.x + rotX g.c h.x h.y, g.y + rotY g.c h.x h.y, g.c + h.c⟩

private def triOne : TriGroup := ⟨0, 0, 0⟩

private def triInv (g : TriGroup) : TriGroup :=
  ⟨rotX (-g.c) (-g.x) (-g.y), rotY (-g.c) (-g.x) (-g.y), -g.c⟩

private lemma rotX_neg (c : Fin 3) (x y : ℤ) : rotX c (-x) (-y) = -rotX c x y := by
  fin_cases c <;> simp [rotX, sub_eq_add_neg, add_comm]

private lemma rotY_neg (c : Fin 3) (x y : ℤ) : rotY c (-x) (-y) = -rotY c x y := by
  fin_cases c <;> simp [rotY, sub_eq_add_neg, add_comm]

private lemma rotX_linear (c : Fin 3) (x1 y1 x2 y2 : ℤ) :
    rotX c (x1 + x2) (y1 + y2) = rotX c x1 y1 + rotX c x2 y2 := by
  fin_cases c <;> simp [rotX] <;> ring

private lemma rotY_linear (c : Fin 3) (x1 y1 x2 y2 : ℤ) :
    rotY c (x1 + x2) (y1 + y2) = rotY c x1 y1 + rotY c x2 y2 := by
  fin_cases c <;> simp [rotY] <;> ring

private lemma rotX_add (a b : Fin 3) (x y : ℤ) :
    rotX a (rotX b x y) (rotY b x y) = rotX (a + b) x y := by
  fin_cases a <;> fin_cases b <;> simp [rotX, rotY, sub_eq_add_neg, add_comm, add_left_comm]

private lemma rotY_add (a b : Fin 3) (x y : ℤ) :
    rotY a (rotX b x y) (rotY b x y) = rotY (a + b) x y := by
  fin_cases a <;> fin_cases b <;> simp [rotX, rotY, sub_eq_add_neg, add_comm]

private lemma triMul_assoc (g h k : TriGroup) :
    triMul (triMul g h) k = triMul g (triMul h k) := by
  apply TriGroup.ext
  · change g.x + rotX g.c h.x h.y + rotX (g.c + h.c) k.x k.y =
      g.x + rotX g.c (h.x + rotX h.c k.x k.y) (h.y + rotY h.c k.x k.y)
    rw [rotX_linear, rotX_add]; ring
  · change g.y + rotY g.c h.x h.y + rotY (g.c + h.c) k.x k.y =
      g.y + rotY g.c (h.x + rotX h.c k.x k.y) (h.y + rotY h.c k.x k.y)
    rw [rotY_linear, rotY_add]; ring
  · exact add_assoc g.c h.c k.c

private lemma triOne_mul (g : TriGroup) : triMul triOne g = g := by
  rcases g with ⟨gx, gy, gc⟩
  fin_cases gc <;> (apply TriGroup.ext <;> simp [triMul, triOne, rotX, rotY])

private lemma triMul_one (g : TriGroup) : triMul g triOne = g := by
  rcases g with ⟨gx, gy, gc⟩
  fin_cases gc <;> (apply TriGroup.ext <;> simp [triMul, triOne, rotX, rotY])

private lemma triInv_mul_cancel (g : TriGroup) : triMul (triInv g) g = triOne := by
  apply TriGroup.ext
  · change rotX (-g.c) (-g.x) (-g.y) + rotX (-g.c) g.x g.y = 0
    rw [rotX_neg]; ring
  · change rotY (-g.c) (-g.x) (-g.y) + rotY (-g.c) g.x g.y = 0
    rw [rotY_neg]; ring
  · exact neg_add_cancel g.c

private instance : Group TriGroup where
  mul := triMul
  one := triOne
  inv := triInv
  mul_assoc := triMul_assoc
  one_mul := triOne_mul
  mul_one := triMul_one
  inv_mul_cancel := triInv_mul_cancel

private instance : Infinite TriGroup :=
  Infinite.of_injective (fun z : ℤ => (⟨z, 0, 0⟩ : TriGroup)) fun _ _ h => by
    simpa using congrArg TriGroup.x h

private def genA : TriGroup := ⟨0, 0, 1⟩
private def genB : TriGroup := ⟨1, 0, 1⟩

private def genVal : Bool → TriGroup
  | false => genA
  | true => genB

/-- Hexagonal norm `H(x, y) = max(|x|, |y|, |x - y|)`. -/
private def hexNorm (x y : ℤ) : ℕ :=
  max (max x.natAbs y.natAbs) (x - y).natAbs

/-- Exact word length on the `c = 0` coset. -/
private def d0 (x y : ℤ) : ℕ :=
  if x = 0 ∧ y ≠ 0 then 2 * y.natAbs + 1 else 2 * hexNorm x y

/-- Exact word length on the `c = 1` coset. -/
private def d1 (x y : ℤ) : ℕ :=
  2 * hexNorm x y + (if x ≤ 0 then 1 else 0) - (if y < x then 1 else 0)

/-- Exact word length on `TriGroup` with respect to `{genA, genB}`. -/
private def wl (g : TriGroup) : ℕ :=
  match g.c.1 with
  | 0 => d0 g.x g.y
  | 1 => d1 g.x g.y
  | _ => d1 g.y (g.y - g.x)

private lemma wl_one : wl 1 = 0 := by
  change d0 0 0 = 0
  simp [d0, hexNorm]

private lemma wl_eq_zero_iff (g : TriGroup) : wl g = 0 ↔ g = 1 := by
  constructor
  · intro h
    rcases g with ⟨x, y, c⟩
    fin_cases c
    · change d0 x y = 0 at h
      by_cases hxy : x = 0 ∧ y ≠ 0
      · simp [d0, hxy] at h
      · have hd : 2 * hexNorm x y = 0 := by simpa [d0, hxy] using h
        simp only [hexNorm] at hd
        apply TriGroup.ext
        · change x = 0; omega
        · change y = 0; omega
        · rfl
    · change d1 x y = 0 at h
      simp only [d1, hexNorm] at h
      split_ifs at h <;> omega
    · change d1 y (y - x) = 0 at h
      simp only [d1, hexNorm] at h
      split_ifs at h <;> omega
  · rintro rfl; exact wl_one

private lemma genA_inv : genA⁻¹ = ⟨0, 0, 2⟩ := by
  ext <;> decide

private lemma genB_inv : genB⁻¹ = ⟨1, 1, 2⟩ := by
  ext <;> decide

private lemma wl_mul_genA_le (g : TriGroup) : wl (g * genA) ≤ wl g + 1 := by
  rcases g with ⟨x, y, c⟩
  fin_cases c
  · change d1 (x + 0) (y + 0) ≤ d0 x y + 1; simp only [d0, d1, hexNorm]; split_ifs <;> omega
  · change d1 (y + (0 - 0)) ((y + (0 - 0)) - (x + -0)) ≤ d1 x y + 1
    simp only [d1, hexNorm]; split_ifs <;> omega
  · change d0 (x + (0 - 0)) (y + -0) ≤ d1 y (y - x) + 1
    simp only [d0, d1, hexNorm]; split_ifs <;> omega

private lemma wl_mul_genA_inv_le (g : TriGroup) : wl (g * genA⁻¹) ≤ wl g + 1 := by
  rw [genA_inv]
  rcases g with ⟨x, y, c⟩
  fin_cases c
  · change d1 (y + 0) ((y + 0) - (x + 0)) ≤ d0 x y + 1
    simp only [d0, d1, hexNorm]; split_ifs <;> omega
  · change d0 (x + -0) (y + (0 - 0)) ≤ d1 x y + 1
    simp only [d0, d1, hexNorm]; split_ifs <;> omega
  · change d1 (x + (0 - 0)) (y + -0) ≤ d1 y (y - x) + 1
    simp only [d1, hexNorm]; split_ifs <;> omega

private lemma wl_mul_genB_le (g : TriGroup) : wl (g * genB) ≤ wl g + 1 := by
  rcases g with ⟨x, y, c⟩
  fin_cases c
  · change d1 (x + 1) (y + 0) ≤ d0 x y + 1; simp only [d0, d1, hexNorm]; split_ifs <;> omega
  · change d1 (y + (1 - 0)) ((y + (1 - 0)) - (x + -0)) ≤ d1 x y + 1
    simp only [d1, hexNorm]; split_ifs <;> omega
  · change d0 (x + (0 - 1)) (y + -1) ≤ d1 y (y - x) + 1
    simp only [d0, d1, hexNorm]; split_ifs <;> omega

private lemma wl_mul_genB_inv_le (g : TriGroup) : wl (g * genB⁻¹) ≤ wl g + 1 := by
  rw [genB_inv]
  rcases g with ⟨x, y, c⟩
  fin_cases c
  · change d1 (y + 1) ((y + 1) - (x + 1)) ≤ d0 x y + 1
    simp only [d0, d1, hexNorm]; split_ifs <;> omega
  · change d0 (x + -1) (y + (1 - 1)) ≤ d1 x y + 1
    simp only [d0, d1, hexNorm]; split_ifs <;> omega
  · change d1 (x + (1 - 1)) (y + -1) ≤ d1 y (y - x) + 1
    simp only [d1, hexNorm]; split_ifs <;> omega

private lemma wl_mul_step_le (g : TriGroup) (i : Bool) (b : Bool) :
    wl (g * cond b (genVal i) (genVal i)⁻¹) ≤ wl g + 1 := by
  cases i <;> cases b
  · exact wl_mul_genA_inv_le g
  · exact wl_mul_genA_le g
  · exact wl_mul_genB_inv_le g
  · exact wl_mul_genB_le g

private lemma exists_step_pred_c0 (x y : ℤ) (hne : x ≠ 0 ∨ y ≠ 0) :
    ∃ (i : Bool) (b : Bool),
      wl ((⟨x, y, 0⟩ : TriGroup) * cond b (genVal i) (genVal i)⁻¹) + 1 = wl ⟨x, y, 0⟩ := by
  by_cases hx : 0 ≤ x
  · by_cases hyx : y < x
    · refine ⟨false, true, ?_⟩
      change d1 (x + 0) (y + 0) + 1 = d0 x y
      simp only [d0, d1, hexNorm]; split_ifs <;> omega
    · refine ⟨false, false, ?_⟩
      simp only [genVal, cond, genA_inv]
      change d1 (y + 0) ((y + 0) - (x + 0)) + 1 = d0 x y
      simp only [d0, d1, hexNorm]; split_ifs <;> omega
  · by_cases hy : 0 ≤ y
    · refine ⟨true, true, ?_⟩
      change d1 (x + 1) (y + 0) + 1 = d0 x y
      simp only [d0, d1, hexNorm]; split_ifs <;> omega
    · refine ⟨true, false, ?_⟩
      simp only [genVal, cond, genB_inv]
      change d1 (y + 1) ((y + 1) - (x + 1)) + 1 = d0 x y
      simp only [d0, d1, hexNorm]; split_ifs <;> omega

private lemma exists_step_pred_c1 (x y : ℤ) :
    ∃ (i : Bool) (b : Bool),
      wl ((⟨x, y, 1⟩ : TriGroup) * cond b (genVal i) (genVal i)⁻¹) + 1 = wl ⟨x, y, 1⟩ := by
  by_cases hx : x ≤ 0
  · by_cases hyx : y < x
    · refine ⟨true, true, ?_⟩
      change d1 (y + (1 - 0)) ((y + (1 - 0)) - (x + -0)) + 1 = d1 x y
      simp only [d1, hexNorm]; split_ifs <;> omega
    · by_cases h0y : x = 0 ∧ 0 < y
      · refine ⟨false, true, ?_⟩
        change d1 (y + (0 - 0)) ((y + (0 - 0)) - (x + -0)) + 1 = d1 x y
        simp only [d1, hexNorm]; split_ifs <;> omega
      · refine ⟨false, false, ?_⟩
        simp only [genVal, cond, genA_inv]
        change d0 (x + -0) (y + (0 - 0)) + 1 = d1 x y
        simp only [d0, d1, hexNorm]; split_ifs <;> omega
  · by_cases hyx : x ≤ y
    · refine ⟨false, true, ?_⟩
      change d1 (y + (0 - 0)) ((y + (0 - 0)) - (x + -0)) + 1 = d1 x y
      simp only [d1, hexNorm]; split_ifs <;> omega
    · by_cases h1y : x = 1 ∧ y < 0
      · refine ⟨true, true, ?_⟩
        change d1 (y + (1 - 0)) ((y + (1 - 0)) - (x + -0)) + 1 = d1 x y
        simp only [d1, hexNorm]; split_ifs <;> omega
      · refine ⟨true, false, ?_⟩
        simp only [genVal, cond, genB_inv]
        change d0 (x + -1) (y + (1 - 1)) + 1 = d1 x y
        simp only [d0, d1, hexNorm]; split_ifs <;> omega

private lemma exists_step_pred_c2 (x y : ℤ) :
    ∃ (i : Bool) (b : Bool),
      wl ((⟨x, y, 2⟩ : TriGroup) * cond b (genVal i) (genVal i)⁻¹) + 1 = wl ⟨x, y, 2⟩ := by
  by_cases hy : y ≤ 0
  · by_cases hx0 : x < 0 ∨ (x = 0 ∧ y = 0)
    · refine ⟨false, true, ?_⟩
      change d0 (x + (0 - 0)) (y + -0) + 1 = d1 y (y - x)
      simp only [d0, d1, hexNorm]; split_ifs <;> omega
    · refine ⟨false, false, ?_⟩
      simp only [genVal, cond, genA_inv]
      change d1 (x + (0 - 0)) (y + -0) + 1 = d1 y (y - x)
      simp only [d1, hexNorm]; split_ifs <;> omega
  · by_cases hxy : y ≤ x
    · refine ⟨true, true, ?_⟩
      change d0 (x + (0 - 1)) (y + -1) + 1 = d1 y (y - x)
      simp only [d0, d1, hexNorm]; split_ifs <;> omega
    · refine ⟨true, false, ?_⟩
      simp only [genVal, cond, genB_inv]
      change d1 (x + (1 - 1)) (y + -1) + 1 = d1 y (y - x)
      simp only [d1, hexNorm]; split_ifs <;> omega

private lemma exists_step_pred (g : TriGroup) (hg : g ≠ 1) :
    ∃ (i : Bool) (b : Bool), wl (g * cond b (genVal i) (genVal i)⁻¹) + 1 = wl g := by
  rcases g with ⟨x, y, c⟩
  fin_cases c
  · have hne : x ≠ 0 ∨ y ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hg
      apply TriGroup.ext
      · exact h0.1
      · exact h0.2
      · rfl
    exact exists_step_pred_c0 x y hne
  · exact exists_step_pred_c1 x y
  · exact exists_step_pred_c2 x y

private lemma mem_closure_genVal (g : TriGroup) : g ∈ Subgroup.closure (Set.range genVal) := by
  suffices h : ∀ n : ℕ, ∀ g : TriGroup, wl g = n → g ∈ Subgroup.closure (Set.range genVal) from
    h (wl g) g rfl
  intro n
  induction n with
  | zero =>
    intro g hg
    rw [(wl_eq_zero_iff g).1 hg]
    exact Subgroup.one_mem _
  | succ k ih =>
    intro g hg
    have hg1 : g ≠ 1 := fun h => by rw [h, wl_one] at hg; omega
    obtain ⟨i, b, hstep⟩ := exists_step_pred g hg1
    have hmem : g * cond b (genVal i) (genVal i)⁻¹ ∈ Subgroup.closure (Set.range genVal) :=
      ih _ (by omega)
    have hs : cond b (genVal i) (genVal i)⁻¹ ∈ Subgroup.closure (Set.range genVal) := by
      cases b
      · exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨i, rfl⟩)
      · exact Subgroup.subset_closure ⟨i, rfl⟩
    have hmul := Subgroup.mul_mem _ hmem (Subgroup.inv_mem _ hs)
    rwa [mul_inv_cancel_right] at hmul

private def triGen : Group.Generators TriGroup Bool where
  val := genVal
  closure_eq_top := by
    rw [eq_top_iff]
    intro g _
    exact mem_closure_genVal g

private lemma wl_wordProd_le (l : List (Bool × Bool)) : wl (triGen.wordProd l) ≤ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [wl_one]
  | append_singleton l p ih =>
    rw [Group.Generators.wordProd_append, Group.Generators.wordProd_singleton, List.length_append,
      List.length_singleton]
    exact (wl_mul_step_le _ p.1 p.2).trans (Nat.add_le_add_right ih 1)

private lemma exists_word_of_wl (g : TriGroup) :
    ∃ l : List (Bool × Bool), l.length ≤ wl g ∧ triGen.wordProd l = g := by
  suffices h : ∀ n : ℕ, ∀ g : TriGroup, wl g = n →
      ∃ l : List (Bool × Bool), l.length ≤ n ∧ triGen.wordProd l = g from h (wl g) g rfl
  intro n
  induction n with
  | zero =>
    intro g hg
    exact ⟨[], le_rfl, by simp [(wl_eq_zero_iff g).1 hg]⟩
  | succ k ih =>
    intro g hg
    have hg1 : g ≠ 1 := fun h => by rw [h, wl_one] at hg; omega
    obtain ⟨i, b, hstep⟩ := exists_step_pred g hg1
    obtain ⟨l, hlen, hprod⟩ := ih (g * cond b (genVal i) (genVal i)⁻¹) (by omega)
    refine ⟨l ++ [(i, !b)], by rw [List.length_append, List.length_singleton]; omega, ?_⟩
    rw [Group.Generators.wordProd_append, Group.Generators.wordProd_singleton, hprod]
    cases b <;> simp [triGen]

private lemma wordLength_eq_wl (g : TriGroup) : triGen.wordLength g = wl g := by
  apply le_antisymm
  · rw [Group.Generators.wordLength_le_iff]
    exact exists_word_of_wl g
  · obtain ⟨l, hlen, hprod⟩ := (triGen.wordLength_le_iff g).mp le_rfl
    calc wl g = wl (triGen.wordProd l) := by rw [hprod]
      _ ≤ l.length := wl_wordProd_le l
      _ ≤ triGen.wordLength g := hlen

/-! ### Exact sphere sizes of `TriGroup` at `2k` and `2k + 1` -/

private lemma hexNorm_le_of_wl_le {g : TriGroup} {n : ℕ} (h : wl g ≤ n) :
    hexNorm g.x g.y ≤ n := by
  rcases g with ⟨x, y, c⟩
  fin_cases c <;> (simp only [wl, d0, d1, hexNorm] at h ⊢; split_ifs at h <;> omega)

private def box (n : ℕ) : Finset TriGroup :=
  ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.univ : Finset (Fin 3))).image
    fun p => ⟨p.1.1, p.1.2, p.2⟩

private lemma mem_box_of_wl_le {g : TriGroup} {n : ℕ} (h : wl g ≤ n) : g ∈ box n := by
  have hH := hexNorm_le_of_wl_le h
  simp only [hexNorm, max_le_iff] at hH
  simp only [box, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
  refine ⟨((g.x, g.y), g.c), ?_, rfl⟩
  dsimp only
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private def ballSet (n : ℕ) : Finset TriGroup :=
  (box n).filter fun g => wl g ≤ n

private def sphereSet (n : ℕ) : Finset TriGroup :=
  (box n).filter fun g => wl g = n

private lemma mem_ballSet_iff (n : ℕ) (g : TriGroup) : g ∈ ballSet n ↔ wl g ≤ n := by
  simp only [ballSet, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_box_of_wl_le h, h⟩⟩

private lemma mem_sphereSet_iff (n : ℕ) (g : TriGroup) : g ∈ sphereSet n ↔ wl g = n := by
  simp only [sphereSet, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_box_of_wl_le h.le, h⟩⟩

private lemma growth_eq_card_ballSet (n : ℕ) : triGen.growth n = (ballSet n).card := by
  unfold Group.Generators.growth
  have heq : {g : TriGroup // triGen.wordLength g ≤ n} ≃ {g : TriGroup // g ∈ ballSet n} :=
    Equiv.subtypeEquivRight fun g => by rw [wordLength_eq_wl, mem_ballSet_iff]
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma card_ballSet_succ (n : ℕ) :
    (ballSet (n + 1)).card = (ballSet n).card + (sphereSet (n + 1)).card := by
  have hunion : ballSet (n + 1) = ballSet n ∪ sphereSet (n + 1) := by
    ext g
    simp only [Finset.mem_union, mem_ballSet_iff, mem_sphereSet_iff]
    omega
  have hdisj : Disjoint (ballSet n) (sphereSet (n + 1)) := by
    rw [Finset.disjoint_left]
    intro g h1 h2
    rw [mem_ballSet_iff] at h1
    rw [mem_sphereSet_iff] at h2
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private def sphereCoset (n : ℕ) (c : Fin 3) : Finset TriGroup :=
  (sphereSet n).filter fun g => g.c = c

private lemma card_sphereSet_split (n : ℕ) :
    (sphereSet n).card =
      (sphereCoset n 0).card + (sphereCoset n 1).card + (sphereCoset n 2).card := by
  have h01 : Disjoint (sphereCoset n 0) (sphereCoset n 1) := by
    rw [Finset.disjoint_left]; intro g h1 h2; simp [sphereCoset] at h1 h2; omega
  have h012 : Disjoint (sphereCoset n 0 ∪ sphereCoset n 1) (sphereCoset n 2) := by
    rw [Finset.disjoint_left]; intro g h1 h2
    simp only [Finset.mem_union, sphereCoset, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, hc⟩ | ⟨_, hc⟩ <;> omega
  have hunion : sphereSet n = (sphereCoset n 0 ∪ sphereCoset n 1) ∪ sphereCoset n 2 := by
    ext g
    simp only [Finset.mem_union, sphereCoset, Finset.mem_filter]
    constructor
    · intro hg
      have hc : g.c = 0 ∨ g.c = 1 ∨ g.c = 2 := by
        rcases g with ⟨_, _, c⟩; fin_cases c <;> simp
      rcases hc with h | h | h
      · exact Or.inl (Or.inl ⟨hg, h⟩)
      · exact Or.inl (Or.inr ⟨hg, h⟩)
      · exact Or.inr ⟨hg, h⟩
    · rintro ((⟨hg, _⟩ | ⟨hg, _⟩) | ⟨hg, _⟩) <;> exact hg
  rw [hunion, Finset.card_union_of_disjoint h012, Finset.card_union_of_disjoint h01]

private lemma card_sphereCoset_two_eq_one (n : ℕ) :
    (sphereCoset n 2).card = (sphereCoset n 1).card := by
  refine Finset.card_bij (fun g _ => (⟨g.y, g.y - g.x, 1⟩ : TriGroup)) ?_ ?_ ?_
  · intro g hg
    simp only [sphereCoset, Finset.mem_filter, mem_sphereSet_iff] at hg ⊢
    rcases hg with ⟨hwl, hc⟩
    refine ⟨?_, trivial⟩
    simpa [wl, hc] using hwl
  · intro g1 hg1 g2 hg2 heq
    simp only [sphereCoset, Finset.mem_filter] at hg1 hg2
    have hx := congrArg TriGroup.x heq
    have hy := congrArg TriGroup.y heq
    ext
    · dsimp at hx hy; omega
    · exact hx
    · rw [hg1.2, hg2.2]
  · intro h hh
    simp only [sphereCoset, Finset.mem_filter, mem_sphereSet_iff] at hh
    refine ⟨⟨h.x - h.y, h.x, 2⟩, ?_, ?_⟩
    · simp only [sphereCoset, Finset.mem_filter, mem_sphereSet_iff]
      refine ⟨?_, trivial⟩
      have hwl := hh.1
      have hc := hh.2
      simp only [wl, hc, Fin.val_one] at hwl
      simpa [wl] using hwl
    · ext <;> simp [hh.2]

private lemma card_sphereCoset_zero_even {k : ℕ} (hk : 1 ≤ k) :
    (sphereCoset (2 * k) 0).card = 6 * k - 2 := by
  let S1 := (Finset.Icc (0 : ℤ) k).image fun y => (⟨(k : ℤ), y, 0⟩ : TriGroup)
  let S2 := (Finset.Icc (-(k : ℤ)) 0).image fun y => (⟨-(k : ℤ), y, 0⟩ : TriGroup)
  let S3 := (Finset.Icc (1 : ℤ) (k - 1)).image fun x => (⟨x, (k : ℤ), 0⟩ : TriGroup)
  let S4 := (Finset.Icc (1 : ℤ) (k - 1)).image fun x => (⟨x, x - k, 0⟩ : TriGroup)
  let S5 := (Finset.Icc (-(k : ℤ) + 1) (-1)).image fun x => (⟨x, -(k : ℤ), 0⟩ : TriGroup)
  let S6 := (Finset.Icc (-(k : ℤ) + 1) (-1)).image fun x => (⟨x, x + k, 0⟩ : TriGroup)
  have hEq : sphereCoset (2 * k) 0 = S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6 := by
    ext g
    simp only [sphereCoset, Finset.mem_filter, mem_sphereSet_iff, Finset.mem_union,
      Finset.mem_image, Finset.mem_Icc, S1, S2, S3, S4, S5, S6]
    constructor
    · rintro ⟨hwl, hc⟩
      simp only [wl, hc, Fin.val_zero, d0, hexNorm] at hwl
      split_ifs at hwl with hxy
      · omega
      · by_cases hxk : g.x = k
        · left; left; left; left; left
          refine ⟨g.y, ⟨by omega, by omega⟩, ?_⟩; ext <;> simp [hxk, hc]
        by_cases hxnk : g.x = -(k : ℤ)
        · left; left; left; left; right
          refine ⟨g.y, ⟨by omega, by omega⟩, ?_⟩; ext <;> simp [hxnk, hc]
        by_cases hxpos : 0 < g.x
        · by_cases hyk : g.y = k
          · left; left; left; right
            refine ⟨g.x, ⟨by omega, by omega⟩, ?_⟩; apply TriGroup.ext <;> simp [hyk, hc]
          · left; left; right
            refine ⟨g.x, ⟨by omega, by omega⟩, ?_⟩
            apply TriGroup.ext; · rfl
            · dsimp; omega
            · exact hc.symm
        · by_cases hynk : g.y = -(k : ℤ)
          · left; right
            refine ⟨g.x, ⟨by omega, by omega⟩, ?_⟩; apply TriGroup.ext <;> simp [hynk, hc]
          · right
            refine ⟨g.x, ⟨by omega, by omega⟩, ?_⟩
            apply TriGroup.ext; · rfl
            · dsimp; omega
            · exact hc.symm
    · rintro (((((⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) |
        ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) <;>
        (refine ⟨?_, rfl⟩; simp only [wl, Fin.val_zero, d0, hexNorm]; split_ifs <;> omega)
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro g h1 h2
    simp only [S1, S2, Finset.mem_image, Finset.mem_Icc] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩
    have := congrArg TriGroup.x h; dsimp at this; omega
  have hd123 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]; intro g h1 h2
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at h1 h2
    rcases h2 with ⟨x, hx, rfl⟩
    rcases h1 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> (have := congrArg TriGroup.x h; dsimp at this; omega)
  have hd1234 : Disjoint (S1 ∪ S2 ∪ S3) S4 := by
    rw [Finset.disjoint_left]; intro g h1 h2
    simp only [S1, S2, S3, S4, Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at h1 h2
    rcases h2 with ⟨x, hx, rfl⟩
    rcases h1 with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩
    · have := congrArg TriGroup.x h; dsimp at this; omega
    · have := congrArg TriGroup.x h; dsimp at this; omega
    · have := congrArg TriGroup.y h; dsimp at this; omega
  have hd12345 : Disjoint (S1 ∪ S2 ∪ S3 ∪ S4) S5 := by
    rw [Finset.disjoint_left]; intro g h1 h2
    simp only [S1, S2, S3, S4, S5, Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at h1 h2
    rcases h2 with ⟨x, hx, rfl⟩
    rcases h1 with ((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;>
      (have := congrArg TriGroup.x h; dsimp at this; omega)
  have hd123456 : Disjoint (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5) S6 := by
    rw [Finset.disjoint_left]; intro g h1 h2
    simp only [S1, S2, S3, S4, S5, S6, Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at h1 h2
    rcases h2 with ⟨x, hx, rfl⟩
    rcases h1 with (((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩
    · have := congrArg TriGroup.x h; dsimp at this; omega
    · have := congrArg TriGroup.x h; dsimp at this; omega
    · have := congrArg TriGroup.x h; dsimp at this; omega
    · have := congrArg TriGroup.x h; dsimp at this; omega
    · have := congrArg TriGroup.y h; dsimp at this; omega
  have hc1 : S1.card = k + 1 := by
    rw [Finset.card_image_of_injective _ fun _ _ h => congrArg TriGroup.y h, Int.card_Icc]; omega
  have hc2 : S2.card = k + 1 := by
    rw [Finset.card_image_of_injective _ fun _ _ h => congrArg TriGroup.y h, Int.card_Icc]; omega
  have hc3 : S3.card = k - 1 := by
    rw [Finset.card_image_of_injective _ fun _ _ h => congrArg TriGroup.x h, Int.card_Icc]; omega
  have hc4 : S4.card = k - 1 := by
    rw [Finset.card_image_of_injective _ fun _ _ h => congrArg TriGroup.x h, Int.card_Icc]; omega
  have hc5 : S5.card = k - 1 := by
    rw [Finset.card_image_of_injective _ fun _ _ h => congrArg TriGroup.x h, Int.card_Icc]; omega
  have hc6 : S6.card = k - 1 := by
    rw [Finset.card_image_of_injective _ fun _ _ h => congrArg TriGroup.x h, Int.card_Icc]; omega
  rw [hEq, Finset.card_union_of_disjoint hd123456, Finset.card_union_of_disjoint hd12345,
    Finset.card_union_of_disjoint hd1234, Finset.card_union_of_disjoint hd123,
    Finset.card_union_of_disjoint hd12, hc1, hc2, hc3, hc4, hc5, hc6]
  omega

private lemma card_sphereCoset_zero_odd {k : ℕ} (hk : 1 ≤ k) :
    (sphereCoset (2 * k + 1) 0).card = 2 := by
  have hEq : sphereCoset (2 * k + 1) 0 = {⟨0, (k : ℤ), 0⟩, ⟨0, -(k : ℤ), 0⟩} := by
    ext g
    simp only [sphereCoset, Finset.mem_filter, mem_sphereSet_iff, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hwl, hc⟩
      simp only [wl, hc, Fin.val_zero, d0, hexNorm] at hwl
      split_ifs at hwl with hxy
      · by_cases hy : 0 ≤ g.y
        · left; apply TriGroup.ext; · exact hxy.1
          · dsimp; omega
          · exact hc
        · right; apply TriGroup.ext; · exact hxy.1
          · dsimp; omega
          · exact hc
      · omega
    · rintro (rfl | rfl)
      · refine ⟨?_, rfl⟩
        change d0 0 (k : ℤ) = 2 * k + 1
        have hk0 : k ≠ 0 := by omega
        simp [d0, hk0]
      · refine ⟨?_, rfl⟩
        change d0 0 (-(k : ℤ)) = 2 * k + 1
        have hk0 : k ≠ 0 := by omega
        simp [d0, hk0]
  rw [hEq, Finset.card_pair]
  intro h
  have := congrArg TriGroup.y h
  dsimp at this
  omega

private lemma card_sphereCoset_one_even {k : ℕ} (hk : 1 ≤ k) :
    (sphereCoset (2 * k) 1).card = 2 * k := by
  let S1 := (Finset.Icc (1 : ℤ) k).image fun x => (⟨x, (k : ℤ), 1⟩ : TriGroup)
  let S2 := (Finset.Icc (-(k : ℤ) + 1) 0).image fun x => (⟨x, -(k : ℤ), 1⟩ : TriGroup)
  have hEq : sphereCoset (2 * k) 1 = S1 ∪ S2 := by
    ext g
    simp only [sphereCoset, Finset.mem_filter, mem_sphereSet_iff, Finset.mem_union,
      Finset.mem_image, Finset.mem_Icc, S1, S2]
    constructor
    · rintro ⟨hwl, hc⟩
      simp only [wl, hc, Fin.val_one, d1, hexNorm] at hwl
      split_ifs at hwl
      · right
        refine ⟨g.x, ⟨by omega, by omega⟩, ?_⟩
        apply TriGroup.ext; · rfl
        · dsimp; omega
        · exact hc.symm
      · omega
      · omega
      · left
        refine ⟨g.x, ⟨by omega, by omega⟩, ?_⟩
        apply TriGroup.ext; · rfl
        · dsimp; omega
        · exact hc.symm
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;>
        (refine ⟨?_, rfl⟩; simp only [wl, Fin.val_one, d1, hexNorm]; split_ifs <;> omega)
  have hd : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro g h1 h2
    simp only [S1, S2, Finset.mem_image, Finset.mem_Icc] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩
    have := congrArg TriGroup.x h; dsimp at this; omega
  have hc1 : S1.card = k := by
    rw [Finset.card_image_of_injective _ fun _ _ h => congrArg TriGroup.x h, Int.card_Icc]; omega
  have hc2 : S2.card = k := by
    rw [Finset.card_image_of_injective _ fun _ _ h => congrArg TriGroup.x h, Int.card_Icc]; omega
  rw [hEq, Finset.card_union_of_disjoint hd, hc1, hc2]
  omega

private lemma card_sphereCoset_one_odd {k : ℕ} (hk : 1 ≤ k) :
    (sphereCoset (2 * k + 1) 1).card = 4 * k + 2 := by
  let S1 := (Finset.Icc (-(k : ℤ)) 0).image fun x => (⟨x, x + k, 1⟩ : TriGroup)
  let S2 := (Finset.Icc (-(k : ℤ)) (-1)).image fun y => (⟨-(k : ℤ), y, 1⟩ : TriGroup)
  let S3 := (Finset.Icc (1 : ℤ) (k + 1)).image fun x => (⟨x, x - (k + 1), 1⟩ : TriGroup)
  let S4 := (Finset.Icc (1 : ℤ) k).image fun y => (⟨(k : ℤ) + 1, y, 1⟩ : TriGroup)
  have hEq : sphereCoset (2 * k + 1) 1 = S1 ∪ S2 ∪ S3 ∪ S4 := by
    ext g
    simp only [sphereCoset, Finset.mem_filter, mem_sphereSet_iff, Finset.mem_union,
      Finset.mem_image, Finset.mem_Icc, S1, S2, S3, S4]
    constructor
    · rintro ⟨hwl, hc⟩
      simp only [wl, hc, Fin.val_one, d1, hexNorm] at hwl
      split_ifs at hwl
      · omega
      · by_cases hy : 0 ≤ g.y
        · left; left; left
          refine ⟨g.x, ⟨by omega, by omega⟩, ?_⟩
          apply TriGroup.ext; · rfl
          · dsimp; omega
          · exact hc.symm
        · left; left; right
          refine ⟨g.y, ⟨by omega, by omega⟩, ?_⟩
          apply TriGroup.ext; · dsimp; omega
          · rfl
          · exact hc.symm
      · by_cases hy : g.y ≤ 0
        · left; right
          refine ⟨g.x, ⟨by omega, by omega⟩, ?_⟩
          apply TriGroup.ext; · rfl
          · dsimp; omega
          · exact hc.symm
        · right
          refine ⟨g.y, ⟨by omega, by omega⟩, ?_⟩
          apply TriGroup.ext; · dsimp; omega
          · rfl
          · exact hc.symm
      · omega
    · rintro (((⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨y, hy, rfl⟩) <;>
        (refine ⟨?_, rfl⟩; simp only [wl, Fin.val_one, d1, hexNorm]; split_ifs <;> omega)
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro g h1 h2
    simp only [S1, S2, Finset.mem_image, Finset.mem_Icc] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩
    have := congrArg TriGroup.y h; dsimp at this; omega
  have hd123 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]; intro g h1 h2
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at h1 h2
    rcases h2 with ⟨_, _, rfl⟩
    rcases h1 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> (have := congrArg TriGroup.x h; dsimp at this; omega)
  have hd1234 : Disjoint (S1 ∪ S2 ∪ S3) S4 := by
    rw [Finset.disjoint_left]; intro g h1 h2
    simp only [S1, S2, S3, S4, Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at h1 h2
    rcases h2 with ⟨_, _, rfl⟩
    rcases h1 with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩
    · have := congrArg TriGroup.x h; dsimp at this; omega
    · have := congrArg TriGroup.x h; dsimp at this; omega
    · have := congrArg TriGroup.y h; dsimp at this; omega
  have hc1 : S1.card = k + 1 := by
    rw [Finset.card_image_of_injective _ fun _ _ h => congrArg TriGroup.x h, Int.card_Icc]; omega
  have hc2 : S2.card = k := by
    rw [Finset.card_image_of_injective _ fun _ _ h => congrArg TriGroup.y h, Int.card_Icc]; omega
  have hc3 : S3.card = k + 1 := by
    rw [Finset.card_image_of_injective _ fun _ _ h => congrArg TriGroup.x h, Int.card_Icc]; omega
  have hc4 : S4.card = k := by
    rw [Finset.card_image_of_injective _ fun _ _ h => congrArg TriGroup.y h, Int.card_Icc]; omega
  rw [hEq, Finset.card_union_of_disjoint hd1234, Finset.card_union_of_disjoint hd123,
    Finset.card_union_of_disjoint hd12, hc1, hc2, hc3, hc4]
  omega

private lemma card_sphereSet_even {k : ℕ} (hk : 1 ≤ k) :
    (sphereSet (2 * k)).card = 10 * k - 2 := by
  rw [card_sphereSet_split, card_sphereCoset_two_eq_one, card_sphereCoset_zero_even hk,
    card_sphereCoset_one_even hk]
  omega

private lemma card_sphereSet_odd {k : ℕ} (hk : 1 ≤ k) :
    (sphereSet (2 * k + 1)).card = 8 * k + 6 := by
  rw [card_sphereSet_split, card_sphereCoset_two_eq_one, card_sphereCoset_zero_odd hk,
    card_sphereCoset_one_odd hk]
  omega

end Counterexample

/--
Resolved false: de la Harpe and Grigorchuk (Algebra and Logic 37 (1998), 353-356, abstract) refute
the conjecture with the infinite group `⟨a, b | a³ = b³ = (ab)³ = 1⟩`, whose growth function
violates `σ(n) ≤ (σ(n - 1) + σ(n + 1)) / 2` for arbitrarily large `n`; the Kourovka Archive answers
5.2 "No". Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The
Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 5.2
(V. V. Belyaev, N. F. Sesekin); resolution: P. de la Harpe and R. I. Grigorchuk, Local convexity of
the growth function of finitely generated groups and question 5.2 in the Kourovka notebook, Algebra
and Logic 37 (1998), 353-356, abstract: using the group ⟨a, b | a³ = b³ = (ab)³ = 1⟩ the authors
refute the conjecture that the growth function σ(n) of a finitely generated group satisfies σ(n) ≤
(σ(n-1) + σ(n+1))/2 for all sufficiently large n; Kourovka Archive, Problem 5.2: No,
https://doi.org/10.1007/BF02671688.
-/
public theorem growthFunctionLocallyConvex_refuted : ¬ growthFunctionLocallyConvex := by
  intro hconv
  obtain ⟨N, hN⟩ := hconv TriGroup Bool triGen
  let k := max N 5
  have hk5 : 5 ≤ k := le_max_right N 5
  have h2k_ge : N ≤ 2 * k := le_trans (le_max_left N 5) (by omega)
  have hineq := hN (2 * k) h2k_ge
  rw [growth_eq_card_ballSet, growth_eq_card_ballSet, growth_eq_card_ballSet] at hineq
  have hstep1 : (ballSet (2 * k)).card = (ballSet (2 * k - 1)).card + (sphereSet (2 * k)).card := by
    have := card_ballSet_succ (2 * k - 1)
    rwa [show 2 * k - 1 + 1 = 2 * k by omega] at this
  have hstep2 : (ballSet (2 * k + 1)).card =
      (ballSet (2 * k)).card + (sphereSet (2 * k + 1)).card :=
    card_ballSet_succ (2 * k)
  have hs_even : (sphereSet (2 * k)).card = 10 * k - 2 := card_sphereSet_even (by omega)
  have hs_odd : (sphereSet (2 * k + 1)).card = 8 * k + 6 := card_sphereSet_odd (by omega)
  omega

end MathlibExt.GroupTheory.GrowthFunctionLocalConvexityKourovka5Problem2Wanted
