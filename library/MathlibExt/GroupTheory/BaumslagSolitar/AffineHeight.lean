/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BaumslagSolitarGenerators
public import Mathlib.Algebra.Group.End
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Group.WordProd
import Mathlib.Algebra.Group.Opposite
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Height and the affine right action of a Baumslag–Solitar group

Write `a` and `t` for the generators numbered zero and one, respectively. With `b = t⁻¹`,
`BaumslagSolitar.conj_pow` gives `a^m b = b a^n`. The maps act on the right: the permutation
for `g * u` applies the one for `g` first. The action need not be faithful.
-/

open MulOpposite Multiplicative

namespace MetaMathlibExt.BaumslagSolitar.AffineHeight

variable {m n : ℕ+}

local notation "A" => of m n 0
local notation "T₀" => of m n 1
local notation "B" => (of m n 1)⁻¹
local notation "R" => ((n : ℕ) : ℝ) / (m : ℕ)

/-- For `BS(m,n)` with positive integers `m,n`, an integer character `h` and a right action
`T` by permutations of the real line. With `a` the first generator and `b` the inverse of the
second, the values are `h(a) = 0`, `h(b) = 1`, `T_a(x) = x + 1` and `T_b(x) = (n/m) x`.
The action of `g u` is `T_u ∘ T_g`. -/
@[expose] public def IsAffinePair (h : BaumslagSolitar m n → ℤ)
    (T : BaumslagSolitar m n → Equiv.Perm ℝ) : Prop :=
  h 1 = 0 ∧ (∀ g u, h (g * u) = h g + h u) ∧ h A = 0 ∧ h B = 1 ∧
    T 1 = 1 ∧ (∀ g u x, T (g * u) x = T u (T g x)) ∧
    (∀ x, T A x = x + 1) ∧ (∀ x, T B x = R * x)

variable {h : BaumslagSolitar m n → ℤ} {T : BaumslagSolitar m n → Equiv.Perm ℝ}

/-- For an affine pair on `BS(m,n)` with `m,n` positive, the original conjugating generator
`t = of m n 1` has height `-1` and sends every real `x` to `x / (n/m)`. -/
public theorem IsAffinePair.stable_letter (hp : IsAffinePair h T) :
    h T₀ = -1 ∧ ∀ x, T T₀ x = x / R := by
  obtain ⟨hz, hm, _, hb, h1, hmul, _, hB⟩ := hp
  constructor
  · have ht := hm T₀ B
    rw [mul_inv_cancel, hz, hb] at ht
    exact add_eq_zero_iff_eq_neg.mp ht.symm
  · intro x
    have hr : R ≠ 0 :=
      div_ne_zero (Nat.cast_ne_zero.mpr n.ne_zero) (Nat.cast_ne_zero.mpr m.ne_zero)
    have he := hmul T₀ B x
    rw [mul_inv_cancel, h1, Equiv.Perm.one_apply, hB] at he
    exact (eq_div_iff hr).mpr ((mul_comm _ _).trans he.symm)

/-- For all positive integers `m, n`, there is exactly one pair of an integer character and
a right action of `BS(m,n)` by real-line bijections with `h(a) = 0`, `h(b) = 1`,
`T_a(x) = x + 1`, and `T_b(x) = (n/m) x`, where `a` is the first generator and `b = t⁻¹`
is the inverse of the second. This uses `BaumslagSolitar.existsUnique_hom`.

Source: [Clara Löh, *Geometric Group Theory*, 29 July 2022 (Example 1.2.22,
p. 27)][loeh2022geometricgrouptheory] (not read; unverified), for the presentation. -/
public theorem existsUnique_pair (m n : ℕ+) :
    ∃! p : (BaumslagSolitar m n → ℤ) × (BaumslagSolitar m n → Equiv.Perm ℝ),
      IsAffinePair p.1 p.2 := by
  let r := ((n : ℕ) : ℝ) / (m : ℕ)
  have hm : ((m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.ne_zero
  have hr : r ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr n.ne_zero) hm
  let X : Multiplicative ℤ × (Equiv.Perm ℝ)ᵐᵒᵖ := (1, op (Equiv.addRight 1))
  let Y : Multiplicative ℤ × (Equiv.Perm ℝ)ᵐᵒᵖ := (ofAdd (-1), op (Equiv.divRight₀ r hr))
  -- In the opposite group, Y X^m = X^n Y says z/r + m = (z+n)/r.
  have rel : Y * X ^ (m : ℕ) * Y⁻¹ = X ^ (n : ℕ) := by
    apply mul_inv_eq_iff_eq_mul.mpr
    refine Prod.ext (by simp [X]) (unop_injective (Equiv.Perm.ext fun z => ?_))
    suffices z / r + (m : ℕ) = (z + (n : ℕ)) / r by simpa [X, Y] using this
    field_simp
    rw [show r * (m : ℕ) = (n : ℕ) from div_mul_cancel₀ _ hm]
  obtain ⟨f, ⟨ha, ht⟩, hu⟩ := existsUnique_hom (m := m) (n := n) rel
  refine ⟨(fun g => (f g).1.toAdd, fun g => unop (f g).2), ?_, ?_⟩
  · simp [IsAffinePair, ha, ht, X, Y, r, mul_comm]
  · rintro ⟨h, T⟩ hp
    change IsAffinePair h T at hp
    obtain ⟨hht, hTt⟩ := hp.stable_letter
    obtain ⟨hz, hadd, hha, _, h1, hmul, hTa, _⟩ := hp
    let F : BaumslagSolitar m n →* Multiplicative ℤ × (Equiv.Perm ℝ)ᵐᵒᵖ :=
      { toFun := fun g => (ofAdd (h g), op (T g))
        map_one' := by change (ofAdd (h 1), op (T 1)) = 1; rw [hz, h1]; rfl
        map_mul' := fun g u => Prod.ext (congrArg ofAdd (hadd g u))
          (congrArg op (Equiv.Perm.ext (hmul g u))) }
    have eq : F = f := hu F ⟨Prod.ext (congrArg ofAdd hha) (congrArg op (Equiv.Perm.ext hTa)),
      Prod.ext (congrArg ofAdd hht) (congrArg op (Equiv.Perm.ext hTt))⟩
    apply Prod.ext
    · exact funext fun g => congrArg (fun z => toAdd z.1) (DFunLike.congr_fun eq g)
    · exact funext fun g => congrArg (fun z : Multiplicative ℤ × (Equiv.Perm ℝ)ᵐᵒᵖ => unop z.2)
        (DFunLike.congr_fun eq g)

/-- For positive integers `m,n`, the generating family of `BS(m,n)` in which `false` labels
`a` and `true` labels `b = t⁻¹`. In a signed word the second Boolean is `true` for a direct
letter and `false` for its inverse, as in `Group.Generators.wordProd`. -/
@[expose] public def generators (m n : ℕ+) : Group.Generators (BaumslagSolitar m n) Bool where
  val i := if i then (of m n 1)⁻¹ else of m n 0
  closure_eq_top := by
    let H := Subgroup.closure (Set.range fun i : Bool => if i then (of m n 1)⁻¹ else of m n 0)
    have ha : of m n 0 ∈ H := Subgroup.subset_closure ⟨false, rfl⟩
    have hb : (of m n 1)⁻¹ ∈ H := Subgroup.subset_closure ⟨true, rfl⟩
    exact top_unique fun g _ => PresentedGroup.generated_by {relator m n 0 1} H
      (Fin.forall_fin_two.mpr ⟨ha, (H.inv_mem_iff).mp hb⟩) g

/-- For a height and right action on `BS(m,n)` as in `IsAffinePair`, the height of any
element `g` is the exponent sum of `b = t⁻¹` in every signed word for `g` in `a,b`. Both
signs of `a` contribute zero, `b` contributes one and its inverse contributes minus one. -/
public theorem IsAffinePair.height_word (hp : IsAffinePair h T) (g : BaumslagSolitar m n)
    (w : List (Bool × Bool)) (hw : (generators m n).wordProd w = g) :
    h g = (w.map fun s => if s.1 then (if s.2 then 1 else -1 : ℤ) else 0).sum := by
  obtain ⟨ht, _⟩ := hp.stable_letter
  obtain ⟨hz, hm, ha, hb, _⟩ := hp
  have hai : h A⁻¹ = 0 := by
    have he := hm A A⁻¹
    simpa only [mul_inv_cancel, hz, ha, zero_add] using he.symm
  subst g
  induction w with
  | nil => simpa using hz
  | cons s w ih =>
    obtain ⟨i, j⟩ := s
    rw [Group.Generators.wordProd_cons, hm, ih, List.map_cons, List.sum_cons]
    cases i <;> cases j <;> simp [generators, ha, hai, hb, ht]

/-- For all positive integers `m,n` and every pair `h,T` as in `IsAffinePair`, the action
of every group element `g` on the real line is affine, with slope `(n/m) ^ (h g)` and
constant term `T g 0`. -/
public theorem IsAffinePair.affine (hp : IsAffinePair h T) (g : BaumslagSolitar m n) (x : ℝ) :
    T g x = R ^ h g * x + T g 0 := by
  have hword := hp.height_word
  have hTt := hp.stable_letter.2
  obtain ⟨_, _, _, _, h1, hmul, hA, hB⟩ := hp
  have hAi (z) : T A⁻¹ z = z - 1 := by
    have he := hmul A⁻¹ A z
    rw [inv_mul_cancel, h1, Equiv.Perm.one_apply, hA] at he
    exact eq_sub_of_add_eq he.symm
  have hr : R ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr n.ne_zero) (Nat.cast_ne_zero.mpr m.ne_zero)
  have diff (u v : ℝ) : T g u - T g v = R ^ h g * (u - v) := by
    obtain ⟨w, rfl⟩ := (generators m n).wordProd_surjective g
    rw [hword _ w rfl]
    induction w generalizing u v with
    | nil => simp [h1]
    | cons s w ih =>
      obtain ⟨i, j⟩ := s
      rw [Group.Generators.wordProd_cons, hmul, hmul, ih, List.map_cons, List.sum_cons,
        zpow_add₀ hr]
      cases i <;> cases j <;> simp [generators, hA, hAi, hB, hTt, div_eq_mul_inv] <;> ring
  exact sub_eq_iff_eq_add.mp (by simpa only [sub_zero] using diff x 0)

/-- For equal positive parameters, the height of `b` is still one although every slope in
`IsAffinePair.affine` is one. Thus every element acts by a translation. -/
public theorem IsAffinePair.equal_parameters {h : BaumslagSolitar m m → ℤ}
    {T : BaumslagSolitar m m → Equiv.Perm ℝ} (hp : IsAffinePair h T) :
    h (of m m 1)⁻¹ = 1 ∧ ∀ g, (((m : ℕ) : ℝ) / (m : ℕ)) ^ h g = 1 ∧
      ∀ x, T g x = x + T g 0 := by
  refine ⟨hp.2.2.2.1, fun g => ?_⟩
  have hs : (((m : ℕ) : ℝ) / (m : ℕ)) ^ h g = 1 := by
    rw [div_self (Nat.cast_ne_zero.mpr m.ne_zero), one_zpow]
  exact ⟨hs, fun x => by rw [hp.affine, hs, one_mul]⟩

end MetaMathlibExt.BaumslagSolitar.AffineHeight
