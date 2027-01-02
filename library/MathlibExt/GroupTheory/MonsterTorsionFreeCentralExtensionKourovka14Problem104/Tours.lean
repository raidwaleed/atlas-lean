/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Perm.Support
import Mathlib.Tactic.IntervalCases

/-!
# Return times for a permutation on charted slots

The descent through slots 1506 to 6 and then 0 uses each coordinate involution twice.
The return from 0 can visit one or two points outside the slots. The exterior involution
may move points of the residual set out of it or fix them individually.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PrefixPerm

local notation "Sym" => Equiv.Perm ℕ

/-- The change of coordinate at the upper slot of each of 225 adjacent pairs. -/
def mark (g : ℕ → Sym) (j : ℕ) : Sym :=
  if 7 ≤ j ∧ j ≤ 1351 ∧ j % 6 = 1 then g ((j - 7) / 6) else 1

/-- The action within slot `j` uses the same change on both members of a pair. -/
def payload (g : ℕ → Sym) (j : ℕ) : Sym := mark g j * mark g (j + 1)

variable {g : ℕ → Sym} {s : ℕ → ℕ → ℕ} {c q r : Sym} {E J : Set ℕ}

/-- Equations for the descent permutation `c`, its slot action `q`, and the exterior
involution `r`. Points of the residual set `J` can return via either branch of `exit`. -/
structure Tour (g : ℕ → Sym) (s : ℕ → ℕ → ℕ) (c q r : Sym) (E J : Set ℕ) : Prop where
  invol : ∀ i < 225, Function.Involutive (g i)
  step : ∀ j < 1506, ∀ x, c (s (j + 1) x) = q (s j x)
  wrap : ∀ x, c (s 0 x) = q (s 1506 x)
  first : ∀ x, q (s 0 x) = s 5 x
  fifth : ∀ x, q (s 5 x) = s 0 x
  act : ∀ j < 1506, j ≠ 0 → j ≠ 5 → ∀ x, q (s j x) = s j (payload g j x)
  last : ∀ x, q (s 1506 x) = s 1506 x ∨ q (s 1506 x) ∈ J
  back : Function.Involutive q
  enter : ∀ y ∈ J, q y ∈ Set.range (s 1506)
  idle : ∀ y ∈ E, y ∉ J → q y = y
  residual : J ⊆ E
  exit : ∀ y ∈ J, r y = y ∨ r y ∉ J
  stable : Set.MapsTo r E E
  twice : Function.Involutive r
  outside : ∀ y ∈ E, c y = q (r y)

namespace Tour

private theorem cancel (h : ∀ i < 225, Function.Involutive (g i)) (j x : ℕ) :
    payload g j (mark g (j + 1) x) = mark g j x := by
  rw [payload, Equiv.Perm.mul_apply]
  apply congrArg
  unfold mark
  split
  · exact h _ (by omega) _
  · rfl

variable (t : Tour g s c q r E J)
include t

private theorem finish (x : ℕ) :
    ∃ j ≤ 2, (c ^ (j + 1)) (s 0 x) = s 1506 x := by
  rcases t.last x with h | h
  · exact ⟨0, by decide, by rw [show 0 + 1 = 1 by rfl, pow_one, t.wrap, h]⟩
  have he := t.residual h
  rcases t.exit _ h with hr | hr
  · refine ⟨1, by decide, ?_⟩
    rw [show 1 + 1 = 2 by rfl, sq, Equiv.Perm.mul_apply, t.wrap, t.outside _ he, hr, t.back]
  · refine ⟨2, le_rfl, ?_⟩
    have hs := t.stable he
    rw [pow_succ', sq, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, t.wrap,
      t.outside _ he, t.idle _ hs hr, t.outside _ hs, t.twice, t.back]

private theorem descent (x : ℕ) (i : ℕ) (hi : i ≤ 1500) :
    (c ^ i) (s 1506 x) = s (1506 - i) (mark g (1506 - i) x) := by
  induction i with
  | zero => simp [mark]
  | succ i ih =>
    have h : 1506 - i = 1506 - (i + 1) + 1 := by omega
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), h, t.step _ (by omega),
      t.act _ (by omega) (by omega) (by omega), cancel t.invol]

private theorem zero (x : ℕ) : (c ^ 1501) (s 1506 x) = s 0 x := by
  rw [show 1501 = 1500 + 1 by rfl, pow_succ', Equiv.Perm.mul_apply, t.descent x 1500 le_rfl]
  change c (s (5 + 1) (mark g 6 x)) = _
  rw [t.step 5 (by decide), t.fifth]
  simp [mark]

private theorem start (x : ℕ) : ∃ j ≤ 2, (c ^ (1502 + j)) (s 1506 x) = s 1506 x := by
  obtain ⟨j, hj, h⟩ := t.finish x
  refine ⟨j, hj, ?_⟩
  rw [show 1502 + j = j + 1 + 1501 by omega, pow_add, Equiv.Perm.mul_apply, t.zero, h]

/-- Under the tour equations each point of slot 0 or slots 6 through 1506 returns
after 1502, 1503, or 1504 steps. -/
theorem long (k : ℕ) (hk : k = 0 ∨ 6 ≤ k ∧ k ≤ 1506) (x : ℕ) :
    ∃ j ≤ 2, (c ^ (1502 + j)) (s k x) = s k x := by
  have reach : ∃ y i, (c ^ i) (s 1506 y) = s k x := by
    rcases hk with rfl | h
    · exact ⟨x, 1501, t.zero x⟩
    obtain ⟨y, rfl⟩ := (mark g k).surjective x
    refine ⟨y, 1506 - k, ?_⟩
    rw [t.descent y _ (by omega), Nat.sub_sub_self h.2]
  obtain ⟨y, i, hi⟩ := reach
  obtain ⟨j, hj, he⟩ := t.start y
  refine ⟨j, hj, ?_⟩
  rw [← hi, ← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm, pow_add, Equiv.Perm.mul_apply, he]

/-- Under the tour equations an exterior point returns in two steps or has one
of the three return times of the long tour. -/
theorem exterior (x : ℕ) (hx : x ∈ E) :
    (c ^ 2) x = x ∨ ∃ j ≤ 2, (c ^ (1502 + j)) x = x := by
  have pull (y : ℕ) (hy : r y ∈ J) : ∃ j ≤ 2, (c ^ (1502 + j)) (q (r y)) = q (r y) := by
    obtain ⟨z, hz⟩ := t.enter _ hy
    rw [← hz]
    exact t.start z
  have backStep (y : ℕ) (hy : y ∈ E) (h : r y ∈ J) :
      ∃ j ≤ 2, (c ^ (1502 + j)) y = y := by
    obtain ⟨j, hj, he⟩ := pull _ h
    refine ⟨j, hj, c.injective ?_⟩
    rwa [← Equiv.Perm.mul_apply, ← pow_succ', pow_succ, Equiv.Perm.mul_apply, t.outside _ hy]
  by_cases h : r x ∈ J
  · exact .inr (backStep x hx h)
  have e : c x = r x := by rw [t.outside x hx, t.idle _ (t.stable hx) h]
  by_cases h' : r (r x) ∈ J
  · obtain ⟨j, hj, he⟩ := backStep _ (t.stable hx) h'
    refine .inr ⟨j, hj, c.injective ?_⟩
    rwa [← Equiv.Perm.mul_apply, ← pow_succ', pow_succ, Equiv.Perm.mul_apply, e]
  · left
    rw [sq, Equiv.Perm.mul_apply, e, t.outside _ (t.stable hx),
      t.idle _ (t.stable (t.stable hx)) h', t.twice]

/-- In a tour slot 1 maps to slot 5 without a coordinate change. -/
theorem one (x : ℕ) : c (s 1 x) = s 5 x := (t.step 0 (by decide) x).trans (t.first x)

/-- In a tour slots 2 through 5 descend without a coordinate change. -/
theorem down (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 4) (x : ℕ) :
    c (s (i + 1) x) = s i x := by
  rw [t.step _ (by omega), t.act _ (by omega) (by omega) (by omega)]
  simp [payload, mark, show ¬7 ≤ i by omega, show ¬7 ≤ i + 1 by omega]

/-- Under the tour equations five steps fix every point of slots 1 through 5. -/
theorem short (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 5) (x : ℕ) :
    (c ^ 5) (s i x) = s i x := by
  have a := t.down 1 (by decide) (by decide) x
  have b := t.down 2 (by decide) (by decide) x
  have d := t.down 3 (by decide) (by decide) x
  have e := t.down 4 (by decide) (by decide) x
  change c (s 2 x) = _ at a
  change c (s 3 x) = _ at b
  change c (s 4 x) = _ at d
  change c (s 5 x) = _ at e
  interval_cases i <;> rw [show 5 = 1 + 1 + 1 + 1 + 1 by rfl, pow_succ', pow_succ',
    pow_succ', pow_succ', pow_one] <;> simp only [Equiv.Perm.mul_apply, t.one, a, b, d, e]

omit t in
private theorem multiple {x m n : ℕ} (h : (c ^ m) x = x) (d : m ∣ n) : (c ^ n) x = x := by
  obtain ⟨a, rfl⟩ := d
  rw [pow_mul]
  exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self h a

omit t in
private theorem residue {x m n : ℕ} (h : (c ^ m) x = x) (hn : 1 ≤ n)
    (d : m ∣ n - 1) : (c ^ n) x = c x := by
  have e := multiple h d
  rw [← Nat.sub_add_cancel hn, pow_succ', Equiv.Perm.mul_apply, e]

private theorem other (n : ℕ) (hn : 2 ∣ n ∧ 1502 ∣ n ∧ 1503 ∣ n ∧ 1504 ∣ n)
    (x : ℕ) (h : x ∈ E ∨ ∃ k, (k = 0 ∨ 6 ≤ k ∧ k ≤ 1506) ∧ x ∈ Set.range (s k)) :
    (c ^ n) x = x := by
  have hh : (c ^ 2) x = x ∨ ∃ j ≤ 2, (c ^ (1502 + j)) x = x := by
    rcases h with he | ⟨k, hk, y, rfl⟩
    · exact t.exterior _ he
    · exact .inr (t.long k hk y)
  rcases hh with h₂ | ⟨j, hj, h⟩
  · exact multiple h₂ hn.1
  apply multiple h
  interval_cases j
  · exact hn.2.1
  · exact hn.2.2.1
  · exact hn.2.2.2

end Tour

/-- The five slots starting at index `j`. -/
def window (s : ℕ → ℕ → ℕ) (j : ℕ) : Set ℕ :=
  {x | ∃ i, j ≤ i ∧ i ≤ j + 4 ∧ x ∈ Set.range (s i)}

/-- Suppose the tour equations hold, and `U`, `E`, and slots 0 through 1506 cover the
space. Suppose `p` fixes the complement of `U`, while on `U` the permutation `c` agrees with
`p` and its 1507th power fixes every point. One power of `c` equals `p`. Another agrees with
`c` on slots 1 through 5 and fixes all points outside them. -/
theorem Tour.extract (t : Tour g s c q r E J) (U : Set ℕ) (p : Sym)
    (cover : ∀ x ∉ U, x ∈ E ∨ ∃ i ≤ 1506, x ∈ Set.range (s i))
    (idle : ∀ x ∉ U, p x = x)
    (act : ∀ x ∈ U, c x = p x) (period : ∀ x ∈ U, (c ^ 1507) x = x) :
    (∃ n : ℕ, c ^ n = p) ∧ ∃ m : ℕ, (∀ x ∈ window s 1, (c ^ m) x = c x) ∧
      ∀ x ∉ window s 1, (c ^ m) x = x := by
  have rest (x : ℕ) (hx : x ∉ U) (hw : x ∉ window s 1) :
      x ∈ E ∨ ∃ k, (k = 0 ∨ 6 ≤ k ∧ k ≤ 1506) ∧ x ∈ Set.range (s k) := by
    rcases cover x hx with he | ⟨k, hk, hxk⟩
    · exact .inl he
    right
    refine ⟨k, ?_, hxk⟩
    by_contra h
    exact hw ⟨k, by omega, by omega, hxk⟩
  have five (x : ℕ) (hx : x ∈ window s 1) : (c ^ 5) x = x := by
    obtain ⟨i, hi, hi', y, rfl⟩ := hx
    exact t.short i hi hi' y
  constructor
  · refine ⟨3666912145920, ?_⟩
    ext x
    by_cases hx : x ∈ U
    · exact (residue (period x hx) (by decide +kernel) (by decide +kernel)).trans (act x hx)
    rw [idle _ hx]
    by_cases hw : x ∈ window s 1
    · exact multiple (five _ hw) (by decide +kernel)
    exact t.other _ (by decide +kernel) x (rest x hx hw)
  · refine ⟨10233401118336, fun x hx ↦ residue (five _ hx) (by decide +kernel)
      (by decide +kernel), ?_⟩
    intro x hw
    by_cases hx : x ∈ U
    · exact multiple (period _ hx) (by decide +kernel)
    exact t.other _ (by decide +kernel) x (rest x hx hw)

end MathlibExt.GroupTheory.PrefixPerm
