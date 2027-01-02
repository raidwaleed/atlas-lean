/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Data.Rat.Denumerable
import Mathlib.Analysis.Real.Cardinality

/-!
# No real-valued welfare function on infinite streams in [0, 1] is Paretian and anonymous

Throughout: a stream is a map `x : ℕ → Y` to a partially ordered set `Y`, `x ≥ y` means `x t ≥ y t`
for all `t`, and `x > y` means `x ≥ y` and `x ≠ y`. A finite permutation is a permutation of `ℕ`
that moves only finitely many numbers.

* `not_exists_representation_of_lt`: if `Y` has two elements `u < v`, then no real-valued function
  `W` on the streams satisfies `W x > W y` whenever `x > y`, and `W (x ∘ π) = W x` for every finite
  permutation `π`.
* `basu_mitra`: the case of the interval `Y = [0, 1]`.

For the proof, number the rationals. For a real number `a` let `x a` be the stream with the value
`v` at the rationals below `a` and `u` elsewhere, and let `y a` be `x a` with one value `u` raised
to `v`. For `a < b` a swap, possibly the identity, takes `y a` to a stream that is at most `x b`.
So the open intervals from `W (x a)` to `W (y a)` are nonempty and disjoint for different `a`;
but there are only countably many pairwise disjoint nonempty open intervals, since each contains
a rational number.
-/

public section

namespace MathlibExt.GameTheory.SocialChoice

/-- **Paretian and anonymous welfare functions on streams with two comparable values.**
Let `Y` be a partially ordered
set with two elements `u < v`. There is no function `W` from the streams `ℕ → Y` to the real numbers
such that

* strong Pareto: `W x > W y` whenever `x t ≥ y t` for all `t` and `x ≠ y`;
* finite anonymity: `W (x ∘ π) = W x` for every stream `x` and every permutation `π` of `ℕ` that
  moves only finitely many numbers.

This is the theorem of Basu and Mitra for streams with values in `Y`; the proof uses only streams
with the two values `u` and `v`. -/
theorem not_exists_representation_of_lt {Y : Type*} [PartialOrder Y] {u v : Y} (huv : u < v) :
    ¬ ∃ W : (ℕ → Y) → ℝ, (∀ x y : ℕ → Y, y < x → W y < W x) ∧
      ∀ (x : ℕ → Y) (π : Equiv.Perm ℕ), {t | π t ≠ t}.Finite → W (x ∘ π) = W x := by
  classical
  rintro ⟨W, hP, hA⟩
  obtain ⟨e⟩ : Nonempty (ℕ ≃ ℚ) := ⟨(Denumerable.eqv ℚ).symm⟩
  have hW {x y : ℕ → Y} (h : x ≤ y) : W x ≤ W y := by
    rcases h.eq_or_lt with h | h
    · rw [h]
    · exact (hP _ _ h).le
  -- the stream with the value `v` at the rationals below `a`
  let x : ℝ → ℕ → Y := fun a t => if (e t : ℝ) < a then v else u
  have hex (a : ℝ) : ∃ t, a ≤ e t := by
    obtain ⟨q, hq⟩ := exists_rat_gt a
    exact ⟨e.symm q, by rw [e.apply_symm_apply]; exact hq.le⟩
  choose t₀ ht₀ using hex
  let y : ℝ → ℕ → Y := fun a => Function.update (x a) (t₀ a) v
  have hxu (a : ℝ) : x a (t₀ a) = u := ite_eq_right (not_lt.mpr (ht₀ a))
  have hy (a : ℝ) : y a (t₀ a) = v := Function.update_self _ _ _
  have hy' (a : ℝ) {t : ℕ} (h : t ≠ t₀ a) : y a t = x a t := Function.update_of_ne h _ _
  have hle (a : ℝ) (t : ℕ) : u ≤ x a t ∧ x a t ≤ v := by
    simp only [x]
    split_ifs
    exacts [⟨huv.le, le_rfl⟩, ⟨le_rfl, huv.le⟩]
  have hxy (a : ℝ) : W (x a) < W (y a) := by
    refine hP _ _ (Pi.lt_def.mpr ⟨fun t => ?_, t₀ a, ?_⟩)
    · by_cases h : t = t₀ a
      · rw [h, hy, hxu]
        exact huv.le
      · rw [hy' a h]
    · rw [hy, hxu]
      exact huv
  have hyx {a b : ℝ} (hab : a < b) : W (y a) ≤ W (x b) := by
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hab
    set s := e.symm q
    have hs : e s = q := e.apply_symm_apply q
    have hswap : {t | Equiv.swap (t₀ a) s t ≠ t}.Finite := by
      refine (Set.toFinite {t₀ a, s}).subset fun t ht => ?_
      by_contra h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
      exact ht (Equiv.swap_apply_of_ne_of_ne h.1 h.2)
    rw [← hA (y a) _ hswap]
    refine hW fun t => ?_
    have hbs : x b s = v := ite_eq_left (by rw [hs]; exact hq₂)
    by_cases h₁ : t = s
    · rw [h₁, hbs, Function.comp_apply, Equiv.swap_apply_right, hy]
    by_cases h₂ : t = t₀ a
    · rw [Function.comp_apply, h₂, Equiv.swap_apply_left]
      rw [h₂] at h₁
      rw [hy' a (Ne.symm h₁),
        show x a s = u from ite_eq_right (by rw [hs]; exact not_lt.mpr hq₁.le)]
      exact (hle b _).1
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h₂ h₁, hy' a h₂]
      simp only [x]
      split_ifs with h h'
      · exact le_rfl
      · exact absurd (h.trans hab) h'
      · exact huv.le
      · exact le_rfl
  choose r hr₁ hr₂ using fun a => exists_rat_btwn (hxy a)
  have hr : Function.Injective r := by
    have hlt {a b : ℝ} (hab : a < b) : r a < r b := by
      exact_mod_cast ((hr₂ a).trans_le (hyx hab)).trans (hr₁ b)
    intro a b h
    rcases lt_trichotomy a b with hab | hab | hab
    · exact absurd h (hlt hab).ne
    · exact hab
    · exact absurd h (hlt hab).ne'
  exact not_countable (α := ℝ) hr.countable

/-- **Basu–Mitra impossibility for infinite utility streams.** There is no function `W` from the
streams `x : ℕ → [0, 1]` to the real numbers such that

* strong Pareto: `W x > W y` whenever `x t ≥ y t` for all `t` and `x t > y t` for some `t`;
* finite anonymity: `W (x ∘ π) = W x` for every stream `x` and every permutation `π` of `ℕ` that
  moves only finitely many numbers.

Source: K. Basu and T. Mitra, *Aggregating infinite utility streams with intergenerational equity:
the impossibility of being Paretian*, Econometrica 71 (2003), 1557–1563 (not read; unverified). The
proof is derived here. -/
theorem basu_mitra :
    ¬ ∃ W : (ℕ → Set.Icc (0 : ℝ) 1) → ℝ, (∀ x y : ℕ → Set.Icc (0 : ℝ) 1, y < x → W y < W x) ∧
      ∀ (x : ℕ → Set.Icc (0 : ℝ) 1) (π : Equiv.Perm ℕ), {t | π t ≠ t}.Finite →
        W (x ∘ π) = W x :=
  not_exists_representation_of_lt (u := ⟨0, by simp⟩) (v := ⟨1, by simp⟩)
    (Subtype.mk_lt_mk.mpr one_pos)

end MathlibExt.GameTheory.SocialChoice
