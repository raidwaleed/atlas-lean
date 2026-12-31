/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Order.LiminfLimsup
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Simultaneous returns of powers of unit complex numbers
-/

open Filter Finset

namespace MathlibExt

-- Width ε/2 leaves room for the right endpoint of [-1,1] in the q bins.
private theorem phase_bins {q : ℕ} {ε : ℝ} (hε : 0 < ε) (h : 4 < (q : ℝ) * ε) :
    ∃ b : {x : ℝ // |x| ≤ 1} → Fin q, ∀ x y, b x = b y → |x.val - y.val| < ε / 2 := by
  have hp := half_pos hε
  let scale (x : {x : ℝ // |x| ≤ 1}) := (x.val + 1) / (ε / 2)
  have nonneg (x) : 0 ≤ scale x :=
    div_nonneg (by linarith [(abs_le.mp x.property).1]) hp.le
  have lt (x) : ⌊scale x⌋₊ < q := by
    rw [Nat.floor_lt (nonneg x)]
    exact (div_lt_iff₀ hp).mpr (by linarith [(abs_le.mp x.property).2])
  refine ⟨fun x => ⟨⌊scale x⌋₊, lt x⟩, ?_⟩
  intro x y he
  have hint : ⌊scale x⌋ = ⌊scale y⌋ := by
    rw [← Int.natCast_floor_eq_floor (nonneg x), ← Int.natCast_floor_eq_floor (nonneg y)]
    exact congrArg Nat.cast (congrArg Fin.val he)
  have close := Int.abs_sub_lt_one_of_floor_eq_floor hint
  unfold scale at close
  rwa [← sub_div, add_sub_add_right_eq_sub, abs_div, abs_of_pos hp, div_lt_iff₀ hp,
    one_mul] at close

/-- For any `d ≥ 1` complex numbers of modulus one and any tolerance `ε > 0`, let `c N`
count the integers `0 ≤ n < N` for which every coordinate raised to `n` is strictly within
`ε` of one. If the positive integer `q` satisfies `q * ε > 4`, then `c N ≥ N / q^(2d)` for
every `N ≥ 1`, and the lower natural density is at least `1 / q^(2d)`. The coordinates
need not be distinct or of infinite order. -/
public theorem finite_phase_returns_density (d q : ℕ) (g : Fin d → ℂ) (ε : ℝ)
    (_hd : 1 ≤ d) (hg : ∀ j, ‖g j‖ = 1) (hε : 0 < ε) (hq : 1 ≤ q) (h : 4 < (q : ℝ) * ε) :
    let c := fun N : ℕ => ((range N).filter (fun n => ∀ j, ‖g j ^ n - 1‖ < ε)).card
    (∀ N : ℕ, 1 ≤ N → (N : ℝ) / (q : ℝ) ^ (2 * d) ≤ c N) ∧
    ((q : ℝ) ^ (2 * d))⁻¹ ≤ liminf (fun N : ℕ => (c N : ℝ) / N) atTop := by
  intro c
  obtain ⟨b, hb⟩ := phase_bins hε h
  have unit (n : ℕ) (j : Fin d) : ‖g j ^ n‖ = 1 := by rw [Complex.norm_pow, hg, one_pow]
  let code (n : ℕ) (j : Fin d) : Fin q × Fin q :=
    (b ⟨(g j ^ n).re, (Complex.abs_re_le_norm _).trans_eq (unit n j)⟩,
     b ⟨(g j ^ n).im, (Complex.abs_im_le_norm _).trans_eq (unit n j)⟩)
  have close {m n : ℕ} (hmn : m ≤ n) (he : code n = code m) (j : Fin d) :
      ‖g j ^ (n - m) - 1‖ < ε := by
    have hr := hb _ _ (congrArg Prod.fst (congrFun he j))
    have hi := hb _ _ (congrArg Prod.snd (congrFun he j))
    calc
      ‖g j ^ (n - m) - 1‖ = ‖(g j ^ (n - m) - 1) * g j ^ m‖ := by
        rw [Complex.norm_mul, unit, mul_one]
      _ = ‖g j ^ n - g j ^ m‖ := by rw [sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel hmn]
      _ ≤ _ := Complex.norm_le_abs_re_add_abs_im _
      _ < ε := by
        rw [Complex.sub_re, Complex.sub_im]
        exact (add_lt_add hr hi).trans_eq (add_halves ε)
  have count (N : ℕ) : N ≤ q ^ (2 * d) * c N := by
    have boxes : (univ : Finset (Fin d → Fin q × Fin q)).card = q ^ (2 * d) := by
      simp [pow_mul, sq]
    by_contra! hsmall
    have hlt : (univ : Finset (Fin d → Fin q × Fin q)).card * c N < (range N).card := by
      rwa [boxes, card_range]
    obtain ⟨k, _, hk⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (fun n _ => mem_univ (code n)) hlt
    let S := (range N).filter (fun n => code n = k)
    have hS : S.Nonempty := card_pos.mp ((Nat.zero_le (c N)).trans_lt hk)
    let m := S.min' hS
    have hm : code m = k := (mem_filter.mp (S.min'_mem hS)).2
    have le (n) (hn : n ∈ S) : m ≤ n := S.min'_le n hn
    -- Subtract the first time in this box. Its own image is the return at zero.
    apply hk.not_ge
    refine card_le_card_of_injOn (fun n => n - m) ?_ ?_
    · intro n hn
      obtain ⟨hnN, hen⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.sub_lt_of_lt (mem_range.mp hnN)),
        close (le n hn) (hen.trans hm.symm)⟩
    · intro n hn k hk he
      exact (Nat.sub_add_cancel (le n hn)).symm.trans
        ((congrArg (· + m) he).trans (Nat.sub_add_cancel (le k hk)))
  have finite (N : ℕ) : (N : ℝ) / (q : ℝ) ^ (2 * d) ≤ c N := by
    have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q from hq)
    rw [div_le_iff₀ (pow_pos hq' _), mul_comm]
    exact_mod_cast count N
  refine ⟨fun N _ => finite N, le_liminf_of_le ?_ ?_⟩
  · refine isCoboundedUnder_ge_of_eventually_le (atTop : Filter ℕ) (x := (1 : ℝ)) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from hN)
    rw [div_le_iff₀ hn, one_mul]
    have hle : c N ≤ N := (card_filter_le (range N) _).trans_eq (card_range N)
    exact_mod_cast hle
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from hN)
    rw [le_div_iff₀ hn, mul_comm, ← div_eq_mul_inv]
    exact finite N

end MathlibExt
