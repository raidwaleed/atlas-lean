/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PerrinMixedSquares
import MathlibExt.NumberTheory.PerrinSquares
import Mathlib.Tactic

/-!
# Negative-index Perrin numbers equal to signed forward squares

The index gap and the signed sieve reduce a solution to a small pair translated by
four steps forward and one step backward. Two pairs survive the first difference
modulo 25. For these, the Perrin doubling formula determines the linear term in
the expansion to second order.
-/

namespace MetaMathlibExt.PerrinNegSq

private def correction (a b : ℕ) (t : ℤ) : ℤ :=
  10 * jump (jump value) a - jump value b ^ 2 - t * jump (jump value) 6

-- Cancel the step over the integers. Only 3 and the multiplier need to be units
-- modulo 25.
private theorem second_obstruction {a b : ℕ} {c u t x y z w q : ℤ} (hc : c ≠ 0)
    (hu : IsCoprime u 25) (he : 2 * t * x + c * (w - q ^ 2) = 0)
    (hd : 6 * x = c * (x ^ 2 - y - 2 * z))
    (hx : x ≡ 0 [ZMOD 25]) (hy : y ≡ u ^ 2 * jump (jump value) 6 [ZMOD 25])
    (hz : z ≡ u ^ 2 * jump (jump value) 6 [ZMOD 25])
    (hw : w ≡ 10 * (u ^ 2 * jump (jump value) a) [ZMOD 25])
    (hq : q ≡ u * jump value b [ZMOD 25]) : correction a b t % 25 = 0 := by
  have h : t * (x ^ 2 - y - 2 * z) + 3 * (w - q ^ 2) = 0 := by
    apply mul_left_cancel₀ hc
    linear_combination 3 * he - t * hd
  have hm := ((((hx.pow 2).sub hy).sub (hz.mul_left 2)).mul_left t).add
    ((hw.sub (hq.pow 2)).mul_left 3)
  rw [h] at hm
  have h3 : IsCoprime (3 : ℤ) 25 := ⟨-8, 1, by decide⟩
  apply Int.dvd_iff_emod_eq_zero.mp
  apply (h3.mul_left (hu.pow_left (m := 2))).symm.dvd_of_dvd_mul_left
  rw [← Int.modEq_zero_iff_dvd]
  refine Int.ModEq.trans ?_ hm.symm
  unfold correction
  apply congrArg (fun i : ℤ => i % 25)
  ring

private def firstJump (a b : ℕ) (e : ℤ) : ℤ :=
  4 * jump value a + 2 * e * value b * jump value b

private theorem first_exceptions : ∀ a b : Fin 36, ∀ e ∈ ([1, -1] : List ℤ),
    value a = e * value b ^ 2 → firstJump a b e % 25 = 0 →
    e = 1 ∧ ((a.val = 8 ∧ b.val = 13) ∨ (a.val = 11 ∧ b.val = 4)) := by
  decide +kernel

-- On each exceptional pair the linear term is a multiple of the difference at zero.
private theorem exceptional_relation {a b : ℕ} {g : ℕ → ℤ} (hg : Rec g)
    (hab : (a = 8 ∧ b = 13) ∨ (a = 11 ∧ b = 4)) :
    ∃ t : ℤ, 4 * g a + 2 * value b * g b = 2 * t * g 6 ∧ correction a b t % 25 ≠ 0 := by
  have h9 : g 9 = g 6 - g 8 := hg 6
  have h10 : g 10 = g 7 - g 9 := hg 7
  have h11 : g 11 = g 8 - g 10 := hg 8
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨1, ?_, by decide⟩
    have h12 : g 12 = g 9 - g 11 := hg 9
    have h13 : g 13 = g 10 - g 12 := hg 10
    rw [show value 13 = -1 by decide]
    omega
  · refine ⟨4, ?_, by decide⟩
    have h7 : g 7 = g 4 - g 6 := hg 4
    rw [show value 4 = 2 by decide]
    omega

private theorem exclude_differences {a b : ℕ} {c u e y z w : ℤ} {g : ℕ → ℤ}
    (ha : a ≤ 35) (hb : b ≤ 35) (he : e = 1 ∨ e = -1) (hv : value a = e * value b ^ 2)
    (hc : c ≠ 0) (hc25 : 25 ∣ c) (hu : IsCoprime u 25) (hg : Rec g)
    (hs : value a + 4 * c * g a + c ^ 2 * w = e * (value b - c * g b) ^ 2)
    (hd : 6 * g 6 = c * (g 6 ^ 2 - y - 2 * z))
    (hgm : ∀ n, g n ≡ u * jump value n [ZMOD 25])
    (hy : y ≡ u ^ 2 * jump (jump value) 6 [ZMOD 25])
    (hz : z ≡ u ^ 2 * jump (jump value) 6 [ZMOD 25])
    (hw : w ≡ 10 * (u ^ 2 * jump (jump value) a) [ZMOD 25]) : False := by
  have h : 4 * g a + 2 * e * value b * g b + c * (w - e * g b ^ 2) = 0 := by
    apply mul_left_cancel₀ hc
    linear_combination hs - hv
  have hmod : firstJump a b e % 25 = 0 := by
    apply Int.dvd_iff_emod_eq_zero.mp
    apply hu.symm.dvd_of_dvd_mul_left
    rw [← Int.modEq_zero_iff_dvd, firstJump, mul_add, mul_left_comm u 4,
      mul_left_comm u (2 * e * value b)]
    refine (((hgm a).mul_left 4).add ((hgm b).mul_left (2 * e * value b))).symm.trans ?_
    rw [eq_neg_of_add_eq_zero_left h, Int.modEq_zero_iff_dvd, dvd_neg]
    exact dvd_mul_of_dvd_left hc25 _
  obtain ⟨rfl, hab⟩ := first_exceptions ⟨a, by omega⟩ ⟨b, by omega⟩ e (by simpa using he) hv hmod
  obtain ⟨t, ht, hne⟩ := exceptional_relation hg hab
  rw [mul_one, one_mul, ht] at h
  have hx := hgm 6
  rw [show jump value 6 = 25 by decide] at hx
  exact hne (second_obstruction hc hu h hd
    (hx.trans (dvd_mul_left (25 : ℤ) u).modEq_zero_int) hy hz hw (hgm b))

private theorem jump_congr {f g : ℕ → ℤ} {u : ℤ}
    (h : ∀ n, f n ≡ u * g n [ZMOD 25]) (n : ℕ) : jump f n ≡ u * jump g n [ZMOD 25] := by
  rw [jump, jump, mul_add, mul_add, mul_left_comm u 10, mul_left_comm u 13, mul_left_comm u 8]
  exact (((h n).mul_left 10).add ((h (n + 1)).mul_left 13)).add ((h (n + 2)).mul_left 8)

-- Reindex a motion by the number of steps taken from the initial tail.
private def translate (p : ℕ) (f : ℕ → ℤ) (j n : ℕ) := f (n + j * p)

private theorem translated_motion {p : ℕ} {c u : ℤ} {f : ℕ → ℤ} (hm : Motion p c u)
    (hf : Rec f) : ∃ g, Rec g ∧ ∀ j n : ℕ,
      translate p f (j + 1) n = translate p f j n + c * translate p g j n ∧
      translate p g j n ≡ u * jump (translate p f j) n [ZMOD 25] := by
  obtain ⟨g, hg, h⟩ := hm f hf
  refine ⟨g, hg, fun j n => ?_⟩
  have hj : jump (translate p f j) n = jump f (n + j * p) := by
    simp only [jump, translate, add_right_comm n 1 (j * p), add_right_comm n 2 (j * p)]
  rw [hj]
  simpa only [translate, Nat.succ_mul, ← add_assoc] using h (n + j * p)

private theorem shift_contradiction {a b : ℕ} {c u e : ℤ} {F G H : ℕ → ℕ → ℤ}
    (ha : a ≤ 35) (hb : b ≤ 35) (he : e = 1 ∨ e = -1) (hv : value a = e * value b ^ 2)
    (hc : c ≠ 0) (hc25 : 25 ∣ c) (hu : IsCoprime u 25) (hg : Rec (G 1))
    (hF : ∀ j n, F (j + 1) n = F j n + c * G j n ∧ G j n ≡ u * jump (F j) n [ZMOD 25])
    (hG : ∀ j n, G (j + 1) n = G j n + c * H j n ∧ H j n ≡ u * jump (G j) n [ZMOD 25])
    (hbase : F 2 = value) (hd : F 1 6 ^ 2 = F 0 6 + 2 * F 3 6)
    (hs : F 6 a = e * F 1 b ^ 2) : False := by
  have hm (j n : ℕ) : F j n ≡ F 0 n [ZMOD 25] := by
    induction j with
    | zero => rfl
    | succ j ih =>
      refine Int.ModEq.trans ?_ ih
      rw [(hF j n).1]
      exact Int.ModEq.symm (by
        rw [Int.modEq_iff_dvd, add_sub_cancel_left]
        exact dvd_mul_of_dvd_left hc25 _)
  have hgm (j n : ℕ) : G j n ≡ u * jump value n [ZMOD 25] := by
    have hvj (k : ℕ) : F j k ≡ 1 * value k [ZMOD 25] := by
      rw [one_mul, ← hbase]
      exact (hm j k).trans (hm 2 k).symm
    simpa only [one_mul] using (hF j n).2.trans ((jump_congr hvj n).mul_left u)
  have hhm (j n : ℕ) : H j n ≡ u ^ 2 * jump (jump value) n [ZMOD 25] := by
    rw [sq, mul_assoc]
    exact (hG j n).2.trans ((jump_congr (hgm j) n).mul_left u)
  let w := 4 * H 1 a + 3 * H 2 a + 2 * H 3 a + H 4 a
  have hw : w ≡ 10 * (u ^ 2 * jump (jump value) a) [ZMOD 25] := by
    have hw' := ((((hhm 1 a).mul_left 4).add ((hhm 2 a).mul_left 3)).add
      ((hhm 3 a).mul_left 2)).add (hhm 4 a)
    refine hw'.trans ?_
    apply congrArg (fun i : ℤ => i % 25)
    ring
  have back (n : ℕ) : F 1 n = value n - c * G 1 n := by
    rw [← hbase, (hF 1 n).1, add_sub_cancel_right]
  -- Summing the next four first differences counts H₁ through H₄ with weights 4, 3, 2, 1.
  have forward : F 6 a = value a + 4 * c * G 1 a + c ^ 2 * w := by
    rw [(hF 5 a).1, (hF 4 a).1, (hF 3 a).1, (hF 2 a).1, hbase,
      (hG 4 a).1, (hG 3 a).1, (hG 2 a).1, (hG 1 a).1]
    unfold w
    ring
  rw [forward, back] at hs
  refine exclude_differences ha hb he hv hc hc25 hu hg hs ?_ (hgm 1) (hhm 0 6) (hhm 1 6) hw
  have hz : F 0 6 = 3 - 2 * c * G 1 6 + c ^ 2 * H 0 6 := by
    have h := back 6
    rw [show value 6 = 3 by decide] at h
    linear_combination h - (hF 0 6).1 + c * (hG 0 6).1
  rw [back, hz, (hF 2 6).1, hbase, (hG 1 6).1, show value 6 = 3 by decide] at hd
  apply mul_left_cancel₀ hc
  linear_combination -hd

-- Choose a tail two steps before the reduced pair. The translation at step two
-- is then exactly value, and steps zero and one are available for doubling.
private theorem no_positive_shift {a b s : ℕ} {e : ℤ} (ha : a ≤ 35) (hb : b ≤ 35)
    (he : e = 1 ∨ e = -1) (hv : value a = e * value b ^ 2) (hs : 0 < s)
    (h : signedValue ((a : ℤ) - 6 + 4 * ↑(1680 * s)) =
      e * signedValue ((b : ℤ) - 6 - ↑(1680 * s)) ^ 2) : False := by
  obtain ⟨c, u, hc, hc25, hu, hm⟩ := lift_jump hs
  let p := 1680 * s
  let i : ℤ := -6 - 2 * p
  let f (n : ℕ) := signedValue (i + n)
  obtain ⟨g, hg, hF⟩ := translated_motion (f := f) hm (signed_tail i)
  obtain ⟨q, _, hG⟩ := translated_motion hm hg
  have hr : Rec (translate p g 1) := by
    intro n
    simp only [translate, add_right_comm n 3 (1 * p), add_right_comm n 2 (1 * p)]
    exact hg (n + 1 * p)
  have atStep (j n : ℕ) :
      translate p f j n = signedValue ((n : ℤ) - 6 + (j - 2 : ℤ) * p) := by
    simp only [translate, f, i, Nat.cast_add, Nat.cast_mul]
    congr 1
    ring
  refine shift_contradiction ha hb he hv hc hc25 hu hr hF hG ?_ ?_ ?_
  · funext n
    rw [atStep]
    norm_num [signedValue_eq]
  · have hd := perrin_double sum_roots pair_roots prod_roots p
    rw [atStep, atStep, atStep]
    norm_num
    rw [show -(2 * (p : ℤ)) = -↑(2 * p : ℕ) by omega,
      signedValue_neg_natCast, signedValue_neg_natCast, signedValue_natCast]
    exact_mod_cast hd
  · rw [atStep, atStep]
    norm_num
    simpa only [sub_eq_add_neg, p] using h

private theorem small_pairs : ∀ a b : Fin 36, 6 < a.val → b.val < 6 →
    (value a = value b ^ 2 ∨ value a = -(value b ^ 2)) →
    (a.val = 11 ∧ (b.val = 4 ∨ b.val = 2)) ∨ (a.val = 24 ∧ (b.val = 1 ∨ b.val = 0)) := by
  decide +kernel

private theorem signed_pairs {k h : ℕ} {e : ℤ} (hk : 0 < k) (hh : 0 < h)
    (he : e = 1 ∨ e = -1) (hsol : perrinNeg k = e * (perrinSequence h : ℤ) ^ 2) :
    (k = 5 ∧ (h = 2 ∨ h = 4)) ∨ (k = 18 ∧ (h = 5 ∨ h = 6)) := by
  have hs : perrinNeg k ^ 2 = (perrinSequence h : ℤ) ^ 4 := by
    rw [hsol]
    rcases he with rfl | rfl <;> ring
  have hg := (mixed_gap (Or.inr rfl) hs).2
  rw [abs_lt] at hg
  have hsi := signed_sieve (i := k) (j := -(h : ℤ)) he
    (by rw [signedValue_natCast, signedValue_neg_natCast, hsol])
  let a := (((k : ℤ) + 6) % 3360).toNat
  let b := ((-(h : ℤ) + 6) % 3360).toNat
  obtain ⟨ha, hb, hv, _⟩ := (hsi : Good a b e)
  -- The two differences are congruent modulo 3360 and less than 1785 apart.
  have hd : (k : ℤ) - 4 * h = (a : ℤ) - 6 + 4 * ((b : ℤ) - 6) := by
    unfold a b at *
    omega
  let s := ((h + b - 6) / 3360) * 2
  have hp : (h : ℤ) + b - 6 = ↑(1680 * s) := by unfold s b; omega
  by_cases hz : s = 0
  · have heq : value a = value b ^ 2 ∨ value a = -(value b ^ 2) := by
      rcases he with rfl | rfl
      · exact Or.inl (by simpa using hv)
      · exact Or.inr (by simpa using hv)
    have hpair := small_pairs ⟨a, by omega⟩ ⟨b, by omega⟩ (by change 6 < a; omega)
      (by change b < 6; omega) heq
    simp only at hpair
    omega
  exfalso
  apply no_positive_shift ha hb he hv (Nat.pos_of_ne_zero hz)
  rw [show (a : ℤ) - 6 + 4 * ↑(1680 * s) = k by omega,
    show (b : ℤ) - 6 - ↑(1680 * s) = -(h : ℤ) by omega,
    signedValue_natCast, signedValue_neg_natCast, hsol]

end MetaMathlibExt.PerrinNegSq

namespace MetaMathlibExt

open PerrinNegSq

/-- **Negative-index Perrin numbers equal to plus or minus a Perrin square.** Let $R_k$ denote the
Perrin sequence, extended to negative indices. The pairs of positive integers $(n, m)$ with
$R_{-n} = R_m^2$ or $R_{-n} = -R_m^2$ are exactly $(5, 2)$, $(5, 4)$, $(18, 5)$ and $(18, 6)$;
that is, $R_{-5} = 4 = R_2^2 = R_4^2$ and $R_{-18} = 25 = R_5^2 = R_6^2$.

Source: Karen J. Sacanamboy, Eric F. Bravo, and Jhon J. Bravo, *Perrin Squares
Which Are Again Perrin*, INTEGERS 25 (2025), Article A70, Theorem 2
(`integers-2025-A70-thm-2`). -/
public theorem perrinNeg_eq_pm_perrinSequence_sq :
    {nm : ℕ × ℕ | 0 < nm.1 ∧ 0 < nm.2 ∧
      (perrinNeg nm.1 = (perrinSequence nm.2 : ℤ) ^ 2 ∨
        perrinNeg nm.1 = -((perrinSequence nm.2 : ℤ) ^ 2))} =
      {(5, 2), (5, 4), (18, 5), (18, 6)} := by
  ext ⟨k, h⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hk, hh, hsol⟩
    obtain ⟨e, he, heq⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
        perrinNeg k = e * (perrinSequence h : ℤ) ^ 2 := by
      rcases hsol with hsol | hsol
      · exact ⟨1, Or.inl rfl, by rw [one_mul, hsol]⟩
      · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, hsol]⟩
    have := signed_pairs hk hh he heq
    omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

end MetaMathlibExt
