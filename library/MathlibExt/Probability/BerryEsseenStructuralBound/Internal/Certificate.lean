/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseenModel
import MathlibExt.Probability.BerryEsseen.VanBeek.Large
import MathlibExt.Probability.BerryEsseenConstantXiaoLi2026UnverifiedUpperBoundHolds
import MathlibExt.Probability.BerryEsseenStructuralBound.Internal.Cell
import MathlibExt.Probability.BerryEsseenStructuralBound.Internal.SmallScale
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# The structural Berry–Esseen bound for third moments at least `1.772`

For a standardized law with third absolute moment `β ≥ 1.772` and a positive integer `n`, the
distribution function of the normalized sum differs from that of the standard normal law by at most
`0.34445 * (β + 0.489) / √n` (`cdf_error_le_of_thirdMoment_ge`).
-/

public section

open Real Set MeasureTheory ProbabilityTheory BerryEsseenModel
open BerryEsseenWanted.UpperBound4395.Internal

namespace BerryEsseenWanted.StructuralBound.Internal

variable {μ : Measure ℝ}

/-! ### Lists of rectangles -/

/- The check of the strip `al ≤ 10⁴ a ≤ ah`. The entries `(Hh, k)` of the list stand for rectangles
that follow each other in `H`, from `Hl` on. The last one has `Hh = 0` and no upper bound on `H`. -/
private def stripCheck (ws : List Row) (al ah : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => false
  | Hl, c :: cs => cellCheck ws al ah Hl c.1 c.2 &&
      (Nat.beq c.1 0 || (Nat.ble Hl c.1 && stripCheck ws al ah c.1 cs))

/- The check of a list of strips `(ah, cells)` that follow each other in `a`, from `al` to `lim`.
Each strip starts at `H = 2.772`. -/
private def coverCheck (ws : List Row) (lim : ℕ) : ℕ → List (ℕ × List (ℕ × ℕ)) → Bool
  | al, [] => Nat.ble lim al
  | al, s :: ss => Nat.ble al s.1 && stripCheck ws al s.1 27720 s.2 && coverCheck ws lim s.1 ss

private lemma stripCheck_sound {ws : List Row} (hW : RowsOK 800 ws)
    (h0 : ∀ i < 800, (rw' ws i).2.1 = 0) (h : IsStandardizedLaw μ) (n : ℕ+) {al ah : ℕ}
    (hal : 0 < al) (ha1 : (al : ℝ) / 10000 ≤ (thirdMoment μ + 1) / √(n.1 : ℝ))
    (ha2 : (thirdMoment μ + 1) / √(n.1 : ℝ) ≤ (ah : ℝ) / 10000) (x : ℝ) :
    ∀ {cs : List (ℕ × ℕ)} {Hl : ℕ}, 10000 ≤ Hl → (Hl : ℝ) / 10000 ≤ thirdMoment μ + 1 →
      stripCheck ws al ah Hl cs = true → |cdf (normalizedLaw μ n) x - normalCDF x| ≤
        34445 / 100000 * (thirdMoment μ + 489 / 1000) / √(n.1 : ℝ)
  | [], _, _, _, hc => by simp [stripCheck] at hc
  | c :: cs, Hl, hHl, hH, hc => by
    simp only [stripCheck, Bool.and_eq_true, Bool.or_eq_true] at hc
    obtain ⟨c1, c2 | ⟨c2, c3⟩⟩ := hc
    · exact cellCheck_sound hW h0 h n hal hHl c1 ha1 ha2 hH (Or.inl (Nat.eq_of_beq_eq_true c2)) x
    · rcases le_total (thirdMoment μ + 1) ((c.1 : ℝ) / 10000) with hq | hq
      · exact cellCheck_sound hW h0 h n hal hHl c1 ha1 ha2 hH (Or.inr hq) x
      · exact stripCheck_sound hW h0 h n hal ha1 ha2 x (hHl.trans (Nat.le_of_ble_eq_true c2)) hq c3

private lemma coverCheck_sound {ws : List Row} (hW : RowsOK 800 ws)
    (h0 : ∀ i < 800, (rw' ws i).2.1 = 0) (h : IsStandardizedLaw μ)
    (hβ : 443 / 250 ≤ thirdMoment μ) (n : ℕ+) (x : ℝ) {lim : ℕ} :
    ∀ {ss : List (ℕ × List (ℕ × ℕ))} {al : ℕ}, 0 < al →
      (al : ℝ) / 10000 ≤ (thirdMoment μ + 1) / √(n.1 : ℝ) → coverCheck ws lim al ss = true →
      |cdf (normalizedLaw μ n) x - normalCDF x| ≤
        34445 / 100000 * (thirdMoment μ + 489 / 1000) / √(n.1 : ℝ) ∨
      (lim : ℝ) / 10000 ≤ (thirdMoment μ + 1) / √(n.1 : ℝ)
  | [], al, _, ha1, hc => by
    have hl : (lim : ℝ) ≤ al := Nat.cast_le.2 (Nat.le_of_ble_eq_true hc)
    exact Or.inr (le_trans (by gcongr) ha1)
  | s :: ss, al, hal, ha1, hc => by
    simp only [coverCheck, Bool.and_eq_true] at hc
    obtain ⟨⟨c1, c2⟩, c3⟩ := hc
    rcases le_total ((thirdMoment μ + 1) / √(n.1 : ℝ)) ((s.1 : ℝ) / 10000) with hq | hq
    · exact Or.inl
        (stripCheck_sound hW h0 h n hal ha1 hq x (by norm_num) (by push_cast; linarith) c2)
    · exact coverCheck_sound hW h0 h hβ n x (hal.trans_le (Nat.le_of_ble_eq_true c1)) hq c3

/-! ### The checks -/

/- The six lists below hold 97 cells. They cover all pairs `(a, H)` with `1 / 10 ≤ a ≤ 2` and
`2.772 ≤ H`, where `a = (β + 1) / √n` and `H = β + 1`. -/

private theorem cover₁ : coverCheck gridE.rows 5820 1000 [
    (1100, [(0, 61)]), (1230, [(0, 68)]), (1390, [(0, 76)]), (1580, [(0, 85)]), (1800, [(0, 95)]),
    (2050, [(0, 106)]), (2340, [(0, 116)]), (2670, [(0, 128)]), (3030, [(0, 140)]),
    (3410, [(0, 152)]), (3810, [(0, 165)]), (4230, [(0, 177)]), (4650, [(0, 188)]),
    (5070, [(0, 200)]), (5460, [(0, 210)]), (5820, [(0, 220)])] = true := by
  decide +kernel

private theorem cover₂ : coverCheck gridE.rows 8660 5820 [
    (6150, [(0, 228)]), (6420, [(0, 235)]), (6660, [(0, 241)]), (7060, [(35200, 240), (0, 244)]),
    (7420, [(35200, 248), (0, 252)]), (7740, [(35300, 255), (0, 260)]),
    (8020, [(35600, 261), (0, 266)]), (8260, [(36200, 266), (0, 271)]),
    (8460, [(37300, 270), (0, 276)]), (8660, [(35600, 273), (0, 280)])] = true := by
  decide +kernel

private theorem cover₃ : coverCheck gridE.rows 9820 8660 [
    (8820, [(37000, 277), (0, 283)]), (8980, [(35900, 279), (0, 286)]),
    (9220, [(30900, 280), (41100, 284), (0, 288)]), (9420, [(31900, 284), (48900, 290), (0, 290)]),
    (9620, [(31300, 287), (44300, 293), (0, 296)]),
    (9820, [(30900, 290), (41600, 295), (0, 300)])] = true := by
  decide +kernel

private theorem cover₄ : coverCheck gridE.rows 11020 9820 [
    (10020, [(30500, 293), (39400, 298), (0, 304)]),
    (10220, [(30300, 296), (38400, 301), (0, 308)]),
    (10420, [(30200, 299), (37900, 304), (0, 311)]),
    (10620, [(30100, 302), (37700, 307), (0, 315)]),
    (10820, [(30200, 306), (38400, 311), (0, 318)]),
    (11020, [(30300, 309), (39400, 314), (0, 322)])] = true := by
  decide +kernel

private theorem cover₅ : coverCheck gridE.rows 12220 11020 [
    (11200, [(31300, 312), (48000, 320), (0, 323)]),
    (11440, [(29700, 314), (36100, 319), (0, 328)]),
    (11680, [(30200, 318), (39700, 324), (0, 332)]),
    (11920, [(31000, 322), (47400, 330), (0, 335)]),
    (12220, [(30100, 325), (39800, 331), (0, 340)])] = true := by
  decide +kernel

private theorem cover₆ : coverCheck gridE.rows 20000 12220 [
    (12460, [(33600, 331), (0, 344)]), (12760, [(33100, 334), (0, 347)]),
    (13130, [(32900, 338), (0, 352)]), (13550, [(34800, 344), (0, 358)]),
    (14180, [(32200, 349), (0, 363)]), (14530, [(0, 365)]), (15020, [(0, 369)]),
    (15820, [(0, 376)]), (17200, [(0, 386)]), (20000, [(0, 400)])] = true := by
  decide +kernel

private theorem remote_ok :
    ((gridE.rows.drop 75).take 680).all (fun w => Nat.ble 110000000000 w.2.2.1) = true := by
  decide +kernel

private lemma remote_rows (i : ℕ) (h1 : 75 ≤ i) (h2 : i < 755) :
    110000000000 ≤ (rw' gridE.rows i).2.2.1 := by
  have hj : i - 75 < (gridE.rows.drop 75).length := by rw [List.length_drop, kv6]; omega
  refine Nat.le_of_ble_eq_true (List.all_eq_true.mp remote_ok _ ?_)
  refine List.mem_take_iff_getElem.mpr ⟨i - 75, lt_min (by omega) hj, ?_⟩
  have e := rw'_drop (ws := gridE.rows) (k := 75) (i := i - 75)
  rw [Nat.add_sub_of_le h1] at e
  simpa only [rw', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    using e

private lemma const_rows (i : ℕ) (hi : i < 800) : (rw' gridE.rows i).2.1 = 0 := by
  have hm : rw' gridE.rows i ∈ gridE.rows := by
    unfold rw'
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [kv6]; exact hi)]
    exact List.getElem_mem _
  exact Nat.eq_of_beq_eq_true (List.all_eq_true.1 kv7 _ hm)

lemma cdf_error_le_of_thirdMoment_ge (h : IsStandardizedLaw μ) (hβ : 443 / 250 ≤ thirdMoment μ)
    (n : ℕ+) (x : ℝ) : |cdf (normalizedLaw μ n) x - normalCDF x| ≤
      34445 / 100000 * (thirdMoment μ + 489 / 1000) / √(n.1 : ℝ) := by
  have hr : 0 < √(n.1 : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast n.2)
  have hW : RowsOK 800 gridE.rows := rowsOK_of_chk kv1 (by norm_num) kv6 kv4
  rcases le_or_gt ((thirdMoment μ + 1) / √(n.1 : ℝ)) (1 / 10) with ha | ha
  · exact cdf_error_le_of_small (kappa_majorant kv1) hW const_rows remote_rows h hβ n ha x
  have cover := fun {lim al ss} => coverCheck_sound hW const_rows h hβ n x (lim := lim) (al := al)
    (ss := ss)
  obtain hb | a₁ := cover (by norm_num) (by push_cast; linarith) cover₁
  · exact hb
  obtain hb | a₂ := cover (by norm_num) a₁ cover₂
  · exact hb
  obtain hb | a₃ := cover (by norm_num) a₂ cover₃
  · exact hb
  obtain hb | a₄ := cover (by norm_num) a₃ cover₄
  · exact hb
  obtain hb | a₅ := cover (by norm_num) a₄ cover₅
  · exact hb
  obtain hb | a₆ := cover (by norm_num) a₅ cover₆
  · exact hb
  refine (BerryEsseen.VanBeek.cdf_error_le (BerryEsseen.VanBeek.standardized_sum h n) x).trans ?_
  push_cast at a₆
  rw [le_div_iff₀ hr] at a₆ ⊢
  linarith

end BerryEsseenWanted.StructuralBound.Internal
