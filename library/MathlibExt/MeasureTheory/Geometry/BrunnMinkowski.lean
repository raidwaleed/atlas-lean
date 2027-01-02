/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import MathlibExt.MeasureTheory.Integral.PrekopaLeindler
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory

section

open MeasureTheory
open scoped Pointwise ENNReal

namespace MathlibExt.MeasureTheory.Geometry.BrunnMinkowskiWanted

/-- Translating `B` by a point of `A` stays inside the Minkowski sum. -/
private theorem bm_volume_le_volume_add {n : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    [BorelSpace (EuclideanSpace ℝ (Fin n))]
    (A B : Set (EuclideanSpace ℝ (Fin n)))
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ A) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) B ≤
      (volume : Measure (EuclideanSpace ℝ (Fin n))) (A + B) := by
  rw [← measure_vadd volume a B]
  exact measure_mono (Set.vadd_set_subset_add ha)

/-- `n`-th root representation of a finite nonzero `ℝ≥0∞` number. -/
private theorem bm_exists_ofReal_pow_eq (n : ℕ) (hn : 0 < n) (α : ℝ≥0∞)
    (h0 : α ≠ 0) (htop : α ≠ ⊤) :
    0 < Real.rpow α.toReal ((1 : ℝ) / (n : ℝ)) ∧
      α = ENNReal.ofReal ((Real.rpow α.toReal ((1 : ℝ) / (n : ℝ))) ^ n) ∧
      ENNReal.rpow α ((1 : ℝ) / (n : ℝ)) =
        ENNReal.ofReal (Real.rpow α.toReal ((1 : ℝ) / (n : ℝ))) := by
  have hTpos : 0 < α.toReal := ENNReal.toReal_pos h0 htop
  refine ⟨Real.rpow_pos_of_pos hTpos _, ?_, ?_⟩
  · rw [one_div, Real.rpow_eq_pow, Real.rpow_inv_natCast_pow hTpos.le hn.ne',
      ENNReal.ofReal_toReal htop]
  · rw [Real.rpow_eq_pow, ENNReal.toReal_rpow,
      ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by positivity) htop),
      ENNReal.rpow_eq_pow]

/-- Multiplicative Brunn–Minkowski from Prékopa–Leindler. -/
private theorem bm_volume_rpow_mul_le_of_convex_combination {n : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    [BorelSpace (EuclideanSpace ℝ (Fin n))]
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {K L M : Set (EuclideanSpace ℝ (Fin n))}
    (hK : MeasurableSet K) (hL : MeasurableSet L) (hM : MeasurableSet M)
    (hmem : ∀ x ∈ K, ∀ y ∈ L, (1 - t) • x + t • y ∈ M) :
    ENNReal.rpow ((volume : Measure (EuclideanSpace ℝ (Fin n))) K) (1 - t) *
        ENNReal.rpow ((volume : Measure (EuclideanSpace ℝ (Fin n))) L) t ≤
      (volume : Measure (EuclideanSpace ℝ (Fin n))) M := by
  have h1t : (0 : ℝ) < 1 - t := by linarith
  have hfgh : ∀ x y : EuclideanSpace ℝ (Fin n),
      ENNReal.rpow (K.indicator 1 x) (1 - t) *
          ENNReal.rpow (L.indicator 1 y) t ≤
        M.indicator 1 ((1 - t) • x + t • y) := by
    intro x y
    by_cases hx : x ∈ K
    · by_cases hy : y ∈ L
      · simp [hx, hy, hmem x hx y hy]
      · simp [hy, ht0]
    · simp [hx, h1t]
  simpa only [lintegral_indicator_one hK, lintegral_indicator_one hL,
    lintegral_indicator_one hM] using
    MathlibExt.MeasureTheory.Integral.PrekopaLeindlerWanted.prekopa_leindler ht0 ht1
      (measurable_one.indicator hK) (measurable_one.indicator hL)
      (measurable_one.indicator hM) hfgh

/-- Inverse dilation normalizes an `ofReal`-power volume. -/
private theorem bm_volume_inv_smul_eq_ofReal_pow {n : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    [BorelSpace (EuclideanSpace ℝ (Fin n))]
    (S : Set (EuclideanSpace ℝ (Fin n))) {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hS : (volume : Measure (EuclideanSpace ℝ (Fin n))) S =
      ENNReal.ofReal (c ^ n)) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (((c / d)⁻¹) • S) =
      ENNReal.ofReal (d ^ n) := by
  have hcd : (0 : ℝ) ≤ (c / d)⁻¹ := by positivity
  have hpow_nn : (0 : ℝ) ≤ ((c / d)⁻¹) ^ n := by positivity
  rw [Measure.addHaar_smul_of_nonneg _ hcd, finrank_euclideanSpace_fin, hS,
    ← ENNReal.ofReal_mul hpow_nn, inv_div, div_pow, div_mul_cancel₀ _ (pow_ne_zero n (ne_of_gt hc))]

/-- Core estimate: positive `ofReal`-power volumes add under Minkowski sum. -/
private theorem bm_ofReal_pow_add_le_volume_add {n : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    [BorelSpace (EuclideanSpace ℝ (Fin n))]
    {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsCompact A) (hB : IsCompact B)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hAvol : (volume : Measure (EuclideanSpace ℝ (Fin n))) A =
      ENNReal.ofReal (a ^ n))
    (hBvol : (volume : Measure (EuclideanSpace ℝ (Fin n))) B =
      ENNReal.ofReal (b ^ n)) :
    ENNReal.ofReal ((a + b) ^ n) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin n))) ((A + B)) := by
  have hab : (0 : ℝ) < a + b := by linarith
  set t : ℝ := b / (a + b) with htdef
  have ht0 : 0 < t := div_pos hb hab
  have ht1 : t < 1 := by rw [htdef, div_lt_one hab]; linarith
  have h1t : (0 : ℝ) < 1 - t := by linarith
  have h1t_eq : 1 - t = a / (a + b) := by
    rw [htdef]
    field_simp
    ring
  have h1t_ne : (1 : ℝ) - t ≠ 0 := ne_of_gt h1t
  have ht_ne : t ≠ 0 := ne_of_gt ht0
  have hKm : MeasurableSet ((1 - t)⁻¹ • A) :=
    (IsCompact.smul _ hA).measurableSet
  have hLm : MeasurableSet (t⁻¹ • B) :=
    (IsCompact.smul _ hB).measurableSet
  have hMm : MeasurableSet ((A + B)) :=
    (hA.add hB).measurableSet
  have hmem : ∀ x ∈ (1 - t)⁻¹ • A, ∀ y ∈ t⁻¹ • B,
      (1 - t) • x + t • y ∈ (A + B) := by
    intro x hx y hy
    have hAx : (1 - t) • x ∈ A := (Set.mem_inv_smul_set_iff₀ h1t_ne A x).mp hx
    have hBy : t • y ∈ B := (Set.mem_inv_smul_set_iff₀ ht_ne B y).mp hy
    exact Set.add_mem_add hAx hBy
  have hPL := bm_volume_rpow_mul_le_of_convex_combination ht0 ht1 hKm hLm hMm hmem
  have hKvol : (volume : Measure (EuclideanSpace ℝ (Fin n))) ((1 - t)⁻¹ • A) =
      ENNReal.ofReal ((a + b) ^ n) := by
    rw [h1t_eq]
    exact bm_volume_inv_smul_eq_ofReal_pow A ha hab hAvol
  have hLvol : (volume : Measure (EuclideanSpace ℝ (Fin n))) (t⁻¹ • B) =
      ENNReal.ofReal ((a + b) ^ n) := by
    rw [htdef]
    exact bm_volume_inv_smul_eq_ofReal_pow B hb hab hBvol
  have hc0 : ENNReal.ofReal ((a + b) ^ n) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos hab n)).ne'
  rwa [hKvol, hLvol, ENNReal.rpow_eq_pow, ENNReal.rpow_eq_pow,
    ← ENNReal.rpow_add _ _ hc0 ENNReal.ofReal_ne_top, sub_add_cancel, ENNReal.rpow_one] at hPL

/-- Brunn–Minkowski when both volumes are nonzero. -/
private theorem bm_brunn_minkowski_of_pos {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    [BorelSpace (EuclideanSpace ℝ (Fin n))]
    {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsCompact A) (hB : IsCompact B)
    (hA0 : (volume : Measure (EuclideanSpace ℝ (Fin n))) A ≠ 0)
    (hB0 : (volume : Measure (EuclideanSpace ℝ (Fin n))) B ≠ 0) :
    ENNReal.rpow ((volume : Measure (EuclideanSpace ℝ (Fin n))) ((A + B)))
        ((1 : ℝ) / (n : ℝ)) ≥
      ENNReal.rpow ((volume : Measure (EuclideanSpace ℝ (Fin n))) A)
        ((1 : ℝ) / (n : ℝ)) +
      ENNReal.rpow ((volume : Measure (EuclideanSpace ℝ (Fin n))) B)
        ((1 : ℝ) / (n : ℝ)) := by
  obtain ⟨hapos, hAeq, hArpow⟩ := bm_exists_ofReal_pow_eq n hn _ hA0 hA.measure_lt_top.ne
  obtain ⟨hbpos, hBeq, hBrpow⟩ := bm_exists_ofReal_pow_eq n hn _ hB0 hB.measure_lt_top.ne
  have hcore := bm_ofReal_pow_add_le_volume_add hA hB hapos hbpos hAeq hBeq
  rw [hArpow, hBrpow, ← ENNReal.ofReal_add hapos.le hbpos.le]
  rw [ENNReal.ofReal_pow (add_pos hapos hbpos).le, ← ENNReal.rpow_natCast] at hcore
  rw [one_div] at hcore ⊢
  exact (ENNReal.le_rpow_inv_iff (Nat.cast_pos.mpr hn)).mpr hcore

/-- Brunn–Minkowski when one volume vanishes. -/
private theorem bm_brunn_minkowski_of_volume_eq_zero {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    [BorelSpace (EuclideanSpace ℝ (Fin n))]
    {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (h0 : (volume : Measure (EuclideanSpace ℝ (Fin n))) A = 0 ∨
      (volume : Measure (EuclideanSpace ℝ (Fin n))) B = 0) :
    ENNReal.rpow ((volume : Measure (EuclideanSpace ℝ (Fin n))) ((A + B)))
        ((1 : ℝ) / (n : ℝ)) ≥
      ENNReal.rpow ((volume : Measure (EuclideanSpace ℝ (Fin n))) A)
        ((1 : ℝ) / (n : ℝ)) +
      ENNReal.rpow ((volume : Measure (EuclideanSpace ℝ (Fin n))) B)
        ((1 : ℝ) / (n : ℝ)) := by
  have hexp : (0 : ℝ) < (1 : ℝ) / (n : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hn)
  rcases h0 with hA0 | hB0
  · obtain ⟨a, ha⟩ := hAne
    rw [hA0, ENNReal.rpow_eq_pow 0, ENNReal.zero_rpow_of_pos hexp, zero_add]
    exact ENNReal.rpow_le_rpow (bm_volume_le_volume_add A B ha) hexp.le
  · obtain ⟨b, hb⟩ := hBne
    rw [hB0, ENNReal.rpow_eq_pow 0, ENNReal.zero_rpow_of_pos hexp, add_zero, add_comm A B]
    exact ENNReal.rpow_le_rpow (bm_volume_le_volume_add B A hb) hexp.le

end MathlibExt.MeasureTheory.Geometry.BrunnMinkowskiWanted

end

@[expose] public section

open MeasureTheory
open scoped Pointwise

namespace MathlibExt.MeasureTheory.Geometry.BrunnMinkowskiWanted

/--
**Brunn–Minkowski inequality.** Let $n \ge 1$, let $A$ and $B$ be nonempty compact subsets of
$\mathbb{R}^n$, let $A + B = \{a + b : a \in A,\ b \in B\}$ be their Minkowski sum, and let
$\mathrm{vol}$ denote Lebesgue measure on $\mathbb{R}^n$. Then

$$\mathrm{vol}(A + B)^{1/n} \ge \mathrm{vol}(A)^{1/n} + \mathrm{vol}(B)^{1/n}.$$

Proves `Wanted` entry `brunn_minkowski`.

Source: H. Brunn, Über Ovale und Eiflächen (1887); H. Minkowski, Geometrie der Zahlen (1896);
modern formulation R. J. Gardner, Bull. AMS 39 (2002), 355–406, DOI 10.1090/S0273-0979-02-00941-2.
-/
public theorem brunn_minkowski
    {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    [BorelSpace (EuclideanSpace ℝ (Fin n))]
    {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsCompact A) (hAne : A.Nonempty)
    (hB : IsCompact B) (hBne : B.Nonempty) :
    ENNReal.rpow ((volume : Measure (EuclideanSpace ℝ (Fin n))) ((A + B)))
        ((1 : ℝ) / (n : ℝ)) ≥
      ENNReal.rpow ((volume : Measure (EuclideanSpace ℝ (Fin n))) A)
        ((1 : ℝ) / (n : ℝ)) +
      ENNReal.rpow ((volume : Measure (EuclideanSpace ℝ (Fin n))) B)
        ((1 : ℝ) / (n : ℝ)) := by
  by_cases h : (volume : Measure (EuclideanSpace ℝ (Fin n))) A = 0 ∨
      (volume : Measure (EuclideanSpace ℝ (Fin n))) B = 0
  · exact bm_brunn_minkowski_of_volume_eq_zero hn hAne hBne h
  · rw [not_or] at h
    exact bm_brunn_minkowski_of_pos hn hA hB h.1 h.2

end MathlibExt.MeasureTheory.Geometry.BrunnMinkowskiWanted
