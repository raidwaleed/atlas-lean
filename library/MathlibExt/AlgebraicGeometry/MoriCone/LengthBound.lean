/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MoriCone.CurveDegrees
public import MathlibExt.AlgebraicGeometry.NumericalCurveCones

/-!
# 2. Shortening a curve

Two statements about curves are assumed in this chapter, and one follows from them. All three speak
of a line bundle `K` on `X`, the two assumptions also of a line bundle `H`; the first and the last
speak of a number `n`, the second of a factor `β`.

* `Splits K H n`: a curve of genus zero with `H·C > 0` and `-K·C > n + 1` has the same degree for
  every line bundle as a sum of at least two curves of genus zero with positive degree for `H`. The
  parts may be equal.
* `DominantBreak K H β`: for every line bundle `T` whose degree on each curve is at least that of
  `H`, and every curve `C` with `K·C < 0`, there is a curve `E` of genus zero with `T·E > 0` and
  `(-K·C)·(T·E) ≤ β·(T·C)`.
* The result, `length_bound`: for every integral combination `D` of line bundles which is
  nonnegative on all curves, and every curve `C` with `K·C < 0`, there is a curve `E` of genus zero
  with `0 < -K·E ≤ n + 1` and `(-K·C)·(D·E) ≤ (n + 1)·(D·C)`.

So the constant `β` of the assumption has become `n + 1`, `D` need not dominate `H` any more, and
`E` itself has small degree for `-K`. In the whole chapter `H` is ample and `X` is Noetherian over
an algebraically closed field, where this is not said.

**From dominating to nonnegative line bundles.** `DominantBreak.weakBreak` says that the second
statement gives `WeakBreak K H β`, when `β` is a natural number: for every line bundle `T` that is
nonnegative on all curves, and every curve `C` with `K·C < 0`, there is a curve `E` of genus zero
with `H·E > 0` and `(-K·C)·(T·E) ≤ β·(T·C)`. One applies `DominantBreak` to `H + mT` with a large
`m`; degrees are integers, so the contribution of `H` cannot spoil the inequality for `T` (`gap`).

**From some factor to `n + 1`.** Let `Splits K H n` hold, and `WeakBreak K H β` with some `β ≥ 0`.

1. A curve `E` of genus zero with `H·E > 0`, on which a nonnegative `T` is smaller than `b`, can be
   replaced by one with the same properties and `-K·E ≤ n + 1` (`short_of_small`): as long as
   `-K·E > n + 1`, split `E` and go on with a part, whose degree for `H` is smaller.
2. For a nonnegative `P` and a curve with `K < 0`, choose a rational `q ≥ 0` such that `P + qK` is
   still nonnegative on all curves, but `β·(P + qK) < -K` on some curve `B` with `K·B < 0`
   (`pencil`). Weak bend and break for `B`, applied to a multiple of `P + qK` without denominators,
   gives a curve `E` of genus zero with `H·E > 0` on which `P + qK` is less than `1`, and by step 1
   one with `-K·E ≤ n + 1` as well (`short_pencil`).
3. Take `P = H + M·D` with a large `M`. On `C` one has `P + qK ≥ 0`, which bounds `q` from above; on
   `E` one has `P + qK < 1`. As `H·E ≥ 1`, the latter gives `M·(D·E) < q·(-K·E)`. So `-K·E > 0`, and
   with `-K·E ≤ n + 1` this bounds `D·E`. The error is smaller than `1`, and
   `(-K·C)·(D·E) - (n + 1)·(D·C)` is an integer, so it is at most `0` (`bound`). This proves
   `length_bound`.

**Where `H` has to be ample.** It has nonnegative degree on every curve, which the choices `H + mT`
and `H + M·D` need. And it bounds all other degrees, so that `H·E > 0` whenever some line bundle has
positive degree on `E` (`exists_abs_curveDegrees_le`). That integral combinations of line bundles
are degrees of actual line bundles (`realize`) needs no ample line bundle.

The map of the whole proof stands in `MoriCone/ConeTheorem.lean`.
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.NumericalCurveCones
open MathlibExt.AlgebraicGeometry.ProjectiveLineSystems

universe u

@[expose] public noncomputable section

/-! ### Numerical reduction of bend and break -/

namespace MathlibExt.AlgebraicGeometry.MoriCone.Internal.LengthBound

open CurveDegrees

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (.of k))}

/- Weak bend and break with the factor `β` for line bundles `K` and `H`: for every line bundle `T`
of nonnegative degree on all curves and every curve `C` with `K · C < 0` there is a curve `E` of
genus zero with positive degree for `H` and `(-K · C) * (T · E) ≤ β * (T · C)`. The line bundle `H`
is not assumed to be ample, and the degree of `K` on `E` is not restricted. -/
def WeakBreak (K H : LineBundle X.left) (β : ℝ) : Prop :=
  ∀ T : LineBundle X.left, (∀ E : Curve X, 0 ≤ curveDegrees E T) →
    ∀ C : Curve X, curveDegrees C K < 0 →
    ∃ E : Curve X, genus E.source.hom = 0 ∧ 0 < curveDegrees E H ∧
      (-curveDegrees C K) * curveDegrees E T ≤ β * curveDegrees C T

/- The splitting condition for line bundles `K` and `H` and a number `n`: for every curve `C` of
genus zero on `X` with positive degree for `H` and `-K · C > n + 1`, there are at least two curves
of genus zero, not necessarily distinct, with positive degree for `H`, whose degrees for every line
bundle add up to the degree of `C`. The line bundle `H` is not assumed to be ample. -/
def Splits (K H : LineBundle X.left) (n : ℕ) : Prop :=
  ∀ C : Curve X, genus C.source.hom = 0 → 0 < curveDegrees C H →
    n + 1 < -curveDegrees C K → ∃ m : ℕ, 2 ≤ m ∧ ∃ E : Fin m → Curve X,
      (∀ j, genus (E j).source.hom = 0 ∧ 0 < curveDegrees (E j) H) ∧
      ∀ L, curveDegrees C L = ∑ j, curveDegrees (E j) L

/-- Let `P` and `K` be real-valued functions on a set such that `P` is nonnegative and `K` takes a
negative value, and let `β ≥ 0`. There is a rational number `q ≥ 0` such that `P + q * K` is
nonnegative and `β * (P x + q * K x) < -K x` for some `x` with `K x < 0`. -/
private theorem pencil {ι : Type*} (P K : ι → ℝ) (hP : ∀ x, 0 ≤ P x) (c : ι) (hc : K c < 0)
    {β : ℝ} (hβ : 0 ≤ β) :
    ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (∀ x, 0 ≤ P x + (q : ℝ) * K x) ∧
      ∃ x, K x < 0 ∧ β * (P x + (q : ℝ) * K x) < -K x := by
  let S : Set ℝ := {t | ∃ x, K x < 0 ∧ t = P x / (-K x)}
  have hs : S.Nonempty := ⟨_, c, hc, rfl⟩
  have h0 : 0 ∈ lowerBounds S := by
    rintro _ ⟨x, hx, rfl⟩
    exact div_nonneg (hP _) (neg_nonneg.mpr hx.le)
  let r := sInf S
  have hr : 0 ≤ r := le_csInf hs h0
  let δ := 1 / (β + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hq : ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ r ∧ r < (q : ℝ) + δ := by
    rcases hr.eq_or_lt with h | h
    · exact ⟨0, by simp, by simpa using hr, by simpa [← h] using hδ⟩
    obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (show max 0 (r - δ) < r from
      max_lt h (by linarith))
    exact ⟨q, ((le_max_left _ _).trans h₁.le), h₂.le, by
      have := (le_max_right _ _).trans_lt h₁
      linarith⟩
  obtain ⟨q, hq, hqr, hrq⟩ := hq
  refine ⟨q, hq, fun y ↦ ?_, ?_⟩
  · rcases le_or_gt 0 (K y) with h | h
    · exact add_nonneg (hP y) (mul_nonneg hq h)
    have ht : (q : ℝ) ≤ P y / (-K y) := hqr.trans (csInf_le ⟨0, h0⟩ ⟨y, h, rfl⟩)
    linarith [(le_div_iff₀ (by linarith : 0 < -K y)).mp ht]
  · obtain ⟨_, ⟨x, hx, rfl⟩, hx'⟩ := exists_lt_of_csInf_lt hs hrq
    have ht := (div_lt_iff₀ (by linarith : 0 < -K x)).mp hx'
    have ht' : (β + 1) * δ = 1 := mul_one_div_cancel (by linarith)
    have ht'' : β * δ < 1 := by linarith
    have hu : P x + (q : ℝ) * K x < δ * (-K x) := by linarith
    refine ⟨x, hx, (mul_le_mul_of_nonneg_left hu.le hβ).trans_lt ?_⟩
    rw [← mul_assoc]
    exact (mul_lt_mul_of_pos_right ht'' (neg_pos.mpr hx)).trans_eq (one_mul _)

omit [IsAlgClosed k] in
/-- If `H` has positive degree along `E` and larger degree along `C`, then the integer part of its
degree along `E` is smaller than that of its degree along `C`. -/
private theorem smaller (C E : Curve X) (H : LineBundle X.left) (h : 0 < curveDegrees E H)
    (h' : curveDegrees E H < curveDegrees C H) :
    ⌊curveDegrees E H⌋₊ < ⌊curveDegrees C H⌋₊ := by
  obtain ⟨d, hd⟩ := integral_degree C H
  rw [hd] at h' ⊢
  have hd' : 0 ≤ d := by exact_mod_cast (h.trans h').le
  rw [← Int.toNat_of_nonneg hd', Int.cast_natCast, Nat.floor_natCast]
  rw [← Int.toNat_of_nonneg hd', Int.cast_natCast] at h'
  exact (Nat.floor_lt h.le).mpr h'

/-- Assume the splitting condition for `K`, `H` and `n`, and let `T` be a line bundle of nonnegative
degree on all curves. If some curve of genus zero has positive degree for `H` and degree less than
`b` for `T`, then some curve `E` of genus zero with these properties satisfies `-K · E ≤ n + 1`. -/
private theorem short_of_small {K H : LineBundle X.left} {n : ℕ} (split : Splits (X := X) K H n)
    (T : LineBundle X.left) (hT : ∀ E : Curve X, 0 ≤ curveDegrees E T) (b : ℝ)
    (h : ∃ E : Curve X, genus E.source.hom = 0 ∧ 0 < curveDegrees E H ∧ curveDegrees E T < b) :
    ∃ E : Curve X, genus E.source.hom = 0 ∧ 0 < curveDegrees E H ∧ curveDegrees E T < b ∧
      -curveDegrees E K ≤ n + 1 := by
  classical
  let S : Set (Curve X) := {E | genus E.source.hom = 0 ∧ 0 < curveDegrees E H ∧
    curveDegrees E T < b}
  have hS : ∃ d : ℕ, ∃ E ∈ S, ⌊curveDegrees E H⌋₊ = d := by
    obtain ⟨E, he⟩ := h
    exact ⟨_, E, he, rfl⟩
  obtain ⟨C, ⟨hC, hH, hsmall⟩, hdeg⟩ := Nat.find_spec hS
  have hmin : ∀ E ∈ S, ⌊curveDegrees C H⌋₊ ≤ ⌊curveDegrees E H⌋₊ := fun E he ↦
    hdeg.le.trans (Nat.find_min' hS ⟨E, he, rfl⟩)
  refine ⟨C, hC, hH, hsmall, le_of_not_gt fun hgt ↦ ?_⟩
  obtain ⟨m, hm, E, he, hsum⟩ := split C hC hH hgt
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  have ht : curveDegrees (E i) T ≤ curveDegrees C T := by
    rw [hsum T]
    exact Finset.single_le_sum (fun l _ ↦ hT (E l)) (Finset.mem_univ i)
  have hu : curveDegrees (E i) H < curveDegrees C H := by
    rw [hsum H]
    exact Finset.single_lt_sum (f := fun l ↦ curveDegrees (E l) H)
      (Fin.ne_of_val_ne one_ne_zero : j ≠ i) (Finset.mem_univ i) (Finset.mem_univ j) (he j).2
      fun l _ _ ↦ (he l).2.le
  exact (smaller C (E i) H (he i).2 hu).not_ge
    (hmin (E i) ⟨(he i).1, (he i).2, ht.trans_lt hsmall⟩)

end MathlibExt.AlgebraicGeometry.MoriCone.Internal.LengthBound
end

public noncomputable section

/-! ### Bounded anticanonical degree from weak bend and break -/

namespace MathlibExt.AlgebraicGeometry.MoriCone.Internal.LengthBound

open CurveDegrees

open Finsupp (linearCombination)

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (.of k))}
  [IsNoetherian X.left] {K H : LineBundle X.left} (hH : IsAmpleLine H)
  {n : ℕ} {β : ℝ} (hβ : 0 ≤ β) (br : WeakBreak (X := X) K H β)
  (split : Splits (X := X) K H n)

omit [IsAlgClosed k] [_root_.AlgebraicGeometry.IsNoetherian X.left] in
private theorem realize_pencil (P : LineBundle X.left →₀ ℤ) (q : ℚ) :
    ∃ T : LineBundle X.left, ∀ E : Curve X,
      curveDegrees E T =
        q.den * (linearCombination ℤ (curveDegrees E) P + (q : ℝ) * curveDegrees E K) := by
  obtain ⟨T, hT⟩ := realize ((q.den : ℤ) • P + Finsupp.single K q.num)
  refine ⟨T, fun E ↦ ?_⟩
  have he : (q.num : ℝ) = q * q.den := by exact_mod_cast (Rat.mul_den_eq_num q).symm
  rw [hT, map_add, map_smul, Finsupp.linearCombination_single, zsmul_eq_mul, zsmul_eq_mul, he]
  push_cast
  ring

omit [_root_.AlgebraicGeometry.IsNoetherian X.left] in
include hβ br split in
private theorem short_pencil (P : LineBundle X.left →₀ ℤ)
    (hp : ∀ E : Curve X, 0 ≤ linearCombination ℤ (curveDegrees E) P)
    (C : Curve X) (hc : curveDegrees C K < 0) :
    ∃ q : ℝ, 0 ≤ q ∧ 0 ≤ linearCombination ℤ (curveDegrees C) P + q * curveDegrees C K ∧
      ∃ E : Curve X, genus E.source.hom = 0 ∧ 0 < curveDegrees E H ∧
        linearCombination ℤ (curveDegrees E) P + q * curveDegrees E K < 1 ∧
          -curveDegrees E K ≤ n + 1 := by
  obtain ⟨q, hq, hnef, A, hA, hratio⟩ := pencil (fun E ↦ linearCombination ℤ (curveDegrees E) P)
    (fun E ↦ curveDegrees E K) hp C hc hβ
  obtain ⟨T, hT⟩ := realize_pencil (K := K) P q
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have ht : ∀ E : Curve X, 0 ≤ curveDegrees E T := fun E ↦ by
    rw [hT]
    exact mul_nonneg hd.le (hnef E)
  obtain ⟨B, hb, hb', hB⟩ := br T ht A hA
  have hbT : curveDegrees B T < q.den := by
    apply lt_of_mul_lt_mul_left _ (neg_pos.mpr hA).le
    refine hB.trans_lt ?_
    rw [hT]
    linarith only [mul_lt_mul_of_pos_left hratio hd]
  obtain ⟨E, he, he', hE, heK⟩ := short_of_small split T ht q.den ⟨B, hb, hb', hbT⟩
  rw [hT] at hE
  exact ⟨q, hq, hnef C, E, he, he', lt_of_mul_lt_mul_left
    (hE.trans_eq (mul_one _).symm) hd.le, heK⟩

private theorem bound (n : ℕ) {p h d e u v M q : ℝ}
    (hp : 0 < p) (hM : 0 < M) (hbig : p + (n + 1) * h < M)
    (hq : 0 ≤ q) (hqc : q * p ≤ h + M * d) (hqe : v + M * e - q * u < 1)
    (hv : 1 ≤ v) (he : 0 ≤ e) (hu : u ≤ n + 1)
    (hi : ∃ z : ℤ, p * e - (n + 1) * d = z) : 0 < u ∧ p * e ≤ (n + 1) * d := by
  have he' : M * e < q * u := by linarith
  have hu' : 0 < u := pos_of_mul_pos_right ((mul_nonneg hM.le he).trans_lt he') hq
  have hlt : M * (p * e - (n + 1) * d) < M := by
    have hle := mul_le_mul_of_nonneg_left hu hq
    have h1 := mul_lt_mul_of_pos_left (he'.trans_le hle) hp
    have h2 := mul_le_mul_of_nonneg_left hqc (show 0 ≤ (n : ℝ) + 1 by positivity)
    linarith only [h1, h2, hbig, hp]
  obtain ⟨z, hz⟩ := hi
  rw [hz] at hlt
  have hz' : (z : ℝ) < 1 := lt_of_mul_lt_mul_left (hlt.trans_eq (mul_one _).symm) hM.le
  have hz'' : z < 1 := by exact_mod_cast hz'
  exact ⟨hu', sub_nonpos.mp (hz.trans_le (by exact_mod_cast (show z ≤ 0 by omega)))⟩

include hH hβ br split in
/- Let `H` be an ample line bundle on a Noetherian scheme over an algebraically closed field, and
assume `WeakBreak K H β` with `β ≥ 0` and `Splits K H n`. For every integral combination `D` of line
bundles that is nonnegative on all curves and every curve `C` with `K · C < 0` there is a curve `E`
of genus zero with `0 < -K · E ≤ n + 1` and `(-K · C) * (D · E) ≤ (n + 1) * (D · C)`. -/
theorem length_bound (D : LineBundle X.left →₀ ℤ)
    (hD : ∀ E : Curve X, 0 ≤ linearCombination ℤ (curveDegrees E) D)
    (C : Curve X) (hc : curveDegrees C K < 0) :
    ∃ E : Curve X, genus E.source.hom = 0 ∧ 0 < -curveDegrees E K ∧
      -curveDegrees E K ≤ n + 1 ∧
      (-curveDegrees C K) * linearCombination ℤ (curveDegrees E) D ≤
        (n + 1) * linearCombination ℤ (curveDegrees C) D := by
  obtain ⟨M, hM⟩ := exists_nat_gt (max 0 (-curveDegrees C K + (n + 1) * curveDegrees C H))
  have hm : (0 : ℝ) < M := (le_max_left _ _).trans_lt hM
  let P := Finsupp.single H (1 : ℤ) + (M : ℤ) • D
  have hP : ∀ E : Curve X, linearCombination ℤ (curveDegrees E) P =
      curveDegrees E H + M * linearCombination ℤ (curveDegrees E) D := fun E ↦ by
    rw [map_add, map_smul, Finsupp.linearCombination_single]
    simp
  have hp : ∀ E : Curve X, 0 ≤ linearCombination ℤ (curveDegrees E) P := fun E ↦ by
    rw [hP]
    exact add_nonneg ((exists_abs_curveDegrees_le H hH).1 E) (mul_nonneg hm.le (hD E))
  obtain ⟨q, hq, hqc, E, he, hH', hqe, hlen⟩ := short_pencil hβ br split P hp C hc
  rw [hP] at hqc hqe
  obtain ⟨L, hL⟩ := realize D
  have hi : ∃ z : ℤ, -curveDegrees C K * linearCombination ℤ (curveDegrees E) D -
      (n + 1) * linearCombination ℤ (curveDegrees C) D = z := by
    obtain ⟨p, hp⟩ := integral_degree C K
    obtain ⟨d, hd⟩ := integral_degree C L
    obtain ⟨e, he⟩ := integral_degree E L
    refine ⟨-p * e - (n + 1 : ℤ) * d, ?_⟩
    rw [← hL, ← hL, hp, hd, he]
    push_cast
    ring
  obtain ⟨h1, h2⟩ := bound n (neg_pos.mpr hc) hm ((le_max_right _ _).trans_lt hM) hq
    (by linarith only [hqc]) (by linarith only [hqe]) (positive_degree E H hH') (hD E) hlen hi
  exact ⟨E, he, h1, hlen, h2⟩

end MathlibExt.AlgebraicGeometry.MoriCone.Internal.LengthBound
end

@[expose] public noncomputable section

/-! ### Weak bend and break from line bundles that dominate an ample one -/

namespace MathlibExt.AlgebraicGeometry.MoriCone.Internal.LengthBound

open CurveDegrees

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (.of k))}
  {K H : LineBundle X.left}

/- Weak bend and break with the factor `β` for line bundles that dominate `H`: for every line bundle
`T` whose degree on every curve is at least that of `H` and every curve `C` with `K · C < 0` there
is a curve `E` of genus zero with positive degree for `T` and `(-K · C) * (T · E) ≤ β * (T · C)`. -/
def DominantBreak (K H : LineBundle X.left) (β : ℝ) : Prop :=
  ∀ T : LineBundle X.left, (∀ E : Curve X, curveDegrees E H ≤ curveDegrees E T) →
    ∀ C : Curve X, curveDegrees C K < 0 →
    ∃ E : Curve X, genus E.source.hom = 0 ∧ 0 < curveDegrees E T ∧
      (-curveDegrees C K) * curveDegrees E T ≤ β * curveDegrees C T

variable [IsNoetherian X.left] (hH : IsAmpleLine H)

omit [IsAlgClosed k] in
include hH in
private theorem dominates {C : Curve X} {L : LineBundle X.left}
    (hp : 0 < curveDegrees C L) : 0 < curveDegrees C H := by
  obtain ⟨b, hb, h⟩ := (exists_abs_curveDegrees_le H hH).2 L
  exact pos_of_mul_pos_right (hp.trans_le ((le_abs_self _).trans (h _))) hb

private theorem gap {p d e h v : ℝ} {B m : ℕ} (hm : B * h < (m : ℝ)) (hm0 : 0 < (m : ℝ))
    (hp : 0 < p) (hv : 0 ≤ v) (hi : ∃ z : ℤ, p * e - B * d = z)
    (h : p * (v + m * e) ≤ B * (h + m * d)) : p * e ≤ B * d := by
  obtain ⟨z, hz⟩ := hi
  have hz1 : (m : ℝ) * z < m := by
    rw [← hz]
    linarith only [hm, h, mul_nonneg hp.le hv]
  have hz2 : (z : ℝ) < 1 := lt_of_mul_lt_mul_left (hz1.trans_eq (mul_one _).symm) hm0.le
  have hz3 : z < 1 := by exact_mod_cast hz2
  exact sub_nonpos.mp (hz.trans_le (by exact_mod_cast (show z ≤ 0 by omega)))

include hH in
/- Let `H` be an ample line bundle on a Noetherian scheme over an algebraically closed field and let
`B` be a natural number. If `DominantBreak K H B` holds, then so does `WeakBreak K H B`. -/
theorem DominantBreak.weakBreak {B : ℕ} (h : DominantBreak (X := X) K H B) :
    WeakBreak (X := X) K H B := by
  intro T ht C hc
  have hn := (exists_abs_curveDegrees_le H hH).1
  obtain ⟨m, hm⟩ := exists_nat_gt (B * curveDegrees C H)
  have hm0 : 0 < (m : ℝ) := (mul_nonneg (Nat.cast_nonneg _) (hn C)).trans_lt hm
  let A := tensorLine H (powerLine T m)
  have ha (E : Curve X) : curveDegrees E A = curveDegrees E H + m * curveDegrees E T := by
    unfold A
    rw [curveDegrees_tensor, curveDegrees_power]
  have hl (E : Curve X) : curveDegrees E H ≤ curveDegrees E A := by
    rw [ha]; exact le_add_of_nonneg_right (mul_nonneg hm0.le (ht E))
  obtain ⟨E, he, hE, heq⟩ := h A hl C hc
  rw [ha, ha] at heq
  refine ⟨E, he, dominates hH hE, gap hm hm0 (neg_pos.mpr hc) (hn E) ?_ heq⟩
  obtain ⟨p, hp'⟩ := integral_degree C K
  obtain ⟨e, he'⟩ := integral_degree E T
  obtain ⟨d, hd⟩ := integral_degree C T
  exact ⟨-p * e - B * d, by rw [hp', he', hd]; push_cast; rfl⟩

end MathlibExt.AlgebraicGeometry.MoriCone.Internal.LengthBound
