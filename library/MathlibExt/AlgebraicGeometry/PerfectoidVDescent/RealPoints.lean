/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Real points of a ring with a distinguished subring and a pseudo-uniformizer

Let `D` be a subring of a commutative ring `A` and let `t : A`. The set `realPoints D t` consists of
the valuations of `A` with nonnegative real values which are at most `1` on `D` and take the value
`1 / 2` at `t`.

* `exists_real_valuation` coarsens a valuation of arbitrary rank to a real one, when `t` has nonzero
  value less than `1` and every element has value at most `1` after multiplication by some power of
  `t`.
* `exists_valuationSubring_of_not_isIntegral` separates an element which is not integral over `D`
  from `D` by a valuation subring of a field.
* `isIntegral_of_realPoints` and `sq_mul_mem_of_realPoints` bound the elements which have value at
  most `1` at every real point.
-/

@[expose] public section

open NNReal

namespace MathlibExt.AlgebraicGeometry.PerfectoidVDescent

/-- If `a < b` are nonnegative real numbers, then there is a rational number `q` with
`a < (1 / 2) ^ q` and `(1 / 2) ^ q < b`. -/
theorem exists_rat_rpow_btwn {a b : ℝ≥0} (hab : a < b) :
    ∃ q : ℚ, a < (1 / 2 : ℝ≥0) ^ (q : ℝ) ∧ (1 / 2 : ℝ≥0) ^ (q : ℝ) < b := by
  have hb : 0 < b := lt_of_le_of_lt zero_le hab
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  have hc : 0 < c := lt_of_le_of_lt zero_le hac
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (Real.logb_lt_logb_of_base_lt_one hhalf hhalf1 hc hcb)
  refine ⟨q, hac.trans ?_, ?_⟩ <;> rw [← NNReal.coe_lt_coe, NNReal.coe_rpow]
  · simpa using (Real.lt_logb_iff_rpow_lt_of_base_lt_one hhalf hhalf1 hc).1 hq2
  · simpa using (Real.logb_lt_iff_lt_rpow_of_base_lt_one hhalf hhalf1 hb).1 hq1

section Exponents
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-- The rational exponents `q = m / n` with `γ ^ n ≤ τ ^ m`. -/
private def exponents (τ γ : Γ) : Set ℚ := {q | γ ^ q.den ≤ τ ^ q.num}

/-- If `n ≠ 0` and `q * n = m`, then `q` is an exponent if and only if `γ ^ n ≤ τ ^ m`. -/
private theorem mem_exponents_iff {τ γ : Γ} {q : ℚ} {n : ℕ} {m : ℤ} (hn : n ≠ 0)
    (h : q * n = m) : q ∈ exponents τ γ ↔ γ ^ n ≤ τ ^ m := by
  have hcross : q.num * n = m * q.den := by
    have : (q.num : ℚ) * n = m * q.den := by rw [← h, ← q.mul_den_eq_num]; ring
    exact_mod_cast this
  change γ ^ q.den ≤ τ ^ q.num ↔ _
  rw [← pow_le_pow_iff_left₀ zero_le zero_le hn, ← pow_mul, mul_comm q.den, pow_mul,
    ← zpow_natCast (τ ^ q.num), ← zpow_mul, hcross, zpow_mul, zpow_natCast,
    pow_le_pow_iff_left₀ zero_le zero_le q.den_nz]

/-- If `τ ≠ 0`, then the sum of an exponent of `γ` and an exponent of `δ` is an exponent of `γ * δ`,
and the sum of a rational number which is not an exponent of `γ` and one which is not an exponent of
`δ` is not an exponent of `γ * δ`. -/
private theorem add_exponents {τ γ δ : Γ} (hτ : τ ≠ 0) (q r : ℚ) :
    (q ∈ exponents τ γ → r ∈ exponents τ δ → q + r ∈ exponents τ (γ * δ)) ∧
      (q ∉ exponents τ γ → r ∉ exponents τ δ → q + r ∉ exponents τ (γ * δ)) := by
  have hn := mul_ne_zero q.den_nz r.den_nz
  have hq : q * (q.den * r.den : ℕ) = (q.num * r.den : ℤ) := by
    push_cast; rw [← mul_assoc, q.mul_den_eq_num]
  have hr : r * (q.den * r.den : ℕ) = (r.num * q.den : ℤ) := by
    push_cast; rw [mul_left_comm, r.mul_den_eq_num, mul_comm]
  rw [mem_exponents_iff hn hq, mem_exponents_iff hn hr,
    mem_exponents_iff hn (by rw [add_mul, hq, hr, Int.cast_add]), mul_pow, zpow_add₀ hτ,
    not_le, not_le, not_le]
  exact ⟨mul_le_mul', fun h1 h2 ↦ mul_lt_mul'' h1 h2 zero_le zero_le⟩

/-- If `0 < τ < 1`, then the exponents of `τ ^ k` are the rational numbers at most `k`. -/
private theorem mem_exponents_pow {τ : Γ} (hτ : τ ≠ 0) (hτ1 : τ < 1) (k : ℕ) (q : ℚ) :
    q ∈ exponents τ (τ ^ k) ↔ q ≤ k := by
  change (τ ^ k) ^ q.den ≤ τ ^ q.num ↔ _
  rw [← pow_mul, ← zpow_natCast, zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 hτ) hτ1,
    Rat.le_iff]
  simp

/-- The real number attached to `γ` when `τ` is given absolute value `1 / 2`. -/
private noncomputable def realValue (τ γ : Γ) : ℝ≥0 :=
  sInf ((fun q : ℚ ↦ (1 / 2 : ℝ≥0) ^ (q : ℝ)) '' exponents τ γ)

private theorem realValue_le {τ γ : Γ} {q : ℚ} (hq : q ∈ exponents τ γ) :
    realValue τ γ ≤ (1 / 2 : ℝ≥0) ^ (q : ℝ) :=
  csInf_le (OrderBot.bddBelow _) ⟨q, hq, rfl⟩

/-- If `γ` has an exponent and all its exponents are at most `q`, then its real value is at least
`(1 / 2) ^ q`. -/
private theorem le_realValue {τ γ : Γ} (hne : (exponents τ γ).Nonempty) {q : ℚ}
    (h : ∀ r ∈ exponents τ γ, r ≤ q) : (1 / 2 : ℝ≥0) ^ (q : ℝ) ≤ realValue τ γ := by
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨r, hr, rfl⟩
  exact NNReal.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by exact_mod_cast h r hr)

private theorem realValue_mono {τ γ δ : Γ} (h : γ ≤ δ) (hne : (exponents τ δ).Nonempty) :
    realValue τ γ ≤ realValue τ δ :=
  csInf_le_csInf (OrderBot.bddBelow _) (hne.image _)
    (Set.image_mono fun _ hq ↦ (pow_le_pow_left' h _).trans hq)

private theorem realValue_mul {τ γ δ : Γ} (hτ : τ ≠ 0) (hτ1 : τ < 1)
    (hγ : (exponents τ γ).Nonempty) (hδ : (exponents τ δ).Nonempty) :
    realValue τ (γ * δ) = realValue τ γ * realValue τ δ := by
  have hadd (q r : ℚ) :
      (1 / 2 : ℝ≥0) ^ ((q + r : ℚ) : ℝ) = (1 / 2) ^ (q : ℝ) * (1 / 2) ^ (r : ℝ) := by
    rw [Rat.cast_add, NNReal.rpow_add (by norm_num)]
  apply le_antisymm
  · have : Nonempty (exponents τ γ) := hγ.to_subtype
    have : Nonempty (exponents τ δ) := hδ.to_subtype
    change _ ≤ sInf _ * sInf _
    rw [sInf_image', sInf_image']
    refine NNReal.le_iInf_mul fun q ↦ NNReal.le_mul_iInf fun r ↦ ?_
    rw [← hadd]
    exact realValue_le ((add_exponents hτ _ _).1 q.2 r.2)
  · by_contra! hlt
    have hδ0 := pos_of_mul_pos_right (zero_le.trans_lt hlt) zero_le
    obtain ⟨q, hq1, hq2⟩ := exists_rat_rpow_btwn ((div_lt_iff₀ hδ0).2 hlt)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_rpow_btwn ((div_lt_comm₀ hδ0 (by positivity)).1 hq1)
    rw [div_lt_iff₀' (by positivity), ← hadd] at hr1
    have hqr := (add_exponents hτ q r).2 (fun h ↦ (realValue_le h).not_gt hq2)
      fun h ↦ (realValue_le h).not_gt hr2
    have hne : (exponents τ (γ * δ)).Nonempty :=
      let ⟨_, h1⟩ := hγ; let ⟨_, h2⟩ := hδ; ⟨_, (add_exponents hτ _ _).1 h1 h2⟩
    refine hr1.not_ge (le_realValue hne fun s hs ↦ not_lt.1 fun h ↦ hqr ?_)
    have hs' := (mem_exponents_pow hτ hτ1 0 (q + r - s)).2 (by simpa using h.le)
    simpa using (add_exponents hτ _ _).1 hs hs'

/-- If `0 < τ < 1`, then the real value of `τ ^ k` is `(1 / 2) ^ k`. -/
private theorem realValue_pow {τ : Γ} (hτ : τ ≠ 0) (hτ1 : τ < 1) (k : ℕ) :
    realValue τ (τ ^ k) = (1 / 2) ^ k := by
  have hk := (mem_exponents_pow hτ hτ1 k k).2 le_rfl
  rw [← NNReal.rpow_natCast, ← Rat.cast_natCast]
  exact (realValue_le hk).antisymm
    (le_realValue ⟨_, hk⟩ fun q hq ↦ (mem_exponents_pow hτ hτ1 k q).1 hq)

private theorem realValue_zero (τ : Γ) : realValue τ 0 = 0 := by
  by_contra hne
  obtain ⟨q, -, hq⟩ := exists_rat_rpow_btwn (pos_iff_ne_zero.2 hne)
  exact (realValue_le (by simp [exponents])).not_gt hq

/-- If `τ ≠ 0` and `τ ^ m * γ ≤ 1` for some natural number `m`, then `γ` has an exponent. -/
private theorem exponents_nonempty {τ γ : Γ} (hτ : τ ≠ 0) {m : ℕ} (h : τ ^ m * γ ≤ 1) :
    (exponents τ γ).Nonempty := by
  refine ⟨-m, (mem_exponents_iff (m := -m) one_ne_zero (by simp)).2 ?_⟩
  rwa [pow_one, zpow_neg, zpow_natCast, ← one_div, le_div_iff₀' (zero_lt_iff.2 (pow_ne_zero _ hτ))]

end Exponents

section Valuation
variable {A Γ : Type*} [CommRing A] [LinearOrderedCommGroupWithZero Γ]

/-- Let `v` be a valuation on a commutative ring `A` and let `t : A` satisfy `v t ≠ 0` and
`v t < 1`. Suppose that for every `a : A` there is a natural number `m` with `v (t ^ m * a) ≤ 1`.
Then there is a valuation `w` on `A` with nonnegative real values such that `w t = 1 / 2` and
`w a ≤ w b` whenever `v a ≤ v b`. -/
theorem exists_real_valuation (v : Valuation A Γ) (t : A) (h0 : v t ≠ 0) (h1 : v t < 1)
    (hb : ∀ a, ∃ m : ℕ, v (t ^ m * a) ≤ 1) :
    ∃ w : Valuation A ℝ≥0, w t = 1 / 2 ∧ ∀ a b, v a ≤ v b → w a ≤ w b := by
  have hne : ∀ a, (exponents (v t) (v a)).Nonempty := fun a ↦ by
    obtain ⟨m, hm⟩ := hb a
    rw [map_mul, map_pow] at hm
    exact exponents_nonempty h0 hm
  have hmono : ∀ a b, v a ≤ v b → realValue (v t) (v a) ≤ realValue (v t) (v b) :=
    fun a b h ↦ realValue_mono h (hne b)
  refine ⟨⟨⟨⟨fun a ↦ realValue (v t) (v a), ?_⟩, ?_, ?_⟩, ?_⟩, ?_, hmono⟩
  · simp [realValue_zero]
  · simpa using realValue_pow h0 h1 0
  · intro a b
    simp only [map_mul]
    exact realValue_mul h0 h1 (hne a) (hne b)
  · intro a b
    rcases le_max_iff.1 (v.map_add a b) with h | h
    · exact (hmono _ _ h).trans (le_max_left _ _)
    · exact (hmono _ _ h).trans (le_max_right _ _)
  · simpa using realValue_pow h0 h1 1

private theorem half_rpow_pow_den (q : ℚ) :
    ((1 / 2 : ℝ≥0) ^ (q : ℝ)) ^ q.den * (1 / 2 : ℝ≥0) ^ (-q.num).toNat =
      (1 / 2 : ℝ≥0) ^ q.num.toNat := by
  simp_rw [← NNReal.rpow_natCast]
  rw [← NNReal.rpow_mul, ← NNReal.rpow_add (by norm_num)]
  congr 1
  have h : q * q.den + (-q.num).toNat = q.num.toNat := by
    rw [q.mul_den_eq_num]
    exact_mod_cast (by omega : q.num + (-q.num).toNat = q.num.toNat)
  exact_mod_cast h

/-- Let `v` be a valuation with nonnegative real values on a commutative ring, let `t` be an element
with `v t = 1 / 2`, and let `q` be a rational number with numerator `m` and denominator `n` in
lowest terms, where `n > 0`. Then `v a ≤ (1 / 2) ^ q` if and only if
`v (a ^ n * t ^ (-m).toNat) ≤ v (t ^ m.toNat)`, for every element `a`. Here `k.toNat` is `k` for an
integer `k ≥ 0` and `0` for `k < 0`. -/
theorem le_rpow_iff {v : Valuation A ℝ≥0} {t : A} (hv : v t = 1 / 2) (a : A) (q : ℚ) :
    v a ≤ (1 / 2 : ℝ≥0) ^ (q : ℝ) ↔ v (a ^ q.den * t ^ (-q.num).toNat) ≤ v (t ^ q.num.toNat) := by
  rw [map_mul, map_pow, map_pow, map_pow, hv, ← half_rpow_pow_den,
    mul_le_mul_iff_left₀ (by positivity), pow_le_pow_iff_left₀ zero_le zero_le q.den_nz]

/-- Let `v` be a valuation with nonnegative real values on a commutative ring, let `t` be an element
with `v t = 1 / 2`, and let `q` be a rational number with numerator `m` and denominator `n` in
lowest terms, where `n > 0`. Then `(1 / 2) ^ q ≤ v a` if and only if
`v (t ^ m.toNat) ≤ v (a ^ n * t ^ (-m).toNat)`, for every element `a`. Here `k.toNat` is `k` for an
integer `k ≥ 0` and `0` for `k < 0`. -/
theorem rpow_le_iff {v : Valuation A ℝ≥0} {t : A} (hv : v t = 1 / 2) (a : A) (q : ℚ) :
    (1 / 2 : ℝ≥0) ^ (q : ℝ) ≤ v a ↔ v (t ^ q.num.toNat) ≤ v (a ^ q.den * t ^ (-q.num).toNat) := by
  rw [map_mul, map_pow, map_pow, map_pow, hv, ← half_rpow_pow_den,
    mul_le_mul_iff_left₀ (by positivity), pow_le_pow_iff_left₀ zero_le zero_le q.den_nz]

/-- Let `v` and `w` be valuations with nonnegative real values on a commutative ring, and let `t` be
an element with `v t = w t = 1 / 2`. If `w a ≤ w b` whenever `v a ≤ v b`, then `w = v`. -/
theorem eq_of_mono {v w : Valuation A ℝ≥0} {t : A} (hv : v t = 1 / 2) (hw : w t = 1 / 2)
    (h : ∀ a b, v a ≤ v b → w a ≤ w b) : w = v := by
  ext1 a
  apply le_antisymm
  · by_contra hlt
    obtain ⟨q, hq1, hq2⟩ := exists_rat_rpow_btwn (not_le.1 hlt)
    exact absurd ((le_rpow_iff hw a q).2 (h _ _ ((le_rpow_iff hv a q).1 hq1.le))) (not_le.2 hq2)
  · by_contra hlt
    obtain ⟨q, hq1, hq2⟩ := exists_rat_rpow_btwn (not_le.1 hlt)
    exact absurd ((rpow_le_iff hw a q).2 (h _ _ ((rpow_le_iff hv a q).1 hq2.le))) (not_le.2 hq1)

end Valuation

/-! ### Elements bounded by one at every real point -/

section Bounded
universe u
variable {A : Type u} [CommRing A]

/-- If an element `x` of a commutative ring `A` is not integral over a subring `D`, then there are a
field `K`, a ring homomorphism `φ : A →+* K` and a valuation subring of `K` which contains `φ d` for
every `d ∈ D` but does not contain `φ x`. -/
theorem exists_valuationSubring_of_not_isIntegral (D : Subring A) (x : A)
    (hx : ¬ IsIntegral D x) :
    ∃ (K : Type u) (_ : Field K) (φ : A →+* K) (V : ValuationSubring K),
      (∀ d ∈ D, φ d ∈ V) ∧ φ x ∉ V := by
  let S : Submonoid A :=
    { carrier := {a | ∃ P : Polynomial D, P.Monic ∧ Polynomial.aeval x P = a}
      one_mem' := ⟨1, Polynomial.monic_one, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
        exact ⟨P * Q, hP.mul hQ, by simp⟩ }
  obtain ⟨Q, hQ, -, hdisj⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal A) S (by
    rw [Submodule.bot_coe, Set.disjoint_singleton_left]
    exact hx)
  let K := FractionRing (A ⧸ Q)
  have hR : IsIntegrallyClosedIn (integralClosure D K).toSubring K :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure D K) K)
  have hxR : algebraMap A K x ∉ (integralClosure D K).toSubring := by
    rintro ⟨P, hP, hPx⟩
    rw [← Polynomial.aeval_def, Polynomial.aeval_algebraMap_apply,
      IsScalarTower.algebraMap_apply A (A ⧸ Q) K] at hPx
    exact Set.disjoint_left.1 hdisj (Ideal.Quotient.eq_zero_iff_mem.1
      ((FaithfulSMul.algebraMap_eq_zero_iff (A ⧸ Q) K).1 hPx)) ⟨P, hP, rfl⟩
  obtain ⟨V, hV, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxR
  exact ⟨K, inferInstance, algebraMap A K, V,
    fun d hd ↦ hV (isIntegral_algebraMap (R := D) (x := ⟨d, hd⟩)), hxV⟩

/-- The set of valuations on `A` with nonnegative real values which are at most `1` on the subring
`D` and equal to `1 / 2` at `t`. -/
def realPoints (D : Subring A) (t : A) : Set (Valuation A ℝ≥0) :=
  {v | (∀ d ∈ D, v d ≤ 1) ∧ v t = 1 / 2}

/-- Let `D` be a subring of a commutative ring `A` and let `t` be a unit of `A` such that every
element of `A` lies in `D` after multiplication by some power of `t`. If `w x ≤ 1` for every
`w ∈ realPoints D t`, then `t * x` is integral over `D`. -/
theorem isIntegral_of_realPoints {D : Subring A} {t : A} (htu : IsUnit t)
    (hb : ∀ a, ∃ m : ℕ, t ^ m * a ∈ D) {x : A} (hx : ∀ w ∈ realPoints D t, w x ≤ 1) :
    IsIntegral D (t * x) := by
  by_contra hint
  obtain ⟨K, _, φ, V, hV, hxV⟩ := exists_valuationSubring_of_not_isIntegral D (t * x) hint
  let v : Valuation A V.ValueGroup := V.valuation.comap φ
  have hv : ∀ a, v a ≤ 1 ↔ φ a ∈ V := fun a ↦ V.valuation_le_one_iff _
  have h0 : v t ≠ 0 := (htu.map v).ne_zero
  have hvx : 1 < v t * v x := by
    rw [← map_mul, ← not_le, hv]
    exact hxV
  have hb' : ∀ a, ∃ m : ℕ, v (t ^ m * a) ≤ 1 := fun a ↦ by
    obtain ⟨m, hm⟩ := hb a
    exact ⟨m, (hv _).2 (hV _ hm)⟩
  have h1 : v t < 1 := by
    by_contra hle
    rw [not_lt] at hle
    obtain ⟨m, hm⟩ := hb' (t * x)
    rw [map_mul, map_mul, map_pow] at hm
    exact absurd hm (not_le.2 (lt_of_lt_of_le hvx (le_mul_of_one_le_left' (one_le_pow₀ hle))))
  obtain ⟨w, hwt, hw⟩ := exists_real_valuation v t h0 h1 hb'
  have hwD : w ∈ realPoints D t := by
    refine ⟨fun d hd ↦ ?_, hwt⟩
    have := hw d 1 (by rw [map_one, hv]; exact hV d hd)
    rwa [map_one] at this
  have h2 := hw 1 (t * x) (by rw [map_one, map_mul]; exact hvx.le)
  rw [map_one, map_mul, hwt] at h2
  exact (h2.trans (mul_le_of_le_one_right' (hx w hwD))).not_gt (NNReal.half_lt_self one_ne_zero)

/-- Let `D` be a subring of a commutative ring `A`, and let `t ∈ D` be such that every element of
`A` lies in `D` after multiplication by some power of `t`. If `y : A` is integral over `D`, then
there is a natural number `m` with `t ^ m * y ^ n ∈ D` for every natural number `n`. -/
theorem exists_pow_mul_mem_of_isIntegral {D : Subring A} {t : A}
    (ht : t ∈ D) (hb : ∀ a, ∃ m : ℕ, t ^ m * a ∈ D) {y : A} (hy : IsIntegral D y) :
    ∃ m : ℕ, ∀ n : ℕ, t ^ m * y ^ n ∈ D := by
  obtain ⟨s, hs⟩ := hy.fg_adjoin_singleton
  choose f hf using hb
  have hle : Submodule.span D (s : Set A) ≤
      (1 : Submodule D A).comap (LinearMap.mulLeft D (t ^ s.sup f)) := by
    refine Submodule.span_le.2 fun z hz ↦ Submodule.mem_one.2 ⟨⟨t ^ s.sup f * z, ?_⟩, rfl⟩
    rw [← Nat.sub_add_cancel (Finset.le_sup hz), pow_add, mul_assoc]
    exact D.mul_mem (D.pow_mem ht _) (hf z)
  refine ⟨s.sup f, fun n ↦ ?_⟩
  have hyn : y ^ n ∈ Submodule.span D (s : Set A) := by
    rw [hs]
    exact pow_mem (Algebra.self_mem_adjoin_singleton D y) n
  obtain ⟨d, hd⟩ := Submodule.mem_one.1 (hle hyn)
  rw [← LinearMap.mulLeft_apply D, ← hd]
  exact d.2

/-- Let `p > 1` be a natural number, let `D` be a subring of a commutative ring which contains `a`
whenever it contains `a ^ p`, and let `t ∈ D`. If `m` is a natural number with `t ^ m * y ^ n ∈ D`
for every natural number `n`, then `t * y ∈ D`. -/
theorem mul_mem_of_forall_pow {D : Subring A} {t y : A} {p : ℕ} (hp : 1 < p)
    (hroot : ∀ a, a ^ p ∈ D → a ∈ D) (ht : t ∈ D) {m : ℕ} (h : ∀ n : ℕ, t ^ m * y ^ n ∈ D) :
    t * y ∈ D := by
  have hroot' : ∀ (k : ℕ) (a : A), a ^ p ^ k ∈ D → a ∈ D := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => exact fun a ha ↦ ih a (hroot _ (by rwa [← pow_mul, ← pow_succ]))
  apply hroot' m
  rw [mul_pow, ← Nat.sub_add_cancel (Nat.lt_pow_self hp).le, pow_add, mul_assoc,
    Nat.sub_add_cancel (Nat.lt_pow_self hp).le]
  exact D.mul_mem (D.pow_mem ht _) (h _)

/-- Let `D` be a subring of a commutative ring `A` which, for some natural number `p > 1`, contains
`a` whenever it contains `a ^ p`. Let `t ∈ D` be a unit of `A` such that every element of `A` lies
in `D` after multiplication by some power of `t`. If `w x ≤ 1` for every `w ∈ realPoints D t`, then
`t ^ 2 * x ∈ D`. -/
theorem sq_mul_mem_of_realPoints {D : Subring A} {t : A} {p : ℕ} (hp : 1 < p)
    (hroot : ∀ a, a ^ p ∈ D → a ∈ D) (ht : t ∈ D) (htu : IsUnit t)
    (hb : ∀ a, ∃ m : ℕ, t ^ m * a ∈ D) {x : A} (hx : ∀ w ∈ realPoints D t, w x ≤ 1) :
    t ^ 2 * x ∈ D := by
  obtain ⟨m, hm⟩ := exists_pow_mul_mem_of_isIntegral ht hb (isIntegral_of_realPoints htu hb hx)
  have := mul_mem_of_forall_pow hp hroot ht hm
  rwa [pow_two, mul_assoc]

end Bounded

end MathlibExt.AlgebraicGeometry.PerfectoidVDescent
