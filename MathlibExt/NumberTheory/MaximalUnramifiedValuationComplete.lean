/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Valuation.Discrete.Basic
public import Mathlib.Topology.Algebra.Valued.WithVal
public import MathlibExt.NumberTheory.RamificationInertia.MaximalUnramified
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import MathlibExt.NumberTheory.RamificationInertia.MaximalUnramifiedIntegers
import MathlibExt.RingTheory.DiscreteValuationRing.IntegralClosureComplete

@[expose] public section

namespace IntermediateField

section Helpers

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation K Γ) [hv : v.IsRankOneDiscrete]

private lemma eq_one_of_le_one_of_mul_eq_one {a b : Γ} (ha : a ≤ 1) (hb : b ≤ 1)
    (hab : a * b = 1) : a = 1 := by
  apply le_antisymm ha
  calc
    (1 : Γ) = a * b := hab.symm
    _ ≤ a := mul_le_of_le_one_right' hb

/-- For `b : Γˣ` with `b < 1` and `m < n : ℤ`, we have `b ^ n < b ^ m`. -/
private lemma zpow_lt_zpow_of_lt_one {b : Γˣ} (hb : b < 1) {m n : ℤ} (hmn : m < n) :
    b ^ n < b ^ m := by
  have hk_pos : 0 < (n - m).toNat := by omega
  have h1 : b ^ (n - m).toNat < 1 := pow_lt_one' hb (Nat.ne_of_gt hk_pos)
  have h2 : b ^ (n - m) < 1 := by
    rwa [← Int.toNat_of_nonneg (by omega : 0 ≤ n - m), zpow_natCast]
  have h3 : b ^ (n - m) * b ^ m < 1 * b ^ m := mul_lt_mul_left h2 (b ^ m)
  rwa [← zpow_add, sub_add_cancel, one_mul] at h3

/-- For a rank-one discrete valuation `v` with uniformizer `π`, powers of `v π` are eventually
strictly below any element of `v.valueGroup`. -/
private lemma exists_pow_lt_of_mem_valueGroup {π : K} (hπ : v.IsUniformizer π)
    {γ : Γˣ} (hγ : γ ∈ v.valueGroup) :
    ∃ n : ℕ, v (π ^ n) < (γ : Γ) := by
  rw [← Valuation.IsRankOneDiscrete.generator_zpowers_eq_valueGroup v,
    Subgroup.mem_zpowers_iff] at hγ
  obtain ⟨k, hk⟩ := hγ
  let n : ℕ := Int.toNat (max 0 (k + 1))
  refine ⟨n, ?_⟩
  rw [map_pow, hπ.val, ← hk]
  have hkn : k < (n : ℤ) := by omega
  have hlt : Valuation.IsRankOneDiscrete.generator v ^ (n : ℤ) <
      Valuation.IsRankOneDiscrete.generator v ^ k :=
    zpow_lt_zpow_of_lt_one (Valuation.IsRankOneDiscrete.generator_lt_one v) hkn
  have hlt' : ((Valuation.IsRankOneDiscrete.generator v ^ (n : ℤ) : Γˣ) : Γ) <
      ((Valuation.IsRankOneDiscrete.generator v ^ k : Γˣ) : Γ) := hlt
  simpa using hlt'

/-- For a rank-one discrete valuation `v` with uniformizer `π`, membership in the `n`-th power
of the maximal ideal of `v.valuationSubring` is equivalent to `v x ≤ v π ^ n`. -/
private lemma mem_maximalIdeal_pow_iff {π : K} (hπ : v.IsUniformizer π)
    (x : v.valuationSubring) (n : ℕ) :
    x ∈ IsLocalRing.maximalIdeal v.valuationSubring ^ n ↔ v (x : K) ≤ v π ^ n := by
  let ϖ : v.valuationSubring := ⟨π, le_of_lt hπ.val_lt_one⟩
  have hgen : IsLocalRing.maximalIdeal v.valuationSubring = Ideal.span {ϖ} :=
    Valuation.IsUniformizer.is_generator (v := v) (π := ϖ) hπ
  rw [hgen, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, hy⟩
    have hy' : (x : K) = π ^ n * (y : K) := by
      have := congrArg Subtype.val hy
      simpa [ϖ] using this
    rw [hy', map_mul, map_pow]
    exact mul_le_of_le_one_right' y.2
  · intro hle
    have hπ0 : π ≠ 0 := hπ.ne_zero
    have hy_mem : (x : K) / π ^ n ∈ v.valuationSubring := by
      rw [Valuation.mem_valuationSubring_iff, map_div₀, map_pow]
      exact div_le_one_of_le₀ hle zero_le
    refine ⟨⟨(x : K) / π ^ n, hy_mem⟩, Subtype.ext ?_⟩
    change (x : K) = π ^ n * ((x : K) / π ^ n)
    rw [mul_div_cancel₀ _ (pow_ne_zero n hπ0)]

/-- Completeness of `WithVal v` implies `IsAdicComplete` for the maximal ideal of
`v.valuationSubring`. -/
private lemma isAdicComplete_valuationSubring_of_completeSpace
    [CompleteSpace (WithVal v)] {π : K} (hπ : v.IsUniformizer π) :
    IsAdicComplete (IsLocalRing.maximalIdeal v.valuationSubring) v.valuationSubring := by
  let A := v.valuationSubring
  let I := IsLocalRing.maximalIdeal A
  have : IsDiscreteValuationRing A := Valuation.valuationSubring_isDiscreteValuationRing v
  have hsmul_top : ∀ n : ℕ, (I ^ n : Ideal A) • (⊤ : Submodule A A) = I ^ n := fun n => by
    rw [smul_eq_mul, Ideal.mul_top]
  have hHaus : IsHausdorff I A := by
    refine ⟨fun x hx => ?_⟩
    by_contra hx0
    have hxK : (x : K) ≠ 0 := fun h => hx0 (Subtype.ext h)
    have hvx_ne : v (x : K) ≠ 0 := (v.ne_zero_iff).mpr hxK
    let γ : Γˣ := Units.mk0 (v (x : K)) hvx_ne
    have hγ_mem : γ ∈ v.valueGroup :=
      Subgroup.subset_closure ⟨(x : K), by simp [γ]⟩
    obtain ⟨n, hn⟩ := exists_pow_lt_of_mem_valueGroup v hπ hγ_mem
    have hmem : x ∈ I ^ n := by
      have h1 := hx n
      rw [SModEq.zero, hsmul_top] at h1
      exact h1
    have hle : v (x : K) ≤ v π ^ n := (mem_maximalIdeal_pow_iff v hπ x n).mp hmem
    rw [map_pow] at hn
    exact not_lt_of_ge hle (by simpa [γ] using hn)
  have hPrec : IsPrecomplete I A := by
    refine ⟨fun f hf => ?_⟩
    let g : ℕ → WithVal v := fun n => WithVal.toVal v (f n : K)
    have hCauchy : CauchySeq g := by
      rw [cauchySeq_iff]
      intro U hU
      rw [(Valued.hasBasis_uniformity (WithVal v) Γ).mem_iff] at hU
      obtain ⟨γ, -, hγ⟩ := hU
      have hγ_emb_ne : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 :=
        (map_ne_zero_iff _ MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective).mpr
          (Units.ne_zero γ)
      let γ' : Γˣ := Units.mk0 (MonoidWithZeroHom.ValueGroup₀.embedding γ.1) hγ_emb_ne
      have hγ'_mem : γ' ∈ v.valueGroup := by
        rw [← WithVal.valueGroup_eq (v := v)]
        cases hγ1 : γ.1 with
        | none => exact absurd hγ1 (Units.ne_zero γ)
        | some u =>
          have : γ' = u.1 := Units.ext (by simp [γ', hγ1]; rfl)
          rw [this]
          exact u.2
      obtain ⟨N, hN⟩ := exists_pow_lt_of_mem_valueGroup v hπ hγ'_mem
      refine ⟨N, fun m hm n hn => hγ ?_⟩
      change (Valued.v (R := WithVal v)).restrict (g n - g m) < γ.1
      have hdiff : v ((f n : K) - (f m : K)) ≤ v π ^ N := by
        have h1 : f N - f m ∈ I ^ N := by
          have := hf hm
          rw [SModEq.sub_mem, hsmul_top] at this
          exact this
        have h2 : f N - f n ∈ I ^ N := by
          have := hf hn
          rw [SModEq.sub_mem, hsmul_top] at this
          exact this
        have h3 : f n - f m ∈ I ^ N := by
          have := (I ^ N).sub_mem h1 h2
          simpa using this
        exact (mem_maximalIdeal_pow_iff v hπ (f n - f m) N).mp h3
      rw [← MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.lt_iff_lt,
        Valuation.embedding_restrict]
      have hval : Valued.v (g n - g m) = v ((f n : K) - (f m : K)) := rfl
      rw [hval]
      rw [map_pow] at hN
      exact lt_of_le_of_lt hdiff (by simpa [γ'] using hN)
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hCauchy
    have hL_ball : ∀ n : ℕ, v (WithVal.ofVal L - (f n : K)) ≤ v π ^ n := by
      intro n
      by_contra hlt
      push Not at hlt
      have hdiff_ne : (Valued.v (R := WithVal v)).restrict (L - g n) ≠ 0 := by
        intro h0
        have hval0 : Valued.v (L - g n) = 0 := by
          have := congrArg MonoidWithZeroHom.ValueGroup₀.embedding h0
          simpa [Valuation.embedding_restrict] using this
        have hval0' : v (WithVal.ofVal L - (f n : K)) = 0 := hval0
        rw [hval0'] at hlt
        exact not_lt_of_ge zero_le hlt
      let γ : (Valued.v (R := WithVal v)).ValueGroup₀ˣ :=
        Units.mk0 ((Valued.v (R := WithVal v)).restrict (L - g n)) hdiff_ne
      have hnhds : {y : WithVal v |
          (Valued.v (R := WithVal v)).restrict (y - L) < γ.1} ∈ nhds L :=
        Valued.mem_nhds.mpr ⟨γ, Set.Subset.rfl⟩
      have hev := hL.eventually hnhds
      rw [Filter.eventually_atTop] at hev
      obtain ⟨M, hM⟩ := hev
      let k := max M n
      have hkM : M ≤ k := le_max_left M n
      have hkn : n ≤ k := le_max_right M n
      have hk1 : v ((f k : K) - WithVal.ofVal L) < v (WithVal.ofVal L - (f n : K)) := by
        have h1 := hM k hkM
        have h2 : Valued.v (g k - L) < Valued.v (L - g n) := by
          have := MonoidWithZeroHom.ValueGroup₀.embedding_strictMono h1
          simpa [γ, Valuation.embedding_restrict] using this
        exact h2
      have hk2 : v ((f k : K) - (f n : K)) ≤ v π ^ n := by
        have hsub : f n - f k ∈ I ^ n := by
          have := hf hkn
          rw [SModEq.sub_mem, hsmul_top] at this
          exact this
        have hsub' : f k - f n ∈ I ^ n := by
          have := (I ^ n).neg_mem hsub
          simpa using this
        exact (mem_maximalIdeal_pow_iff v hπ (f k - f n) n).mp hsub'
      have htri : v (WithVal.ofVal L - (f n : K)) ≤
          max (v (WithVal.ofVal L - (f k : K))) (v ((f k : K) - (f n : K))) := by
        have : WithVal.ofVal L - (f n : K) =
            (WithVal.ofVal L - (f k : K)) + ((f k : K) - (f n : K)) := by ring
        rw [this]
        exact v.map_add _ _
      rw [Valuation.map_sub_swap v (WithVal.ofVal L) (f k : K)] at htri
      have hmax : max (v ((f k : K) - WithVal.ofVal L)) (v ((f k : K) - (f n : K))) <
          v (WithVal.ofVal L - (f n : K)) := max_lt hk1 (lt_of_le_of_lt hk2 hlt)
      exact not_lt_of_ge htri hmax
    have hL_mem : WithVal.ofVal L ∈ A := by
      have h0 := hL_ball 0
      rw [pow_zero] at h0
      have : WithVal.ofVal L = (WithVal.ofVal L - (f 0 : K)) + (f 0 : K) := by ring
      rw [Valuation.mem_valuationSubring_iff, this]
      exact le_trans (v.map_add _ _) (max_le h0 (f 0).2)
    refine ⟨⟨WithVal.ofVal L, hL_mem⟩, fun n => ?_⟩
    rw [SModEq.sub_mem, hsmul_top]
    have hmem : (⟨WithVal.ofVal L, hL_mem⟩ : A) - f n ∈ I ^ n :=
      (mem_maximalIdeal_pow_iff v hπ _ n).mpr (hL_ball n)
    have := (I ^ n).neg_mem hmem
    simpa using this
  exact { toIsHausdorff := hHaus, toIsPrecomplete := hPrec }

/-- Map `ℕ∞ → Γ` sending `⊤ ↦ 0` and `(n : ℕ) ↦ γ ^ n`. -/
private def enatPow (γ : Γ) : ℕ∞ → Γ
  | ⊤ => 0
  | (n : ℕ) => γ ^ n

private lemma enatPow_zero (γ : Γ) : enatPow γ 0 = 1 := by
  change enatPow γ (0 : ℕ) = 1
  simp [enatPow]

private lemma enatPow_top (γ : Γ) : enatPow γ ⊤ = 0 := rfl

private lemma enatPow_add (γ : Γ) (a b : ℕ∞) :
    enatPow γ (a + b) = enatPow γ a * enatPow γ b := by
  cases a with
  | top =>
    rw [top_add, enatPow_top, zero_mul]
  | coe m =>
    cases b with
    | top =>
      rw [add_top, enatPow_top, mul_zero]
    | coe n =>
      change enatPow γ ((m + n : ℕ) : ℕ∞) = γ ^ m * γ ^ n
      simp [enatPow, pow_add]

private lemma enatPow_antitone {γ : Γ} (hγ : γ ≤ 1) {a b : ℕ∞} (hab : a ≤ b) :
    enatPow γ b ≤ enatPow γ a := by
  cases b with
  | top => exact zero_le
  | coe n =>
    cases a with
    | top => exact absurd hab (not_le_of_gt (WithTop.coe_lt_top n))
    | coe m =>
      have hmn : m ≤ n := WithTop.coe_le_coe.mp hab
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      change γ ^ (m + k) ≤ γ ^ m
      rw [pow_add]
      exact mul_le_of_le_one_right' (pow_le_one' hγ k)

/-- Valuation on a discrete valuation ring `O` taking values in `Γ` via `γ ^ (addVal O r)`. -/
private noncomputable def dvrValuation {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (γ : Γ) (hγ : γ ≤ 1) : Valuation O Γ where
  toFun r := enatPow γ (IsDiscreteValuationRing.addVal O r)
  map_zero' := by rw [IsDiscreteValuationRing.addVal_zero, enatPow_top]
  map_one' := by rw [IsDiscreteValuationRing.addVal_one, enatPow_zero]
  map_mul' r s := by rw [IsDiscreteValuationRing.addVal_mul, enatPow_add]
  map_add_le_max' r s := by
    have hmin := (IsDiscreteValuationRing.addVal O).map_add r s
    have hant := enatPow_antitone hγ hmin
    rcases le_total (IsDiscreteValuationRing.addVal O r) (IsDiscreteValuationRing.addVal O s) with
      h | h
    · rw [min_eq_left h] at hant
      exact le_trans hant (le_max_left _ _)
    · rw [min_eq_right h] at hant
      exact le_trans hant (le_max_right _ _)

private lemma dvrValuation_apply_unit_mul_pow {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {γ : Γ} (hγ : γ ≤ 1) {ϖ : O} (hϖ : Irreducible ϖ)
    (u : Oˣ) (n : ℕ) :
    dvrValuation γ hγ ((u : O) * ϖ ^ n) = γ ^ n := by
  change enatPow γ (IsDiscreteValuationRing.addVal O ((u : O) * ϖ ^ n)) = γ ^ n
  rw [IsDiscreteValuationRing.addVal_def' u hϖ n]
  rfl

private lemma dvrValuation_ne_zero {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {γ : Γ} (hγ : γ ≤ 1) (hγ0 : γ ≠ 0) {r : O} (hr : r ≠ 0) :
    dvrValuation γ hγ r ≠ 0 := by
  change enatPow γ (IsDiscreteValuationRing.addVal O r) ≠ 0
  have htop : IsDiscreteValuationRing.addVal O r ≠ ⊤ :=
    (IsDiscreteValuationRing.addVal_eq_top_iff.not).mpr hr
  cases h : IsDiscreteValuationRing.addVal O r with
  | top => exact absurd h htop
  | coe n => exact pow_ne_zero n hγ0

/-- Every nonzero element of a discrete valuation ring factors as `u * ϖ ^ n` for a unit `u`
and an irreducible element `ϖ`. -/
private lemma exists_unit_mul_pow_of_irreducible {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {r ϖ : O} (hr : r ≠ 0) (hϖ : Irreducible ϖ) :
    ∃ (n : ℕ) (u : Oˣ), (u : O) * ϖ ^ n = r := by
  obtain ⟨n, hassoc⟩ := IsDiscreteValuationRing.associated_pow_irreducible hr hϖ
  obtain ⟨u, hu⟩ := hassoc.symm
  exact ⟨n, u, by rw [mul_comm, hu]⟩

/-- Two elements `< 1` generating the same cyclic subgroup of `Γˣ` are equal. -/
private lemma eq_of_zpowers_eq_of_lt_one {a b : Γˣ} (h : Subgroup.zpowers a = Subgroup.zpowers b)
    (ha : a < 1) (hb : b < 1) : a = b := by
  have ha_mem : a ∈ Subgroup.zpowers b := h ▸ Subgroup.mem_zpowers a
  have hb_mem : b ∈ Subgroup.zpowers a := h.symm ▸ Subgroup.mem_zpowers b
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp ha_mem
  obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.mp hb_mem
  have hkl : b ^ (k * l) = b := by rw [zpow_mul, hk, hl]
  have hpow : b ^ (k * l - 1) = 1 := by
    rw [zpow_sub, zpow_one, hkl, mul_inv_cancel]
  have hkl1 : k * l = 1 := by
    by_contra hne
    have hlt : b ^ (k * l - 1) ≠ 1 := by
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr hne) with hneg | hpos
      · have : 1 < b ^ (k * l - 1) := by
          simpa using zpow_lt_zpow_of_lt_one hb hneg
        exact ne_of_gt this
      · have : b ^ (k * l - 1) < 1 := by
          simpa using zpow_lt_zpow_of_lt_one hb hpos
        exact ne_of_lt this
    exact hlt hpow
  have hk_cases : k = 1 ∨ k = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hkl1
  rcases hk_cases with rfl | rfl
  · simpa using hk.symm
  · rw [zpow_neg_one] at hk
    have h1 : 1 < b⁻¹ := one_lt_inv'.mpr hb
    rw [hk] at h1
    exact absurd (lt_trans h1 ha) (lt_irrefl 1)

end Helpers

/-- **The valuation of the maximal unramified extension.** Let `K` be complete for the
rank-one discrete valuation `v`, let `π` be a uniformizer, and let `Ks` be a separable
closure of `K`. The maximal unramified subextension of `Ks/K` relative to the valuation
ring of `v` admits a unique valuation extending `v`. Its value group equals that of `v`,
it is rank-one discrete, and the image of `π` is a uniformizer.

Completeness is for the uniform structure induced by `v`, expressed using `WithVal v`.
Extension and uniqueness use exact restriction in the common ordered value codomain `Γ`,
fixing the normalization; value groups are compared as subgroups of `Γˣ`.

Sources: J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*,
book draft of 2022-05-26, §1.3.2, p. 24; J. S. Milne, *Algebraic Number Theory*,
v3.08 (2020), Theorem 7.38, p. 123, and footnote 10, p. 127,
https://www.jmilne.org/math/CourseNotes/ANT.pdf. -/
public theorem maximalUnramifiedSubextension_valuation
    (K Ks Γ : Type*) [Field K] [Field Ks] [LinearOrderedCommGroupWithZero Γ]
    [Algebra K Ks] [IsSepClosure K Ks] (v : Valuation K Γ)
    [v.IsRankOneDiscrete] [CompleteSpace (WithVal v)]
    (π : K) (hπ : v.IsUniformizer π) :
    let Kur := maximalUnramifiedSubextension v.valuationSubring K Ks
    ∃ w : Valuation Kur Γ,
      w.comap (algebraMap K Kur) = v ∧
      (∀ w' : Valuation Kur Γ, w'.comap (algebraMap K Kur) = v → w' = w) ∧
      w.valueGroup = v.valueGroup ∧
      ∃ hw : w.IsRankOneDiscrete,
        letI := hw
        w.IsUniformizer (algebraMap K Kur π) := by
  intro Kur
  let A := v.valuationSubring
  have : IsDiscreteValuationRing A := Valuation.valuationSubring_isDiscreteValuationRing v
  have : IsAdicComplete (IsLocalRing.maximalIdeal A) A :=
    isAdicComplete_valuationSubring_of_completeSpace v hπ
  let ϖ : A := ⟨π, le_of_lt hπ.val_lt_one⟩
  have hϖ : Irreducible ϖ := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
    exact Valuation.IsUniformizer.is_generator (v := v) (π := ϖ) hπ
  have hsep : ∀ E : IntermediateField K Ks, Algebra.IsSeparable K E := fun E =>
    ⟨fun x => by
      have hx : IsSeparable K (x : Ks) := Algebra.IsSeparable.isSeparable K (x : Ks)
      rw [IsSeparable, ← minpoly.algHom_eq E.val E.val.injective x]
      exact hx⟩
  have hD : ∀ E : IntermediateField K Ks, FiniteDimensional K E →
      IsDiscreteValuationRing (integralClosure A E) := by
    intro E hfin
    have : Algebra.IsSeparable K E := hsep E
    exact IsIntegralClosure.isDiscreteValuationRing_of_isAdicComplete A K E (integralClosure A E)
  have hF : ∀ E : IntermediateField K Ks, FiniteDimensional K E →
      Module.Finite A (integralClosure A E) := by
    intro E hfin
    have : Algebra.IsSeparable K E := hsep E
    exact IsIntegralClosure.finite A K E (integralClosure A E)
  have hprops :=
    maximalUnramifiedSubextension_integralClosure_properties (A := A) (K := K) (Ω := Ks)
      hD hF hϖ
  let O := integralClosure A Kur
  have : IsDiscreteValuationRing O := hprops.1
  have hϖO : Irreducible (algebraMap A O ϖ) := hprops.2
  have : IsFractionRing O Kur := by
    refine IsFractionRing.of_field (R := O) (K := Kur) ?_
    intro x
    obtain ⟨E, hE, hxE⟩ :=
      exists_isFiniteUnramified_of_mem_maximalUnramifiedSubextension hD hF x.2
    have : FiniteDimensional K E := hE.1
    have : IsFractionRing (integralClosure A E) E :=
      integralClosure.isFractionRing_of_finite_extension (A := A) K E
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (nonZeroDivisors (integralClosure A E))
      (⟨x.1, hxE⟩ : E)
    have hle : E ≤ Kur := le_maximalUnramifiedSubextension hE
    let incl : integralClosure A E →ₐ[A] O :=
      ((IntermediateField.inclusion hle).restrictScalars A).mapIntegralClosure
    have hs0 : (algebraMap O Kur (incl s.1)) ≠ 0 := by
      intro h0
      have hsE : (s.1 : E) = 0 := Subtype.ext (congrArg (fun z : Kur => (z : Ks)) h0)
      exact nonZeroDivisors.ne_zero s.2 (Subtype.ext hsE)
    refine ⟨incl r, incl s.1, eq_div_of_mul_eq hs0 ?_⟩
    apply Subtype.ext
    exact congrArg (fun z : E => (z : Ks)) hrs
  let wO : Valuation O Γ := dvrValuation (v π) (le_of_lt hπ.val_lt_one)
  have hS : nonZeroDivisors O ≤ wO.supp.primeCompl := by
    intro r hr
    change wO r ≠ 0
    exact dvrValuation_ne_zero (le_of_lt hπ.val_lt_one) hπ.val_ne_zero
      (nonZeroDivisors.ne_zero hr)
  let w : Valuation Kur Γ := wO.extendToLocalization hS Kur
  have hw_algO : ∀ r : O, w (algebraMap O Kur r) = wO r := fun r =>
    Valuation.extendToLocalization_apply_map_apply wO hS Kur r
  have hw_comap : w.comap (algebraMap K Kur) = v := by
    ext x
    rw [Valuation.comap_apply]
    by_cases hx : x = 0
    · simp [hx]
    have hval_A : ∀ a : A, w (algebraMap K Kur (a : K)) = v (a : K) := by
      intro a
      by_cases ha : a = 0
      · simp [ha]
      obtain ⟨n, u, hau⟩ := exists_unit_mul_pow_of_irreducible ha hϖ
      have h1 : algebraMap K Kur (a : K) = algebraMap O Kur (algebraMap A O a) := rfl
      have h2 : wO (algebraMap A O a) = (v π) ^ n := by
        rw [← hau, map_mul, map_pow]
        have := dvrValuation_apply_unit_mul_pow (le_of_lt hπ.val_lt_one) hϖO
          (Units.map (algebraMap A O).toMonoidHom u) n
        simpa using this
      have h3 : v (a : K) = (v π) ^ n := by
        have haK : (a : K) = (u : A) * π ^ n := by
          have := congrArg Subtype.val hau
          simpa [ϖ] using this.symm
        rw [haK, map_mul, map_pow]
        have hu1 : v ((u : A) : K) = 1 := by
          have hmul : v ((u : A) : K) * v (((u⁻¹ : Aˣ) : A) : K) = 1 := by
            rw [← map_mul]
            have : ((u : A) : K) * (((u⁻¹ : Aˣ) : A) : K) = 1 := by
              exact_mod_cast Units.mul_inv u
            rw [this, map_one]
          exact eq_one_of_le_one_of_mul_eq_one (u : A).2 (u⁻¹ : Aˣ).1.2 hmul
        rw [hu1, one_mul]
      rw [h1, hw_algO, h2, h3]
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) x
    have hb0 : (b.1 : K) ≠ 0 := by
      intro h
      exact nonZeroDivisors.ne_zero b.2 (Subtype.ext h)
    have hx_eq : x = (a : K) / (b.1 : K) := eq_div_of_mul_eq hb0 hab
    rw [hx_eq, map_div₀, map_div₀, map_div₀, hval_A a, hval_A b.1]
  have hvg : w.valueGroup = v.valueGroup := by
    apply le_antisymm
    · rw [MonoidWithZeroHom.valueGroup, Subgroup.closure_le]
      rintro γ ⟨x, hx⟩
      have hx0 : x ≠ 0 := by
        rintro rfl
        rw [map_zero] at hx
        exact Units.ne_zero γ hx.symm
      obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (nonZeroDivisors O) x
      have hs0 : s.1 ≠ 0 := nonZeroDivisors.ne_zero s.2
      have hr0 : r ≠ 0 := by
        intro h0
        apply hx0
        have : x * algebraMap O Kur s.1 = 0 := by simpa [h0] using hrs
        exact (mul_eq_zero.mp this).resolve_right
          ((FaithfulSMul.algebraMap_injective O Kur).ne hs0)
      obtain ⟨m, u, hru⟩ := exists_unit_mul_pow_of_irreducible hr0 hϖO
      obtain ⟨n, t, hst⟩ := exists_unit_mul_pow_of_irreducible hs0 hϖO
      have hx_eq : x = algebraMap O Kur r / algebraMap O Kur s.1 :=
        eq_div_of_mul_eq ((FaithfulSMul.algebraMap_injective O Kur).ne hs0) hrs
      have hwx : w x = (v π) ^ m / (v π) ^ n := by
        rw [hx_eq, map_div₀, hw_algO, hw_algO, ← hru, ← hst,
          dvrValuation_apply_unit_mul_pow (le_of_lt hπ.val_lt_one) hϖO u m,
          dvrValuation_apply_unit_mul_pow (le_of_lt hπ.val_lt_one) hϖO t n]
      have hγ_eq : γ = (Valuation.IsRankOneDiscrete.generator v) ^ ((m : ℤ) - (n : ℤ)) := by
        apply Units.ext
        rw [← hx]
        change w x = ((Valuation.IsRankOneDiscrete.generator v ^ ((m : ℤ) - (n : ℤ)) : Γˣ) : Γ)
        rw [hwx, div_eq_mul_inv, ← zpow_natCast, ← zpow_natCast, ← zpow_neg,
          ← zpow_add₀ hπ.val_ne_zero, hπ.val]
        simp [sub_eq_add_neg]
      rw [hγ_eq, ← Valuation.IsRankOneDiscrete.generator_zpowers_eq_valueGroup v]
      exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _
    · rw [MonoidWithZeroHom.valueGroup, Subgroup.closure_le]
      rintro γ ⟨x, hx⟩
      have hx' : w (algebraMap K Kur x) = γ := by
        have := congrArg (fun f : Valuation K Γ => f x) hw_comap
        rw [Valuation.comap_apply] at this
        exact this.trans hx
      exact Subgroup.subset_closure ⟨algebraMap K Kur x, hx'⟩
  have hw_disc : w.IsRankOneDiscrete :=
    ⟨Valuation.IsRankOneDiscrete.generator v,
      (Valuation.IsRankOneDiscrete.generator_zpowers_eq_valueGroup v).trans hvg.symm,
      Valuation.IsRankOneDiscrete.generator_lt_one v⟩
  have hw_unif : letI := hw_disc; w.IsUniformizer (algebraMap K Kur π) := by
    let _ := hw_disc
    rw [Valuation.IsUniformizer.iff]
    have hgen_eq : Valuation.IsRankOneDiscrete.generator w =
        Valuation.IsRankOneDiscrete.generator v :=
      eq_of_zpowers_eq_of_lt_one
        ((Valuation.IsRankOneDiscrete.generator_zpowers_eq_valueGroup w).trans
          (hvg.trans (Valuation.IsRankOneDiscrete.generator_zpowers_eq_valueGroup v).symm))
        (Valuation.IsRankOneDiscrete.generator_lt_one w)
        (Valuation.IsRankOneDiscrete.generator_lt_one v)
    rw [hgen_eq]
    have := congrArg (fun f : Valuation K Γ => f π) hw_comap
    rw [Valuation.comap_apply] at this
    exact this.trans hπ.val
  have hw_uniq : ∀ w' : Valuation Kur Γ, w'.comap (algebraMap K Kur) = v → w' = w := by
    intro w' hw'
    ext x
    obtain ⟨E, hE, hxE⟩ :=
      exists_isFiniteUnramified_of_mem_maximalUnramifiedSubextension hD hF x.2
    have : FiniteDimensional K E := hE.1
    have : Algebra.IsSeparable K E := hsep E
    have : IsDiscreteValuationRing (integralClosure A E) := hD E hE.1
    have : Module.Finite A (integralClosure A E) := hF E hE.1
    have hle : E ≤ Kur := le_maximalUnramifiedSubextension hE
    let w'E : Valuation E Γ := w'.comap (IntermediateField.inclusion hle).toRingHom
    have hw'E_K : ∀ k : K, w'E (algebraMap K E k) = v k := fun k => by
      have := congrArg (fun f : Valuation K Γ => f k) hw'
      simpa [w'E, Valuation.comap_apply] using this
    let _ : Algebra A ↥w'E.integer := RingHom.toAlgebra
      ((algebraMap A E).codRestrict w'E.integer fun a => by
        rw [Valuation.mem_integer_iff, IsScalarTower.algebraMap_apply A K E, hw'E_K]
        exact a.2)
    have : IsScalarTower A ↥w'E.integer E :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsLocalHom (algebraMap A ↥w'E.integer) := by
      refine ⟨fun a ha => ?_⟩
      have h1 : w'E (algebraMap K E (a : K)) = 1 := by
        obtain ⟨u, hu⟩ := ha
        have hmul : w'E ((u : ↥w'E.integer) : E) *
            w'E (((u⁻¹ : (↥w'E.integer)ˣ) : ↥w'E.integer) : E) = 1 := by
          rw [← map_mul]
          have : ((u : ↥w'E.integer) : E) *
              (((u⁻¹ : (↥w'E.integer)ˣ) : ↥w'E.integer) : E) = 1 := by
            exact_mod_cast Units.mul_inv u
          rw [this, map_one]
        have heq : ((u : ↥w'E.integer) : E) = algebraMap K E (a : K) := by
          have := congrArg (fun z : ↥w'E.integer => (z : E)) hu
          exact this
        rw [← heq]
        exact eq_one_of_le_one_of_mul_eq_one u.1.2 u⁻¹.1.2 hmul
      rw [hw'E_K] at h1
      have ha0 : (a : K) ≠ 0 := by
        intro h0
        rw [h0, map_zero] at h1
        exact zero_ne_one h1
      have ha_inv : (a : K)⁻¹ ∈ A := by
        rw [Valuation.mem_valuationSubring_iff, map_inv₀, h1, inv_one]
      exact isUnit_iff_exists_inv.mpr ⟨⟨(a : K)⁻¹, ha_inv⟩, Subtype.ext (mul_inv_cancel₀ ha0)⟩
    have hIC : IsIntegralClosure ↥w'E.integer A E :=
      Valuation.integer_isIntegralClosure_of_isAdicComplete A K E Γ w'E
    have hϖE : Irreducible (algebraMap A (integralClosure A E) ϖ) :=
      hE.irreducible_algebraMap hϖ
    have hval_OE : ∀ r : integralClosure A E,
        w'E (r : E) = w (IntermediateField.inclusion hle (r : E)) := by
      intro r
      by_cases hr : r = 0
      · simp [hr]
      obtain ⟨n, u, hru⟩ := exists_unit_mul_pow_of_irreducible hr hϖE
      have hu_int : (u : integralClosure A E).1 ∈ w'E.integer := by
        have := (IsIntegralClosure.isIntegral_iff (R := A) (A := ↥w'E.integer) (B := E)).mp
          (u : integralClosure A E).2
        obtain ⟨y, hy⟩ := this
        rw [← hy]
        exact y.2
      have huinv_int : (u⁻¹ : (integralClosure A E)ˣ).1.1 ∈ w'E.integer := by
        have := (IsIntegralClosure.isIntegral_iff (R := A) (A := ↥w'E.integer) (B := E)).mp
          (u⁻¹ : (integralClosure A E)ˣ).1.2
        obtain ⟨y, hy⟩ := this
        rw [← hy]
        exact y.2
      have hwu1 : w'E ((u : integralClosure A E) : E) = 1 := by
        have hmul : w'E ((u : integralClosure A E) : E) *
            w'E (((u⁻¹ : (integralClosure A E)ˣ) : integralClosure A E) : E) = 1 := by
          rw [← map_mul]
          have : ((u : integralClosure A E) : E) *
              (((u⁻¹ : (integralClosure A E)ˣ) : integralClosure A E) : E) = 1 := by
            exact_mod_cast Units.mul_inv u
          rw [this, map_one]
        exact eq_one_of_le_one_of_mul_eq_one hu_int huinv_int hmul
      have hrE : (r : E) = ((u : integralClosure A E) : E) * (algebraMap K E π) ^ n := by
        have := congrArg Subtype.val hru
        simpa [ϖ, IsScalarTower.algebraMap_apply A K E] using this.symm
      rw [hrE, map_mul, map_pow, hwu1, one_mul, hw'E_K]
      let incl : integralClosure A E →ₐ[A] O :=
        ((IntermediateField.inclusion hle).restrictScalars A).mapIntegralClosure
      have hincl_val : IntermediateField.inclusion hle (r : E) = algebraMap O Kur (incl r) := rfl
      rw [← hrE, hincl_val, hw_algO, ← hru, map_mul, map_pow]
      have h2 := dvrValuation_apply_unit_mul_pow (le_of_lt hπ.val_lt_one) hϖO
        (Units.map incl.toRingHom.toMonoidHom u) n
      simpa [incl] using h2.symm
    have : IsFractionRing (integralClosure A E) E :=
      integralClosure.isFractionRing_of_finite_extension (A := A) K E
    let xE : E := ⟨x.1, hxE⟩
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (nonZeroDivisors (integralClosure A E)) xE
    have hs0 : (s.1 : E) ≠ 0 := fun h =>
      nonZeroDivisors.ne_zero s.2 (Subtype.ext h)
    have hxE_eq : xE = (r : E) / (s.1 : E) := eq_div_of_mul_eq hs0 hrs
    have hx_eq : x = IntermediateField.inclusion hle xE := Subtype.ext rfl
    rw [hx_eq]
    change w'E xE = w (IntermediateField.inclusion hle xE)
    rw [hxE_eq, map_div₀, map_div₀, map_div₀, hval_OE r, hval_OE s.1]
  exact ⟨w, hw_comap, hw_uniq, hvg, hw_disc, hw_unif⟩

end IntermediateField
