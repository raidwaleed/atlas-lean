/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.GroupTheory.Index
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic
import MathlibExt.AlgebraicGeometry.EllipticCurve.OrdinaryTraces.Internal.QuadraticInvariant
import MathlibExt.AlgebraicGeometry.EllipticCurve.VariableChangePoint

/-!
# Ordinary Frobenius traces of elliptic curves over finite fields

Let `F` be a finite field with `q = p ^ a` elements. The negative of a Frobenius trace over `F` is
again a Frobenius trace over `F`, and every integer `β` with `β ^ 2 ≤ 4 * q` and `p ∤ β` is the
Frobenius trace `q + 1 - #E(F)` of an elliptic curve `E` over `F`. The second statement is
Deuring's theorem on ordinary traces, formalized here.

## References

* [M. Deuring, *Die Typen der Multiplikatorenringe elliptischer Funktionenkörper*
  (pp. 197–272)][deuring1941typen].
* W. C. Waterhouse, *Abelian varieties over finite fields*, Annales scientifiques de l'École
  Normale Supérieure, 1969.
-/

namespace MetaMathlibExt

namespace OrdinaryTraces.Internal

open WeierstrassCurve

private def IsTrace (F : Type*) [Field F] [Finite F] (β : ℤ) : Prop :=
  ∃ W : WeierstrassCurve F, W.IsElliptic ∧ W.toAffine.frobeniusTrace = β

variable {F : Type*} [Field F] [Finite F]

/-! ### Counting affine points fibre by fibre -/

private lemma trace_eq_sub_sum [Fintype F] (W : WeierstrassCurve F) [W.IsElliptic] :
    W.toAffine.frobeniusTrace =
      (Nat.card F : ℤ) - ∑ x : F, (Nat.card {y : F // W.toAffine.Equation x y} : ℤ) := by
  rw [WeierstrassCurve.Affine.frobeniusTrace_eq,
    W.toAffine.natCard_point_eq_natCard_affineSolutions_add_one,
    Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype W.toAffine.Equation), Nat.card_sigma]
  push_cast
  ring

/-- Let `W` and `W'` be elliptic curves over the finite field `F`, and let `e` be a permutation of
`F`. If for every `x` the numbers of solutions `y` in `F` of the equations of `W` at `x` and of `W'`
at `e x` add up to `2`, then the Frobenius trace of `W'` is the negative of that of `W`. -/
private lemma trace_eq_neg_of_fibres (W W' : WeierstrassCurve F) [W.IsElliptic]
    [W'.IsElliptic] (e : F ≃ F)
    (h : ∀ x : F, Nat.card {y : F // W.toAffine.Equation x y} +
      Nat.card {y : F // W'.toAffine.Equation (e x) y} = 2) :
    W'.toAffine.frobeniusTrace = -W.toAffine.frobeniusTrace := by
  have := Fintype.ofFinite F
  have hs : ∑ x : F, ((Nat.card {y : F // W.toAffine.Equation x y} : ℤ) +
      Nat.card {y : F // W'.toAffine.Equation (e x) y}) = Nat.card F * 2 := by
    simp [← Nat.cast_add, h, Nat.card_eq_fintype_card]
  rw [Finset.sum_add_distrib] at hs
  rw [trace_eq_sub_sum W, trace_eq_sub_sum W', ← e.sum_comp]
  linarith

private lemma trace_variableChange (C : WeierstrassCurve.VariableChange F)
    (W : WeierstrassCurve F) [W.IsElliptic] :
    (C • W).toAffine.frobeniusTrace = W.toAffine.frobeniusTrace := by
  rw [WeierstrassCurve.Affine.frobeniusTrace_eq, WeierstrassCurve.Affine.frobeniusTrace_eq,
    WeierstrassCurve.VariableChange.natCard_point_eq]

/-! ### Quadratic twists in odd characteristic -/

omit [Finite F] in
private lemma card_sq_add_card_sq_mul [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2) {e : F}
    (he : quadraticChar F e = -1) (c : F) :
    Nat.card {y : F // y ^ 2 = c} + Nat.card {y : F // y ^ 2 = e * c} = 2 := by
  have h (a : F) : (Nat.card {y : F // y ^ 2 = a} : ℤ) = quadraticChar F a + 1 := by
    rw [← quadraticChar_card_sqrts hF, ← Nat.card_eq_card_toFinset]; rfl
  zify
  rw [h, h, map_mul, he]
  ring

private def quadTwist (W : WeierstrassCurve F) (d : F) : WeierstrassCurve F :=
  ⟨0, d * W.a₂, 0, d ^ 2 * W.a₄, d ^ 3 * W.a₆⟩

omit [Finite F] in
private lemma Δ_quadTwist (W : WeierstrassCurve F) (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) (d : F) :
    (quadTwist W d).Δ = d ^ 6 * W.Δ := by
  simp only [quadTwist, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, h₁, h₃]
  ring

private lemma isElliptic_quadTwist (W : WeierstrassCurve F) [W.IsElliptic] (h₁ : W.a₁ = 0)
    (h₃ : W.a₃ = 0) {d : F} (hd : d ≠ 0) : (quadTwist W d).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, Δ_quadTwist W h₁ h₃, IsUnit.mul_iff]
  exact ⟨(Ne.isUnit hd).pow 6, W.isUnit_Δ⟩

private lemma trace_quadTwist (W : WeierstrassCurve F) [W.IsElliptic] (h₁ : W.a₁ = 0)
    (h₃ : W.a₃ = 0) (hF : ringChar F ≠ 2) {d : F} (hd : ¬ IsSquare d)
    [(quadTwist W d).IsElliptic] :
    (quadTwist W d).toAffine.frobeniusTrace = -W.toAffine.frobeniusTrace := by
  classical
  have := Fintype.ofFinite F
  have hd0 : d ≠ 0 := fun h => hd (h ▸ IsSquare.zero)
  have he : quadraticChar F (d ^ 3) = -1 := by
    rw [map_pow, quadraticChar_neg_one_iff_not_isSquare.mpr hd]; norm_num
  refine trace_eq_neg_of_fibres W _ (Equiv.mulLeft₀ d hd0) fun u => ?_
  rw [← card_sq_add_card_sq_mul hF he (u ^ 3 + W.a₂ * u ^ 2 + W.a₄ * u + W.a₆)]
  congr 1 <;> refine Nat.card_congr (Equiv.subtypeEquivRight fun y => ?_) <;>
    rw [WeierstrassCurve.Affine.equation_iff]
  · simp [h₁, h₃]
  · simp only [quadTwist, Equiv.mulLeft₀_apply]
    constructor <;> intro h <;> linear_combination h

private lemma isTrace_neg_of_ringChar_ne_two (hF : ringChar F ≠ 2) {β : ℤ} (h : IsTrace F β) :
    IsTrace F (-β) := by
  obtain ⟨W, hW, rfl⟩ := h
  let _ : Invertible (2 : F) := invertibleOfNonzero (Ring.two_ne_zero hF)
  obtain ⟨C, hC⟩ := W.exists_variableChange_isCharNeTwoNF
  obtain ⟨d, hd⟩ := FiniteField.exists_nonsquare hF
  have hd0 : d ≠ 0 := fun h => hd (h ▸ IsSquare.zero)
  have h₁ : (C • W).a₁ = 0 := hC.a₁
  have h₃ : (C • W).a₃ = 0 := hC.a₃
  have := isElliptic_quadTwist (C • W) h₁ h₃ hd0
  refine ⟨quadTwist (C • W) d, this, ?_⟩
  rw [trace_quadTwist (C • W) h₁ h₃ hF hd, trace_variableChange]

/-! ### Twists in characteristic two -/

private def artinSchreier (F : Type*) [Field F] [CharP F 2] : F →+ F where
  toFun z := z ^ 2 + z
  map_zero' := by simp
  map_add' z w := by
    have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
    linear_combination (z * w) * h2

omit [Finite F] in
private lemma artinSchreier_apply [CharP F 2] (z : F) : artinSchreier F z = z ^ 2 + z := rfl

private lemma exists_artinSchreier_shift [CharP F 2] :
    ∃ δ : F, ∀ c : F, Nat.card {z : F // z ^ 2 + z = c} +
      Nat.card {z : F // z ^ 2 + z = c + δ} = 2 := by
  have hker : Nat.card (artinSchreier F).ker = 2 := by
    have : ((artinSchreier F).ker : Set F) = {0, 1} := by
      ext z
      simp [AddMonoidHom.mem_ker, artinSchreier_apply, sq, ← mul_add_one, CharTwo.add_eq_zero]
    rw [← SetLike.coe_sort_coe, this, Nat.card_coe_set_eq, Set.ncard_pair zero_ne_one]
  have hmem : ∀ c ∈ (artinSchreier F).range, Nat.card {z : F // z ^ 2 + z = c} = 2 := by
    rintro _ ⟨z, rfl⟩
    exact (Nat.card_congr ((artinSchreier F).fiberEquivKer z)).trans hker
  have hnot : ∀ c ∉ (artinSchreier F).range, Nat.card {z : F // z ^ 2 + z = c} = 0 :=
    fun c hc => Nat.card_eq_zero.2 (.inl ⟨fun z => hc ⟨z.1, z.2⟩⟩)
  obtain ⟨δ, hδ⟩ := AddSubgroup.index_eq_two_iff.1 (AddSubgroup.index_range.trans hker)
  refine ⟨δ, fun c => ?_⟩
  rcases hδ c with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hnot _ h2, hmem _ h1]
  · rw [hmem _ h1, hnot _ h2]

omit [Finite F] in
private lemma card_sq_add_mul_eq (b c : F) (hb : b ≠ 0) :
    Nat.card {y : F // y ^ 2 + b * y = c} = Nat.card {z : F // z ^ 2 + z = c / b ^ 2} :=
  (Nat.card_congr ((Equiv.mulLeft₀ b hb).subtypeEquiv fun z => by
    rw [eq_div_iff (pow_ne_zero 2 hb), Equiv.mulLeft₀_apply]; ring_nf)).symm

private lemma card_frobenius_fibre [CharP F 2] (c : F) : Nat.card {y : F // y ^ 2 = c} = 1 := by
  obtain ⟨y, hy, hu⟩ := (bijective_frobenius F 2).existsUnique c
  exact Nat.card_eq_one_iff_exists.2 ⟨⟨y, hy⟩, fun z => Subtype.ext (hu z.1 z.2)⟩

/-- If the finite field `F` has characteristic two, then there is `δ` in `F` such that, for all `b`
and `c` in `F`, the numbers of solutions `y` in `F` of `y ^ 2 + b * y = c` and of
`y ^ 2 + b * y = c + δ * b ^ 2` add up to `2`. -/
private lemma exists_card_sq_add_mul_shift [CharP F 2] :
    ∃ δ : F, ∀ b c : F, Nat.card {y : F // y ^ 2 + b * y = c} +
      Nat.card {y : F // y ^ 2 + b * y = c + δ * b ^ 2} = 2 := by
  obtain ⟨δ, hδ⟩ := exists_artinSchreier_shift (F := F)
  refine ⟨δ, fun b c => ?_⟩
  rcases eq_or_ne b 0 with rfl | hb
  · simp [card_frobenius_fibre]
  · rw [card_sq_add_mul_eq _ _ hb, card_sq_add_mul_eq _ _ hb, add_div,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 hb)]
    exact hδ _

private lemma isTrace_neg_of_jNeZeroNF [CharP F 2] (W : WeierstrassCurve F) [W.IsElliptic]
    [W.IsCharTwoJNeZeroNF] : IsTrace F (-W.toAffine.frobeniusTrace) := by
  obtain ⟨δ, hδ⟩ := exists_card_sq_add_mul_shift (F := F)
  let W' : WeierstrassCurve F := ⟨1, W.a₂ + δ, 0, 0, W.a₆⟩
  have : W'.IsCharTwoJNeZeroNF := ⟨rfl, rfl, rfl⟩
  have hW' : W'.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.Δ_of_isCharTwoJNeZeroNF_of_char_two]
    have := W.isUnit_Δ
    rwa [WeierstrassCurve.Δ_of_isCharTwoJNeZeroNF_of_char_two] at this
  refine ⟨W', hW', trace_eq_neg_of_fibres W W' (.refl F) fun x => ?_⟩
  have h₁ : W.a₁ = 1 := WeierstrassCurve.a₁_of_isCharTwoJNeZeroNF W
  have h₃ : W.a₃ = 0 := WeierstrassCurve.a₃_of_isCharTwoJNeZeroNF W
  have h₄ : W.a₄ = 0 := WeierstrassCurve.a₄_of_isCharTwoJNeZeroNF W
  rw [← hδ x (x ^ 3 + W.a₂ * x ^ 2 + W.a₆)]
  congr 1 <;> refine Nat.card_congr (Equiv.subtypeEquivRight fun y => ?_) <;>
    simp only [WeierstrassCurve.Affine.equation_iff, h₁, h₃, h₄, W', Equiv.refl_apply] <;>
    constructor <;> intro h <;> linear_combination h

private lemma isTrace_neg_of_jEqZeroNF [CharP F 2] (W : WeierstrassCurve F) [W.IsElliptic]
    [W.IsCharTwoJEqZeroNF] : IsTrace F (-W.toAffine.frobeniusTrace) := by
  obtain ⟨δ, hδ⟩ := exists_card_sq_add_mul_shift (F := F)
  have h₁ : W.a₁ = 0 := WeierstrassCurve.a₁_of_isCharTwoJEqZeroNF W
  have h₂ : W.a₂ = 0 := WeierstrassCurve.a₂_of_isCharTwoJEqZeroNF W
  have hΔ := W.isUnit_Δ
  rw [WeierstrassCurve.Δ_of_isCharTwoJEqZeroNF_of_char_two] at hΔ
  let W' : WeierstrassCurve F := ⟨0, 0, W.a₃, W.a₄, W.a₆ + δ * W.a₃ ^ 2⟩
  have : W'.IsCharTwoJEqZeroNF := ⟨rfl, rfl⟩
  have hW' : W'.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.Δ_of_isCharTwoJEqZeroNF_of_char_two]
    exact hΔ
  refine ⟨W', hW', trace_eq_neg_of_fibres W W' (.refl F) fun x => ?_⟩
  rw [← hδ W.a₃ (x ^ 3 + W.a₄ * x + W.a₆)]
  congr 1 <;> refine Nat.card_congr (Equiv.subtypeEquivRight fun y => ?_) <;>
    simp only [WeierstrassCurve.Affine.equation_iff, h₁, h₂, W', Equiv.refl_apply] <;>
    constructor <;> intro h <;> linear_combination h

private lemma isTrace_neg_of_ringChar_eq_two (hF : ringChar F = 2) {β : ℤ} (h : IsTrace F β) :
    IsTrace F (-β) := by
  obtain ⟨W, hW, rfl⟩ := h
  have : CharP F 2 := ringChar.of_eq hF
  obtain ⟨C, hC⟩ := W.exists_variableChange_isCharTwoNF
  rw [← trace_variableChange C W]
  rcases hC with _ | _
  · exact isTrace_neg_of_jNeZeroNF (C • W)
  · exact isTrace_neg_of_jEqZeroNF (C • W)

/-! ### Ordinary traces -/

private lemma pos_of_card {p a : ℕ} (hq : Nat.card F = p ^ a) : 0 < a := by
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · subst h0
    have := Finite.one_lt_card (α := F)
    rw [hq, pow_zero] at this
    exact absurd this (lt_irrefl 1)
  · exact h0

private lemma sq_lt_of_not_dvd {p a : ℕ} (hp : p.Prime) (ha : 0 < a) {β : ℤ}
    (hb : β ^ 2 ≤ 4 * (p : ℤ) ^ a) (hd : ¬(p : ℤ) ∣ β) : β ^ 2 < 4 * (p : ℤ) ^ a :=
  hb.lt_of_ne fun he => hd ((Nat.prime_iff_prime_int.1 hp).dvd_of_dvd_pow (n := 2)
    (by rw [he]; exact dvd_mul_of_dvd_right (dvd_pow_self _ ha.ne') _))

end OrdinaryTraces.Internal

open OrdinaryTraces.Internal

/-- **Negating a Frobenius trace.** Let $F$ be a finite field with $q$ elements. If an integer
$\beta$ is the Frobenius trace $q + 1 - \#E(F)$ of some elliptic curve $E$ over $F$, then $-\beta$
is the Frobenius trace of some elliptic curve over $F$.

Source: W. C. Waterhouse, *Abelian varieties over finite fields*, Annales scientifiques de
l'École Normale Supérieure, 1969. -/
public theorem exists_isElliptic_frobeniusTrace_eq_neg {F : Type*} [Field F] [Finite F] {β : ℤ}
    (h : ∃ W : WeierstrassCurve F, W.IsElliptic ∧ W.toAffine.frobeniusTrace = β) :
    ∃ W : WeierstrassCurve F, W.IsElliptic ∧ W.toAffine.frobeniusTrace = -β := by
  by_cases hF : ringChar F = 2
  · exact isTrace_neg_of_ringChar_eq_two hF h
  · exact isTrace_neg_of_ringChar_ne_two hF h

/-- **Deuring's theorem on ordinary traces.** Let $p$ be a prime and let $F$ be a finite field
with $q = p^a$ elements. Every integer $\beta$ with $\beta^2 \le 4q$ and $p \nmid \beta$ is the
Frobenius trace $q + 1 - \#E(F)$ of some elliptic curve $E$ over $F$, where $\#E(F)$ counts the
points of $E$ over $F$ including the point at infinity.

Source: [M. Deuring, *Die Typen der Multiplikatorenringe elliptischer Funktionenkörper*
(pp. 197–272)][deuring1941typen]. -/
public theorem exists_isElliptic_frobeniusTrace_eq_of_not_dvd {F : Type*} [Field F] [Finite F]
    {p a : ℕ} (hp : p.Prime) (hq : Nat.card F = p ^ a) {β : ℤ} (hb : β ^ 2 ≤ 4 * (p : ℤ) ^ a)
    (hd : ¬(p : ℤ) ∣ β) :
    ∃ W : WeierstrassCurve F, W.IsElliptic ∧ W.toAffine.frobeniusTrace = β := by
  have : Fact p.Prime := ⟨hp⟩
  have := Fintype.ofFinite F
  have : CharP F p := charP_of_card_eq_prime_pow (by rw [← Nat.card_eq_fintype_card, hq])
  have ha := pos_of_card (F := F) hq
  obtain ⟨W, hW, ht⟩ := trace_of_quadratic ha hq (sq_lt_of_not_dvd hp ha hb hd) (Or.inl hd)
  rcases ht with ht | ht
  · exact ⟨W, hW, ht⟩
  · simpa only [neg_neg] using exists_isElliptic_frobeniusTrace_eq_neg ⟨W, hW, ht⟩

end MetaMathlibExt
