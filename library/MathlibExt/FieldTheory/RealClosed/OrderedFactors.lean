/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.GroupTheory.Sylow
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Polynomial factors and signs over ordered real closed fields
-/

open Module Polynomial Set IntermediateField

namespace MathlibExt

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

-- Completing the characteristic polynomial of an element outside K gives a nonsquare in K.
private lemma shifted_square [CharZero K] (hd : finrank K L = 2) (x : L)
    (hx : x ∉ range (algebraMap K L)) :
    ∃ a d : K, ¬IsSquare d ∧ (x - algebraMap K L a) ^ 2 = algebraMap K L d := by
  let : Algebra.IsQuadraticExtension K L := { finrank_eq_two' := hd }
  let : CharZero L := Algebra.charZero_of_charZero K L
  let a := Algebra.trace K L x / 2
  let d := a ^ 2 - Algebra.norm K x
  have he : (x - algebraMap K L a) ^ 2 = algebraMap K L d := by
    have h := Algebra.IsQuadraticExtension.sq_eq_trace_smul_sub_norm K x
    rw [Algebra.smul_def] at h
    simp only [d, a, map_sub, map_pow, map_div₀, map_ofNat]
    linear_combination h
  refine ⟨a, d, ?_, he⟩
  intro hs
  obtain ⟨z, hz⟩ := (isSquare_iff_exists_sq d).mp hs
  rw [hz, map_pow] at he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · exact hx ⟨z + a, by rw [map_add, ← h, sub_add_cancel]⟩
  · exact hx ⟨-z + a, by rw [map_add, map_neg, ← h, sub_add_cancel]⟩

private lemma nonsquare_of_quadratic [CharZero K] (hd : finrank K L = 2) :
    ∃ d : K, ¬IsSquare d ∧ IsSquare (algebraMap K L d) := by
  have h : ¬Function.Surjective (algebraMap K L) := by
    intro hs
    have h1 := Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
      ⟨(algebraMap K L).injective, hs⟩
    omega
  unfold Function.Surjective at h
  obtain ⟨x, hx⟩ := not_forall.mp h
  obtain ⟨a, d, hn, he⟩ := shifted_square hd x hx
  exact ⟨d, hn, (isSquare_iff_exists_sq _).mpr ⟨_, he.symm⟩⟩

variable [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]

-- For a non-scalar x write (x - a)² = d < 0. Taking s² = a² - d with s positive gives
-- (x + s)² = 2(a + s)x and a + s > 0, so division by a square root is safe.
private lemma quadratic_all_squares (hd : finrank K L = 2) (x : L) : IsSquare x := by
  by_cases hx : x ∈ range (algebraMap K L)
  · obtain ⟨c, rfl⟩ := hx
    rcases le_or_gt 0 c with hc | hc
    · exact (IsRealClosed.nonneg_iff_isSquare.mp hc).map _
    obtain ⟨d, hn, hs⟩ := nonsquare_of_quadratic hd
    have hneg : d < 0 := lt_of_not_ge (hn ∘ IsRealClosed.nonneg_iff_isSquare.mp)
    have ht := IsRealClosed.nonneg_iff_isSquare.mp (div_pos_of_neg_of_neg hc hneg).le
    simpa only [← map_mul, div_mul_cancel₀ _ hneg.ne] using (ht.map (algebraMap K L)).mul hs
  obtain ⟨a, d, hn, he⟩ := shifted_square hd x hx
  have hneg : d < 0 := lt_of_not_ge (hn ∘ IsRealClosed.nonneg_iff_isSquare.mp)
  obtain ⟨t, ht⟩ := IsRealClosed.exists_eq_pow_of_nonneg
    (sub_nonneg.mpr (hneg.le.trans (sq_nonneg a))) (n := 2) (by decide)
  have hlt : |a| < |t| := sq_lt_sq.mp (by linarith only [ht, hneg])
  have hpos : 0 < 2 * (a + |t|) := mul_pos zero_lt_two (by linarith only [neg_le_abs a, hlt])
  obtain ⟨u, hu⟩ := IsRealClosed.exists_eq_pow_of_nonneg hpos.le (n := 2) (by decide)
  refine (isSquare_iff_exists_sq _).mpr ⟨(x + algebraMap K L |t|) / algebraMap K L u, ?_⟩
  have hu0 : u ≠ 0 := by rintro rfl; simp [hu] at hpos
  have hu' : algebraMap K L u ≠ 0 := (_root_.map_ne_zero _).mpr hu0
  rw [div_pow, eq_div_iff (pow_ne_zero _ hu'),
    ← map_pow, ← hu, map_mul, map_ofNat, map_add, add_sq, ← map_pow, sq_abs, ← ht, map_sub, map_pow]
  linear_combination -he

-- Peel off a quadratic subextension of a Galois extension of degree 2^(n+1).
private lemma quadratic_step {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] {n : ℕ} (h : finrank F E = 2 ^ (n + 1)) :
    ∃ M : IntermediateField F E, finrank F M = 2 ∧ finrank M E = 2 ^ n := by
  have hd : 2 ^ n ∣ Nat.card Gal(E/F) := by
    rw [IsGalois.card_aut_eq_finrank, h, pow_succ]
    exact dvd_mul_right _ _
  obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime 2 hd
  have ht := (finrank_fixedField_eq_card H).trans hH
  refine ⟨fixedField H, ?_, ht⟩
  apply Nat.mul_right_cancel (show 0 < 2 ^ n by positivity)
  rw [← ht, finrank_mul_finrank, ht, h, pow_succ']

-- The Sylow fixed field has odd degree, hence degree one. Two successive quadratic
-- extensions are impossible because every element of the first is already a square.
private lemma galois_degree_bound [FiniteDimensional K L] [IsGalois K L] : finrank K L ≤ 2 := by
  let P : Sylow 2 Gal(L/K) := Classical.arbitrary _
  let M := fixedField (P : Subgroup Gal(L/K))
  have hodd : Odd (finrank K M) := by
    rw [finrank_eq_fixingSubgroup_index, fixingSubgroup_fixedField, ← Nat.not_even_iff_odd,
      even_iff_two_dvd]
    exact P.not_dvd_index
  have hM : finrank K M = 1 := by
    obtain ⟨x, hx⟩ := Field.exists_primitive_element K M
    have he := (Field.primitive_element_iff_minpoly_natDegree_eq K x).mp hx
    obtain ⟨y, hy⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f := minpoly K x)
      (he.symm ▸ hodd)
    by_contra hn
    exact (minpoly.irreducible (IsIntegral.of_finite K x)).not_isRoot_of_natDegree_ne_one
      (he.trans_ne hn) hy
  obtain ⟨n, hn⟩ := P.isPGroup.exists_card_eq
  have h : finrank K L = 2 ^ n := by
    rw [← finrank_mul_finrank K M L, hM, one_mul]
    exact (finrank_fixedField_eq_card _).trans hn
  match n with
  | 0 | 1 => simp [h]
  | n + 2 =>
    obtain ⟨F, hF, hL⟩ := quadratic_step h
    obtain ⟨E, hE, _⟩ := quadratic_step hL
    obtain ⟨d, hd, _⟩ := nonsquare_of_quadratic hE
    exact (hd (quadratic_all_squares hF d)).elim

private lemma irreducible_degree_bound {f : K[X]} (hi : Irreducible f) : f.natDegree ≤ 2 := by
  have : IsGalois K f.SplittingField := IsGalois.of_separable_splitting_field hi.separable
  have hd := Polynomial.Irreducible.natDegree_dvd_finrank hi (SplittingField.splits f)
  exact (Nat.le_of_dvd finrank_pos hd).trans galois_degree_bound

private lemma monic_factor_shape {f : K[X]} (hm : f.Monic) (hi : Irreducible f) :
    (∃ a, f = X - C a) ∨ ∃ p q, q ≠ 0 ∧ f = (X - C p) ^ 2 + C (q ^ 2) := by
  have hle := irreducible_degree_bound hi
  have hp := hi.natDegree_pos
  by_cases h : f.natDegree = 1
  · exact .inl ⟨-f.coeff 0, by rw [map_neg, sub_neg_eq_add]; exact hm.eq_X_add_C h⟩
  have hd : f.natDegree = 2 := by omega
  let p := -(f.coeff 1 / 2)
  let d := f.coeff 0 - p ^ 2
  have he : f = (X - C p) ^ 2 + C d := by
    have h1 : f.coeff 1 = -(2 * p) := by unfold p; ring
    have h2 : f.coeff 2 = 1 := hd ▸ hm.coeff_natDegree
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow, hd, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, h2, h1]
    simp only [d, map_one, map_neg, map_mul, map_ofNat, map_sub, map_pow]
    ring
  have hpos : 0 < d := by
    by_contra! hle
    obtain ⟨u, hu⟩ := IsRealClosed.exists_eq_pow_of_nonneg (neg_nonneg.mpr hle) (n := 2) (by decide)
    apply hi.not_isRoot_of_natDegree_ne_one h (x := p + u)
    rw [IsRoot.def, he, eval_add, eval_pow, eval_sub, eval_X, eval_C, eval_C, add_sub_cancel_left,
      ← hu, neg_add_cancel]
  obtain ⟨q, hq⟩ := IsRealClosed.exists_eq_pow_of_nonneg hpos.le (n := 2) (by decide)
  exact .inr ⟨p, q, by rintro rfl; simp [hq] at hpos, he.trans (by rw [hq])⟩

private lemma ordered_factors (f : K[X]) (hf : f ≠ 0) :
    ∃ (c : K) (r s : ℕ) (a : Fin r → K) (p q : Fin s → K), (∀ i, q i ≠ 0) ∧
      f = C c * (∏ j, (X - C (a j))) * ∏ j, ((X - C (p j)) ^ 2 + C (q j ^ 2)) := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases hz : f.natDegree = 0
    · refine ⟨f.coeff 0, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, ?_⟩
      simpa using eq_C_of_natDegree_eq_zero hz
    obtain ⟨g, hm, hi, u, hu⟩ := exists_monic_irreducible_factor f
      (not_isUnit_of_natDegree_pos f (Nat.pos_of_ne_zero hz))
    have hne : u ≠ 0 := right_ne_zero_of_mul (hu.symm.trans_ne hf)
    have hlt : u.natDegree < n := by
      rw [← hn, hu, natDegree_mul hi.ne_zero hne]
      exact Nat.lt_add_of_pos_left hi.natDegree_pos
    obtain ⟨c, r, s, a, p, q, hq, he⟩ := ih _ hlt u hne rfl
    rw [hu, he]
    rcases monic_factor_shape hm hi with ⟨t, rfl⟩ | ⟨x, y, hy, rfl⟩
    · refine ⟨c, r + 1, s, Fin.cons t a, p, q, hq, ?_⟩
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    · refine ⟨c, r, s + 1, a, Fin.cons x p, Fin.cons y q, Fin.forall_fin_succ.mpr ?_, ?_⟩
      · exact ⟨hy, hq⟩
      · rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        ring

/-- Over an ordered real closed field, every nonzero polynomial is a nonzero constant times
linear factors `X - a` and quadratics `(X - p)² + q²` with `q ≠ 0`. Either product may be
empty. Each quadratic is positive everywhere, and the roots in the field are exactly the `a`. -/
public theorem real_closed_positive_quadratic_factors (f : K[X]) (hf : f ≠ 0) :
    ∃ (c : K) (r s : ℕ) (a : Fin r → K) (p q : Fin s → K), c ≠ 0 ∧ (∀ i, q i ≠ 0) ∧
      f = C c * (∏ j, (X - C (a j))) * (∏ j, ((X - C (p j)) ^ 2 + C (q j ^ 2))) ∧
      (∀ t j, 0 < (t - p j) ^ 2 + (q j) ^ 2) ∧ (∀ t, f.eval t = 0 ↔ ∃ j, a j = t) := by
  obtain ⟨c, r, s, a, p, q, hq, he⟩ := ordered_factors f hf
  have hc : c ≠ 0 := by rintro rfl; simp [he] at hf
  have hpos (t : K) (j : Fin s) : 0 < (t - p j) ^ 2 + q j ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (hq j))
  refine ⟨c, r, s, a, p, q, hc, hq, he, hpos, fun t => ?_⟩
  have hn : 0 < ∏ j, ((t - p j) ^ 2 + q j ^ 2) := Finset.prod_pos fun j _ => hpos t j
  simp only [he, eval_mul, eval_C, eval_prod, eval_sub, eval_X, eval_add, eval_pow,
    mul_eq_zero, hn.ne', hc, or_false, false_or, Finset.prod_eq_zero_iff, Finset.mem_univ,
    true_and, sub_eq_zero]
  exact exists_congr fun _ => eq_comm

/-- Over an ordered real closed field a polynomial has constant strict sign on any
order-connected set without a root. Opposite signs at two ordered endpoints force a root
strictly between them. -/
public theorem real_closed_sign_interval (f : K[X]) :
    (∀ J : Set K, OrdConnected J → (∀ t ∈ J, f.eval t ≠ 0) →
      (∀ t ∈ J, 0 < f.eval t) ∨ (∀ t ∈ J, f.eval t < 0)) ∧
    (∀ a b : K, a < b → f.eval a * f.eval b < 0 → ∃ t ∈ Ioo a b, f.eval t = 0) := by
  suffices cross : ∀ a b : K, a < b → f.eval a * f.eval b < 0 →
      ∃ t ∈ Ioo a b, f.eval t = 0 by
    refine ⟨fun J hJ hn => ?_, cross⟩
    by_cases hp : ∀ t ∈ J, 0 < f.eval t
    · exact .inl hp
    push Not at hp
    obtain ⟨x, hx, hfx⟩ := hp
    have hx' := lt_of_le_of_ne hfx (hn x hx)
    right
    intro y hy
    by_contra! h
    have hy' := lt_of_le_of_ne h (hn y hy).symm
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · obtain ⟨t, ht, he⟩ := cross x y hxy (mul_neg_of_neg_of_pos hx' hy')
      exact hn t (hJ.out hx hy (Ioo_subset_Icc_self ht)) he
    · exact hx'.not_ge hy'.le
    · obtain ⟨t, ht, he⟩ := cross y x hyx (mul_neg_of_pos_of_neg hy' hx')
      exact hn t (hJ.out hy hx (Ioo_subset_Icc_self ht)) he
  intro x y hxy hneg
  have hf : f ≠ 0 := by rintro rfl; simp at hneg
  obtain ⟨c, r, s, a, p, q, _, _, he, hp, hr⟩ := real_closed_positive_quadratic_factors f hf
  by_contra! hn
  have hlin (j : Fin r) : 0 ≤ (x - a j) * (y - a j) := by
    rw [← neg_sub (a j) x, ← neg_sub (a j) y, neg_mul_neg, sub_mul_sub_nonneg_iff _ hxy.le]
    by_contra! h
    exact hn (a j) h ((hr _).mpr ⟨j, rfl⟩)
  apply hneg.not_ge
  simp only [he, eval_mul, eval_prod, eval_C, eval_sub, eval_X, eval_pow, eval_add]
  rw [mul_mul_mul_comm, mul_mul_mul_comm c _ c, ← Finset.prod_mul_distrib]
  exact mul_nonneg (mul_nonneg (mul_self_nonneg _) (Finset.prod_nonneg fun j _ => hlin j))
    (mul_nonneg (Finset.prod_pos fun j _ => hp x j).le (Finset.prod_pos fun j _ => hp y j).le)

end MathlibExt
