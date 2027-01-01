/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.GCDMonoid.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Data.Nat.SuccPred
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Strong divisibility and divisor factors

A term at the gcd of two indices is a gcd of the terms, with no normalization.
The lcm of a finite family is also specified by divisibility. In contrast, the
factorization of a term as a product over its divisors is an equality in the ring.
-/

open Finset

namespace MathlibExt

/-- A sequence in a commutative integral domain has strong divisibility if its terms
at positive indices are nonzero and, for positive `m` and `n`, the term at `m.gcd n`
divides both terms and is divisible by every common divisor. The value at zero is
unrestricted. The domain instance is retained because the definition on the page
assumes an integral domain, though the clauses use only divisibility and nonvanishing.
The page's gcd-domain assumption is left to the consequences that need it. -/
@[expose] public def StrongDivisibility {R : Type*} [CommRing R] [_domain : IsDomain R]
    (a : ℕ → R) : Prop :=
  (∀ n : ℕ, 0 < n → a n ≠ 0) ∧ ∀ m n : ℕ, 0 < m → 0 < n →
    a (m.gcd n) ∣ a m ∧ a (m.gcd n) ∣ a n ∧ ∀ x : R, x ∣ a m → x ∣ a n → x ∣ a (m.gcd n)

namespace StrongDivisibility

variable {R : Type*} [CommRing R] [IsDomain R] {a b : ℕ → R} {m n : ℕ}

/-- A strong divisibility sequence is nonzero at every positive index. -/
public theorem ne_zero (ha : StrongDivisibility a) (hn : 0 < n) : a n ≠ 0 := ha.1 n hn

/-- In a strong divisibility sequence, a term divides each term at a positive
multiple of its index. -/
public theorem dvd (ha : StrongDivisibility a) (hn : 0 < n) (h : m ∣ n) : a m ∣ a n := by
  have hm := Nat.pos_of_dvd_of_pos h hn
  simpa only [Nat.gcd_eq_left h] using (ha.2 m n hm hn).2.1

/-- For positive indices of a strong divisibility sequence, the divisors of the term
at the index gcd are exactly the common divisors of the terms. This test needs no
choice of a gcd operation on the domain. -/
public theorem dvd_gcd_iff (ha : StrongDivisibility a) (hm : 0 < m) (hn : 0 < n) {x : R} :
    x ∣ a (m.gcd n) ↔ x ∣ a m ∧ x ∣ a n := by
  obtain ⟨hl, hr, hg⟩ := ha.2 m n hm hn
  exact ⟨fun h ↦ ⟨h.trans hl, h.trans hr⟩, fun h ↦ hg x h.1 h.2⟩

/-- A sequence in a gcd-domain has strong divisibility if its positive terms are
nonzero and the term at each pair's index gcd is associated to the gcd of the terms.
Only pairs of positive indices are tested, and the gcd need not be normalized. -/
public theorem of_associated_gcd [GCDMonoid R] (hne : ∀ n : ℕ, 0 < n → a n ≠ 0)
    (hg : ∀ m n : ℕ, 0 < m → 0 < n → Associated (a (m.gcd n)) (gcd (a m) (a n))) :
    StrongDivisibility a := by
  refine ⟨hne, ?_⟩
  intro m n hm hn
  have h := hg m n hm hn
  exact ⟨h.dvd.trans (gcd_dvd_left _ _), h.dvd.trans (gcd_dvd_right _ _),
    fun _ hx hy ↦ (dvd_gcd hx hy).trans h.symm.dvd⟩

/-- For a strong divisibility sequence in a gcd-domain and positive `m` and `n`,
the gcd of the two associate classes is the class of the term at `m.gcd n`.
`GCDMonoid R` supplies the operation used by `gcd` on associates, without requiring
normalization. `IsGCDMonoid R` asserts existence but supplies no operation. Use
`StrongDivisibility.dvd_gcd_iff` for the same divisor test without a choice. -/
public theorem gcd_mk [GCDMonoid R] (ha : StrongDivisibility a) (hm : 0 < m) (hn : 0 < n) :
    gcd (Associates.mk (a m)) (Associates.mk (a n)) = Associates.mk (a (m.gcd n)) := by
  obtain ⟨hl, hr, hg⟩ := ha.2 m n hm hn
  rw [Associates.gcd_mk_mk, Associates.mk_eq_mk_iff_associated]
  exact associated_of_dvd_dvd (hg _ (gcd_dvd_left _ _) (gcd_dvd_right _ _)) (dvd_gcd hl hr)

-- If a common divisor of x and y is removed from x, the smaller product is
-- still a common multiple of x*p and y*p. Leastness forces that divisor to be a unit.
private theorem lcm_step_iff [IsGCDMonoid R] {x y p : R} (hx : x ≠ 0) (hy : y ≠ 0) (hp : p ≠ 0) :
    (∀ z, x * (y * p) ∣ z ↔ x * p ∣ z ∧ y * p ∣ z) ↔ IsRelPrime x y := by
  constructor
  · intro h d hd he
    obtain ⟨w, hw⟩ := hd
    have hw0 : w ≠ 0 := right_ne_zero_of_mul (hw ▸ hx : d * w ≠ 0)
    have hdiv : x * (y * p) ∣ w * (y * p) := by
      refine (h _).mpr ⟨?_, dvd_mul_left _ _⟩
      rw [hw, ← mul_assoc, mul_dvd_mul_iff_right hp, mul_comm d w]
      exact mul_dvd_mul_left w he
    have hsmall := (mul_dvd_mul_iff_right (mul_ne_zero hy hp)).mp hdiv
    rw [hw] at hsmall
    exact isUnit_of_dvd_one ((mul_dvd_mul_iff_right hw0).mp (by rwa [one_mul]))
  · intro h z
    rw [← mul_assoc]
    constructor
    · intro hd
      exact ⟨(mul_dvd_mul_right (dvd_mul_right x y) p).trans hd,
        (mul_dvd_mul_right (dvd_mul_left y x) p).trans hd⟩
    rintro ⟨ha, hb⟩
    obtain ⟨w, hw⟩ := (dvd_mul_left p x).trans ha
    rw [hw, mul_comm p w, mul_dvd_mul_iff_right hp] at ha hb ⊢
    exact h.mul_dvd ha hb

private theorem insert_step_iff [IsGCDMonoid R] {s : Finset ℕ} (hn : 0 < n)
    (hlt : ∀ i ∈ s, i < n) (hd : n.properDivisors ⊆ s) (hb : ∀ i ∈ insert n s, b i ≠ 0) :
    (∀ z, (∏ i ∈ insert n s, b i) ∣ z ↔
      (∏ i ∈ n.divisors, b i) ∣ z ∧ (∏ i ∈ s, b i) ∣ z) ↔
    ∀ i ∈ s, ¬ i ∣ n → IsRelPrime (b i) (b n) := by
  have hs : ∀ i ∈ s, b i ≠ 0 := fun i hi ↦ hb i (mem_insert_of_mem hi)
  have hp : (∏ i ∈ n.properDivisors, b i) ≠ 0 := prod_ne_zero_iff.mpr fun i hi ↦ hs i (hd hi)
  have hy : (∏ i ∈ s \ n.properDivisors, b i) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i hi ↦ hs i (mem_sdiff.mp hi).1
  have hns : n ∉ s := fun h ↦ (hlt n h).false
  simp only [prod_insert hns, ← Nat.insert_self_properDivisors hn.ne',
    prod_insert Nat.self_notMem_properDivisors, ← prod_sdiff (f := b) hd]
  rw [lcm_step_iff (hb n (mem_insert_self _ _)) hy hp, isRelPrime_comm, IsRelPrime.prod_left_iff]
  constructor
  · intro h i hi hnd
    exact h i (mem_sdiff.mpr ⟨hi, fun e ↦ hnd (Nat.mem_properDivisors.mp e).1⟩)
  · intro h i hi
    obtain ⟨hs', he⟩ := mem_sdiff.mp hi
    exact h i hs' fun e ↦ he (Nat.mem_properDivisors.mpr ⟨e, hlt i hs'⟩)

private theorem prod_dvd_iff_of_relPrime [IsGCDMonoid R] {s : Finset ℕ}
    (hpos : ∀ i ∈ s, 0 < i) (hclosed : ∀ i ∈ s, i.divisors ⊆ s)
    (hb : ∀ i ∈ s, b i ≠ 0)
    (hrel : ∀ n ∈ s, ∀ j ∈ s, j < n → ¬ j ∣ n → IsRelPrime (b j) (b n)) (z : R) :
    (∏ i ∈ s, b i) ∣ z ↔ ∀ i ∈ s, (∏ d ∈ i.divisors, b d) ∣ z := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert n s hlt ih =>
    have hn := hpos n (mem_insert_self _ _)
    have hd : n.properDivisors ⊆ s := by
      intro d he
      have hd' := hclosed n (mem_insert_self _ _) (Nat.properDivisors_subset_divisors he)
      exact (mem_insert.mp hd').resolve_left (Nat.mem_properDivisors.mp he).2.ne
    have hc : ∀ i ∈ s, i.divisors ⊆ s := by
      intro i hi d he
      have hdi := Nat.le_of_dvd (hpos i (mem_insert_of_mem hi)) (Nat.dvd_of_mem_divisors he)
      exact (mem_insert.mp (hclosed i (mem_insert_of_mem hi) he)).resolve_left
        (lt_of_le_of_lt hdi (hlt i hi)).ne
    have step := (insert_step_iff hn hlt hd hb).mpr fun j hj ↦
      hrel n (mem_insert_self _ _) j (mem_insert_of_mem hj) (hlt j hj)
    have prev := ih (fun i hi ↦ hpos i (mem_insert_of_mem hi)) hc
      (fun i hi ↦ hb i (mem_insert_of_mem hi))
      (fun i hi j hj ↦ hrel i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
    rw [step, prev, forall_mem_insert]

-- A divisor of a new factor can be combined with all factors of a proper divisor.
omit [IsDomain R] in
private theorem dvd_mul_term {g : ℕ} {x : R} (hn : 0 < n) (hg : g ∣ n) (hne : g ≠ n)
    (hf : a n = ∏ d ∈ n.divisors, b d) (hf' : a g = ∏ d ∈ g.divisors, b d)
    (hx : x ∣ b n) : x * a g ∣ a n := by
  rw [hf, hf', ← Nat.insert_self_properDivisors hn.ne', prod_insert Nat.self_notMem_properDivisors]
  exact mul_dvd_mul hx
    (prod_dvd_prod_of_subset _ _ b (Nat.divisors_subset_properDivisors hn.ne' hg hne))

/-- On a finite divisor-closed set of positive indices, suppose the terms of a strong
divisibility sequence in a gcd-domain are products of `b` over divisors. The product
of `b` over the whole set is a least common multiple of the terms, in the sense of
divisibility. No values of `b` outside the set are constrained. -/
public theorem prod_dvd_iff [IsGCDMonoid R] (ha : StrongDivisibility a) {s : Finset ℕ}
    (hpos : ∀ i ∈ s, 0 < i) (hclosed : ∀ i ∈ s, i.divisors ⊆ s)
    (hfac : ∀ i ∈ s, a i = ∏ d ∈ i.divisors, b d) (z : R) :
    (∏ i ∈ s, b i) ∣ z ↔ ∀ i ∈ s, a i ∣ z := by
  have hb : ∀ i ∈ s, b i ≠ 0 := by
    intro i hi
    apply ne_zero_of_dvd_ne_zero (ha.ne_zero (hpos i hi))
    rw [hfac i hi]
    exact dvd_prod_of_mem b (Nat.mem_divisors_self i (hpos i hi).ne')
  have hrel : ∀ n ∈ s, ∀ j ∈ s, j < n → ¬ j ∣ n → IsRelPrime (b j) (b n) := by
    intro n hn j hj hlt hnd x hx hy
    have hnj : ¬ n ∣ j := fun h ↦ (not_le_of_gt hlt) (Nat.le_of_dvd (hpos j hj) h)
    have hg := Nat.gcd_pos_of_pos_left n (hpos j hj)
    have hgf := hfac (j.gcd n) (hclosed j hj
      (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, (hpos j hj).ne'⟩))
    have h1 := dvd_mul_term (hpos j hj) (Nat.gcd_dvd_left j n)
      (mt Nat.gcd_eq_left_iff_dvd.mp hnd) (hfac j hj) hgf hx
    have h2 := dvd_mul_term (hpos n hn) (Nat.gcd_dvd_right j n)
      (mt Nat.gcd_eq_right_iff_dvd.mp hnj) (hfac n hn) hgf hy
    have h := (ha.2 j n (hpos j hj) (hpos n hn)).2.2 _ h1 h2
    exact isUnit_of_dvd_one ((mul_dvd_mul_iff_right (ha.ne_zero hg)).mp (by rwa [one_mul]))
  rw [prod_dvd_iff_of_relPrime hpos hclosed hb hrel]
  exact forall_congr' fun i ↦ forall_congr' fun hi ↦ by rw [hfac i hi]

variable [IsGCDMonoid R]

private theorem proper_dvd (ha : StrongDivisibility a) (hn : 0 < n)
    (hfac : ∀ j ∈ n.properDivisors, a j = ∏ d ∈ j.divisors, b d) :
    (∏ d ∈ n.properDivisors, b d) ∣ a n := by
  have hc : ∀ j ∈ n.properDivisors, j.divisors ⊆ n.properDivisors := by
    intro j hj
    obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp hj
    exact Nat.divisors_subset_properDivisors hn.ne' hd hlt.ne
  apply (ha.prod_dvd_iff (fun _ h ↦ Nat.pos_of_mem_properDivisors h) hc hfac _).mpr
  exact fun j hj ↦ ha.dvd hn (Nat.mem_properDivisors.mp hj).1

/-- For a strong divisibility sequence in a gcd-domain and a positive `n`, let `b`
be given only on the proper divisors of `n`. If each corresponding term is the product
of the factors at its divisors, the product of all the given factors divides `a n`.
There is a unique nonzero new factor giving exact equality, including for `n = 1`,
when the given family is empty. The equations already force the given factors to be
nonzero. -/
public theorem extend_factorization (ha : StrongDivisibility a) (hn : 0 < n)
    (b : n.properDivisors → R)
    (hfac : ∀ j : n.properDivisors, a j.val = ∏ d : n.properDivisors with d.val ∣ j.val, b d) :
    (∏ d, b d) ∣ a n ∧ ∃! x : R, x ≠ 0 ∧ a n = x * ∏ d, b d := by
  let c := fun i : ℕ ↦ if h : i ∈ n.properDivisors then b ⟨i, h⟩ else 1
  have hcb (i : n.properDivisors) : c i.val = b i := dite_eq_left i.property
  have hprod : (∏ d ∈ n.properDivisors, c d) = ∏ d, b d := by
    rw [← prod_coe_sort]
    exact prod_congr rfl fun i _ ↦ hcb i
  have hd : (∏ d, b d) ∣ a n := by
    rw [← hprod]
    apply ha.proper_dvd hn
    intro j hj
    rw [hfac ⟨j, hj⟩]
    have hj' := Nat.pos_of_mem_properDivisors hj
    obtain ⟨hdj, hlt⟩ := Nat.mem_properDivisors.mp hj
    have sub := Nat.divisors_subset_properDivisors hn.ne' hdj hlt.ne
    refine prod_bij (fun d _ ↦ d.val) ?_ ?_ ?_ ?_
    · exact fun _ h ↦ Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2, hj'.ne'⟩
    · exact fun _ _ _ _ h ↦ Subtype.ext h
    · exact fun i hi ↦ ⟨⟨i, sub hi⟩, mem_filter.mpr ⟨mem_univ _, Nat.dvd_of_mem_divisors hi⟩, rfl⟩
    · exact fun d _ ↦ (hcb d).symm
  refine ⟨hd, ?_⟩
  have hp := ne_zero_of_dvd_ne_zero (ha.ne_zero hn) hd
  obtain ⟨x, hx⟩ := hd
  rw [mul_comm] at hx
  exact ⟨x, ⟨left_ne_zero_of_mul (hx ▸ ha.ne_zero hn), hx⟩,
    fun _ h ↦ mul_right_cancel₀ hp (h.2.symm.trans hx)⟩

-- The value chosen at an index is used only after proving that the required
-- quotient exists. No positive index depends on the value at zero.
private noncomputable def factors (a : ℕ → R) (n : ℕ) : R :=
  Nat.strongRecOn (motive := fun _ ↦ R) n fun i prev ↦
    Classical.epsilon fun x ↦ a i = x * ∏ d : i.properDivisors, prev d.val
      (Nat.mem_properDivisors.mp d.property).2

private theorem factors_spec (ha : StrongDivisibility a) (hn : 0 < n) :
    a n = ∏ d ∈ n.divisors, factors a d := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hd := ha.proper_dvd (b := factors a) hn fun i hi ↦
      ih i (Nat.mem_properDivisors.mp hi).2 (Nat.pos_of_mem_properDivisors hi)
    obtain ⟨x, hx⟩ := hd
    have hex : ∃ x, a n = x * ∏ d : n.properDivisors, factors a d.val := by
      rw [prod_coe_sort]
      exact ⟨x, hx.trans (mul_comm _ _)⟩
    rw [← Nat.insert_self_properDivisors hn.ne', prod_insert Nat.self_notMem_properDivisors,
      ← prod_coe_sort]
    conv => rhs; lhs; unfold factors; rw [Nat.strongRecOn_eq]
    exact Classical.epsilon_spec hex

/-- A strong divisibility sequence in a gcd-domain has a unique family of nonzero
factors indexed by the positive integers. Each term is exactly the product of the
factors over its positive divisors, including the index itself. In particular the
first factor is `a 1`. No equality is taken modulo units. -/
public theorem existsUnique_divisorFactors (ha : StrongDivisibility a) :
    ∃! b : ℕ+ → R, (∀ n, b n ≠ 0) ∧ ∀ n : ℕ+,
      a n.val = ∏ d : n.val.divisors, b ⟨d.val, Nat.pos_of_mem_divisors d.property⟩ := by
  refine ⟨fun n ↦ factors a n.val, ⟨?_, ?_⟩, ?_⟩
  · intro n
    apply ne_zero_of_dvd_ne_zero (ha.ne_zero n.pos)
    rw [ha.factors_spec n.pos]
    exact dvd_prod_of_mem _ (Nat.mem_divisors_self _ n.ne_zero)
  · intro n
    exact (ha.factors_spec n.pos).trans (prod_coe_sort _ (factors a)).symm
  rintro b ⟨_, hb⟩
  let c (i : ℕ) := if h : 0 < i then b ⟨i, h⟩ else 1
  have hfac (i : ℕ) (hi : 0 < i) : a i = ∏ d ∈ i.divisors, c d := by
    rw [← prod_coe_sort]
    refine (hb ⟨i, hi⟩).trans (prod_congr rfl ?_)
    intro d _
    symm
    exact dite_eq_left (Nat.pos_of_mem_divisors d.property)
  have heq (i : ℕ) (hi : 0 < i) : c i = factors a i := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have hp : (∏ d ∈ i.properDivisors, c d) = ∏ d ∈ i.properDivisors, factors a d := by
        exact prod_congr rfl fun d hd ↦ ih d (Nat.mem_properDivisors.mp hd).2
          (Nat.pos_of_mem_properDivisors hd)
      have h := (hfac i hi).symm.trans (ha.factors_spec hi)
      rw [← Nat.insert_self_properDivisors hi.ne', prod_insert Nat.self_notMem_properDivisors,
        prod_insert Nat.self_notMem_properDivisors, hp] at h
      have hd := ha.proper_dvd (b := factors a) hi fun _ hd ↦
        ha.factors_spec (Nat.pos_of_mem_properDivisors hd)
      exact mul_right_cancel₀ (ne_zero_of_dvd_ne_zero (ha.ne_zero hi) hd) h
  funext i
  exact (show c i.val = b i from dite_eq_left i.pos).symm.trans (heq i.val i.pos)

/-- In a gcd-domain, let `b` be nonzero on the positive indices up to `N ≥ 1`.
Every prefix product is a least common multiple of the corresponding divisor products
if and only if the factors at incomparable indices are relatively prime: every common
divisor is a unit. There is no strong divisibility assumption on the divisor products,
and no value of `b` outside the prefix is constrained. -/
public theorem prefix_lcm_iff (N : ℕ+) (hb : ∀ i ∈ Icc 1 N.val, b i ≠ 0) :
    (∀ n ∈ Icc 1 N.val, ∀ z : R, (∏ i ∈ Icc 1 n, b i) ∣ z ↔
      ∀ j ∈ Icc 1 n, (∏ d ∈ j.divisors, b d) ∣ z) ↔
    ∀ n ∈ Icc 1 N.val, ∀ j ∈ Ico 1 n, ¬ j ∣ n → IsRelPrime (b j) (b n) := by
  constructor
  · intro h n hn j hj hnd
    have hn' := mem_Icc.mp hn
    have hj' := mem_Ico.mp hj
    have hprev : Ico 1 n = Icc 1 (n - 1) := by
      rw [← Ico_add_one_right_eq_Icc, Nat.sub_add_cancel hn'.1]
    have hd : n.properDivisors ⊆ Ico 1 n := fun _ hi ↦
      mem_Ico.mpr ⟨Nat.pos_of_mem_properDivisors hi, (Nat.mem_properDivisors.mp hi).2⟩
    have hb' : ∀ i ∈ insert n (Ico 1 n), b i ≠ 0 := by
      rw [insert_right_Ico hn'.1]
      exact fun i hi ↦ hb i (Icc_subset_Icc le_rfl hn'.2 hi)
    have hn1 : n - 1 ∈ Icc 1 N.val := mem_Icc.mpr
      ⟨hj'.1.trans (Nat.le_sub_one_of_lt hj'.2), (Nat.sub_le _ _).trans hn'.2⟩
    refine (insert_step_iff hn'.1 (fun _ hi ↦ (mem_Ico.mp hi).2) hd hb').mp ?_ j hj hnd
    intro z
    rw [insert_right_Ico hn'.1, h n hn, ← insert_right_Ico hn'.1, forall_mem_insert,
      hprev, h _ hn1]
  · intro h n hn z
    have hsub : Icc 1 n ⊆ Icc 1 N.val := Icc_subset_Icc le_rfl (mem_Icc.mp hn).2
    refine prod_dvd_iff_of_relPrime (fun _ hi ↦ (mem_Icc.mp hi).1) ?_
      (fun i hi ↦ hb i (hsub hi)) ?_ z
    · intro i hi d hd
      have hi' := mem_Icc.mp hi
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
        (Nat.le_of_dvd hi'.1 (Nat.dvd_of_mem_divisors hd)).trans hi'.2⟩
    · intro i hi j hj hji
      exact h i (hsub hi) j (mem_Ico.mpr ⟨(mem_Icc.mp hj).1, hji⟩)

end StrongDivisibility

end MathlibExt
