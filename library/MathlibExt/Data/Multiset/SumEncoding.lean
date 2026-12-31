/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.BigOperators

/-!
# Universal sum encodings of bounded multisets

This file states the sum-based injective multiset encodings behind Lemma 5 and
Corollary 6 of Xu, Hu, Leskovec and Jegelka, *How Powerful are Graph Neural
Networks?*, ICLR 2019. Each encoding is an idealized function `f` whose
multiset sum `M ↦ (M.map f).sum` is injective on multisets of size below a bound
`N`, hence universal: every multiset function `g` factors through the sum. The
rational digit backbone writes each element as a power of a base `b ≥ max N 2`.

## Main results

- `exists_rat_sum_injOn_bounded_multiset`: if `X` is countable then some
  `f : X → ℚ` is injective with `(M.map f).sum` injective on `{M | M.card < N}`.
- `exists_sum_universal_bounded_multiset`: if `X` is countable then some
  `f : X → ℝ` has `(M.map f).sum` injective on `{M | M.card < N}` and every
  `g : Multiset X → β` factors through that sum there.
- `exists_vec_sum_universal_bounded_multiset`: if `X` is countable and `n ≠ 0`
  then some `f : X → Fin n → ℝ` has `(M.map f).sum` injective on
  `{M | M.card < N}` and every `g : Multiset X → β` factors through that sum.
-/

@[expose] public section

namespace Multiset

universe u v

private theorem split_zero {E : Multiset ℕ} :
    E = Multiset.replicate (Multiset.count 0 E) 0 +
      Multiset.filter (fun k => k ≠ 0) E := by
  rw [← filter_eq' E 0]
  exact (filter_add_not (fun k => k = 0) E).symm

/-- If every entry of a multiset of natural numbers is nonzero, subtracting one from
all entries and then adding one recovers the multiset. -/
private theorem shift_roundtrip {R : Multiset ℕ}
    (hR : ∀ k ∈ R, k ≠ 0) :
    (R.map (fun k => k - 1)).map (fun k => k + 1) = R := by
  rw [map_map]
  refine (map_congr rfl ?_).trans (map_id R)
  exact fun k hk => Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (hR k hk))

private theorem sum_split {b : ℕ} {E : Multiset ℕ} :
    (E.map (fun k => b ^ k)).sum = Multiset.count 0 E +
      b * (((Multiset.filter (fun k => k ≠ 0) E).map
        (fun k => k - 1)).map (fun k => b ^ k)).sum := by
  have hR : ∀ k ∈ E.filter (· ≠ 0), k ≠ 0 := fun _ hk => (mem_filter.mp hk).2
  conv_lhs => rw [@split_zero E, map_add, sum_add, ← shift_roundtrip hR]
  simp only [map_replicate, pow_zero, sum_replicate, nsmul_one, Nat.cast_id,
    map_map, Function.comp_def, pow_succ', sum_map_mul_left]

private theorem eq_zero_of_powSum_zero {b : ℕ} (hb : 0 < b)
    {E : Multiset ℕ}
    (h : (E.map (fun k => b ^ k)).sum = 0) : E = 0 := by
  by_contra hne
  obtain ⟨k, hk⟩ := exists_mem_of_ne_zero hne
  exact (pow_ne_zero k hb.ne') (sum_eq_zero_iff.mp h _ (mem_map_of_mem _ hk))

private theorem powSum_inj_aux {b : ℕ} (hb : 2 ≤ b) :
    ∀ (n : ℕ) (E1 E2 : Multiset ℕ),
      (E1.map (fun k => b ^ k)).sum = n →
      (E2.map (fun k => b ^ k)).sum = n →
      E1.card < b → E2.card < b → E1 = E2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E1 E2 h1 h2 hc1 hc2
    have hbpos : 0 < b := by omega
    by_cases hn : n = 0
    · subst hn
      have z1 : E1 = 0 := eq_zero_of_powSum_zero hbpos h1
      have z2 : E2 = 0 := eq_zero_of_powSum_zero hbpos h2
      rw [z1, z2]
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      let tail (E : Multiset ℕ) := (E.filter (· ≠ 0)).map (· - 1)
      let q (E : Multiset ℕ) := ((tail E).map (fun k => b ^ k)).sum
      have peel (E : Multiset ℕ) (h : (E.map (fun k => b ^ k)).sum = n) (hc : E.card < b) :
          (tail E).card < b ∧ n = n % b + b * q E ∧
            E = replicate (n % b) 0 + (tail E).map (· + 1) := by
        have hs : n = E.count 0 + b * q E := h.symm.trans sum_split
        have hd : n % b = E.count 0 := by
          rw [hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ((count_le_card 0 E).trans_lt hc)]
        rw [hd]
        refine ⟨?_, hs, ?_⟩
        · unfold tail
          rw [card_map]
          exact (card_le_card (filter_le _ _)).trans_lt hc
        · unfold tail
          rw [shift_roundtrip (R := E.filter (· ≠ 0)) (fun _ hk => (mem_filter.mp hk).2)]
          exact split_zero
      obtain ⟨ht1, hs1, hr1⟩ := peel E1 h1 hc1
      obtain ⟨ht2, hs2, hr2⟩ := peel E2 h2 hc2
      have hq : q E1 = q E2 :=
        Nat.mul_left_cancel hbpos (Nat.add_left_cancel (hs1.symm.trans hs2))
      have hlt : q E1 < n := by
        have hle : 2 * q E1 ≤ b * q E1 := Nat.mul_le_mul_right _ hb
        omega
      have ht : tail E1 = tail E2 := ih _ hlt _ _ rfl hq.symm ht1 ht2
      rw [hr1, hr2, ht]

/-- If `α` is inhabited and `s : α → γ` is injective on `S`, every `g : α → β`
factors through `s` on `S`. -/
private theorem exists_factor_of_injOn {α γ β : Type*}
    [Inhabited α] (s : α → γ) (S : Set α) (hs : Set.InjOn s S)
    (g : α → β) :
    ∃ φ : γ → β, ∀ x ∈ S, g x = φ (s x) := by
  exact ⟨g ∘ Function.invFunOn s S, fun _ hx => congrArg g (hs.leftInvOn_invFunOn hx).symm⟩

/-- Summing the real casts of a rational-valued function over a multiset is the cast
of the rational sum. -/
theorem sum_map_ratCast {X : Type*} (f : X → ℚ) (M : Multiset X) :
    (M.map (fun x => (f x : ℝ))).sum = (((M.map f).sum : ℚ) : ℝ) := by
  exact M.sum_hom' (Rat.castHom ℝ) f

/-- If the `i`-th coordinate of `fv x` is `fs x` for every `x`, then the `i`-th coordinate
of the sum of `fv` over a multiset is the sum of `fs`. -/
theorem sum_map_apply_eq {X : Type*} {n : ℕ} (fs : X → ℝ)
    (fv : X → Fin n → ℝ) (M : Multiset X) (i : Fin n)
    (h : ∀ x, fv x i = fs x) :
    ((M.map fv).sum) i = (M.map fs).sum := by
  rw [← funext h]
  exact (M.sum_hom' (Pi.evalAddMonoidHom (fun _ => ℝ) i) fv).symm

/-- If `X` is countable then some idealized update function `f : X → ℚ` is
injective and its multiset sum `M ↦ (M.map f).sum` is injective on
`{M | M.card < N}`. The rational encoding of Xu, Hu, Leskovec and Jegelka,
*How Powerful are Graph Neural Networks?*, ICLR 2019. -/
theorem exists_rat_sum_injOn_bounded_multiset {X : Type u} [Countable X] (N : ℕ) :
    ∃ f : X → ℚ,
      Function.Injective f ∧
      Set.InjOn (fun M : Multiset X => (M.map f).sum) {M | M.card < N} := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (α := X)
  set b : ℕ := max N 2 with hbdef
  have hb : 2 ≤ b := by rw [hbdef]; exact le_max_right N 2
  have hNb : N ≤ b := by rw [hbdef]; exact le_max_left N 2
  refine ⟨fun x => ((b ^ e x : ℕ) : ℚ), ?_, ?_⟩
  · apply Function.Injective.comp Nat.cast_injective
    apply Function.Injective.comp _ he
    exact Nat.pow_right_injective hb
  · intro M1 hM1 M2 hM2 heq
    have hnat : ((M1.map e).map (fun k => b ^ k)).sum =
        ((M2.map e).map (fun k => b ^ k)).sum := by
      apply Nat.cast_injective (R := ℚ)
      simpa only [Nat.cast_multiset_sum, map_map, Function.comp_def] using heq
    apply map_injective he
    refine powSum_inj_aux hb _ _ _ hnat rfl ?_ ?_
    · rw [card_map]; exact lt_of_lt_of_le hM1 hNb
    · rw [card_map]; exact lt_of_lt_of_le hM2 hNb

/-- If `X` is countable then some idealized update function `f : X → ℝ` has an
injective multiset sum `M ↦ (M.map f).sum` on `{M | M.card < N}`, and every
`g : Multiset X → β` factors as `g M = φ (M.map f).sum` there. The universal sum
encoding of Xu, Hu, Leskovec and Jegelka, *How Powerful are Graph Neural
Networks?*, ICLR 2019. -/
theorem exists_sum_universal_bounded_multiset {X : Type u} [Countable X] (N : ℕ) :
    ∃ f : X → ℝ,
      Set.InjOn (fun M : Multiset X => (M.map f).sum) {M | M.card < N} ∧
      ∀ {β : Type v} (g : Multiset X → β),
        ∃ φ : ℝ → β, ∀ M : Multiset X, M.card < N → g M = φ (M.map f).sum := by
  obtain ⟨fq, _, hfinjOn⟩ :=
    exists_rat_sum_injOn_bounded_multiset (X := X) N
  have hs : Set.InjOn (fun M : Multiset X =>
      (M.map (fun x => (fq x : ℝ))).sum) {M | M.card < N} := by
    intro M1 hM1 M2 hM2 heq
    simp only at heq
    rw [sum_map_ratCast fq M1, sum_map_ratCast fq M2] at heq
    exact hfinjOn hM1 hM2 (Rat.cast_injective heq)
  exact ⟨_, hs, fun g => exists_factor_of_injOn _ _ hs g⟩

/-- If `X` is countable and `n ≠ 0` (`[NeZero n]`) then some idealized update
function `f : X → Fin n → ℝ` has an injective multiset sum on
`{M | M.card < N}`, and every `g : Multiset X → β` factors as
`g M = φ (M.map f).sum` there. The vector universal sum encoding of Xu, Hu,
Leskovec and Jegelka, *How Powerful are Graph Neural Networks?*, ICLR 2019. -/
theorem exists_vec_sum_universal_bounded_multiset {X : Type u} [Countable X]
    (N n : ℕ) [NeZero n] :
    ∃ f : X → Fin n → ℝ,
      Set.InjOn (fun M : Multiset X => (M.map f).sum) {M | M.card < N} ∧
      ∀ {β : Type v} (g : Multiset X → β),
        ∃ φ : (Fin n → ℝ) → β, ∀ M : Multiset X, M.card < N → g M = φ (M.map f).sum := by
  obtain ⟨fs, hsInj, _⟩ := exists_sum_universal_bounded_multiset.{u, v} (X := X) N
  let fv (x : X) (_ : Fin n) := fs x
  have hs : Set.InjOn (fun M : Multiset X => (M.map fv).sum) {M | M.card < N} := by
    intro M1 hM1 M2 hM2 heq
    apply hsInj hM1 hM2
    simpa only [sum_map_apply_eq fs fv _ 0 (fun _ => rfl)] using congrFun heq (0 : Fin n)
  exact ⟨fv, hs, fun g => exists_factor_of_injOn _ _ hs g⟩

end Multiset
