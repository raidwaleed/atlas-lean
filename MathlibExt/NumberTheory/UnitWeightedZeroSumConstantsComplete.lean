/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.ConsecutiveOrthogonal
public import MathlibExt.Combinatorics.Additive.ConsecutiveZeroSum
public import MathlibExt.Combinatorics.Additive.DavenportElementaryTwo
public import MathlibExt.Combinatorics.Additive.DavenportModuleProd
public import MathlibExt.NumberTheory.EvenIntersectionSubset
public import MathlibExt.NumberTheory.UnitWeightedZeroSumOfDivPrime
public import MathlibExt.NumberTheory.UnitWeightedZeroSumOfEvenUnits
public import MathlibExt.NumberTheory.UnitWeightedZeroSumPrimePowerParity
public import MathlibExt.NumberTheory.WeightedZeroSumCosets
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Padics.PadicVal.Defs
public import MathlibExt.Combinatorics.Additive.ConsecutiveIntervalWeights
public import MathlibExt.Combinatorics.Additive.ConsecutiveWeightedZeroSumRingProd
public import MathlibExt.NumberTheory.UnitWeightedConsecutiveExtremalHalves
public import MathlibExt.NumberTheory.ConsecutiveOddWeights
public import MathlibExt.NumberTheory.WeightOrthogonal
public import MathlibExt.NumberTheory.PowerWeightedDavenportPrime
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unit-weighted zero-sum constants of `ℤ_n`

We prove the remaining theorems from Santanu Mondal, Krishnendu Paul and Shameek Paul,
*On Unit-Weighted Zero-Sum Constants of `ℤ_n`*, INTEGERS 24 (2024), Article A38:
* `consecutive_prod_ge` (Theorem 2.4)
* `exists_unitWeightedZeroSum_card` (Theorem 5.5)
* `exists_weight_mem_subspace` (Corollary 5.7)
* `gao_unit_constant_of_even` (Theorem 6.3)
* `unitEquiv_profile_of_eExtremal` (Theorem 6.6)
* `davenport_proper_subgroup_ge_three` (Corollary 7.7)
* `davenport_unit_pow_ge_three` (Corollary 7.8)
-/

open scoped ArithmeticFunction.Omega

namespace MetaMathlibExt

@[expose] public section

set_option quotPrecheck false in
/-- The set of positive `k` such that every length-`k` sequence in `M` has an `A`-weighted
zero-sum subsequence; `D_A(M)` is its least element. -/
local notation "davenportSet" R:max M:max A:max => {k : ℕ | 0 < k ∧ ∀ x : Fin k → M,
  ∃ I : Finset (Fin k), I.Nonempty ∧
    ∃ a : Fin k → R, (∀ i ∈ I, a i ∈ A) ∧ ∑ i ∈ I, a i • x i = 0}

set_option quotPrecheck false in
/-- The set of positive `k` such that every length-`k` sequence in `M` has an `A`-weighted
zero-sum subsequence of consecutive terms; `C_A(M)` is its least element. -/
local macro "consecutiveSet" R:term:max M:term:max A:term:max : term =>
  `({k : ℕ | 0 < k ∧ ∀ x : Fin k → $M,
    ∃ s t : Fin k, s ≤ t ∧
      ∃ a : Fin k → $R, (∀ i ∈ Finset.Icc s t, a i ∈ $A) ∧ ∑ i ∈ Finset.Icc s t, a i • x i = 0})

set_option quotPrecheck false in
/-- `x : Fin k → ZMod n` is a `U(n)`-weighted zero-sum sequence (all terms used). -/
local notation "IsUnitWeightedZeroSum" n:max x:max =>
  ∃ a : _ → ZMod n, (∀ i, IsUnit (a i)) ∧ ∑ i, a i * x i = 0

set_option quotPrecheck false in
/-- `x : Fin k → ZMod n` has a `U(n)`-weighted zero-sum subsequence of length `L`. -/
local notation "HasUnitWeightedZeroSumOfCard" n:max L:max x:max =>
  ∃ I : Finset _, I.card = L ∧
    ∃ a : _ → ZMod n, (∀ i ∈ I, IsUnit (a i)) ∧ ∑ i ∈ I, a i * x i = 0

set_option quotPrecheck false in
/-- The `ℕ`-indexed sequence `x` of length `L` in `ℤ_n` has no `U(n)`-weighted zero-sum
subsequence of consecutive terms. -/
local notation "NoConsecutiveUnitWeightedZeroSum" n:max L:max x:max =>
  ¬ ∃ s t : ℕ, s ≤ t ∧ t < L ∧ ∃ a : ℕ → ZMod n,
    (∀ i ∈ Finset.Icc s t, IsUnit (a i)) ∧ ∑ i ∈ Finset.Icc s t, a i * x i = 0

section Helpers

-- Two-factor CRT lifts prime-power parity zero-sum existence to any positive modulus `n`.
private theorem unitWeightedZeroSum_of_even_nonDivisible_general {n k : ℕ} (hn : 0 < n)
    (x : Fin k → ZMod n)
    (h : ∀ p ∈ n.primeFactors, ∀ i ∈ Finset.Icc 1 (n.factorization p),
      Even (Finset.univ.filter fun j => ¬ p ^ i ∣ (x j).val).card) :
    ∃ a : Fin k → ZMod n, (∀ j, IsUnit (a j)) ∧ ∑ j, a j * x j = 0 := by
  classical
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      refine ⟨fun _ => 1, fun _ => isUnit_one, ?_⟩
      exact Subsingleton.elim _ _
    · have hn_gt1 : 1 < n := by omega
      let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, hn.ne'⟩
      let r := n.factorization p
      have hr : 0 < r := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp_mem)
      have hpr_dvd : p ^ r ∣ n := Nat.ordProj_dvd n p
      let q := n / p ^ r
      have hn_eq : n = p ^ r * q := (Nat.mul_div_cancel' hpr_dvd).symm
      have hq_pos : 0 < q := by
        by_contra h0
        have hq0 : q = 0 := Nat.eq_zero_of_not_pos h0
        rw [hq0, mul_zero] at hn_eq
        omega
      have hpr_gt1 : 1 < p ^ r := one_lt_pow₀ hp.one_lt hr.ne'
      have hq_lt : q < n := by
        calc
          q = 1 * q := (one_mul q).symm
          _ < p ^ r * q := Nat.mul_lt_mul_of_pos_right hpr_gt1 hq_pos
          _ = n := hn_eq.symm
      have hcop : Nat.Coprime (p ^ r) q := by
        refine Nat.Coprime.pow_left r ?_
        rw [hp.coprime_iff_not_dvd]
        intro hd
        have hpow : p ^ (r + 1) ∣ n := by
          rw [hn_eq, pow_succ]
          exact Nat.mul_dvd_mul_left (p ^ r) hd
        have hle := (hp.pow_dvd_iff_le_factorization hn.ne').mp hpow
        omega
      let e : ZMod n ≃+* ZMod (p ^ r) × ZMod q :=
        (ZMod.ringEquivCongr hn_eq).trans (ZMod.chineseRemainder hcop)
      have he1_val (z : ZMod n) : (e z).1.val = z.val % p ^ r := by
        have : NeZero n := ⟨hn.ne'⟩
        have : NeZero (p ^ r) := ⟨(pow_pos hp.pos r).ne'⟩
        have h1 : (e z).1 = (z.val : ZMod (p ^ r)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val z]
          rw [map_natCast, Prod.fst_natCast]
        rw [h1, ZMod.val_natCast]
      have he2_val (z : ZMod n) : (e z).2.val = z.val % q := by
        have : NeZero n := ⟨hn.ne'⟩
        have : NeZero q := ⟨hq_pos.ne'⟩
        have h2 : (e z).2 = (z.val : ZMod q) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val z]
          rw [map_natCast, Prod.snd_natCast]
        rw [h2, ZMod.val_natCast]
      have h1_even : ∀ i ∈ Finset.Icc 1 r,
          Even (Finset.univ.filter fun j => ¬ p ^ i ∣ ((e (x j)).1).val).card := by
        intro i hi
        have hir : i ≤ r := (Finset.mem_Icc.mp hi).2
        have hdvd_pr : p ^ i ∣ p ^ r := Nat.pow_dvd_pow p hir
        have heq : (Finset.univ.filter fun j => ¬ p ^ i ∣ ((e (x j)).1).val) =
            Finset.univ.filter fun j => ¬ p ^ i ∣ (x j).val := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, he1_val]
          exact not_congr (Nat.dvd_mod_iff hdvd_pr)
        rw [heq]
        exact h p hp_mem i hi
      obtain ⟨a₁, ha₁_u, ha₁_sum⟩ :=
        unitWeightedZeroSum_of_even_nonDivisible hp (fun j => (e (x j)).1) h1_even
      have h2_even : ∀ p' ∈ q.primeFactors, ∀ i ∈ Finset.Icc 1 (q.factorization p'),
          Even (Finset.univ.filter fun j => ¬ p' ^ i ∣ ((e (x j)).2).val).card := by
        intro p' hp' i hi
        have hp'_prime : p'.Prime := Nat.prime_of_mem_primeFactors hp'
        have hp'_dvd_q : p' ∣ q := Nat.dvd_of_mem_primeFactors hp'
        have hp'_dvd_n : p' ∣ n := hp'_dvd_q.trans (hn_eq ▸ dvd_mul_left q (p ^ r))
        have hp'_mem_n : p' ∈ n.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp'_prime, hp'_dvd_n, hn.ne'⟩
        have hne : p' ≠ p := by
          rintro rfl
          exact (hp.coprime_iff_not_dvd.mp (Nat.Coprime.coprime_dvd_left (dvd_pow_self p hr.ne')
            hcop)) hp'_dvd_q
        have hfac : q.factorization p' = n.factorization p' := by
          rw [hn_eq, Nat.factorization_mul (pow_ne_zero r hp.ne_zero) hq_pos.ne', Finsupp.add_apply,
            hp.factorization_pow, Finsupp.single_eq_of_ne hne, zero_add]
        have hi_n : i ∈ Finset.Icc 1 (n.factorization p') := hfac ▸ hi
        have hdvd_q : p' ^ i ∣ q :=
          (Nat.pow_dvd_pow p' (Finset.mem_Icc.mp hi).2).trans (Nat.ordProj_dvd q p')
        have heq : (Finset.univ.filter fun j => ¬ p' ^ i ∣ ((e (x j)).2).val) =
            Finset.univ.filter fun j => ¬ p' ^ i ∣ (x j).val := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, he2_val]
          exact not_congr (Nat.dvd_mod_iff hdvd_q)
        rw [heq]
        exact h p' hp'_mem_n i hi_n
      obtain ⟨a₂, ha₂_u, ha₂_sum⟩ := ih q hq_lt hq_pos (fun j => (e (x j)).2) h2_even
      refine ⟨fun j => e.symm (a₁ j, a₂ j), fun j => ?_, ?_⟩
      · have hprod : IsUnit (a₁ j, a₂ j) := Prod.isUnit_iff.mpr ⟨ha₁_u j, ha₂_u j⟩
        exact hprod.map e.symm.toRingHom
      · apply e.injective
        rw [map_sum, map_zero]
        apply Prod.ext
        · simp only [Prod.fst_sum, map_mul, RingEquiv.apply_symm_apply, Prod.fst_mul, Prod.fst_zero]
          exact ha₁_sum
        · simp only [Prod.snd_sum, map_mul, RingEquiv.apply_symm_apply, Prod.snd_mul, Prod.snd_zero]
          exact ha₂_sum

-- For every positive integer `n`, `2 ^ Ω n ≤ n`.
private theorem two_pow_omega_le {n : ℕ} (hn : 0 < n) : 2 ^ Ω n ≤ n := by
  have hprod := Nat.prod_primeFactorsList hn.ne'
  have hlen : Ω n = n.primeFactorsList.length := ArithmeticFunction.cardFactors_apply
  have hge : ∀ p ∈ n.primeFactorsList, 2 ≤ p := fun p hp =>
    (Nat.prime_of_mem_primeFactorsList hp).two_le
  have haux : ∀ l : List ℕ, (∀ p ∈ l, 2 ≤ p) → 2 ^ l.length ≤ l.prod := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons p l ih =>
      intro hl
      simp only [List.length_cons, List.prod_cons, pow_succ']
      exact Nat.mul_le_mul (hl p (List.mem_cons_self ..))
        (ih fun q hq => hl q (List.mem_cons_of_mem p hq))
  calc
    2 ^ Ω n = 2 ^ n.primeFactorsList.length := by rw [hlen]
    _ ≤ n.primeFactorsList.prod := haux n.primeFactorsList hge
    _ = n := hprod

-- In `ZMod 2`, a sum of indicator values is zero iff the number of `1`s is even.
private theorem even_card_filter_of_sum_zmod2 {α : Type*} (I : Finset α)
    (P : α → Prop) [DecidablePred P]
    (h : ∑ j ∈ I, (if P j then (1 : ZMod 2) else 0) = 0) :
    Even (I.filter P).card := by
  have hsum : ∑ j ∈ I, (if P j then (1 : ZMod 2) else 0) = ((I.filter P).card : ZMod 2) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum, ZMod.natCast_eq_zero_iff] at h
  exact even_iff_two_dvd.mpr h

-- Selecting specified counts from each bucket in a partition gives a subset of the total size.
private theorem exists_subset_of_bucket_counts {α β : Type*} [Fintype α]
    [DecidableEq β] (f : α → β) (B : Finset β) (c : β → ℕ)
    (hc : ∀ b ∈ B, c b ≤ (Finset.univ.filter fun j => f j = b).card) :
    ∃ I : Finset α, I.card = ∑ b ∈ B, c b ∧
      (∀ b ∈ B, (I.filter fun j => f j = b).card = c b) ∧
      ∀ j ∈ I, f j ∈ B := by
  classical
  have hpick : ∀ b : β, b ∈ B → ∃ S : Finset α, S ⊆ Finset.univ.filter (fun j => f j = b) ∧
      S.card = c b := fun b hb => Finset.exists_subset_card_eq (hc b hb)
  choose S hSsub hScard using hpick
  let I : Finset α := B.biUnion fun b => if hb : b ∈ B then S b hb else ∅
  have hdisj : Set.PairwiseDisjoint (B : Set β) fun b => if hb : b ∈ B then S b hb else ∅ := by
    intro b₁ hb₁ b₂ hb₂ hne
    simp only [Finset.mem_coe] at hb₁ hb₂
    simp only [dite_eq_left hb₁, dite_eq_left hb₂, Finset.disjoint_left]
    intro j hj₁ hj₂
    have h1 := (Finset.mem_filter.mp (hSsub b₁ hb₁ hj₁)).2
    have h2 := (Finset.mem_filter.mp (hSsub b₂ hb₂ hj₂)).2
    exact hne (h1.symm.trans h2)
  refine ⟨I, ?_, ?_, ?_⟩
  · rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun b hb => ?_
    simp [dite_eq_left hb, hScard b hb]
  · intro b hb
    have hfilt : I.filter (fun j => f j = b) = S b hb := by
      ext j
      simp only [Finset.mem_filter, I, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨b', hb', hj⟩, hfb⟩
        simp only [dite_eq_left hb'] at hj
        have hfb' := (Finset.mem_filter.mp (hSsub b' hb' hj)).2
        have : b' = b := hfb'.symm.trans hfb
        subst this
        exact hj
      · intro hj
        exact ⟨⟨b, hb, by simpa [dite_eq_left hb] using hj⟩,
          (Finset.mem_filter.mp (hSsub b hb hj)).2⟩
    rw [hfilt, hScard b hb]
  · intro j hj
    obtain ⟨b, hb, hjS⟩ := Finset.mem_biUnion.mp hj
    simp only [dite_eq_left hb] at hjS
    have hfb := (Finset.mem_filter.mp (hSsub b hb hjS)).2
    exact hfb.symm ▸ hb

-- Given nonnegative capacities `cap b` with `t ≤ ∑ b ∈ B, cap b`, there exist `k b ≤ cap b`
-- summing to `t`.
private theorem exists_le_sum_eq {β : Type*} (B : Finset β) (cap : β → ℕ)
    {t : ℕ} (ht : t ≤ ∑ b ∈ B, cap b) :
    ∃ k : β → ℕ, (∀ b ∈ B, k b ≤ cap b) ∧ ∑ b ∈ B, k b = t := by
  classical
  induction B using Finset.induction_on generalizing t with
  | empty =>
    have ht0 : t = 0 := by simpa using ht
    exact ⟨fun _ => 0, by simp, by simp [ht0]⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at ht
    let ka := min t (cap a)
    have hrem : t - ka ≤ ∑ b ∈ s, cap b := by omega
    obtain ⟨k', hk'le, hk'sum⟩ := ih hrem
    refine ⟨Function.update k' a ka, ?_, ?_⟩
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · simp [ka]
      · have hne : b ≠ a := fun h => ha (h ▸ hb)
        simpa [Function.update_of_ne hne] using hk'le b hb
    · rw [Finset.sum_insert ha, Function.update_self]
      have hrest : ∑ b ∈ s, Function.update k' a ka b = ∑ b ∈ s, k' b :=
        Finset.sum_congr rfl fun b hb =>
          Function.update_of_ne (fun h => ha (by rwa [← h])) _ _
      rw [hrest, hk'sum]
      omega

end Helpers

/-- **Consecutive weighted zero-sum constant of a product of modules.** Let $R$ be a ring and
$A \subseteq R$. For an $R$-module $P$, let $C_A(P)$ be the least positive integer $k$, if one
exists, such that every sequence $x_1, \dots, x_k$ in $P$ has indices $s \le t$ and weights
$a_s, \dots, a_t \in A$ with $a_s x_s + \dots + a_t x_t = 0$. If $M$ and $N$ are $R$-modules
for which $C_A(M)$, $C_A(N)$ and $C_A(M \times N)$ all exist, then
$C_A(M \times N) \ge C_A(M) \, C_A(N)$.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38, Theorem 2.4 (`integers-2024-A38-thm-2-4`). -/
public theorem consecutive_prod_ge {R M N : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (A : Set R) {cM cN c : ℕ}
    (hM : IsLeast {k : ℕ | 0 < k ∧ ∀ x : Fin k → M,
      ∃ s t : Fin k, s ≤ t ∧
        ∃ a : Fin k → R, (∀ i ∈ Finset.Icc s t, a i ∈ A) ∧ ∑ i ∈ Finset.Icc s t, a i • x i = 0}
      cM)
    (hN : IsLeast {k : ℕ | 0 < k ∧ ∀ x : Fin k → N,
      ∃ s t : Fin k, s ≤ t ∧
        ∃ a : Fin k → R, (∀ i ∈ Finset.Icc s t, a i ∈ A) ∧ ∑ i ∈ Finset.Icc s t, a i • x i = 0}
      cN)
    (h : IsLeast {k : ℕ | 0 < k ∧ ∀ x : Fin k → M × N,
      ∃ s t : Fin k, s ≤ t ∧
        ∃ a : Fin k → R, (∀ i ∈ Finset.Icc s t, a i ∈ A) ∧ ∑ i ∈ Finset.Icc s t, a i • x i = 0}
      c) :
    cM * cN ≤ c := by
  have hcM : 0 < cM := hM.1.1
  have hcN : 0 < cN := hN.1.1
  have hc : 0 < c := h.1.1
  by_cases hcM1 : cM = 1
  · subst hcM1
    rw [one_mul]
    apply hN.2
    refine ⟨hc, fun y => ?_⟩
    obtain ⟨s, t, hst, a, ha, hsum⟩ := h.1.2 (fun i => (0, y i))
    refine ⟨s, t, hst, a, ha, ?_⟩
    simpa [Prod.snd_sum, Prod.smul_snd] using congrArg Prod.snd hsum
  by_cases hcN1 : cN = 1
  · subst hcN1
    rw [mul_one]
    apply hM.2
    refine ⟨hc, fun x => ?_⟩
    obtain ⟨s, t, hst, a, ha, hsum⟩ := h.1.2 (fun i => (x i, 0))
    refine ⟨s, t, hst, a, ha, ?_⟩
    simpa [Prod.fst_sum, Prod.smul_fst] using congrArg Prod.fst hsum
  have hMlt : cM - 1 ∉ consecutiveSet R M A := fun hmem => by
    have := hM.2 hmem
    omega
  have hNlt : cN - 1 ∉ consecutiveSet R N A := fun hmem => by
    have := hN.2 hmem
    omega
  simp only [Set.mem_ofPred_eq, not_and, not_forall] at hMlt hNlt
  obtain ⟨x, hx⟩ := hMlt (by omega)
  obtain ⟨y, hy⟩ := hNlt (by omega)
  by_contra! hlt
  have hle : c ≤ cM * cN - 1 := by omega
  let L := cM * cN - 1
  let z : Fin L → M × N := fun i =>
    if hr : i.val % cM < cM - 1 then (x ⟨i.val % cM, hr⟩, 0)
    else (0, y ⟨i.val / cM, by
      have hi : i.val < cM * cN - 1 := i.isLt
      have hdiv := Nat.div_add_mod i.val cM
      have hmod : i.val % cM = cM - 1 := by
        have := Nat.mod_lt i.val hcM
        omega
      rw [hmod] at hdiv
      have hprod : cM * (i.val / cM + 1) ≤ cM * cN - 1 + 1 := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      have hpos : 1 ≤ cM * cN := Nat.mul_pos hcM hcN
      have hprod' : cM * (i.val / cM + 1) ≤ cM * cN := by omega
      have hle_cN : i.val / cM + 1 ≤ cN := Nat.le_of_mul_le_mul_left hprod' hcM
      exact Nat.lt_sub_of_add_lt (by
        have hlt_cN : i.val / cM + 1 < cN := by
          by_contra hge
          have heq : i.val / cM + 1 = cN := by omega
          have : cM * (i.val / cM + 1) = cM * cN := congrArg (cM * ·) heq
          rw [Nat.mul_add, Nat.mul_one] at this
          omega
        omega)⟩)
  obtain ⟨s, t, hst, a, ha, hsum⟩ := h.1.2 (fun i : Fin c => z (Fin.castLE hle i))
  by_cases hcross : ∃ i ∈ Finset.Icc s t, (i.val % cM) = cM - 1
  · -- Interval crosses at least one block boundary: the N-projection gives a consecutive y-sum.
    let B := (Finset.Icc s t).filter fun i => i.val % cM = cM - 1
    have hBne : B.Nonempty := by
      obtain ⟨i, hi, hmod⟩ := hcross
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, hmod⟩⟩
    have hB_snd : ∑ i ∈ B, a i • (z (Fin.castLE hle i)).2 = 0 := by
      have hsnd : ∑ i ∈ Finset.Icc s t, a i • (z (Fin.castLE hle i)).2 = 0 := by
        simpa [Prod.smul_snd, Prod.snd_sum] using congrArg Prod.snd hsum
      rw [← hsnd]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hiB => ?_
      have hne : i.val % cM ≠ cM - 1 := fun hmod => hiB (Finset.mem_filter.mpr ⟨hi, hmod⟩)
      have hlt' : i.val % cM < cM - 1 := by
        have := Nat.mod_lt i.val hcM
        omega
      simp [z, dite_eq_left hlt']
    let q (i : Fin c) : ℕ := i.val / cM
    let s' := B.min' hBne
    let t' := B.max' hBne
    have hq_lt (i : Fin c) (hiB : i ∈ B) : q i < cN - 1 := by
      have hmod : i.val % cM = cM - 1 := (Finset.mem_filter.mp hiB).2
      have hi : i.val < cM * cN - 1 := lt_of_lt_of_le i.isLt hle
      have hdiv := Nat.div_add_mod i.val cM
      rw [hmod] at hdiv
      have hpos : 1 ≤ cM * cN := Nat.mul_pos hcM hcN
      have hlt_prod : cM * (q i + 1) < cM * cN := by
        dsimp [q]
        rw [Nat.mul_add, Nat.mul_one]
        omega
      have : q i + 1 < cN := Nat.lt_of_mul_lt_mul_left hlt_prod
      omega
    have hqs_le : q s' ≤ q t' := Nat.div_le_div_right (Finset.min'_le B t' (Finset.max'_mem B hBne))
    let qMin : Fin (cN - 1) := ⟨q s', hq_lt s' (Finset.min'_mem B hBne)⟩
    let qMax : Fin (cN - 1) := ⟨q t', hq_lt t' (Finset.max'_mem B hBne)⟩
    have hidx_val (u : Fin (cN - 1)) (hu : u ∈ Finset.Icc qMin qMax) :
        u.val * cM + (cM - 1) < c := by
      have hu_le : u.val ≤ q t' := (Finset.mem_Icc.mp hu).2
      have ht'_mod : t'.val % cM = cM - 1 := (Finset.mem_filter.mp (Finset.max'_mem B hBne)).2
      have ht'_eq : q t' * cM + (cM - 1) = t'.val := by
        have hdiv := Nat.div_add_mod t'.val cM
        rw [ht'_mod, Nat.mul_comm] at hdiv
        exact hdiv
      have hle' : u.val * cM + (cM - 1) ≤ t'.val := by
        rw [← ht'_eq]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right cM hu_le) _
      exact lt_of_le_of_lt hle' t'.isLt
    let lift (u : Fin (cN - 1)) : Fin c :=
      if hu : u ∈ Finset.Icc qMin qMax then ⟨u.val * cM + (cM - 1), hidx_val u hu⟩ else s
    apply hy
    refine ⟨qMin, qMax, hqs_le, fun u => a (lift u), fun u hu => ?_, ?_⟩
    · have hmem : lift u ∈ Finset.Icc s t := by
        have hlift : lift u = ⟨u.val * cM + (cM - 1), hidx_val u hu⟩ := dite_eq_left hu
        rw [hlift, Finset.mem_Icc]
        have hs'_mem := Finset.mem_filter.mp (Finset.min'_mem B hBne)
        have ht'_mem := Finset.mem_filter.mp (Finset.max'_mem B hBne)
        have hs'_eq : q s' * cM + (cM - 1) = s'.val := by
          have hdiv := Nat.div_add_mod s'.val cM
          rw [hs'_mem.2, Nat.mul_comm] at hdiv
          exact hdiv
        have ht'_eq : q t' * cM + (cM - 1) = t'.val := by
          have hdiv := Nat.div_add_mod t'.val cM
          rw [ht'_mem.2, Nat.mul_comm] at hdiv
          exact hdiv
        have hu1 : q s' ≤ u.val := (Finset.mem_Icc.mp hu).1
        have hu2 : u.val ≤ q t' := (Finset.mem_Icc.mp hu).2
        have hs_le : s.val ≤ s'.val := (Finset.mem_Icc.mp hs'_mem.1).1
        have ht_le : t'.val ≤ t.val := (Finset.mem_Icc.mp ht'_mem.1).2
        constructor
        · change s.val ≤ u.val * cM + (cM - 1)
          calc
            s.val ≤ s'.val := hs_le
            _ = q s' * cM + (cM - 1) := hs'_eq.symm
            _ ≤ u.val * cM + (cM - 1) := Nat.add_le_add_right (Nat.mul_le_mul_right cM hu1) _
        · change u.val * cM + (cM - 1) ≤ t.val
          calc
            u.val * cM + (cM - 1) ≤ q t' * cM + (cM - 1) :=
              Nat.add_le_add_right (Nat.mul_le_mul_right cM hu2) _
            _ = t'.val := ht'_eq
            _ ≤ t.val := ht_le
      exact ha _ hmem
    · rw [← hB_snd]
      refine Finset.sum_nbij (fun u => lift u) ?_ ?_ ?_ ?_
      · intro u hu
        have hlift : lift u = ⟨u.val * cM + (cM - 1), hidx_val u hu⟩ := dite_eq_left hu
        rw [hlift]
        simp only [B, Finset.mem_filter]
        have hs'_mem := Finset.mem_filter.mp (Finset.min'_mem B hBne)
        have ht'_mem := Finset.mem_filter.mp (Finset.max'_mem B hBne)
        have hs'_eq : q s' * cM + (cM - 1) = s'.val := by
          have hdiv := Nat.div_add_mod s'.val cM
          rw [hs'_mem.2, Nat.mul_comm] at hdiv
          exact hdiv
        have ht'_eq : q t' * cM + (cM - 1) = t'.val := by
          have hdiv := Nat.div_add_mod t'.val cM
          rw [ht'_mem.2, Nat.mul_comm] at hdiv
          exact hdiv
        have hu1 : q s' ≤ u.val := (Finset.mem_Icc.mp hu).1
        have hu2 : u.val ≤ q t' := (Finset.mem_Icc.mp hu).2
        have hs_le : s.val ≤ s'.val := (Finset.mem_Icc.mp hs'_mem.1).1
        have ht_le : t'.val ≤ t.val := (Finset.mem_Icc.mp ht'_mem.1).2
        refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
        · change s.val ≤ u.val * cM + (cM - 1)
          have : q s' * cM ≤ u.val * cM := Nat.mul_le_mul_right cM hu1
          omega
        · change u.val * cM + (cM - 1) ≤ t.val
          have : u.val * cM ≤ q t' * cM := Nat.mul_le_mul_right cM hu2
          omega
        · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      · intro u₁ hu₁ u₂ hu₂ hEq
        simp only [Finset.mem_coe] at hu₁ hu₂
        simp only [lift, dite_eq_left hu₁, dite_eq_left hu₂, Fin.mk.injEq] at hEq
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hcM (by omega))
      · intro i hi
        simp only [Finset.mem_coe] at hi
        let u : Fin (cN - 1) := ⟨q i, hq_lt i hi⟩
        have hu : u ∈ Finset.Icc qMin qMax := by
          refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
          · exact Nat.div_le_div_right (Finset.min'_le B i hi)
          · exact Nat.div_le_div_right (Finset.le_max' B i hi)
        refine ⟨u, hu, ?_⟩
        simp only [lift, dite_eq_left hu]
        apply Fin.ext
        have hmod : i.val % cM = cM - 1 := (Finset.mem_filter.mp hi).2
        have hdiv := Nat.div_add_mod i.val cM
        rw [hmod, Nat.mul_comm] at hdiv
        exact hdiv
      · intro u hu
        simp only [lift, dite_eq_left hu, z]
        have hmod : (u.val * cM + (cM - 1)) % cM = cM - 1 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hnot : ¬ (u.val * cM + (cM - 1)) % cM < cM - 1 := by omega
        have hdiv : (u.val * cM + (cM - 1)) / cM = u.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hcM, Nat.div_eq_of_lt (by omega), Nat.add_zero]
        simp only [Fin.val_castLE, dite_eq_right hnot]
        congr 2
        exact Fin.ext hdiv.symm
  · -- Interval stays inside a single block: the M-projection gives a consecutive x-sum.
    push Not at hcross
    have hmod_lt : ∀ i ∈ Finset.Icc s t, i.val % cM < cM - 1 := fun i hi => by
      have h1 := Nat.mod_lt i.val hcM
      have h2 := hcross i hi
      omega
    have hsame_q : ∀ i ∈ Finset.Icc s t, i.val / cM = s.val / cM := by
      intro i hi
      obtain ⟨hsi, hit⟩ := Finset.mem_Icc.mp hi
      have hstep : ∀ k : ℕ, s.val + k ≤ t.val → (s.val + k) / cM = s.val / cM := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have hk' : s.val + k < c := lt_of_lt_of_le (by omega) t.isLt
          have hmem : (⟨s.val + k, hk'⟩ : Fin c) ∈ Finset.Icc s t :=
            Finset.mem_Icc.mpr ⟨by change s.val ≤ s.val + k; omega,
              by change s.val + k ≤ t.val; omega⟩
          have hlt' : (s.val + k) % cM < cM - 1 := hmod_lt _ hmem
          have hdiv := Nat.div_add_mod (s.val + k) cM
          have hnext : (s.val + k + 1) / cM = (s.val + k) / cM := by
            have heq : s.val + k + 1 = cM * ((s.val + k) / cM) + ((s.val + k) % cM + 1) := by
              omega
            have hrem_lt : (s.val + k) % cM + 1 < cM := by omega
            rw [heq, Nat.mul_add_div hcM, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
          rw [← Nat.add_assoc, hnext, ih (by omega)]
      have heq : s.val + (i.val - s.val) = i.val := Nat.add_sub_of_le hsi
      rw [← heq]
      exact hstep (i.val - s.val) (by omega)
    let rMin : Fin (cM - 1) := ⟨s.val % cM, hmod_lt s (Finset.left_mem_Icc.mpr hst)⟩
    let rMax : Fin (cM - 1) := ⟨t.val % cM, hmod_lt t (Finset.right_mem_Icc.mpr hst)⟩
    have hr_le : rMin ≤ rMax := by
      change s.val % cM ≤ t.val % cM
      have hq := hsame_q t (Finset.right_mem_Icc.mpr hst)
      have hs_eq := Nat.div_add_mod s.val cM
      have ht_eq := Nat.div_add_mod t.val cM
      have hst' : s.val ≤ t.val := hst
      rw [hq] at ht_eq
      omega
    have hidx_val (r : Fin (cM - 1)) (hr : r ∈ Finset.Icc rMin rMax) :
        s.val / cM * cM + r.val < c := by
      have hr2 : r.val ≤ t.val % cM := (Finset.mem_Icc.mp hr).2
      have hq := hsame_q t (Finset.right_mem_Icc.mpr hst)
      have ht_eq := Nat.div_add_mod t.val cM
      rw [hq, Nat.mul_comm] at ht_eq
      have : s.val / cM * cM + r.val ≤ t.val := by omega
      exact lt_of_le_of_lt this t.isLt
    let lift (r : Fin (cM - 1)) : Fin c :=
      if hr : r ∈ Finset.Icc rMin rMax then ⟨s.val / cM * cM + r.val, hidx_val r hr⟩ else s
    apply hx
    refine ⟨rMin, rMax, hr_le, fun r => a (lift r), fun r hr => ?_, ?_⟩
    · have hmem : lift r ∈ Finset.Icc s t := by
        have hlift : lift r = ⟨s.val / cM * cM + r.val, hidx_val r hr⟩ := dite_eq_left hr
        rw [hlift, Finset.mem_Icc]
        have hr1 : s.val % cM ≤ r.val := (Finset.mem_Icc.mp hr).1
        have hr2 : r.val ≤ t.val % cM := (Finset.mem_Icc.mp hr).2
        have hs_eq := Nat.div_add_mod s.val cM
        have ht_eq := Nat.div_add_mod t.val cM
        have hq := hsame_q t (Finset.right_mem_Icc.mpr hst)
        rw [Nat.mul_comm] at hs_eq
        rw [hq, Nat.mul_comm] at ht_eq
        constructor
        · change s.val ≤ s.val / cM * cM + r.val; omega
        · change s.val / cM * cM + r.val ≤ t.val; omega
      exact ha _ hmem
    · have hfst : ∑ i ∈ Finset.Icc s t, a i • (z (Fin.castLE hle i)).1 = 0 := by
        simpa [Prod.smul_fst, Prod.fst_sum] using congrArg Prod.fst hsum
      rw [← hfst]
      refine Finset.sum_nbij (fun r => lift r) ?_ ?_ ?_ ?_
      · intro r hr
        have hlift : lift r = ⟨s.val / cM * cM + r.val, hidx_val r hr⟩ := dite_eq_left hr
        rw [hlift, Finset.mem_Icc]
        have hr1 : s.val % cM ≤ r.val := (Finset.mem_Icc.mp hr).1
        have hr2 : r.val ≤ t.val % cM := (Finset.mem_Icc.mp hr).2
        have hs_eq := Nat.div_add_mod s.val cM
        have ht_eq := Nat.div_add_mod t.val cM
        have hq := hsame_q t (Finset.right_mem_Icc.mpr hst)
        rw [Nat.mul_comm] at hs_eq
        rw [hq, Nat.mul_comm] at ht_eq
        constructor
        · change s.val ≤ s.val / cM * cM + r.val; omega
        · change s.val / cM * cM + r.val ≤ t.val; omega
      · intro r₁ hr₁ r₂ hr₂ hEq
        simp only [Finset.mem_coe] at hr₁ hr₂
        simp only [lift, dite_eq_left hr₁, dite_eq_left hr₂, Fin.mk.injEq] at hEq
        exact Fin.ext (by omega)
      · intro i hi
        simp only [Finset.mem_coe] at hi
        let r : Fin (cM - 1) := ⟨i.val % cM, hmod_lt i hi⟩
        have hr : r ∈ Finset.Icc rMin rMax := by
          have hqi := hsame_q i hi
          have hqt := hsame_q t (Finset.right_mem_Icc.mpr hst)
          have hs_eq := Nat.div_add_mod s.val cM
          have hi_eq := Nat.div_add_mod i.val cM
          have ht_eq := Nat.div_add_mod t.val cM
          obtain ⟨hsi, hit⟩ := Finset.mem_Icc.mp hi
          have hsi' : s.val ≤ i.val := hsi
          have hit' : i.val ≤ t.val := hit
          rw [hqi] at hi_eq
          rw [hqt] at ht_eq
          refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
          · change s.val % cM ≤ i.val % cM; omega
          · change i.val % cM ≤ t.val % cM; omega
        refine ⟨r, hr, ?_⟩
        simp only [lift, dite_eq_left hr]
        apply Fin.ext
        have hqi := hsame_q i hi
        have hi_eq := Nat.div_add_mod i.val cM
        rw [hqi, Nat.mul_comm] at hi_eq
        exact hi_eq
      · intro r hr
        simp only [lift, dite_eq_left hr, z]
        have hmod : (s.val / cM * cM + r.val) % cM = r.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hlt' : (s.val / cM * cM + r.val) % cM < cM - 1 := by omega
        simp only [Fin.val_castLE, dite_eq_left hlt']
        congr 2
        exact Fin.ext hmod.symm

/-- **Unit-weighted zero sums of even length in $\mathbb{Z}_n$.** Let $n \ge 1$, let $\Omega(n)$ be
the number of prime factors of $n$ counted with multiplicity, and let $m$ be even with
$2^{\Omega(n)} \le m$. Then every sequence $x_1, \dots, x_{m + \Omega(n)}$ in
$\mathbb{Z}_n = \mathbb{Z}/n\mathbb{Z}$ has a unit-weighted zero-sum subsequence of length $m$:
there are a set $I \subseteq \{1, \dots, m + \Omega(n)\}$ with $|I| = m$ and units $a_i$ of
$\mathbb{Z}_n$ for $i \in I$ such that $\sum_{i \in I} a_i x_i = 0$.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38, Theorem 5.5 (`integers-2024-A38-thm-5-5`). -/
public theorem exists_unitWeightedZeroSum_card {n m : ℕ} (hn : 0 < n) (hme : Even m)
    (hm : 2 ^ Ω n ≤ m) (x : Fin (m + Ω n) → ZMod n) :
    HasUnitWeightedZeroSumOfCard n m x := by
  classical
  let Idx := Σ p : n.primeFactors, Fin (n.factorization p.val)
  have hcard : Fintype.card Idx = Ω n := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort n.primeFactors (fun p => n.factorization p),
      ArithmeticFunction.cardFactors_eq_sum_factorization]
    rfl
  let φ : Fin (Ω n) ≃ Idx := (Fintype.equivFinOfCardEq hcard).symm
  let y : Fin (m + Ω n) → Fin (Ω n) → ZMod 2 := fun j idx =>
    if ¬ (φ idx).1.val ^ ((φ idx).2.val + 1) ∣ (x j).val then 1 else 0
  obtain ⟨I, hIcard, hIsum⟩ := exists_zeroSum_card_zmod_two_pow hme hm y
  let eI : Fin m ≃ I := (Fintype.equivFinOfCardEq (by simp [hIcard])).symm
  have heven : ∀ p ∈ n.primeFactors, ∀ i ∈ Finset.Icc 1 (n.factorization p),
      Even (Finset.univ.filter fun t : Fin m => ¬ p ^ i ∣ (x (eI t)).val).card := by
    intro p hp i hi
    obtain ⟨hi1, hif⟩ := Finset.mem_Icc.mp hi
    let idx : Fin (Ω n) := φ.symm ⟨⟨p, hp⟩, ⟨i - 1, show i - 1 < n.factorization p by omega⟩⟩
    have hidx_sum : ∑ j ∈ I, y j idx = 0 := by
      have h0 := congrFun hIsum idx
      simpa only [Finset.sum_apply, Pi.zero_apply] using h0
    have hidx_eq : ∀ j, y j idx = if ¬ p ^ i ∣ (x j).val then (1 : ZMod 2) else 0 := by
      intro j
      dsimp only [y, idx]
      rw [φ.apply_symm_apply]
      simp [Nat.sub_add_cancel hi1]
    simp_rw [hidx_eq] at hidx_sum
    have hI_even := even_card_filter_of_sum_zmod2 I (fun j => ¬ p ^ i ∣ (x j).val) hidx_sum
    have hbij : (Finset.univ.filter fun t : Fin m => ¬ p ^ i ∣ (x (eI t)).val).card =
        (I.filter fun j => ¬ p ^ i ∣ (x j).val).card := by
      refine Finset.card_bij (fun t _ => (eI t).val) ?_ ?_ ?_
      · intro t ht
        exact Finset.mem_filter.mpr ⟨(eI t).property, (Finset.mem_filter.mp ht).2⟩
      · intro t₁ _ t₂ _ hEq
        exact eI.injective (Subtype.ext hEq)
      · intro j hj
        obtain ⟨hjI, hjP⟩ := Finset.mem_filter.mp hj
        refine ⟨eI.symm ⟨j, hjI⟩, ?_, by simp⟩
        simp [hjP]
    rwa [hbij]
  obtain ⟨a', ha'_u, ha'_sum⟩ :=
    unitWeightedZeroSum_of_even_nonDivisible_general hn (fun t : Fin m => x (eI t)) heven
  let a : Fin (m + Ω n) → ZMod n := fun j => if hj : j ∈ I then a' (eI.symm ⟨j, hj⟩) else 1
  refine ⟨I, hIcard, a, fun j hj => by simpa [a, dite_eq_left hj] using ha'_u _, ?_⟩
  rw [← ha'_sum]
  refine Finset.sum_bij (fun j hj => eI.symm ⟨j, hj⟩) (fun _ _ => Finset.mem_univ _)
    (fun j₁ hj₁ j₂ hj₂ hEq => congrArg Subtype.val (eI.symm.injective hEq))
    (fun t _ => ⟨(eI t).val, (eI t).property, by simp⟩)
    (fun j hj => by simp [a, dite_eq_left hj])

/-- **Every $m$-dimensional subspace of $\mathbb{Z}_2^{m+a}$ has a vector of weight $m$.** Let
$\mathbb{Z}_2 = \mathbb{Z}/2\mathbb{Z}$ and let $m$ be even with $2^a \le m$. Then every subspace
$W$ of $\mathbb{Z}_2^{m+a}$ of dimension $m$ contains a vector with exactly $m$ coordinates equal
to $1$.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38, Corollary 5.7 (`integers-2024-A38-cor-5-7`). -/
public theorem exists_weight_mem_subspace {a m : ℕ} (hme : Even m) (hm : 2 ^ a ≤ m)
    (W : Submodule (ZMod 2) (Fin (m + a) → ZMod 2)) (hW : Module.finrank (ZMod 2) W = m) :
    ∃ v ∈ W, (Finset.univ.filter fun j => v j = 1).card = m := by
  by_contra hno
  push Not at hno
  have hle := (max_finrank_avoiding_weight hme hm).2 ⟨W, hW, hno⟩
  have hmpos : 0 < m := (pow_pos (by decide) a).trans_le hm
  omega

/-- **Unit-weighted Erdős–Ginzburg–Ziv constant of $\mathbb{Z}_n$ for even $n$.** Let $n$ be a
positive even integer, let $U(n)$ be the set of units of $\mathbb{Z}_n = \mathbb{Z}/n\mathbb{Z}$,
and let $\Omega(n)$ be the number of prime factors of $n$ counted with multiplicity. Then
$E_{U(n)}(n) = n + \Omega(n)$, where $E_{U(n)}(n)$ is the least positive integer $k$ such that
for every sequence $(x_1, \dots, x_k)$ in $\mathbb{Z}_n$ there are a set $I$ of exactly $n$
indices and units $a_i \in U(n)$ for $i \in I$ with $\sum_{i \in I} a_i x_i = 0$.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38, Theorem 6.3 (`integers-2024-A38-thm-6-3`). -/
public theorem gao_unit_constant_of_even {n : ℕ} (hn : 0 < n) (he : Even n) :
    IsLeast {k : ℕ | 0 < k ∧ ∀ x : Fin k → ZMod n, HasUnitWeightedZeroSumOfCard n n x}
      (n + Ω n) := by
  refine ⟨⟨by omega, fun x => exists_unitWeightedZeroSum_card hn he (two_pow_omega_le hn) x⟩, ?_⟩
  intro k hk
  by_contra! hlt
  have h2dvd : 2 ∣ n := even_iff_two_dvd.mp he
  have hn_gt1 : 1 < n := Nat.le_of_dvd hn h2dvd
  let L := n.primeFactorsList
  have hLlen : L.length = Ω n := ArithmeticFunction.cardFactors_apply.symm
  have hLpos : 0 < L.length := by
    rw [List.length_pos_iff_ne_nil]
    intro hnil
    have hprod := Nat.prod_primeFactorsList hn.ne'
    change L.prod = n at hprod
    rw [hnil, List.prod_nil] at hprod
    omega
  have hle : k ≤ n + L.length - 1 := by omega
  let d (t : ℕ) : ℕ := (L.take t).prod
  let x : Fin (n + L.length - 1) → ZMod n := fun i =>
    if i.val < L.length then (d i.val : ZMod n) else 0
  obtain ⟨I, hIcard, a, ha, hsum⟩ := hk.2 (fun i : Fin k => x (Fin.castLE hle i))
  -- Since there are only `n - 1` zero entries in `x`, `I` must contain some `i` with `i.val < Ω n`.
  have hnonz : ∃ i ∈ I, i.val < L.length := by
    by_contra hall
    push Not at hall
    have hsub : I ⊆ Finset.univ.filter fun i : Fin k => L.length ≤ i.val := fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hall i hi⟩
    have hcard_le : (Finset.univ.filter fun i : Fin k => L.length ≤ i.val).card ≤ n - 1 := by
      have hinj : Set.InjOn (fun i : Fin k => i.val - L.length)
          (Finset.univ.filter fun i : Fin k => L.length ≤ i.val : Set (Fin k)) := by
        intro i₁ hi₁ i₂ hi₂ hEq
        have h1 : L.length ≤ i₁.val := (Finset.mem_filter.mp hi₁).2
        have h2 : L.length ≤ i₂.val := (Finset.mem_filter.mp hi₂).2
        dsimp only at hEq
        exact Fin.ext (by omega)
      have hmaps : Set.MapsTo (fun i : Fin k => i.val - L.length)
          (Finset.univ.filter fun i : Fin k => L.length ≤ i.val) (Finset.range (n - 1)) := by
        intro i hi
        have h1 : L.length ≤ i.val := (Finset.mem_filter.mp hi).2
        have h2 : i.val < n + L.length - 1 := lt_of_lt_of_le i.isLt hle
        exact Finset.mem_range.mpr (show i.val - L.length < n - 1 by omega)
      simpa using Finset.card_le_card_of_injOn _ hmaps hinj
    have := (Finset.card_le_card hsub).trans hcard_le
    omega
  let S := I.filter fun i => i.val < L.length
  have hSne : S.Nonempty := by
    obtain ⟨i, hi, hlt'⟩ := hnonz
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hlt'⟩⟩
  let i₀ := S.min' hSne
  have hi₀_mem : i₀ ∈ I := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).1
  have hi₀_lt : i₀.val < L.length := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
  let t := i₀.val
  let p := L[t]'hi₀_lt
  have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (List.getElem_mem hi₀_lt)
  have hd_succ : d (t + 1) = d t * p := by
    dsimp only [d, p]
    rw [List.take_add_one, List.getElem?_eq_getElem hi₀_lt, Option.toList_some, List.prod_append,
      List.prod_singleton]
  have hd_dvd_n : d (t + 1) ∣ n := by
    have hprod := Nat.prod_primeFactorsList hn.ne'
    change L.prod = n at hprod
    rw [← hprod, ← List.take_append_drop (t + 1) L, List.prod_append]
    exact dvd_mul_right _ _
  have hd_pos : 0 < d t := by
    refine Nat.pos_of_ne_zero (List.prod_ne_zero fun h0 => ?_)
    exact (Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_take h0)).ne_zero rfl
  -- Reduce the zero sum modulo `d (t + 1)`: every term except `i₀` vanishes.
  let φ := ZMod.castHom hd_dvd_n (ZMod (d (t + 1)))
  have hred : φ (∑ i ∈ I, a i * x (Fin.castLE hle i)) = 0 := by rw [hsum, map_zero]
  rw [map_sum] at hred
  have hsingle : ∑ i ∈ I, φ (a i * x (Fin.castLE hle i)) = φ (a i₀ * x (Fin.castLE hle i₀)) := by
    refine Finset.sum_eq_single i₀ (fun i hi hne => ?_) (fun h => absurd hi₀_mem h)
    rw [map_mul]
    suffices h0 : φ (x (Fin.castLE hle i)) = 0 by rw [h0, mul_zero]
    by_cases hilt : i.val < L.length
    · have hi_ge : t + 1 ≤ i.val := by
        have hmin := Finset.min'_le S i (Finset.mem_filter.mpr ⟨hi, hilt⟩)
        have hlt' : i₀.val < i.val := lt_of_le_of_ne hmin (fun h => hne (Fin.ext h.symm))
        exact hlt'
      have hdvd : d (t + 1) ∣ d i.val := by
        dsimp only [d]
        have htake : L.take (t + 1) <+: L.take i.val := by
          have hmin : min (t + 1) i.val = t + 1 := min_eq_left hi_ge
          rw [← hmin, ← List.take_take]
          exact List.take_prefix _ _
        obtain ⟨rest, hrest⟩ := htake
        rw [← hrest, List.prod_append]
        exact dvd_mul_right _ _
      simp only [x, Fin.val_castLE, ite_eq_left hilt, map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    · simp [x, hilt]
  rw [hsingle, map_mul] at hred
  have hu : IsUnit (φ (a i₀)) := (ha i₀ hi₀_mem).map φ
  have hdx : φ (x (Fin.castLE hle i₀)) = 0 := by
    obtain ⟨u, hu'⟩ := hu
    rw [← hu'] at hred
    have := congrArg (u⁻¹.val * ·) hred
    simpa [← mul_assoc] using this
  simp only [x, Fin.val_castLE, ite_eq_left hi₀_lt, map_natCast,
    ZMod.natCast_eq_zero_iff] at hdx
  rw [hd_succ] at hdx
  have hp1 : p ∣ 1 := by
    obtain ⟨c', hc'⟩ := hdx
    exact ⟨c', Nat.eq_of_mul_eq_mul_left hd_pos (by linarith)⟩
  exact hp.not_dvd_one hp1

/-- **Structure of extremal sequences for unit-weighted zero sums of length $2^r$.** Let $r \ge 1$,
let $n = 2^r$, let $U(n)$ be the set of units of $\mathbb{Z}_n = \mathbb{Z}/n\mathbb{Z}$, and let
$x = (x_1, \dots, x_{n+r-1})$ be a sequence in $\mathbb{Z}_n$ with no $U(n)$-weighted zero-sum
subsequence of length $n$: there is no set $I$ of exactly $n$ indices with units $a_i \in U(n)$
for $i \in I$ such that $\sum_{i \in I} a_i x_i = 0$. Then $x$ is $U(n)$-equivalent to a sequence
$(y_1, \dots, y_{n+r-1})$ in $\mathbb{Z}_n$ in which $2^i$ occurs exactly once for each
$i \in [0, r - 2]$, $2^{r-1}$ occurs an odd number of times and every other term is $0$: there
are a unit $c$, units $b_1, \dots, b_{n+r-1}$ and a permutation $\sigma$ of the indices with
$c \, y_{\sigma(i)} = b_i x_i$ for every $i$.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38, Theorem 6.6 (`integers-2024-A38-thm-6-6`). -/
public theorem unitEquiv_profile_of_eExtremal {r : ℕ} (hr : 1 ≤ r)
    (x : Fin (2 ^ r + r - 1) → ZMod (2 ^ r))
    (hx : ¬ HasUnitWeightedZeroSumOfCard (2 ^ r) (2 ^ r) x) :
    ∃ y : Fin (2 ^ r + r - 1) → ZMod (2 ^ r),
      ((∀ i < r - 1, (Finset.univ.filter fun j => y j = 2 ^ i).card = 1) ∧
        Odd (Finset.univ.filter fun j => y j = 2 ^ (r - 1)).card ∧
        ∀ j, y j = 0 ∨ ∃ i < r, y j = 2 ^ i) ∧
      ∃ c : ZMod (2 ^ r), IsUnit c ∧ ∃ σ : Equiv.Perm (Fin (2 ^ r + r - 1)),
        ∃ b : Fin (2 ^ r + r - 1) → ZMod (2 ^ r), (∀ i, IsUnit (b i)) ∧
          ∀ i, c * y (σ i) = b i * x i := by
  classical
  have : NeZero (2 ^ r) := ⟨pow_ne_zero r (by decide)⟩
  -- Normalize every nonzero entry of `x` by a unit to a power of `2`.
  have hnorm (z : ZMod (2 ^ r)) :
      ∃ b : ZMod (2 ^ r), IsUnit b ∧ (b * z = 0 ∨ ∃ i < r, b * z = 2 ^ i) := by
    by_cases hz : z = 0
    · exact ⟨1, isUnit_one, Or.inl (by simp [hz])⟩
    · have hv_pos : 0 < z.val := Nat.pos_of_ne_zero fun h => hz ((ZMod.val_eq_zero z).mp h)
      have hv_lt : z.val < 2 ^ r := ZMod.val_lt z
      let i := z.val.factorization 2
      have hi_dvd : 2 ^ i ∣ z.val := Nat.ordProj_dvd z.val 2
      have hi_lt : i < r := by
        by_contra hge
        have hle : 2 ^ r ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        have := Nat.le_of_dvd hv_pos hi_dvd
        omega
      let u := z.val / 2 ^ i
      have hu_mul : 2 ^ i * u = z.val := Nat.mul_div_cancel' hi_dvd
      have hu_odd : ¬ 2 ∣ u := by
        intro h2
        have hpow : 2 ^ (i + 1) ∣ z.val := by
          rw [← hu_mul, pow_succ]
          exact Nat.mul_dvd_mul_left (2 ^ i) h2
        have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hv_pos.ne').mp hpow
        omega
      have hu_cop : Nat.Coprime u (2 ^ r) :=
        Nat.Coprime.pow_right r (Nat.prime_two.coprime_iff_not_dvd.mpr hu_odd).symm
      let uUnit : (ZMod (2 ^ r))ˣ := ZMod.unitOfCoprime u hu_cop
      refine ⟨(uUnit⁻¹ : (ZMod (2 ^ r))ˣ).val, uUnit⁻¹.isUnit, Or.inr ⟨i, hi_lt, ?_⟩⟩
      have hz_eq : z = (2 ^ i : ZMod (2 ^ r)) * uUnit.val := by
        rw [← ZMod.natCast_zmod_val z, ← hu_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        rfl
      rw [hz_eq, ← mul_assoc, mul_comm _ (2 ^ i : ZMod (2 ^ r)), mul_assoc]
      change (2 ^ i : ZMod (2 ^ r)) * (uUnit⁻¹ * uUnit : (ZMod (2 ^ r))ˣ).val = 2 ^ i
      simp
  choose b hb_u hb_eq using fun j => hnorm (x j)
  let y : Fin (2 ^ r + r - 1) → ZMod (2 ^ r) := fun j => b j * x j
  have hy_vals : ∀ j, y j = 0 ∨ ∃ i < r, y j = 2 ^ i := hb_eq
  have hy_no : ¬ HasUnitWeightedZeroSumOfCard (2 ^ r) (2 ^ r) y := by
    rintro ⟨I, hIcard, a, ha, hsum⟩
    apply hx
    refine ⟨I, hIcard, fun j => a j * b j, fun j hj => (ha j hj).mul (hb_u j), ?_⟩
    simpa only [y, mul_assoc] using hsum
  -- Classify each index into `r + 1` disjoint buckets: `i < r` for `2 ^ i`, and `r` for `0`.
  have hpow_ne_zero {i : ℕ} (hi : i < r) : (2 ^ i : ZMod (2 ^ r)) ≠ 0 := by
    intro h0
    have hnat : ((2 ^ i : ℕ) : ZMod (2 ^ r)) = 0 := by simpa using h0
    have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp hnat
    have hle := Nat.le_of_dvd (pow_pos (by decide) i) hdvd
    have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) hi
    omega
  have hpow_inj {i₁ i₂ : ℕ} (h1 : i₁ < r) (h2 : i₂ < r)
      (heq : (2 ^ i₁ : ZMod (2 ^ r)) = 2 ^ i₂) : i₁ = i₂ := by
    have hval (i : ℕ) (hi : i < r) : (2 ^ i : ZMod (2 ^ r)).val = 2 ^ i := by
      have hlt : 2 ^ i < 2 ^ r := Nat.pow_lt_pow_right (by decide : 1 < 2) hi
      simpa [Nat.mod_eq_of_lt hlt] using ZMod.val_natCast (n := 2 ^ r) (2 ^ i)
    have hEq := congrArg ZMod.val heq
    rw [hval i₁ h1, hval i₂ h2] at hEq
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) hEq
  let bucket (j : Fin (2 ^ r + r - 1)) : Fin (r + 1) :=
    if h : ∃ i < r, y j = 2 ^ i then ⟨h.choose, by have := h.choose_spec.1; omega⟩
    else ⟨r, by omega⟩
  have hbucket_lt (i : ℕ) (hi : i < r) (j : Fin (2 ^ r + r - 1)) :
      bucket j = ⟨i, by omega⟩ ↔ y j = 2 ^ i := by
    constructor
    · intro hb
      by_cases hex : ∃ i' < r, y j = 2 ^ i'
      · simp only [bucket, dite_eq_left hex, Fin.mk.injEq] at hb
        rw [← hb]
        exact hex.choose_spec.2
      · simp only [bucket, dite_eq_right hex, Fin.mk.injEq] at hb
        omega
    · intro hyj
      have hex : ∃ i' < r, y j = 2 ^ i' := ⟨i, hi, hyj⟩
      simp only [bucket, dite_eq_left hex, Fin.mk.injEq]
      exact hpow_inj hex.choose_spec.1 hi (hex.choose_spec.2.symm.trans hyj)
  have hbucket_r (j : Fin (2 ^ r + r - 1)) : bucket j = ⟨r, by omega⟩ ↔ y j = 0 := by
    constructor
    · intro hb
      rcases hy_vals j with h0 | ⟨i, hi, hyj⟩
      · exact h0
      · exfalso
        have hbi := (hbucket_lt i hi j).mpr hyj
        rw [hbi] at hb
        simp only [Fin.mk.injEq] at hb
        omega
    · intro h0
      have hnot : ¬ ∃ i < r, y j = 2 ^ i := by
        rintro ⟨i, hi, hyj⟩
        exact hpow_ne_zero hi (hyj.symm.trans h0)
      simp [bucket, dite_eq_right hnot]
  let cnt (b : Fin (r + 1)) : ℕ := (Finset.univ.filter fun j => bucket j = b).card
  have hsum_cnt : ∑ b : Fin (r + 1), cnt b = 2 ^ r + r - 1 := by
    have h := Finset.card_eq_sum_card_fiberwise (f := bucket)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    simpa [cnt] using h.symm
  -- Any subset of size `2^r` with even counts in every `i < r` gives a unit-weighted zero sum.
  have hno_even_subset : ¬ ∃ I : Finset (Fin (2 ^ r + r - 1)), I.card = 2 ^ r ∧
      ∀ i : Fin r, Even (I.filter fun j => bucket j = i.castSucc).card := by
    rintro ⟨I, hIcard, hIeven⟩
    let eI : Fin (2 ^ r) ≃ I := (Fintype.equivFinOfCardEq (by simp [hIcard])).symm
    have hpar : ∀ t ∈ Finset.Icc 1 r,
        Even (Finset.univ.filter fun s : Fin (2 ^ r) => ¬ 2 ^ t ∣ (y (eI s)).val).card := by
      intro t ht
      obtain ⟨ht1, htr⟩ := Finset.mem_Icc.mp ht
      have hfilt_eq : ∀ j : Fin (2 ^ r + r - 1),
          (¬ 2 ^ t ∣ (y j).val) ↔ (bucket j).val < t := by
        intro j
        rcases hy_vals j with h0 | ⟨i, hi, hyj⟩
        · have hbr := (hbucket_r j).mpr h0
          rw [h0, hbr]
          simp [show ¬ r < t by omega]
        · have hbi := (hbucket_lt i hi j).mpr hyj
          rw [hbi, hyj]
          have hval : (2 ^ i : ZMod (2 ^ r)).val = 2 ^ i := by
            have hlt : 2 ^ i < 2 ^ r := Nat.pow_lt_pow_right (by decide : 1 < 2) hi
            simpa [Nat.mod_eq_of_lt hlt] using ZMod.val_natCast (n := 2 ^ r) (2 ^ i)
          rw [hval]
          dsimp only
          constructor
          · intro hnd
            by_contra hge
            exact hnd (Nat.pow_dvd_pow 2 (by omega))
          · intro hlt hdvd
            have hle := Nat.le_of_dvd (pow_pos (by decide) i) hdvd
            have := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
            omega
      have hbij : (Finset.univ.filter fun s : Fin (2 ^ r) => ¬ 2 ^ t ∣ (y (eI s)).val).card =
          (I.filter fun j => (bucket j).val < t).card := by
        refine Finset.card_bij (fun s _ => (eI s).val) ?_ ?_ ?_
        · intro s hs
          exact Finset.mem_filter.mpr ⟨(eI s).property, (hfilt_eq _).mp (Finset.mem_filter.mp hs).2⟩
        · intro s₁ _ s₂ _ hEq
          exact eI.injective (Subtype.ext hEq)
        · intro j hj
          obtain ⟨hjI, hjb⟩ := Finset.mem_filter.mp hj
          refine ⟨eI.symm ⟨j, hjI⟩, ?_, by simp⟩
          simp [(hfilt_eq j).mpr hjb]
      rw [hbij]
      have hdecomp : (I.filter fun j => (bucket j).val < t).card =
          ∑ i ∈ (Finset.univ : Finset (Fin r)).filter (fun i => i.val < t),
            (I.filter fun j => bucket j = i.castSucc).card := by
        have h := Finset.card_eq_sum_card_fiberwise (f := bucket)
          (s := I.filter fun j => (bucket j).val < t)
          (t := ((Finset.univ : Finset (Fin r)).filter (fun i => i.val < t)).image Fin.castSucc)
          (fun j hj => by
            have hlt' := (Finset.mem_filter.mp hj).2
            refine Finset.mem_image.mpr ⟨⟨(bucket j).val, by omega⟩, ?_, Fin.ext rfl⟩
            simp [hlt'])
        rw [h, Finset.sum_image (fun _ _ _ _ hEq => Fin.castSucc_injective r hEq)]
        refine Finset.sum_congr rfl fun i hi => ?_
        congr 1
        ext j
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hjI, _⟩, hbj⟩
          exact ⟨hjI, hbj⟩
        · rintro ⟨hjI, hbj⟩
          exact ⟨⟨hjI, by rw [hbj]; exact (Finset.mem_filter.mp hi).2⟩, hbj⟩
      rw [hdecomp]
      exact Finset.even_sum _ fun i _ => hIeven i
    obtain ⟨a', ha'_u, ha'_sum⟩ :=
      unitWeightedZeroSum_of_even_nonDivisible Nat.prime_two (fun s : Fin (2 ^ r) => y (eI s)) hpar
    apply hy_no
    refine ⟨I, hIcard, fun j => if hj : j ∈ I then a' (eI.symm ⟨j, hj⟩) else 1,
      fun j hj => by simpa [dite_eq_left hj] using ha'_u _, ?_⟩
    rw [← ha'_sum]
    refine Finset.sum_bij (fun j hj => eI.symm ⟨j, hj⟩) (fun _ _ => Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ hEq => by
        have := eI.symm.injective hEq
        exact congrArg Subtype.val this)
      (fun s _ => ⟨(eI s).val, (eI s).property, by simp⟩)
      (fun j hj => by simp [dite_eq_left hj])
  -- Every bucket must have odd cardinality.
  have hall_odd : ∀ b : Fin (r + 1), Odd (cnt b) := by
    let oddB := Finset.univ.filter fun b : Fin (r + 1) => Odd (cnt b)
    have hsum_even_cap : ∑ b : Fin (r + 1), (cnt b / 2) * 2 + oddB.card = 2 ^ r + r - 1 := by
      rw [← hsum_cnt]
      have hpart : ∀ b : Fin (r + 1), cnt b = (cnt b / 2) * 2 + if Odd (cnt b) then 1 else 0 := by
        intro b
        by_cases ho : Odd (cnt b)
        · rw [ite_eq_left ho]
          obtain ⟨k, hk⟩ := ho
          omega
        · rw [ite_eq_right ho]
          rw [Nat.not_odd_iff_even] at ho
          obtain ⟨k, hk⟩ := ho
          omega
      conv_rhs => rw [Finset.sum_congr rfl fun b _ => hpart b]
      rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
    have hlt_pow : ∑ b : Fin (r + 1), cnt b / 2 < 2 ^ (r - 1) := by
      by_contra! hge
      obtain ⟨k, hk_le, hk_sum⟩ := exists_le_sum_eq Finset.univ (fun b => cnt b / 2) hge
      obtain ⟨I, hIcard, hIcnt, -⟩ := exists_subset_of_bucket_counts bucket Finset.univ
        (fun b => 2 * k b) (fun b hb => by
          have := hk_le b hb
          dsimp only [cnt] at this
          omega)
      apply hno_even_subset
      refine ⟨I, ?_, fun i => ?_⟩
      · rw [hIcard, ← Finset.mul_sum, hk_sum, ← pow_succ', Nat.sub_add_cancel hr]
      · rw [hIcnt i.castSucc (Finset.mem_univ _)]
        exact even_two_mul _
    have hodd_ge : r ≤ oddB.card := by
      have h2 : ∑ b : Fin (r + 1), (cnt b / 2) * 2 = 2 * ∑ b : Fin (r + 1), cnt b / 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      have h2pow : 2 * 2 ^ (r - 1) = 2 ^ r := by rw [← pow_succ', Nat.sub_add_cancel hr]
      omega
    have hodd_le : oddB.card ≤ r + 1 := by
      calc
        oddB.card ≤ (Finset.univ : Finset (Fin (r + 1))).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        _ = r + 1 := by simp
    have hodd_par : oddB.card % 2 = (r + 1) % 2 := by
      have h2 : (∑ b : Fin (r + 1), (cnt b / 2) * 2) % 2 = 0 := by
        rw [show ∑ b : Fin (r + 1), (cnt b / 2) * 2 = 2 * ∑ b : Fin (r + 1), cnt b / 2 by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring]
        omega
      have h2r : 2 ^ r % 2 = 0 := by
        rw [← Nat.sub_add_cancel hr, pow_succ']
        omega
      have hpow_ge2 : 2 ≤ 2 ^ r := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr
        simpa using this
      omega
    have hodd_eq : oddB.card = r + 1 := by omega
    have huniv : oddB = Finset.univ :=
      Finset.eq_univ_of_card oddB (by simpa using hodd_eq)
    intro b
    have hb : b ∈ oddB := huniv ▸ Finset.mem_univ b
    exact (Finset.mem_filter.mp hb).2
  -- For `i < r - 1`, `cnt i` cannot be `≥ 3`: otherwise `2^i + 2^i - 2^(i+1) + 0 = 0` gives
  -- a 4-element zero-sum block, and the remaining buckets yield `2^r - 4` even-bucket elements.
  have hcnt_one : ∀ i (hi : i < r - 1), cnt ⟨i, by omega⟩ = 1 := by
    intro i hi
    have hodd_i := hall_odd ⟨i, by omega⟩
    by_contra hne1
    have hge3 : 3 ≤ cnt ⟨i, by omega⟩ := by
      obtain ⟨k, hk⟩ := hodd_i
      omega
    have hge1_next : 1 ≤ cnt ⟨i + 1, by omega⟩ := by
      obtain ⟨k, hk⟩ := hall_odd ⟨i + 1, by omega⟩
      omega
    have hge1_zero : 1 ≤ cnt ⟨r, by omega⟩ := by
      obtain ⟨k, hk⟩ := hall_odd ⟨r, by omega⟩
      omega
    have hr2 : 2 ≤ r := by omega
    have h2r_ge4 : 4 ≤ 2 ^ r := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr2
      simpa using this
    let bi : Fin (r + 1) := ⟨i, by omega⟩
    let bnext : Fin (r + 1) := ⟨i + 1, by omega⟩
    let bzero : Fin (r + 1) := ⟨r, by omega⟩
    have hne_in : bi ≠ bnext := by simp [bi, bnext, Fin.ext_iff]
    have hne_iz : bi ≠ bzero := by simp [bi, bzero, Fin.ext_iff]; omega
    have hne_nz : bnext ≠ bzero := by simp [bnext, bzero, Fin.ext_iff]; omega
    -- Pick 2 elements from `bi`, 1 from `bnext`, 1 from `bzero` as a 4-element zero-sum block.
    obtain ⟨S_i, hSi_sub, hSi_card⟩ :=
      Finset.exists_subset_card_eq (show 2 ≤ cnt bi by dsimp only [bi]; omega)
    obtain ⟨S_n, hSn_sub, hSn_card⟩ :=
      Finset.exists_subset_card_eq (show 1 ≤ cnt bnext by dsimp only [bnext]; omega)
    obtain ⟨S_z, hSz_sub, hSz_card⟩ :=
      Finset.exists_subset_card_eq (show 1 ≤ cnt bzero by dsimp only [bzero]; omega)
    let Q := S_i ∪ S_n ∪ S_z
    have hdisj_in : Disjoint S_i S_n := Finset.disjoint_left.mpr fun j hj1 hj2 =>
      hne_in ((Finset.mem_filter.mp (hSi_sub hj1)).2.symm.trans
        (Finset.mem_filter.mp (hSn_sub hj2)).2)
    have hdisj_iz : Disjoint S_i S_z := Finset.disjoint_left.mpr fun j hj1 hj2 =>
      hne_iz ((Finset.mem_filter.mp (hSi_sub hj1)).2.symm.trans
        (Finset.mem_filter.mp (hSz_sub hj2)).2)
    have hdisj_nz : Disjoint S_n S_z := Finset.disjoint_left.mpr fun j hj1 hj2 =>
      hne_nz ((Finset.mem_filter.mp (hSn_sub hj1)).2.symm.trans
        (Finset.mem_filter.mp (hSz_sub hj2)).2)
    have hQ_card : Q.card = 4 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_iz, hdisj_nz⟩),
        Finset.card_union_of_disjoint hdisj_in, hSi_card, hSn_card, hSz_card]
    -- The remaining elements in each bucket have total even capacity `2^r - 4`.
    let rem (b : Fin (r + 1)) : Finset (Fin (2 ^ r + r - 1)) :=
      (Finset.univ.filter fun j => bucket j = b) \ Q
    have hrem_card (b : Fin (r + 1)) : (rem b).card =
        cnt b - (if b = bi then 2 else if b = bnext then 1 else if b = bzero then 1 else 0) := by
      have hsub : (Finset.univ.filter fun j => bucket j = b) ∩ Q =
          if b = bi then S_i else if b = bnext then S_n else if b = bzero then S_z else ∅ := by
        ext j
        by_cases h1 : b = bi
        · subst h1
          simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
            Q, Finset.mem_union, ite_true]
          constructor
          · rintro ⟨hjb, (hj | hj) | hj⟩
            · exact hj
            · exact absurd (hjb.symm.trans (Finset.mem_filter.mp (hSn_sub hj)).2) hne_in
            · exact absurd (hjb.symm.trans (Finset.mem_filter.mp (hSz_sub hj)).2) hne_iz
          · intro hj
            exact ⟨(Finset.mem_filter.mp (hSi_sub hj)).2, Or.inl (Or.inl hj)⟩
        · by_cases h2 : b = bnext
          · subst h2
            simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
              ite_eq_right h1, Q, Finset.mem_union, ite_true]
            constructor
            · rintro ⟨hjb, (hj | hj) | hj⟩
              · exact absurd ((Finset.mem_filter.mp (hSi_sub hj)).2.symm.trans hjb) hne_in
              · exact hj
              · exact absurd (hjb.symm.trans (Finset.mem_filter.mp (hSz_sub hj)).2) hne_nz
            · intro hj
              exact ⟨(Finset.mem_filter.mp (hSn_sub hj)).2, Or.inl (Or.inr hj)⟩
          · by_cases h3 : b = bzero
            · subst h3
              simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
                ite_eq_right h1, ite_eq_right h2, Q, Finset.mem_union, ite_true]
              constructor
              · rintro ⟨hjb, (hj | hj) | hj⟩
                · exact absurd ((Finset.mem_filter.mp (hSi_sub hj)).2.symm.trans hjb) hne_iz
                · exact absurd ((Finset.mem_filter.mp (hSn_sub hj)).2.symm.trans hjb) hne_nz
                · exact hj
              · intro hj
                exact ⟨(Finset.mem_filter.mp (hSz_sub hj)).2, Or.inr hj⟩
            · simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
                ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, Q, Finset.mem_union,
                Finset.notMem_empty, iff_false, not_and]
              rintro hjb ((hj | hj) | hj)
              · exact h1 (hjb.symm.trans (Finset.mem_filter.mp (hSi_sub hj)).2)
              · exact h2 (hjb.symm.trans (Finset.mem_filter.mp (hSn_sub hj)).2)
              · exact h3 (hjb.symm.trans (Finset.mem_filter.mp (hSz_sub hj)).2)
      have hsdiff : (rem b).card =
          cnt b - ((Finset.univ.filter fun j => bucket j = b) ∩ Q).card := by
        have hadd := Finset.card_sdiff_add_card_inter
          (Finset.univ.filter fun j => bucket j = b) Q
        change (rem b).card + ((Finset.univ.filter fun j => bucket j = b) ∩ Q).card = cnt b at hadd
        omega
      rw [hsdiff, hsub]
      split_ifs <;> simp [hSi_card, hSn_card, hSz_card]
    have hrem_even_sum : ∑ b : Fin (r + 1), (rem b).card / 2 * 2 = 2 ^ r - 4 := by
      have hterm (b : Fin (r + 1)) : (rem b).card / 2 * 2 =
          cnt b - (if b = bi then 3 else if b = bnext then 1 else if b = bzero then 1 else 1) := by
        rw [hrem_card b]
        obtain ⟨k, hk⟩ := hall_odd b
        split_ifs <;> omega
      have hsum_sub : ∑ b : Fin (r + 1),
          (cnt b - if b = bi then 3 else 1) =
          (∑ b : Fin (r + 1), cnt b) - ∑ b : Fin (r + 1), (if b = bi then 3 else 1 : ℕ) := by
        rw [← Finset.sum_tsub_distrib]
        intro b _
        by_cases h1 : b = bi
        · subst h1; simpa using hge3
        · obtain ⟨k, hk⟩ := hall_odd b; simp [h1]; omega
      have hsimp_term : ∀ b : Fin (r + 1),
          (rem b).card / 2 * 2 = cnt b - (if b = bi then 3 else 1) := by
        intro b
        rw [hterm b]
        split_ifs <;> rfl
      rw [Finset.sum_congr rfl fun b _ => hsimp_term b, hsum_sub, hsum_cnt]
      have hsub_val : ∑ b : Fin (r + 1), (if b = bi then 3 else 1 : ℕ) = r + 3 := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
          Finset.filter_eq', ite_eq_left (Finset.mem_univ bi), Finset.card_singleton]
        have hne_card : (Finset.univ.filter fun b : Fin (r + 1) => ¬ b = bi).card = r := by
          have h := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin (r + 1)))) (p := fun b => b = bi)
          rw [Finset.filter_eq', ite_eq_left (Finset.mem_univ bi), Finset.card_singleton,
            Finset.card_univ, Fintype.card_fin] at h
          omega
        rw [hne_card]
        omega
      rw [hsub_val]
      omega
    -- Pick `(rem b).card / 2 * 2` elements from each `rem b` to form `J` disjoint from `Q`.
    have hpick_rem : ∀ b : Fin (r + 1), ∃ T : Finset (Fin (2 ^ r + r - 1)),
        T ⊆ rem b ∧ T.card = (rem b).card / 2 * 2 :=
      fun b => Finset.exists_subset_card_eq (by omega)
    choose T hTsub hTcard using hpick_rem
    let J : Finset (Fin (2 ^ r + r - 1)) := Finset.univ.biUnion T
    have hTdisj :
        Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (r + 1))) : Set (Fin (r + 1))) T := by
      intro b₁ _ b₂ _ hne
      refine Finset.disjoint_left.mpr fun j hj1 hj2 => hne ?_
      have h1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hTsub b₁ hj1)).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hTsub b₂ hj2)).1).2
      exact h1.symm.trans h2
    have hJ_card : J.card = 2 ^ r - 4 := by
      rw [Finset.card_biUnion hTdisj]
      simpa [hTcard] using hrem_even_sum
    have hJQ_disj : Disjoint J Q := Finset.disjoint_left.mpr fun j hjJ hjQ => by
      obtain ⟨b, _, hjT⟩ := Finset.mem_biUnion.mp hjJ
      exact (Finset.mem_sdiff.mp (hTsub b hjT)).2 hjQ
    -- Every `i' < r` has even count in `J`, so `J` has a unit-weighted zero sum.
    have hJ_even : ∀ b : Fin (r + 1), Even (J.filter fun j => bucket j = b).card := by
      intro b
      have hfilt : J.filter (fun j => bucket j = b) = T b := by
        ext j
        simp only [Finset.mem_filter, J, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨b', hjT⟩, hjb⟩
          have hjb' := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hTsub b' hjT)).1).2
          have : b' = b := hjb'.symm.trans hjb
          subst this
          exact hjT
        · intro hjT
          exact ⟨⟨b, hjT⟩, (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hTsub b hjT)).1).2⟩
      rw [hfilt, hTcard b]
      exact ⟨(rem b).card / 2, by ring⟩
    let eJ : Fin (2 ^ r - 4) ≃ J := (Fintype.equivFinOfCardEq (by simp [hJ_card])).symm
    have hJ_par : ∀ t ∈ Finset.Icc 1 r,
        Even (Finset.univ.filter fun s : Fin (2 ^ r - 4) => ¬ 2 ^ t ∣ (y (eJ s)).val).card := by
      intro t ht
      obtain ⟨ht1, htr⟩ := Finset.mem_Icc.mp ht
      have hfilt_eq : ∀ j : Fin (2 ^ r + r - 1),
          (¬ 2 ^ t ∣ (y j).val) ↔ (bucket j).val < t := by
        intro j
        rcases hy_vals j with h0 | ⟨i', hi', hyj⟩
        · rw [h0, (hbucket_r j).mpr h0]; simp [show ¬ r < t by omega]
        · rw [(hbucket_lt i' hi' j).mpr hyj, hyj]
          have hval : (2 ^ i' : ZMod (2 ^ r)).val = 2 ^ i' := by
            have hlt : 2 ^ i' < 2 ^ r := Nat.pow_lt_pow_right (by decide : 1 < 2) hi'
            simpa [Nat.mod_eq_of_lt hlt] using ZMod.val_natCast (n := 2 ^ r) (2 ^ i')
          rw [hval]
          dsimp only
          constructor
          · intro hnd; by_contra hge; exact hnd (Nat.pow_dvd_pow 2 (by omega))
          · intro hlt hdvd
            have := Nat.le_of_dvd (pow_pos (by decide) i') hdvd
            have := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
            omega
      have hbij : (Finset.univ.filter fun s : Fin (2 ^ r - 4) => ¬ 2 ^ t ∣ (y (eJ s)).val).card =
          (J.filter fun j => (bucket j).val < t).card := by
        refine Finset.card_bij (fun s _ => (eJ s).val) ?_ ?_ ?_
        · intro s hs
          exact Finset.mem_filter.mpr ⟨(eJ s).property, (hfilt_eq _).mp (Finset.mem_filter.mp hs).2⟩
        · intro s₁ _ s₂ _ hEq; exact eJ.injective (Subtype.ext hEq)
        · intro j hj
          obtain ⟨hjJ, hjb⟩ := Finset.mem_filter.mp hj
          refine ⟨eJ.symm ⟨j, hjJ⟩, ?_, by simp⟩
          simp [(hfilt_eq j).mpr hjb]
      rw [hbij]
      have hdecomp : (J.filter fun j => (bucket j).val < t).card =
          ∑ b ∈ (Finset.univ : Finset (Fin (r + 1))).filter (fun b => b.val < t),
            (J.filter fun j => bucket j = b).card := by
        have h := Finset.card_eq_sum_card_fiberwise (f := bucket)
          (s := J.filter fun j => (bucket j).val < t)
          (t := (Finset.univ : Finset (Fin (r + 1))).filter (fun b => b.val < t))
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        rw [h]
        refine Finset.sum_congr rfl fun b hb => ?_
        congr 1; ext j; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hjJ, _⟩, hjb⟩ => ⟨hjJ, hjb⟩,
          fun ⟨hjJ, hjb⟩ => ⟨⟨hjJ, hjb ▸ (Finset.mem_filter.mp hb).2⟩, hjb⟩⟩
      rw [hdecomp]
      exact Finset.even_sum _ fun b _ => hJ_even b
    obtain ⟨aJ, haJ_u, haJ_sum⟩ :=
      unitWeightedZeroSum_of_even_nonDivisible Nat.prime_two (fun s => y (eJ s)) hJ_par
    -- Define weights on `J ∪ Q`: `aJ` on `J`, `1` on `S_i ∪ S_z`, and `-1` on `S_n`.
    let aAll : Fin (2 ^ r + r - 1) → ZMod (2 ^ r) := fun j =>
      if hj : j ∈ J then aJ (eJ.symm ⟨j, hj⟩)
      else if j ∈ S_n then (-1 : ZMod (2 ^ r)) else 1
    apply hy_no
    refine ⟨J ∪ Q, by rw [Finset.card_union_of_disjoint hJQ_disj, hJ_card, hQ_card]; omega,
      aAll, fun j _ => ?_, ?_⟩
    · dsimp only [aAll]
      split_ifs
      · exact haJ_u _
      · exact isUnit_one.neg
      · exact isUnit_one
    · rw [Finset.sum_union hJQ_disj]
      have hsumJ : ∑ j ∈ J, aAll j * y j = 0 := by
        rw [← haJ_sum]
        refine Finset.sum_bij (fun j hj => eJ.symm ⟨j, hj⟩) (fun _ _ => Finset.mem_univ _)
          (fun j₁ hj₁ j₂ hj₂ hEq => congrArg Subtype.val (eJ.symm.injective hEq))
          (fun s _ => ⟨(eJ s).val, (eJ s).property, by simp⟩)
          (fun j hj => by simp [aAll, dite_eq_left hj])
      have hsumQ : ∑ j ∈ Q, aAll j * y j = 0 := by
        rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_iz, hdisj_nz⟩),
          Finset.sum_union hdisj_in]
        have hSi_sum : ∑ j ∈ S_i, aAll j * y j = 2 * (2 ^ i : ZMod (2 ^ r)) := by
          have hterm : ∀ j ∈ S_i, aAll j * y j = (2 ^ i : ZMod (2 ^ r)) := fun j hj => by
            have hjQ : j ∈ Q := Finset.mem_union_left _ (Finset.mem_union_left _ hj)
            have hjJ : j ∉ J := fun h => Finset.disjoint_left.mp hJQ_disj h hjQ
            have hjSn : j ∉ S_n := Finset.disjoint_left.mp hdisj_in hj
            have hyj : y j = 2 ^ i :=
              (hbucket_lt i (by omega) j).mp (Finset.mem_filter.mp (hSi_sub hj)).2
            simp [aAll, dite_eq_right hjJ, ite_eq_right hjSn, hyj]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, hSi_card, nsmul_eq_mul]
          norm_num
        have hSn_sum : ∑ j ∈ S_n, aAll j * y j = -(2 ^ (i + 1) : ZMod (2 ^ r)) := by
          have hterm : ∀ j ∈ S_n, aAll j * y j = -(2 ^ (i + 1) : ZMod (2 ^ r)) := fun j hj => by
            have hjQ : j ∈ Q := Finset.mem_union_left _ (Finset.mem_union_right _ hj)
            have hjJ : j ∉ J := fun h => Finset.disjoint_left.mp hJQ_disj h hjQ
            have hyj : y j = 2 ^ (i + 1) :=
              (hbucket_lt (i + 1) (by omega) j).mp (Finset.mem_filter.mp (hSn_sub hj)).2
            simp [aAll, dite_eq_right hjJ, ite_eq_left hj, hyj]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, hSn_card, one_smul]
        have hSz_sum : ∑ j ∈ S_z, aAll j * y j = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hyj : y j = 0 := (hbucket_r j).mp (Finset.mem_filter.mp (hSz_sub hj)).2
          simp [hyj]
        rw [hSi_sum, hSn_sum, hSz_sum, pow_succ']
        ring
      rw [hsumJ, hsumQ, add_zero]
  refine ⟨y, ⟨?_, ?_, hy_vals⟩, 1, isUnit_one, Equiv.refl _, b, hb_u, fun i => by simp [y]⟩
  · intro i hi
    have heq : (Finset.univ.filter fun j => y j = 2 ^ i) =
        Finset.univ.filter fun j => bucket j = ⟨i, by omega⟩ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hbucket_lt i (by omega) j).symm
    rw [heq]
    exact hcnt_one i hi
  · have heq : (Finset.univ.filter fun j => y j = 2 ^ (r - 1)) =
        Finset.univ.filter fun j => bucket j = ⟨r - 1, by omega⟩ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hbucket_lt (r - 1) (by omega) j).symm
    rw [heq]
    exact hall_odd ⟨r - 1, by omega⟩

/-- **Weighted zero-sum free pairs for a proper subgroup of $F^\times$.** Let $F$ be a field and
$A$ a proper subgroup of the multiplicative group $F^\times$. Then some sequence $x_1, x_2$ in
$F$ has no $A$-weighted zero-sum subsequence: there is no nonempty $I \subseteq \{1, 2\}$ with
weights $a_i \in A$ for $i \in I$ such that $\sum_{i \in I} a_i x_i = 0$.

Hence the weighted Davenport constant $D_A(F)$, the least positive $k$ such that every sequence
of length $k$ in $F$ has an $A$-weighted zero-sum subsequence, is at least $3$ when it exists.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38, Corollary 7.7 (`integers-2024-A38-cor-7-7`). -/
public theorem davenport_proper_subgroup_ge_three {F : Type*} [Field F]
    (A : Subgroup Fˣ) (hA : A ≠ ⊤) :
    2 ∉ davenportSet F F (((↑) : Fˣ → F) '' A) := by
  have hex : ∃ u : Fˣ, u ∉ A := by
    by_contra hall
    push Not at hall
    apply hA
    ext u
    exact ⟨fun _ => trivial, fun _ => hall u⟩
  obtain ⟨u, hu⟩ := hex
  intro hmem
  have hno := (pair_no_weightedZeroSum_iff A (x := (1 : F)) (y := -(u : F)) one_ne_zero
    (neg_ne_zero.mpr u.ne_zero)).mpr (by
      intro hq
      rw [QuotientGroup.eq] at hq
      have h1 : Units.mk0 (1 : F) one_ne_zero = 1 := Units.ext rfl
      have h2 : Units.mk0 (- -(u : F)) (neg_ne_zero.mpr (neg_ne_zero.mpr u.ne_zero)) = u :=
        Units.ext (neg_neg _)
      rw [h1, h2, inv_one, one_mul] at hq
      exact hu hq)
  obtain ⟨I, hI, a, ha, hsum⟩ := hmem.2 ![1, -(u : F)]
  exact hno ⟨I, hI, a, ha, by simpa using hsum⟩

/-- **Weighted zero-sum free pairs for $k$-th power weights modulo a prime.** Let $k \ge 2$, let
$p$ be a prime with $p \equiv 1 \pmod k$, and let $U(p)^k = \{u^k : u \in \mathbb{Z}_p^\times\}$.
Then some sequence $x_1, x_2$ in $\mathbb{Z}_p$ has no $U(p)^k$-weighted zero-sum subsequence:
there is no nonempty $I \subseteq \{1, 2\}$ with weights $a_i \in U(p)^k$ for $i \in I$ such that
$\sum_{i \in I} a_i x_i = 0$.

Hence the weighted Davenport constant $D_{U(p)^k}(p)$, the least positive $k'$ such that every
sequence of length $k'$ in $\mathbb{Z}_p$ has a $U(p)^k$-weighted zero-sum subsequence, is at
least $3$.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38, Corollary 7.8 (`integers-2024-A38-cor-7-8`). -/
public theorem davenport_unit_pow_ge_three {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hpk : p % k = 1) :
    2 ∉ davenportSet (ZMod p) (ZMod p) {x : ZMod p | ∃ u : ZMod p, IsUnit u ∧ x = u ^ k} := by
  have : Fact p.Prime := ⟨hp⟩
  let A : Subgroup (ZMod p)ˣ := (powMonoidHom k : (ZMod p)ˣ →* (ZMod p)ˣ).range
  have hA_eq : (((↑) : (ZMod p)ˣ → ZMod p) '' (A : Set (ZMod p)ˣ)) =
      {x : ZMod p | ∃ u : ZMod p, IsUnit u ∧ x = u ^ k} := by
    ext x
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨u.val, u.isUnit, by simp⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨v, rfl⟩ := hu
      exact ⟨v ^ k, ⟨v, rfl⟩, by simp⟩
  rw [← hA_eq]
  apply davenport_proper_subgroup_ge_three A
  intro htop
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hgA : g ∈ A := htop.symm ▸ trivial
  obtain ⟨u, hu⟩ := hgA
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hord : orderOf g = p - 1 := by
    rw [← hcard, ← Nat.card_eq_fintype_card, orderOf_eq_card_of_forall_mem_zpowers hg]
  have hkdvd : k ∣ p - 1 := by
    have h2 : 2 ≤ p := hp.two_le
    have hdiv := Nat.div_add_mod p k
    exact ⟨p / k, by omega⟩
  obtain ⟨m, hm⟩ := hkdvd
  have hm_lt : m < p - 1 := by
    have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    nlinarith
  have hm_pos : 0 < m := by
    have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    nlinarith
  have hgm : g ^ m = 1 := by
    rw [← hu]
    change (u ^ k) ^ m = 1
    rw [← pow_mul, ← hm, ← hcard]
    exact pow_card_eq_one
  have hdvd := orderOf_dvd_of_pow_eq_one hgm
  rw [hord] at hdvd
  exact (Nat.le_of_dvd hm_pos hdvd).not_gt hm_lt

end

end MetaMathlibExt
