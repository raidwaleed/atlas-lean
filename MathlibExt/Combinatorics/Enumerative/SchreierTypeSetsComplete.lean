/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Strongly sparse strong Schreier sets and partitions with restricted parts

Proof of Theorem 7 (strongly sparse case) of Kevin Beanland and Hùng Việt Chu, "On
Schreier-Type Sets, Partitions, and Compositions", *Journal of Integer Sequences* 27 (2024),
Article 24.4.4 (<https://cs.uwaterloo.ca/journals/JIS/VOL27/Beanland/bean4.html>).
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.Enumerative.RefinedSchreierMinimum
public import MathlibExt.Combinatorics.Enumerative.SchreierSparseCount
public import MathlibExt.Combinatorics.Enumerative.StrongSchreierCount

import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Data.Multiset.Bind
import Mathlib.Tactic.Positivity

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Combinatorics.Enumerative.SchreierTypeSetsWanted

/-- **Partitions avoiding parts from 2 up to a bound and large even parts.** For natural numbers
$n$ and $\ell$, $|H_{n,\ell}|$ is the number of partitions of $n$ none of whose parts lies in
$\{2, \dots, \ell\}$ and none of whose parts is an even number greater than $2\ell$. -/
def partitionNoSmallNoEvenCount (n l : ℕ) : ℕ :=
  (Nat.Partition.restricted n
    (fun x => ¬ (2 ≤ x ∧ x ≤ l) ∧ (Even x → x ≤ 2 * l))).card

private theorem multiset_filter_sum_le (s : Multiset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (s.filter p).sum ≤ s.sum := by
  have h := congrArg Multiset.sum (Multiset.filter_add_not p s)
  rw [Multiset.sum_add] at h
  omega

/-- Splitting off parts equal to `1` gives a bijection between partitions of `u` whose parts
satisfy `¬ (2 ≤ x ∧ x ≤ l) ∧ Q x` (with `Q 1`) and `Σ i : Fin (u + 1)`, partitions of `i` into
parts satisfying `l + 1 ≤ x ∧ Q x`. -/
private theorem card_split_ones (u l : ℕ) (hl : 1 ≤ l) (Q : ℕ → Prop) [DecidablePred Q]
    (hQ1 : Q 1) :
    (Nat.Partition.restricted u (fun x => ¬ (2 ≤ x ∧ x ≤ l) ∧ Q x)).card =
      ∑ i ∈ Finset.range (u + 1),
        (Nat.Partition.restricted i (fun x => l + 1 ≤ x ∧ Q x)).card := by
  let LHS :=
    {P : Nat.Partition u // P ∈ Nat.Partition.restricted u (fun x => ¬ (2 ≤ x ∧ x ≤ l) ∧ Q x)}
  let RHS := Σ i : Fin (u + 1),
    {P : Nat.Partition i.val // P ∈ Nat.Partition.restricted i.val (fun x => l + 1 ≤ x ∧ Q x)}
  have hcard : Fintype.card LHS = Fintype.card RHS := by
    refine Fintype.card_congr {
      toFun := fun ⟨P, hP⟩ => by
        simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hP
        let big : Multiset ℕ := P.parts.filter (· ≠ 1)
        have hle : big.sum ≤ u := by
          rw [← P.parts_sum]
          exact multiset_filter_sum_le P.parts (· ≠ 1)
        refine ⟨⟨big.sum, Nat.lt_succ_of_le hle⟩, ⟨⟨big, fun hx => ?_, rfl⟩, ?_⟩⟩
        · exact P.parts_pos (Multiset.mem_of_mem_filter hx)
        · simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
          intro x hx
          obtain ⟨hxP, hx1⟩ := Multiset.mem_filter.mp hx
          have hpos := P.parts_pos hxP
          have hcond := hP x hxP
          exact ⟨by omega, hcond.2⟩
      invFun := fun ⟨⟨i, hi⟩, ⟨P, hP⟩⟩ => by
        simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hP
        let parts' : Multiset ℕ := Multiset.replicate (u - i) 1 + P.parts
        have hsum' : parts'.sum = u := by
          simp only [parts', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one,
            P.parts_sum]
          omega
        refine ⟨⟨parts', fun hx => ?_, hsum'⟩, ?_⟩
        · rcases Multiset.mem_add.mp hx with h1 | h2
          · rw [Multiset.eq_of_mem_replicate h1]; exact one_pos
          · exact P.parts_pos h2
        · simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
          intro x hx
          rcases Multiset.mem_add.mp hx with h1 | h2
          · rw [Multiset.eq_of_mem_replicate h1]; exact ⟨by omega, hQ1⟩
          · have hc := hP x h2; exact ⟨by omega, hc.2⟩
      left_inv := fun ⟨P, hP⟩ => by
        apply Subtype.ext
        apply Nat.Partition.ext
        change Multiset.replicate (u - (P.parts.filter (· ≠ 1)).sum) 1 +
          P.parts.filter (· ≠ 1) = P.parts
        have hsplit := Multiset.filter_add_not (· = 1) P.parts
        have hones : P.parts.filter (· = 1) = Multiset.replicate (P.parts.count 1) 1 := by
          ext x
          rw [Multiset.count_filter, Multiset.count_replicate]
          by_cases hx : x = 1
          · subst hx; simp
          · have h1 : ¬ (1 = x) := fun h => hx h.symm
            simp [hx, h1]
        have hsum_eq := congrArg Multiset.sum hsplit
        rw [hones, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one,
          P.parts_sum] at hsum_eq
        have hcnt : u - (P.parts.filter (· ≠ 1)).sum = P.parts.count 1 := by
          have hnot : P.parts.filter (fun a => ¬ a = 1) = P.parts.filter (· ≠ 1) := rfl
          rw [hnot] at hsum_eq
          omega
        rw [hcnt, ← hones]
        exact hsplit
      right_inv := fun ⟨⟨i, hi⟩, ⟨P, hP'⟩⟩ => by
        have hP := hP'
        simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hP
        have hfilt : (Multiset.replicate (u - i) 1 + P.parts).filter (· ≠ 1) = P.parts := by
          rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr (fun x hx => by
            rw [Multiset.eq_of_mem_replicate hx]; exact not_not.mpr rfl), Multiset.zero_add,
            Multiset.filter_eq_self.mpr fun x hx => by have := (hP x hx).1; omega]
        have hsum : ((Multiset.replicate (u - i) 1 + P.parts).filter (· ≠ 1)).sum = i := by
          rw [hfilt, P.parts_sum]
        have hmk : ∀ (m : ℕ) (hm : m < u + 1) (B : Nat.Partition m) (hB)
            (hmi : m = i) (hp : B.parts = P.parts),
            (⟨⟨m, hm⟩, ⟨B, hB⟩⟩ : RHS) = ⟨⟨i, hi⟩, ⟨P, hP'⟩⟩ := by
          rintro _ _ B hB rfl hp
          congr 1
          exact Subtype.ext (Nat.Partition.ext hp)
        exact hmk _ _ _ _ hsum hfilt }
  rw [← Fintype.card_coe]
  change Fintype.card LHS = _
  rw [hcard, Fintype.card_sigma]
  simp_rw [Fintype.card_coe]
  exact Fin.sum_univ_eq_sum_range
    (fun i => (Nat.Partition.restricted i fun x => l + 1 ≤ x ∧ Q x).card) (u + 1)

private def basePart (l : ℕ) : ℕ → ℕ × ℕ
  | x =>
    if h : 2 * l < x ∧ x % 2 = 0 then
      have : x / 2 < x := Nat.div_lt_self (by omega) (by omega)
      let p := basePart l (x / 2)
      (p.1 + 1, p.2)
    else (0, x)
termination_by x => x

private theorem basePart_spec (l : ℕ) :
    ∀ x, l + 1 ≤ x →
      l + 1 ≤ (basePart l x).2 ∧
      (Even (basePart l x).2 → (basePart l x).2 ≤ 2 * l) ∧
      2 ^ (basePart l x).1 * (basePart l x).2 = x := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro hx
    rw [basePart]
    split_ifs with h
    · have hlt : x / 2 < x := Nat.div_lt_self (by omega) (by omega)
      have hge : l + 1 ≤ x / 2 := by omega
      obtain ⟨h1, h2, h3⟩ := ih (x / 2) hlt hge
      refine ⟨h1, h2, ?_⟩
      dsimp only
      rw [Nat.pow_succ, Nat.mul_right_comm, h3]
      omega
    · refine ⟨hx, fun hev => ?_, by simp⟩
      rcases hev with ⟨m, hm⟩
      by_contra hgt
      exact h ⟨by omega, by omega⟩

private theorem basePart_unique (l : ℕ) {r : ℕ} (hr : l + 1 ≤ r)
    (heven : Even r → r ≤ 2 * l) : ∀ k, basePart l (2 ^ k * r) = (k, r) := by
  intro k; induction k with
  | zero =>
    rw [Nat.pow_zero, one_mul, basePart]
    split_ifs with h
    · exfalso
      have hev : Even r := ⟨r / 2, by omega⟩
      have := heven hev
      omega
    · rfl
  | succ k ih =>
    rw [basePart]
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hgt : 2 * l < 2 ^ (k + 1) * r := by
      rw [Nat.pow_succ, Nat.mul_assoc]
      have h1 : 1 * (2 * r) ≤ 2 ^ k * (2 * r) := Nat.mul_le_mul_right (2 * r) hpow
      omega
    have hmod : (2 ^ (k + 1) * r) % 2 = 0 := by
      rw [Nat.pow_succ, Nat.mul_right_comm]
      omega
    rw [dite_eq_left_iff.mpr fun hc => absurd ⟨hgt, hmod⟩ hc]
    have hdiv : 2 ^ (k + 1) * r / 2 = 2 ^ k * r := by
      rw [Nat.pow_succ, Nat.mul_right_comm, Nat.mul_div_cancel _ (by omega)]
    rw [hdiv, ih]

private def bits : ℕ → Finset ℕ
  | 0 => ∅
  | m + 1 =>
    have : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by omega)
    let s := (bits ((m + 1) / 2)).image (· + 1)
    if (m + 1) % 2 = 1 then insert 0 s else s
termination_by m => m

private theorem sum_two_pow_bits : ∀ m : ℕ, ∑ k ∈ bits m, 2 ^ k = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [bits]
    | succ m =>
      rw [bits]
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by omega)
      have hih := ih ((m + 1) / 2) hlt
      have hsum_img : ∑ k ∈ (bits ((m + 1) / 2)).image (· + 1), 2 ^ k = 2 * ((m + 1) / 2) := by
        rw [Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
        simp_rw [Nat.pow_succ, Nat.mul_comm _ 2]
        rw [← Finset.mul_sum, hih]
      have h0_notMem : 0 ∉ (bits ((m + 1) / 2)).image (· + 1) := by
        simp
      split_ifs with h
      · rw [Finset.sum_insert h0_notMem, Nat.pow_zero, hsum_img]
        omega
      · rw [hsum_img]
        omega

private theorem bits_sum_two_pow (S : Finset ℕ) : bits (∑ k ∈ S, 2 ^ k) = S := by
  suffices h : ∀ m : ℕ, ∀ S : Finset ℕ, ∑ k ∈ S, 2 ^ k = m → bits m = S from h _ S rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hS
    cases m with
    | zero =>
      rw [bits]
      ext k
      simp only [Finset.notMem_empty, false_iff]
      intro hk
      have h1 : 2 ^ k ≤ ∑ j ∈ S, 2 ^ j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk
      have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    | succ m =>
      let T : Finset ℕ := (S.erase 0).image (· - 1)
      have hT_img : T.image (· + 1) = S.erase 0 := by
        ext x
        simp only [T, Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨y, ⟨z, ⟨hz0, hzS⟩, rfl⟩, rfl⟩
          have : z - 1 + 1 = z := by omega
          rw [this]
          exact ⟨hz0, hzS⟩
        · rintro ⟨hx0, hxS⟩
          exact ⟨x - 1, ⟨x, ⟨hx0, hxS⟩, rfl⟩, by omega⟩
      have hsum_T : ∑ k ∈ S.erase 0, 2 ^ k = 2 * ∑ k ∈ T, 2 ^ k := by
        rw [← hT_img, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
        simp_rw [Nat.pow_succ, Nat.mul_comm _ 2]
        rw [← Finset.mul_sum]
      rw [bits]
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by omega)
      by_cases h0 : 0 ∈ S
      · have hsplit : ∑ k ∈ S, 2 ^ k = 1 + ∑ k ∈ S.erase 0, 2 ^ k := by
          rw [← Finset.add_sum_erase S (fun k => 2 ^ k) h0, Nat.pow_zero]
        have hmod : (m + 1) % 2 = 1 := by omega
        have hdiv : (m + 1) / 2 = ∑ k ∈ T, 2 ^ k := by omega
        rw [ite_eq_left_iff.mpr fun hc => absurd hmod hc, ih _ hlt T hdiv.symm, hT_img,
          Finset.insert_erase h0]
      · have hsplit : S.erase 0 = S := Finset.erase_eq_of_notMem h0
        rw [hsplit] at hsum_T
        have hmod : ¬ (m + 1) % 2 = 1 := by omega
        have hdiv : (m + 1) / 2 = ∑ k ∈ T, 2 ^ k := by omega
        rw [ite_eq_right_iff.mpr fun hc => absurd hc hmod, ih _ hlt T hdiv.symm, hT_img, hsplit]

private theorem card_distinct_eq_noLargeEven (i l : ℕ) :
    partitionDistinctMinPartCount i (l + 1) =
      (Nat.Partition.restricted i (fun x => l + 1 ≤ x ∧ (Even x → x ≤ 2 * l))).card := by
  let D := {P : Nat.Partition i //
    P ∈ Nat.Partition.restricted i (fun x => l + 1 ≤ x) ∩ Nat.Partition.distincts i}
  let O := {Q : Nat.Partition i //
    Q ∈ Nat.Partition.restricted i (fun x => l + 1 ≤ x ∧ (Even x → x ≤ 2 * l))}
  have hcard : Fintype.card D = Fintype.card O := by
    refine Fintype.card_congr {
      toFun := fun ⟨P, hP⟩ => by
        obtain ⟨hge, hnd⟩ := Finset.mem_inter.mp hP
        simp only [Nat.Partition.restricted, Nat.Partition.distincts, Finset.mem_filter,
          Finset.mem_univ, true_and] at hge hnd
        let parts' : Multiset ℕ :=
          P.parts.bind fun x => Multiset.replicate (2 ^ (basePart l x).1) (basePart l x).2
        have hsum' : parts'.sum = i := by
          dsimp only [parts']
          rw [Multiset.sum_bind]
          conv_rhs => rw [← P.parts_sum, ← Multiset.map_id P.parts]
          congr 1
          refine Multiset.map_congr rfl fun x hx => ?_
          rw [Multiset.sum_replicate, smul_eq_mul]
          exact (basePart_spec l x (hge x hx)).2.2
        refine ⟨⟨parts', fun hy => ?_, hsum'⟩, ?_⟩
        · obtain ⟨x, hx, hy'⟩ := Multiset.mem_bind.mp hy
          rw [Multiset.eq_of_mem_replicate hy']
          have := (basePart_spec l x (hge x hx)).1
          omega
        · simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
          intro y hy
          obtain ⟨x, hx, hy'⟩ := Multiset.mem_bind.mp hy
          rw [Multiset.eq_of_mem_replicate hy']
          exact ⟨(basePart_spec l x (hge x hx)).1, (basePart_spec l x (hge x hx)).2.1⟩
      invFun := fun ⟨Q, hQ⟩ => by
        simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hQ
        let parts' : Multiset ℕ :=
          Q.parts.toFinset.val.bind fun r => (bits (Q.parts.count r)).val.map fun k => 2 ^ k * r
        have hsum' : parts'.sum = i := by
          dsimp only [parts']
          rw [Multiset.sum_bind]
          have h1 : (Q.parts.toFinset.val.map fun r =>
              ((bits (Q.parts.count r)).val.map fun k => 2 ^ k * r).sum).sum =
              ∑ r ∈ Q.parts.toFinset, Q.parts.count r * r := by
            change ∑ r ∈ Q.parts.toFinset, ∑ k ∈ bits (Q.parts.count r), 2 ^ k * r = _
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [← Finset.sum_mul, sum_two_pow_bits]
          rw [h1]
          have h2 : ∑ r ∈ Q.parts.toFinset, Q.parts.count r * r = Q.parts.sum := by
            have hsum_finset : ∀ (s : Finset ℕ) (f : ℕ → Multiset ℕ),
                (∑ r ∈ s, f r).sum = ∑ r ∈ s, (f r).sum := fun s f => by
              classical
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ih => simp [Finset.sum_insert ha, ih]
            conv_rhs => rw [← Multiset.toFinset_sum_count_nsmul_eq Q.parts]
            rw [hsum_finset]
            simp [Multiset.sum_nsmul, smul_eq_mul]
          rw [h2, Q.parts_sum]
        have hge' : ∀ x ∈ parts', l + 1 ≤ x := by
          intro x hx
          obtain ⟨r, hr, hx'⟩ := Multiset.mem_bind.mp hx
          obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hx'
          have hrQ : r ∈ Q.parts := Multiset.mem_toFinset.mp hr
          have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          have h2 : l + 1 ≤ r := (hQ r hrQ).1
          exact le_trans h2 (Nat.le_mul_of_pos_left r (by omega))
        have hnd' : parts'.Nodup := by
          rw [Multiset.nodup_bind]
          refine ⟨fun r hr => ?_, ?_⟩
          · refine Multiset.Nodup.map (fun k₁ k₂ heq => ?_) (bits (Q.parts.count r)).nodup
            have hrQ : r ∈ Q.parts := Multiset.mem_toFinset.mp hr
            have h1 := basePart_unique l (hQ r hrQ).1 (hQ r hrQ).2 k₁
            have h2 := basePart_unique l (hQ r hrQ).1 (hQ r hrQ).2 k₂
            rw [heq] at h1
            exact congrArg Prod.fst (h1.symm.trans h2)
          · obtain ⟨L, hL, hpw⟩ := Multiset.nodup_iff_pairwise.mp Q.parts.toFinset.nodup
            refine ⟨L, hL, hpw.imp_of_mem fun {r₁ r₂} hr₁ hr₂ hne => ?_⟩
            rw [Function.onFun, Multiset.disjoint_left]
            intro x hx₁ hx₂
            obtain ⟨k₁, _, rfl⟩ := Multiset.mem_map.mp hx₁
            obtain ⟨k₂, _, heq⟩ := Multiset.mem_map.mp hx₂
            have hr₁Q : r₁ ∈ Q.parts := Multiset.mem_toFinset.mp
              (by rw [← Finset.mem_val, hL]; exact Multiset.mem_coe.mpr hr₁)
            have hr₂Q : r₂ ∈ Q.parts := Multiset.mem_toFinset.mp
              (by rw [← Finset.mem_val, hL]; exact Multiset.mem_coe.mpr hr₂)
            have h1 := basePart_unique l (hQ r₁ hr₁Q).1 (hQ r₁ hr₁Q).2 k₁
            have h2 := basePart_unique l (hQ r₂ hr₂Q).1 (hQ r₂ hr₂Q).2 k₂
            rw [heq] at h2
            exact hne (congrArg Prod.snd (h1.symm.trans h2))
        refine ⟨⟨parts', fun hx => by have := hge' _ hx; omega, hsum'⟩,
          Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
        · simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hge'
        · simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hnd'
      left_inv := fun ⟨P, hP⟩ => by
        obtain ⟨hge, hnd⟩ := Finset.mem_inter.mp hP
        simp only [Nat.Partition.restricted, Nat.Partition.distincts, Finset.mem_filter,
          Finset.mem_univ, true_and] at hge hnd
        apply Subtype.ext
        apply Nat.Partition.ext
        let Qparts : Multiset ℕ :=
          P.parts.bind fun x => Multiset.replicate (2 ^ (basePart l x).1) (basePart l x).2
        have hcount : ∀ r : ℕ, l + 1 ≤ r → (Even r → r ≤ 2 * l) →
            Qparts.count r =
              ∑ k ∈ (P.parts.toFinset.filter fun x => (basePart l x).2 = r).image
                (fun x => (basePart l x).1), 2 ^ k := by
          intro r _ _
          rw [Multiset.count_bind]
          have hmap : (P.parts.map fun x =>
              (Multiset.replicate (2 ^ (basePart l x).1) (basePart l x).2).count r).sum =
              ∑ x ∈ P.parts.toFinset, if (basePart l x).2 = r then 2 ^ (basePart l x).1 else 0 := by
            have heq : P.parts = P.parts.toFinset.val :=
              (Multiset.dedup_eq_self.mpr hnd).symm
            conv_lhs => rw [heq]
            change ∑ x ∈ P.parts.toFinset, _ = _
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Multiset.count_replicate]
          rw [hmap, ← Finset.sum_filter, Finset.sum_image]
          intro x₁ hx₁ x₂ hx₂ hfst
          have hx₁' := Finset.mem_filter.mp hx₁
          have hx₂' := Finset.mem_filter.mp hx₂
          have h1 := (basePart_spec l x₁ (hge x₁ (Multiset.mem_toFinset.mp hx₁'.1))).2.2
          have h2 := (basePart_spec l x₂ (hge x₂ (Multiset.mem_toFinset.mp hx₂'.1))).2.2
          rw [hx₁'.2] at h1
          rw [hx₂'.2] at h2
          dsimp only at hfst
          rw [← h1, ← h2, hfst]
        have hLnd : (Qparts.toFinset.val.bind fun r =>
            (bits (Qparts.count r)).val.map fun k => 2 ^ k * r).Nodup := by
          rw [Multiset.nodup_bind]
          have hQr : ∀ r ∈ Qparts, l + 1 ≤ r ∧ (Even r → r ≤ 2 * l) := fun r hr => by
            obtain ⟨x, hx, hr'⟩ := Multiset.mem_bind.mp hr
            rw [Multiset.eq_of_mem_replicate hr']
            exact ⟨(basePart_spec l x (hge x hx)).1, (basePart_spec l x (hge x hx)).2.1⟩
          refine ⟨fun r hr => ?_, ?_⟩
          · refine Multiset.Nodup.map (fun k₁ k₂ heq => ?_) (bits (Qparts.count r)).nodup
            have hrQ := hQr r (Multiset.mem_toFinset.mp hr)
            have h1 := basePart_unique l hrQ.1 hrQ.2 k₁
            have h2 := basePart_unique l hrQ.1 hrQ.2 k₂
            rw [heq] at h1
            exact congrArg Prod.fst (h1.symm.trans h2)
          · obtain ⟨L, hL, hpw⟩ := Multiset.nodup_iff_pairwise.mp Qparts.toFinset.nodup
            refine ⟨L, hL, hpw.imp_of_mem fun {r₁ r₂} hr₁ hr₂ hne => ?_⟩
            rw [Function.onFun, Multiset.disjoint_left]
            intro x hx₁ hx₂
            obtain ⟨k₁, _, rfl⟩ := Multiset.mem_map.mp hx₁
            obtain ⟨k₂, _, heq⟩ := Multiset.mem_map.mp hx₂
            have hr₁Q := hQr r₁ (Multiset.mem_toFinset.mp
              (by rw [← Finset.mem_val, hL]; exact Multiset.mem_coe.mpr hr₁))
            have hr₂Q := hQr r₂ (Multiset.mem_toFinset.mp
              (by rw [← Finset.mem_val, hL]; exact Multiset.mem_coe.mpr hr₂))
            have h1 := basePart_unique l hr₁Q.1 hr₁Q.2 k₁
            have h2 := basePart_unique l hr₂Q.1 hr₂Q.2 k₂
            rw [heq] at h2
            exact hne (congrArg Prod.snd (h1.symm.trans h2))
        change (Qparts.toFinset.val.bind fun r =>
          (bits (Qparts.count r)).val.map fun k => 2 ^ k * r) = P.parts
        refine (Multiset.Nodup.ext hLnd hnd).mpr fun x => ?_
        constructor
        · intro hx
          obtain ⟨r, hr, hx'⟩ := Multiset.mem_bind.mp hx
          obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hx'
          have hrQ : r ∈ Qparts := Multiset.mem_toFinset.mp hr
          obtain ⟨y, hy, hry⟩ := Multiset.mem_bind.mp hrQ
          have hrspec := basePart_spec l y (hge y hy)
          rw [← Multiset.eq_of_mem_replicate hry] at hrspec
          rw [hcount r hrspec.1 hrspec.2.1, bits_sum_two_pow] at hk
          obtain ⟨z, hz, hzk⟩ := Finset.mem_image.mp hk
          obtain ⟨hzP, hzr⟩ := Finset.mem_filter.mp hz
          have hzP' : z ∈ P.parts := Multiset.mem_toFinset.mp hzP
          have hspec := (basePart_spec l z (hge z hzP')).2.2
          rw [hzk, hzr] at hspec
          rwa [hspec]
        · intro hx
          set k := (basePart l x).1
          set r := (basePart l x).2
          have hspec := basePart_spec l x (hge x hx)
          have hrQ : r ∈ Qparts := Multiset.mem_bind.mpr
            ⟨x, hx, Multiset.mem_replicate.mpr ⟨by positivity, rfl⟩⟩
          refine Multiset.mem_bind.mpr ⟨r, Multiset.mem_toFinset.mpr hrQ,
            Multiset.mem_map.mpr ⟨k, ?_, hspec.2.2⟩⟩
          change k ∈ bits (Qparts.count r)
          rw [hcount r hspec.1 hspec.2.1, bits_sum_two_pow]
          exact Finset.mem_image.mpr
            ⟨x, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hx, rfl⟩, rfl⟩
      right_inv := fun ⟨Q, hQ⟩ => by
        simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hQ
        apply Subtype.ext
        apply Nat.Partition.ext
        change ((Q.parts.toFinset.val.bind fun r =>
            (bits (Q.parts.count r)).val.map fun k => 2 ^ k * r).bind fun x =>
          Multiset.replicate (2 ^ (basePart l x).1) (basePart l x).2) = Q.parts
        ext r
        rw [Multiset.bind_assoc, Multiset.count_bind]
        have hstep : (Q.parts.toFinset.val.map fun s =>
            (((bits (Q.parts.count s)).val.map fun k => 2 ^ k * s).bind fun x =>
              Multiset.replicate (2 ^ (basePart l x).1) (basePart l x).2).count r).sum =
            ∑ s ∈ Q.parts.toFinset, if s = r then Q.parts.count s else 0 := by
          change ∑ s ∈ Q.parts.toFinset, _ = _
          refine Finset.sum_congr rfl fun s hs => ?_
          have hsQ : s ∈ Q.parts := Multiset.mem_toFinset.mp hs
          rw [Multiset.count_bind, Multiset.map_map]
          change ∑ k ∈ bits (Q.parts.count s), _ = _
          have hterm : ∀ k ∈ bits (Q.parts.count s),
              (Multiset.replicate (2 ^ (basePart l (2 ^ k * s)).1)
                (basePart l (2 ^ k * s)).2).count r = if s = r then 2 ^ k else 0 := fun k _ => by
            rw [basePart_unique l (hQ s hsQ).1 (hQ s hsQ).2 k, Multiset.count_replicate]
          dsimp only [Function.comp_apply]
          rw [Finset.sum_congr rfl hterm]
          split_ifs with hsr
          · exact sum_two_pow_bits _
          · simp
        rw [hstep, Finset.sum_ite_eq']
        split_ifs with hr
        · rfl
        · exact (Multiset.count_eq_zero.mpr (by simpa using hr)).symm }
  unfold partitionDistinctMinPartCount
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact hcard

/-- **Strongly sparse strong Schreier sets and partitions with restricted parts.** For all natural
numbers $n \ge 1$ and $\ell \ge 1$, the number $|A^s_{n,\ell}|$ of strongly sparse $\ell$-strong
Schreier sets $A \subseteq \{1, \dots, n\}$ with $n \in A$ equals $|H_{n-1,\ell}|$, the number of
partitions of $n - 1$ with no part in $\{2, \dots, \ell\}$ and no even part greater than $2\ell$.
Here $A$ is strongly sparse when the differences between consecutive elements of $A$, listed in
increasing order, are strictly increasing, and $\ell$-strong Schreier when every element of $A$ is
at least $\ell|A| - \ell + 1$.

Source: Kevin Beanland and Hùng Việt Chu, "On Schreier-Type
Sets, Partitions, and Compositions", Theorem 7. -/
theorem stronglySparseStrongCount_eq_noSmallNoEven (n l : ℕ)
    (hn : 1 ≤ n) (hl : 1 ≤ l) :
    stronglySparseStrongCount n l =
      partitionNoSmallNoEvenCount (n - 1) l := by
  obtain _ | u := n
  · omega
  rw [stronglySparseStrongCount_eq_sum (u + 1) l (by omega)]
  simp only [partitionNoSmallNoEvenCount]
  rw [Nat.add_sub_cancel_right,
    card_split_ones u l hl (fun x => Even x → x ≤ 2 * l) (fun h => by omega)]
  refine Finset.sum_congr rfl fun i _ => card_distinct_eq_noLargeEven i l

end MathlibExt.Combinatorics.Enumerative.SchreierTypeSetsWanted
