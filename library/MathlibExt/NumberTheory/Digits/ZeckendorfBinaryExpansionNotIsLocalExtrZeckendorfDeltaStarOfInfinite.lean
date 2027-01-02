/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import MathlibExt.NumberTheory.Digits.BinaryFundamentalSequence
public import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryRank
public import MathlibExt.NumberTheory.Digits.ZeckendorfBlockCountRecurrence
public import MathlibExt.NumberTheory.Digits.ZeckendorfFundamentalSequence
public import MathlibExt.NumberTheory.Digits.ZeckendorfMaxBlockScaling
public import MathlibExt.NumberTheory.Digits.ZeckendorfPeriodicBlocks
public import MathlibExt.NumberTheory.Digits.ZeckendorfProperBlockCount
public import MathlibExt.NumberTheory.Digits.ZeckendorfProperBlockLex
public import MathlibExt.NumberTheory.Digits.ZeckendorfSubcollection
public import MathlibExt.NumberTheory.Digits.ZeckendorfClosureUnitReduction
public import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionZeckendorfCollectionSubsetIff
public import
  MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionLimsupZeckendorfBinaryCountDivRpow
public import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionExistsPrefixEqOfLStarNear
public import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionLStarBarDecomposition
public import MathlibExt.NumberTheory.Digits.ZeckendorfReversal
public import MathlibExt.NumberTheory.Digits.ZeckendorfRealExpansion
public import MathlibExt.NumberTheory.Digits.ZeckendorfDeltaStar

/-!
# No local extrema of δ* at infinite Zeckendorf expansions

`MetaMathlibExt.not_isLocalExtr_zeckendorfDeltaStar_of_infinite` shows that δ* has neither
a local minimum nor a local maximum at the value of an infinite expansion from the smaller
of two strictly nested periodic Zeckendorf collections. The proof truncates or extends a
late block to obtain nearby points with smaller and larger values of δ*.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Proposition 7.
-/

namespace MetaMathlibExt

open Filter subcollectionLT_eval_eq_eval_bar

namespace DeltaComparison

variable {L L' : List ℕ} {x y : ℕ → ℕ} {I : Set (ℕ × ℕ)} {s k n : ℕ}
  {Q Q' : ℕ → ℝ}

/-- A cut before index `s` leaves every block that starts before `s` intact. -/
private def Free (I : Set (ℕ × ℕ)) (s : ℕ) : Prop :=
  ∀ p ∈ I, p.1 < s → p.2 < s

private lemma free_zero (I : Set (ℕ × ℕ)) : Free I 0 := fun _ _ h => (Nat.not_lt_zero _ h).elim

private lemma endpoints (h : IsLStarBlockSum L I x) {p : ℕ × ℕ} (hp : p ∈ I) :
    Free I p.1 ∧ Free I (p.2 + 1) := by
  have ho := h.1 p hp
  constructor
  · intro q hq hs
    by_contra! hn
    exact Set.disjoint_left.mp (h.2.1 hq hp (by rintro rfl; omega))
      (show p.1 ∈ Set.Icc q.1 q.2 from ⟨hs.le, hn⟩) ⟨le_rfl, ho⟩
  · intro q hq hs
    by_contra! hn
    exact Set.disjoint_left.mp (h.2.1 hq hp (by rintro rfl; omega))
      (show p.2 ∈ Set.Icc q.1 q.2 from ⟨by omega, by omega⟩) ⟨ho, le_rfl⟩

private lemma nextBlock (he : L.getD 0 0 ≠ 0) (h : IsLStarBlockSum L I x) (hs : Free I s) :
    ∃ k ≥ s, (∀ i, s ≤ i → i < k → x i = maxLStarBlock L s i) ∧
      x k < maxLStarBlock L s k ∧ Free I (k + 1) := by
  by_cases H : ∃ p ∈ I, p.1 = s
  · obtain ⟨p, hp, rfl⟩ := H
    exact ⟨_, h.1 p hp, (h.2.2.1 p hp).1, (h.2.2.1 p hp).2, (endpoints h hp).2⟩
  · push Not at H
    refine ⟨s, le_rfl, fun i hi hj => (hj.not_ge hi).elim, ?_, ?_⟩
    · have hz := h.2.2.2 s fun p hp hi =>
        (hs p hp (hi.1.lt_of_ne (H p hp))).not_ge hi.2
      simpa [hz, maxLStarBlock] using Nat.pos_of_ne_zero he
    · intro p hp hp'
      exact Nat.lt_succ_of_lt (hs p hp (lt_of_le_of_ne (by omega) (H p hp)))

private lemma belowMax (he : L.getD 0 0 ≠ 0) (hx : x ∈ lStarCollection L) :
    DescLexLT x (maxLStarBlock L 0) := by
  obtain ⟨I, h⟩ := hx.2
  obtain ⟨k, -, hpre, hk, -⟩ := nextBlock he h (free_zero I)
  exact ⟨k, hk, fun i => hpre i (Nat.zero_le i)⟩

private lemma embed (hp : IsPeriodicZeckendorfPair L L') (hx : x ∈ lStarCollection L) :
    x ∈ lStarCollection L' := by
  classical
  obtain ⟨hn, I, h⟩ := hx
  let part (p : ℕ × ℕ) (i : ℕ) := if i ∈ Set.Icc p.1 p.2 then x i else 0
  have refineOne (p : ℕ × ℕ) (hpI : p ∈ I) :
      ∃ J, IsLStarBlockSum L' J (part p) ∧ ∀ q ∈ J, q.2 ≤ p.2 := by
    by_cases hz : part p = 0
    · exact ⟨∅, by simp [IsLStarBlockSum, hz, Set.PairwiseDisjoint, Set.Pairwise], by simp⟩
    have hb : IsProperLStarBlock L (part p) p.1 p.2 := by
      refine isProperLStarBlock_iff.mpr ⟨h.1 p hpI, ?_, ?_, ?_⟩
      · intro i hi
        rw [show part p i = x i from ite_eq_left ⟨hi.1, hi.2.le⟩]
        exact (h.2.2.1 p hpI).1 i hi.1 hi.2
      · simpa [part, h.1 p hpI] using (h.2.2.1 p hpI).2
      · exact fun i hi => Classical.byContradiction fun H => hi (ite_eq_right H)
    obtain ⟨J, hJ, he, -⟩ := exists_lStarBlockSum_of_properLStarBlock L L'
      hp.two_le_length hp.head_ne_zero hp.two_le_length' hp.head_ne_zero' hp.ssubset hb hz
    exact ⟨J, hJ, he⟩
  choose J hJ hEnd using refineOne
  let K := {q | ∃ p, ∃ a : p ∈ I, q ∈ J p a ∧ p.1 ≤ q.1}
  have inside {p q : ℕ × ℕ} {a : p ∈ I} (hq : q ∈ J p a) (hs : p.1 ≤ q.1) :
      Set.Icc q.1 q.2 ⊆ Set.Icc p.1 p.2 :=
    fun _ hi => ⟨hs.trans hi.1, hi.2.trans (hEnd p a q hq)⟩
  refine ⟨hn, K, ?_, ?_, ?_, ?_⟩
  · rintro q ⟨p, a, hq, -⟩
    exact (hJ p a).1 q hq
  · rintro q ⟨p, a, hq, hs⟩ r ⟨t, b, hr, ht⟩ hne
    by_cases e : p = t
    · subst t
      exact (hJ p a).2.1 hq hr hne
    · exact (h.2.1 a b e).mono (inside hq hs) (inside hr ht)
  · rintro q ⟨p, a, hq, hs⟩
    obtain ⟨u, v⟩ := (hJ p a).2.2.1 q hq
    constructor
    · intro i hi hj
      simpa only [part, ite_eq_left (inside hq hs (show i ∈ Set.Icc q.1 q.2 from
        ⟨hi, hj.le⟩))] using u i hi hj
    · simpa only [part, ite_eq_left (inside hq hs (Set.right_mem_Icc.mpr ((hJ p a).1 q hq)))]
        using v
  · intro i hi
    by_contra hx
    apply hx
    apply h.2.2.2 i
    intro p a hip
    have hn : part p i ≠ 0 := by simpa only [part, ite_eq_left hip] using hx
    apply hn
    apply (hJ p a).2.2.2 i
    intro q hq hiq
    apply hi q ⟨p, a, hq, ?_⟩ hiq
    by_contra! hl
    have lt : q.1 < q.2 := lt_of_lt_of_le (hl.trans_le hip.1) hiq.2
    have e := (hJ p a).2.2.1 q hq |>.1 q.1 le_rfl lt
    apply hp.head_ne_zero'
    simpa [part, hl.not_ge, maxLStarBlock] using e.symm

-- Reverse the digits between the cut and index n. A block cut short by n becomes
-- a maximal integer block starting at zero, while complete blocks stay proper.
private lemma reversedPieces (he : L.getD 0 0 ≠ 0) (h : IsLStarBlockSum L I x)
    (n s : ℕ) (hs : Free I s) :
    ∃ bs : List ((ℕ →₀ ℕ) × ℕ × ℕ),
      (∀ b ∈ bs, IsLBlock L b.1 b.2.1 b.2.2 ∧ b.2.2 ≤ n - s) ∧
      bs.Pairwise (fun a b => a.2.2 ≤ b.2.1 ∨ b.2.2 ≤ a.2.1) ∧
      (zeckendorfRev n x).filter (· < n - s) = (bs.map Prod.fst).sum := by
  by_cases hn : n ≤ s
  · refine ⟨[], by simp, by simp, ?_⟩
    ext
    simp [Nat.sub_eq_zero_of_le hn]
  obtain ⟨k, hsk, hpre, hk, hf⟩ := nextBlock he h hs
  let m := n - s
  let l := n - (k + 1)
  let z := (zeckendorfRev n x).filter (fun i => l ≤ i ∧ i < m)
  have hl : l < m := by unfold l m; omega
  have refl (i : ℕ) (hi : i < m) :
      periodicTheta L m i = maxLStarBlock L s (n - 1 - i) := by
    unfold m at hi ⊢
    rw [periodicTheta_apply, ite_eq_left hi, maxLStarBlock_of_le (by omega),
      show n - s - 1 - i = n - 1 - i - s by omega]
  have eq (i : ℕ) (hi : l ≤ i) (hki : i < m → n - 1 - i < k) :
      z i = periodicTheta L m i := by
    by_cases hmi : i < m
    · rw [refl i hmi]
      specialize hki hmi
      have hiN : i < n := by unfold m at hmi; omega
      simp only [z, Finsupp.filter_apply, ite_eq_left (And.intro hi hmi), zeckendorfRev_apply,
        ite_eq_left hiN, hpre _ (by unfold m at hmi; omega) hki]
    · simp [z, hmi, periodicTheta_apply]
  have hb : IsLBlock L z l m := by
    refine ⟨by omega, hl, ?_⟩
    by_cases hkn : k < n
    · right
      refine ⟨?_, ?_, ?_⟩
      · ext i
        simp only [Finsupp.filter_apply]
        split
        · rename_i hi
          exact eq i hi.le (by intro h; unfold m at h; unfold l at hi; omega)
        · rfl
      · rw [refl l hl]
        have e : n - 1 - l = k := by unfold l; omega
        simpa [z, Finsupp.filter_apply, hl, zeckendorfRev_apply, e,
          show l < n by omega] using hk
      · ext i
        simp only [z, Finsupp.filter_apply, Finsupp.zero_apply]
        split_ifs <;> first | rfl | omega
    · have e : l = 0 := by unfold l; omega
      exact Or.inl ⟨e, Finsupp.ext fun i => eq i (by omega) (by omega)⟩
  obtain ⟨bs, hbs, hd, hv⟩ := reversedPieces he h n (k + 1) hf
  refine ⟨(z, l, m) :: bs, ?_, ?_, ?_⟩
  · intro b hmem
    rcases List.mem_cons.mp hmem with rfl | ht
    · exact ⟨hb, le_rfl⟩
    · exact ⟨(hbs b ht).1, (hbs b ht).2.trans hl.le⟩
  · exact List.pairwise_cons.mpr ⟨fun b ht => Or.inr (hbs b ht).2, hd⟩
  · rw [List.map_cons, List.sum_cons, ← hv]
    ext i
    change _ = (z + (zeckendorfRev n x).filter (· < l)) i
    simp only [z, Finsupp.add_apply, Finsupp.filter_apply, ← show m = n - s from rfl]
    split_ifs <;> omega
termination_by n - s

private lemma rev_mem (he : L.getD 0 0 ≠ 0) (hx : x ∈ lStarCollection L) (n : ℕ) :
    zeckendorfRev n x ∈ periodicZeckendorfCollection L := by
  obtain ⟨I, h⟩ := hx.2
  obtain ⟨bs, hb, hd, hv⟩ := reversedPieces he h n 0 (free_zero I)
  refine ⟨bs, fun b ht => (hb b ht).1, hd, ?_⟩
  rw [← hv]
  ext i
  by_cases hi : i < n <;> simp [hi, zeckendorfRev_apply]

private lemma reverse_round (he : L.getD 0 0 ≠ 0) (hx : x ∈ lStarCollection L)
    (n : ℕ) : zeckendorfBar (periodicZeckendorfCollection L) (zeckendorfRev n x) =
      zeckendorfRev n x := by
  classical
  let E := periodicZeckendorfCollection L
  let a := zeckendorfRev n x
  have ha : a ∈ E := rev_mem he hx n
  have unique {b p : ℕ →₀ ℕ} (h : IsImmediatePredecessor E a p)
      (g : IsImmediateSuccessor E p b) : b = a := by
    rcases g.2.2 a ha h.2.1 with e | lt
    · exact e.symm
    exact ((asc_iff.mp g.2.1).not_ge ((below_pred h g.1).mp (asc_iff.mp lt))).elim
  unfold zeckendorfBar
  split
  · rename_i h
    obtain ⟨p, hp, hg⟩ := h.choose_spec
    exact unique hp hg
  · rename_i hab
    change 0 = a
    by_contra hn
    apply hab
    let S := {b ∈ E | toColex b < toColex a}
    have fin : S.Finite := by
      apply (Set.finite_Icc 0 (zeckendorfRev n fun _ => L.sum)).subset
      rintro b ⟨hb, ht⟩
      obtain ⟨j, hj, agree⟩ := asc_iff.mpr ht
      have hjn : j < n := by
        by_contra H
        simp [a, zeckendorfRev_apply, H] at hj
      refine ⟨zero_le, fun i => ?_⟩
      rcases lt_or_ge i n with hi | hi
      · rw [zeckendorfRev_apply, ite_eq_left hi]
        exact periodicZeckendorfCollection_digit_le_sum hb i
      · rw [agree i (hjn.trans_le hi)]
        simp [a, zeckendorfRev_apply, hi.not_gt]
    have hz : (0 : ℕ →₀ ℕ) ∈ S :=
      ⟨⟨[], by simp⟩, (Finsupp.toColex_monotone (zero_le : 0 ≤ a)).lt_of_ne
        (toColex.injective.ne hn)⟩
    obtain ⟨p, h, hmax⟩ := Set.exists_max_image S toColex fin ⟨0, hz⟩
    refine ⟨a, p, ⟨h.1, asc_iff.mpr h.2, ?_⟩, ha, asc_iff.mpr h.2, ?_⟩
    · intro z hz hz'
      rcases (hmax z ⟨hz, asc_iff.mp hz'⟩).eq_or_lt with e | lt
      · exact .inl (toColex.injective e)
      · exact .inr (asc_iff.mpr lt)
    · intro z hz hz'
      have H := le_of_not_gt fun lt => (asc_iff.mp hz').not_ge (hmax z ⟨hz, lt⟩)
      exact H.eq_or_lt.imp (fun e => toColex.injective e.symm) asc_iff.mpr

private lemma fixed (he : L.getD 0 0 ≠ 0) (hx : x ∈ lStarCollection L) :
    zeckendorfRevBar L x = x := by
  rw [zeckendorfRevBar, ite_eq_left (belowMax he hx)]
  funext i
  have ev : ∀ᶠ n in atTop,
      zeckendorfRev n (zeckendorfBar (periodicZeckendorfCollection L) (zeckendorfRev n x)) i =
        x i := by
    filter_upwards [eventually_gt_atTop i] with n hn
    rw [reverse_round he hx, zeckendorfRev_apply, ite_eq_left hn, zeckendorfRev_apply,
      ite_eq_left (by omega), show n - 1 - (n - 1 - i) = i by omega]
  split
  · rename_i h
    obtain ⟨n, a, b⟩ := (h.choose_spec.and ev).exists
    exact a.symm.trans b
  · rename_i h
    exact (h ⟨_, ev⟩).elim

/-- Keep the prefix before `s`, use maximal digits on `[s, k)`, then zeros. -/
private def extend (L : List ℕ) (x : ℕ → ℕ) (s k : ℕ) (i : ℕ) : ℕ :=
  if i < s then x i else if i < k then maxLStarBlock L s i else 0

private lemma extended (h : IsLStarBlockSum L I x) (hs : Free I s) (hk : s ≤ k)
    (hpos : 0 < maxLStarBlock L s k) (hn : extend L x s k ≠ 0) :
    extend L x s k ∈ lStarCollection L := by
  let J := {p ∈ I | p.1 < s}
  refine ⟨hn, insert (s, k) J, ?_, ?_, ?_, ?_⟩
  · rintro p (rfl | hp)
    · exact hk
    · exact h.1 p hp.1
  · have d (p : ℕ × ℕ) (hp : p ∈ J) : Disjoint (Set.Icc s k) (Set.Icc p.1 p.2) :=
      Set.disjoint_left.mpr fun _ hi hj => (hs p hp.1 hp.2).not_ge (hi.1.trans hj.2)
    rintro p (rfl | hp) q (rfl | hq) hne
    · exact (hne rfl).elim
    · exact d _ hq
    · exact (d _ hp).symm
    · exact h.2.1 hp.1 hq.1 hne
  · rintro p (rfl | hp)
    · exact ⟨fun i hi hj => by simp [extend, hi.not_gt, hj],
        by simpa [extend, hk.not_gt] using hpos⟩
    · have e := hs p hp.1 hp.2
      exact ⟨fun i hi hj => by
        simpa [extend, hj.trans e] using (h.2.2.1 p hp.1).1 i hi hj,
        by simpa [extend, e] using (h.2.2.1 p hp.1).2⟩
  · intro i hi
    by_cases hi' : i < s
    · rw [extend, ite_eq_left hi']
      exact h.2.2.2 i fun p hp hpi => hi p (.inr ⟨hp, hpi.1.trans_lt hi'⟩) hpi
    · have hik : ¬ i < k := fun e => hi (s, k) (.inl rfl) ⟨le_of_not_gt hi', e.le⟩
      simp [extend, hi', hik]

private lemma powForm (hl : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0)
    (hQ : IsLStarFundamentalSequence L Q) (i : ℕ) : Q i = Q 0 ^ (i + 1) :=
  (geometric_of_bijOn_lStarCollection hl he hQ.strictAnti hQ.mem_Ioo hQ.bijOn).1 i

private lemma orderEval (hl : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0)
    (hQ : IsLStarFundamentalSequence L Q) (hx : x ∈ lStarCollection L)
    (hy : y ∈ lStarCollection L) (lt : DescLexLT x y) :
    zeckendorfRealEval Q x < zeckendorfRealEval Q y :=
  (((existsUnique_lStar_fundamentalSequence L hl he).2 Q hQ.strictAnti hQ.mem_Ioo
    hQ.bijOn).1 x hx y hy).mp lt

private lemma series (hQ : IsLStarFundamentalSequence L Q) (hx : x ∈ lStarCollection L) :
    HasSum (fun i => (x i : ℝ) * Q i) (zeckendorfRealEval Q x) := by
  apply Summable.hasSum
  by_contra h
  exact (hQ.bijOn.mapsTo hx).1.ne' (tsum_eq_zero_of_not_summable h)

private lemma approach (hl : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0) (n : ℕ) :
    ∃ x ∈ lStarCollection L, ∀ i ≤ n, x i = maxLStarBlock L 0 i := by
  let k := (n + 1) * L.length
  have hn : n < k := by unfold k; nlinarith
  have h : IsLStarBlockSum L ∅ 0 := by simp [IsLStarBlockSum, Set.PairwiseDisjoint, Set.Pairwise]
  have e (i : ℕ) (hi : i ≤ n) : extend L 0 0 k i = maxLStarBlock L 0 i := by
    simp [extend, hi.trans_lt hn]
  refine ⟨_, extended h (free_zero ∅) (Nat.zero_le k) ?_ ?_, e⟩
  · simpa [maxLStarBlock, k] using Nat.pos_of_ne_zero he
  · intro hz
    have H := e 0 (Nat.zero_le n)
    apply he
    simpa [hz, maxLStarBlock] using H.symm

-- At their first difference, the larger collection's maximal word has the larger digit.
-- A prefix through that digit gives an expansion above every word of the smaller collection.
private lemma strictBase (hp : IsPeriodicZeckendorfPair L L')
    (hQ : IsLStarFundamentalSequence L Q) (hQ' : IsLStarFundamentalSequence L' Q') :
    Q' 0 < Q 0 := by
  have diff : ∃ i, maxLStarBlock L 0 i ≠ maxLStarBlock L' 0 i := by
    by_contra! heq
    have e : periodicTheta L = periodicTheta L' := by
      funext m
      ext i
      simp only [periodicTheta_apply]
      split
      · simpa [maxLStarBlock] using heq (m - 1 - i)
      · rfl
    exact hp.ssubset.2 (by unfold periodicZeckendorfCollection IsLBlock; rw [e])
  classical
  let j := Nat.find diff
  have agree (i : ℕ) (hi : i < j) : maxLStarBlock L 0 i = maxLStarBlock L' 0 i :=
    not_not.mp (Nat.find_min diff hi)
  obtain ⟨u, hu, eu⟩ := approach hp.two_le_length hp.head_ne_zero j
  obtain ⟨k, hk, ek⟩ := belowMax hp.head_ne_zero' (embed hp hu)
  have hkj : k = j := by
    rcases lt_trichotomy k j with lt | e | gt
    · exact (hk.ne ((eu k lt.le).trans (agree k lt))).elim
    · exact e
    · exact (Nat.find_spec diff ((eu j le_rfl).symm.trans (ek j gt))).elim
  subst k
  rw [eu j le_rfl] at hk
  obtain ⟨v, hv, ev⟩ := approach hp.two_le_length' hp.head_ne_zero' j
  have hv1 := hQ'.bijOn.mapsTo hv
  obtain ⟨w, hw, ew⟩ := hQ.bijOn.surjOn hv1
  have lt : DescLexLT w v := by
    obtain ⟨i, hi, ei⟩ := belowMax hp.head_ne_zero hw
    refine ⟨min i j, ?_, fun t ht => ?_⟩
    · rcases lt_or_ge i j with e | e
      · rwa [min_eq_left e.le, ev i e.le, ← agree i e]
      · rw [min_eq_right e, ev j le_rfl]
        rcases e.eq_or_lt with rfl | gt
        · exact hi.trans hk
        · rwa [ei j gt]
    · obtain ⟨a, b⟩ := lt_min_iff.mp ht
      rw [ei t a, agree t b, ev t b.le]
  have H := orderEval hp.two_le_length' hp.head_ne_zero' hQ' (embed hp hw) hv lt
  rw [← ew] at H
  by_contra! hle
  apply H.not_ge
  apply hasSum_le _ (series hQ hw) (series hQ' (embed hp hw))
  intro i
  rw [powForm hp.two_le_length hp.head_ne_zero hQ i,
    powForm hp.two_le_length' hp.head_ne_zero' hQ' i]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hQ.mem_Ioo 0).1.le hle _) (by positivity)

private lemma dropZeros (he : L.getD 0 0 ≠ 0) (hx : x ∈ lStarCollection L)
    (hz : ∀ i < n, x i = 0) (hn : x n ≠ 0) : (fun i => x (i + n)) ∈ lStarCollection L := by
  obtain ⟨I, h⟩ := hx.2
  have free : Free I n := by
    intro p hp hs
    by_contra! e
    have eq := (h.2.2.1 p hp).1 _ le_rfl (hs.trans_le e)
    apply he
    simpa [hz p.1 hs, maxLStarBlock] using eq.symm
  let J := {p : ℕ × ℕ | (p.1 + n, p.2 + n) ∈ I}
  have trans (i j : ℕ) : maxLStarBlock L (i + n) (j + n) = maxLStarBlock L i j := by
    simp [maxLStarBlock, show j + n - (i + n) = j - i by omega]
  refine ⟨fun e => hn (by simpa using congrFun e 0), J, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact Nat.le_of_add_le_add_right (h.1 _ hp)
  · intro p hp q hq hne
    apply Set.disjoint_left.mpr
    intro i hi hj
    refine Set.disjoint_left.mp (h.2.1 (show (p.1 + n, p.2 + n) ∈ I from hp)
      (show (q.1 + n, q.2 + n) ∈ I from hq) ?_)
      (show i + n ∈ Set.Icc (p.1 + n) (p.2 + n) from
        ⟨Nat.add_le_add_right hi.1 _, Nat.add_le_add_right hi.2 _⟩)
      ⟨Nat.add_le_add_right hj.1 _, Nat.add_le_add_right hj.2 _⟩
    simpa [Prod.ext_iff] using hne
  · intro p hp
    obtain ⟨a, b⟩ := h.2.2.1 (p.1 + n, p.2 + n) hp
    exact ⟨fun i hi hj => (a (i + n) (Nat.add_le_add_right hi _)
      (Nat.add_lt_add_right hj _)).trans (trans _ _), by simpa [trans] using b⟩
  · intro i hi
    apply h.2.2.2
    intro p hp hip
    have hs : n ≤ p.1 := le_of_not_gt fun lt =>
      (free p hp lt).not_ge ((Nat.le_add_left _ _).trans hip.2)
    have ht := hs.trans (h.1 p hp)
    apply hi (p.1 - n, p.2 - n)
    · simpa [J, Nat.sub_add_cancel hs, Nat.sub_add_cancel ht] using hp
    · simp only [Set.mem_Icc] at hip ⊢
      omega

private lemma scale (hl : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0)
    (hQ : IsLStarFundamentalSequence L Q) (hx : x ∈ lStarCollection L)
    (hz : ∀ i < n, x i = 0) :
    zeckendorfRealEval Q x = Q 0 ^ n * zeckendorfRealEval Q (fun i => x (i + n)) := by
  unfold zeckendorfRealEval
  rw [← (series hQ hx).summable.sum_add_tsum_nat_add n,
    Finset.sum_eq_zero (fun i hi => by simp [hz i (Finset.mem_range.mp hi)]), zero_add,
    ← tsum_mul_left]
  apply tsum_congr
  intro i
  rw [powForm hl he hQ (i + n), powForm hl he hQ i, show i + n + 1 = n + (i + 1) by omega,
    pow_add]
  ring

-- Dropping the leading zeros puts the argument in the defining interval of δ₁*.
-- The powers picked up by the two evaluations cancel in the quotient.
private lemma ratio (hp : IsPeriodicZeckendorfPair L L')
    (hQ : IsLStarFundamentalSequence L Q) (hQ' : IsLStarFundamentalSequence L' Q')
    (hx : x ∈ lStarCollection L) :
    zeckendorfDeltaStar L L' Q Q' (zeckendorfRealEval Q' x) =
      zeckendorfRealEval Q x / zeckendorfRealEval Q' x ^ Real.logb (Q' 0) (Q 0) := by
  classical
  have ex : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx.1
  let m := Nat.find ex
  have hz : ∀ i < m, x i = 0 := fun i hi => not_not.mp (Nat.find_min ex hi)
  let z := fun i => x (i + m)
  have hZ : z ∈ lStarCollection L := dropZeros hp.head_ne_zero hx hz (Nat.find_spec ex)
  have hZ' := embed hp hZ
  have hpos := (hQ'.mem_Ioo 0).1
  have hlt := (hQ'.mem_Ioo 0).2
  have hpw := pow_pos hpos m
  have hz0 := (hQ'.bijOn.mapsTo hZ').1
  have hlo : Q' 0 ≤ zeckendorfRealEval Q' z := by
    have one : (1 : ℝ) ≤ z 0 := by
      exact_mod_cast (show 1 ≤ z 0 by
        simp only [z, zero_add]
        exact Nat.pos_of_ne_zero (Nat.find_spec ex))
    exact (le_mul_of_one_le_left hpos.le one).trans
      ((series hQ' hZ').summable.le_tsum 0 fun i _ =>
        mul_nonneg (Nat.cast_nonneg _) (hQ'.mem_Ioo i).1.le)
  rw [scale hp.two_le_length hp.head_ne_zero hQ hx hz,
    scale hp.two_le_length' hp.head_ne_zero' hQ' (embed hp hx) hz]
  let y := Q' 0 ^ m * zeckendorfRealEval Q' z
  have hm : Q' 0 ^ (m + 1) ≤ y ∧ y < Q' 0 ^ m :=
    ⟨by rw [pow_succ]; exact mul_le_mul_of_nonneg_left hlo hpw.le,
      mul_lt_of_lt_one_right hpw (hQ'.bijOn.mapsTo hZ').2⟩
  have H : ∃ i : ℕ, Q' 0 ^ (i + 1) ≤ y ∧ y < Q' 0 ^ i := ⟨m, hm⟩
  have e : H.choose = m := by
    have h := H.choose_spec
    have anti := pow_right_strictAnti₀ hpos hlt
    rcases lt_trichotomy H.choose m with a | a | a
    · exact (h.1.not_gt (hm.2.trans_le (anti.antitone a))).elim
    · exact a
    · exact (hm.1.not_gt (h.2.trans_le (anti.antitone a))).elim
  have H' : ∃ w ∈ lStarCollection L', zeckendorfRealEval Q' w = zeckendorfRealEval Q' z :=
    ⟨z, hZ', rfl⟩
  have e' := hQ'.bijOn.injOn H'.choose_spec.1 hZ' H'.choose_spec.2
  rw [zeckendorfDeltaStar, dite_eq_left H, e, mul_div_cancel_left₀ _ hpw.ne',
    zeckendorfDeltaStarOne, dite_eq_left H', e', fixed hp.head_ne_zero hZ,
    Real.mul_rpow hpw.le hz0.le, ← Real.rpow_natCast_mul hpos.le, mul_comm (m : ℝ),
    Real.rpow_mul_natCast hpos.le, Real.rpow_logb hpos hlt.ne (hQ.mem_Ioo 0).1,
    mul_div_mul_left _ _ (pow_pos (hQ.mem_Ioo 0).1 m).ne']

private lemma gap (hQ : IsLStarFundamentalSequence L Q)
    (hx : x ∈ lStarCollection L) (hy : y ∈ lStarCollection L)
    (hle : x ≤ y) (hlt : x n < y n) :
    Q n ≤ zeckendorfRealEval Q y - zeckendorfRealEval Q x := by
  have h := (series hQ hy).sub (series hQ hx)
  rw [← h.tsum_eq]
  apply le_trans _ (h.summable.le_tsum n ?_)
  · simp only [← sub_mul]
    exact le_mul_of_one_le_left (hQ.mem_Ioo n).1.le (by
      rw [le_sub_iff_add_le']
      exact_mod_cast (show x n + 1 ≤ y n from hlt))
  · intro i _
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hle i)
      (hQ.mem_Ioo i).1.le)

private lemma close (hl : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0)
    (hQ : IsLStarFundamentalSequence L Q) (hx : x ∈ lStarCollection L)
    (hy : y ∈ lStarCollection L) (agree : ∀ i < n, x i = y i) :
    zeckendorfRealEval Q y - zeckendorfRealEval Q x ≤
      Q n * (L.sum * (1 - Q 0)⁻¹) := by
  have h := (series hQ hy).sub (series hQ hx)
  rw [← h.tsum_eq, ← h.summable.sum_add_tsum_nat_add n,
    Finset.sum_eq_zero (fun i hi => by simp [agree i (Finset.mem_range.mp hi)]), zero_add]
  have geom := hasSum_geometric_of_lt_one (hQ.mem_Ioo 0).1.le (hQ.mem_Ioo 0).2
  apply hasSum_le _ ((summable_nat_add_iff n).mpr h.summable).hasSum
    ((geom.mul_left (L.sum : ℝ)).mul_left (Q n))
  intro i
  have hd : y (i + n) ≤ L.sum := by
    simpa [zeckendorfRev_apply] using
      periodicZeckendorfCollection_digit_le_sum (rev_mem he hy (i + n + 1)) 0
  calc
    _ ≤ (y (i + n) : ℝ) * Q (i + n) :=
      sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (hQ.mem_Ioo _).1.le)
    _ ≤ (L.sum : ℝ) * Q (i + n) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (hQ.mem_Ioo _).1.le
    _ = _ := by
      rw [powForm hl he hQ (i + n), powForm hl he hQ n, Nat.add_assoc, pow_add]
      ring

-- Past this index the entire Q' tail is small compared with a single Q digit
-- one period later, since the ratio of the two geometric bases is less than one.
private lemma cutoff (hp : IsPeriodicZeckendorfPair L L')
    (hQ : IsLStarFundamentalSequence L Q) (hQ' : IsLStarFundamentalSequence L' Q')
    {r : ℝ} (hr : 0 < r) :
    ∃ N, ∀ n ≥ N, Q' n * (L'.sum * (1 - Q' 0)⁻¹) < r * Q (n + L.length) := by
  let C := (L'.sum : ℝ) * (1 - Q' 0)⁻¹
  have a := (hQ.mem_Ioo 0).1
  have b := (hQ'.mem_Ioo 0).1
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos b a).le
    ((div_lt_one a).mpr (strictBase hp hQ hQ'))
  have e := (t.mul_const C).eventually (gt_mem_nhds
    (show 0 * C < r * Q 0 ^ L.length by rw [zero_mul]; positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.mp e
  refine ⟨N, fun n hn => ?_⟩
  have H : (Q' 0 / Q 0) ^ (n + 1) * C < r * Q 0 ^ L.length := hN _ (by omega)
  rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ (pow_pos a _)] at H
  rw [powForm hp.two_le_length' hp.head_ne_zero' hQ' n,
    powForm hp.two_le_length hp.head_ne_zero hQ (n + L.length),
    show n + L.length + 1 = L.length + (n + 1) by omega,
    pow_add (Q 0) L.length, ← mul_assoc r]
  exact H

private lemma comparePowers {a b u v g r : ℝ} (hu : 0 < u) (huv : u < v)
    (ha : 0 < a) (hb : b < 1) (hab : a < b) (hg : g ≤ 1) (hr : r ≤ v)
    (hd : v - u < r * (b - a)) : a / u ^ g < b / v ^ g := by
  have hv := hu.trans huv
  have cross : a * v < b * u := by
    have t := hd.trans_le (mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hab.le))
    nlinarith [mul_lt_mul_of_pos_right hb (sub_pos.mpr huv)]
  have bound : v ^ g / u ^ g ≤ v / u := by
    rw [← Real.div_rpow hv.le hu.le]
    exact (Real.rpow_le_rpow_of_exponent_le ((one_le_div hu).mpr huv.le) hg).trans_eq
      (Real.rpow_one _)
  rw [div_lt_div_iff₀ (Real.rpow_pos_of_pos hu _) (Real.rpow_pos_of_pos hv _)]
  apply (div_lt_iff₀ (Real.rpow_pos_of_pos hu g)).mp
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left bound ha.le).trans_lt
    (by rw [← mul_div_assoc]; exact (div_lt_iff₀ hu).mpr cross)

private lemma compareAt (hp : IsPeriodicZeckendorfPair L L')
    (hQ : IsLStarFundamentalSequence L Q) (hQ' : IsLStarFundamentalSequence L' Q')
    (hx : x ∈ lStarCollection L) (hy : y ∈ lStarCollection L)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ zeckendorfRealEval Q' y)
    (small : Q' n * (L'.sum * (1 - Q' 0)⁻¹) < r * Q (n + L.length))
    (agree : ∀ i < n, x i = y i)
    (big : Q (n + L.length) ≤ zeckendorfRealEval Q y - zeckendorfRealEval Q x) :
    dist (zeckendorfRealEval Q' x) (zeckendorfRealEval Q' y) < r ∧
      zeckendorfDeltaStar L L' Q Q' (zeckendorfRealEval Q' x) <
        zeckendorfDeltaStar L L' Q Q' (zeckendorfRealEval Q' y) := by
  have hxy := sub_pos.mp ((hQ.mem_Ioo _).1.trans_le big)
  have lex := (((existsUnique_lStar_fundamentalSequence L hp.two_le_length
    hp.head_ne_zero).2 Q hQ.strictAnti hQ.mem_Ioo hQ.bijOn).1 x hx y hy).mpr hxy
  have hx' := embed hp hx
  have hy' := embed hp hy
  have hxy' := orderEval hp.two_le_length' hp.head_ne_zero' hQ' hx' hy' lex
  have d := (close hp.two_le_length' hp.head_ne_zero' hQ' hx' hy' agree).trans_lt small
  constructor
  · rw [dist_comm, Real.dist_eq, abs_of_pos (sub_pos.mpr hxy')]
    exact d.trans (mul_lt_of_lt_one_right hr (hQ.mem_Ioo _).2)
  · rw [ratio hp hQ hQ' hx, ratio hp hQ hQ' hy]
    apply comparePowers (hQ'.bijOn.mapsTo hx').1 hxy' (hQ.bijOn.mapsTo hx).1
      (hQ.bijOn.mapsTo hy).2 hxy _ hr' (d.trans_le (mul_le_mul_of_nonneg_left big hr.le))
    rw [Real.logb, div_le_iff_of_neg (Real.log_neg (hQ'.mem_Ioo 0).1 (hQ'.mem_Ioo 0).2),
      one_mul]
    exact Real.log_le_log (hQ'.mem_Ioo 0).1 (strictBase hp hQ hQ').le

private lemma late (he : L.getD 0 0 ≠ 0) (h : IsLStarBlockSum L I x)
    (hinf : ∀ M, ∃ i, M < i ∧ x i ≠ 0) (N : ℕ) :
    ∃ p ∈ I, N < p.1 ∧ x p.1 ≠ 0 := by
  have after (M : ℕ) : ∃ p ∈ I, M < p.2 ∧ x p.1 ≠ 0 := by
    obtain ⟨i, hi, hxi⟩ := hinf M
    obtain ⟨p, hp, hpi⟩ : ∃ p ∈ I, i ∈ Set.Icc p.1 p.2 := by
      by_contra! H
      exact hxi (h.2.2.2 i H)
    refine ⟨p, hp, hi.trans_le hpi.2, ?_⟩
    rcases (h.1 p hp).eq_or_lt with e | lt
    · rwa [le_antisymm hpi.1 (hpi.2.trans e.ge)]
    · rw [(h.2.2.1 p hp).1 _ le_rfl lt]
      simpa [maxLStarBlock] using he
  obtain ⟨q, hq, hN, -⟩ := after N
  obtain ⟨p, hp, hqp, hn⟩ := after q.2
  refine ⟨p, hp, hN.trans ?_, hn⟩
  exact lt_of_not_ge fun le => hqp.not_ge
    (Nat.le_of_lt_succ ((endpoints h hq).2 p hp (Nat.lt_succ_of_le le)))

-- At the end of a proper block, follow the maximal word through two more periods.
-- The first extra period alone beats the original word in lexicographic order.
private lemma raiseBlock (hl : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0)
    (hQ : IsLStarFundamentalSequence L Q) (hx : x ∈ lStarCollection L)
    (h : IsLStarBlockSum L I x) (hp : (s, k) ∈ I) :
    ∃ y ∈ lStarCollection L, (∀ i < k, x i = y i) ∧
      Q (k + L.length) ≤ zeckendorfRealEval Q y - zeckendorfRealEval Q x := by
  have hsk : s ≤ k := h.1 _ hp
  have hs : Free I s := (endpoints h hp).1
  have pre : ∀ i, s ≤ i → i < k → x i = maxLStarBlock L s i := (h.2.2.1 _ hp).1
  have hk : x k < maxLStarBlock L s k := (h.2.2.1 _ hp).2
  have period (i : ℕ) (hi : s ≤ i) :
      maxLStarBlock L s (i + L.length) = maxLStarBlock L s i := by
    rw [maxLStarBlock_of_le (by omega), maxLStarBlock_of_le hi,
      show i + L.length - s = i - s + L.length by omega, Nat.add_mod_right]
  let j := k + L.length
  let l := j + L.length
  have hkj : k < j := by unfold j; omega
  have hjl : j < l := by unfold l; omega
  have hj : 0 < maxLStarBlock L s j := by
    rw [period k hsk]
    exact Nat.zero_lt_of_lt hk
  have hl' : 0 < maxLStarBlock L s l := by
    rw [period j (by omega)]
    exact hj
  have larger (b : ℕ) (hb : k < b) (hb' : 0 < maxLStarBlock L s b) :
      extend L x s b ∈ lStarCollection L ∧ (∀ i < k, x i = extend L x s b i) ∧
      DescLexLT x (extend L x s b) := by
    have first : ∀ i < k, x i = extend L x s b i := by
      intro i hi
      by_cases H : i < s
      · simp [extend, H]
      · simp [extend, H, hi.trans hb, pre i (le_of_not_gt H) hi]
    have more : x k < extend L x s b k := by simpa [extend, hsk.not_gt, hb] using hk
    refine ⟨extended h hs (by omega) hb' ?_, first, k, more, first⟩
    intro e
    simp [e] at more
  obtain ⟨hy, agree, -⟩ := larger l (hkj.trans hjl) hl'
  obtain ⟨hz, -, lt⟩ := larger j hkj hj
  refine ⟨_, hy, agree, le_trans (gap (n := j) hQ hz hy ?_ ?_)
    (sub_le_sub_left (orderEval hl he hQ hx hz lt).le _)⟩
  · intro i
    change extend L x s j i ≤ extend L x s l i
    by_cases hij : i < j
    · simp [extend, hij, hij.trans hjl]
    · have his : ¬ i < s := fun hi => hij (hi.trans_le (hsk.trans hkj.le))
      simp [extend, his, hij]
  · simpa [extend, (hsk.trans hkj.le).not_gt, hjl] using hj

private lemma bracket (hp : IsPeriodicZeckendorfPair L L')
    (hQ : IsLStarFundamentalSequence L Q) (hQ' : IsLStarFundamentalSequence L' Q')
    (hx : x ∈ lStarCollection L) (hinf : ∀ M, ∃ i, M < i ∧ x i ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    let f := zeckendorfDeltaStar L L' Q Q'
    let a := zeckendorfRealEval Q' x
    (∃ b, dist b a < δ ∧ f b < f a) ∧ (∃ c, dist c a < δ ∧ f a < f c) := by
  let r := min δ (zeckendorfRealEval Q' x)
  have hr := lt_min hδ (hQ'.bijOn.mapsTo (embed hp hx)).1
  obtain ⟨N, hN⟩ := cutoff hp hQ hQ' hr
  obtain ⟨I, h⟩ := hx.2
  obtain ⟨i, hi, hxi⟩ := hinf N
  obtain ⟨⟨s, k⟩, hsk, his, hxs⟩ := late hp.head_ne_zero h hinf i
  change i < s at his
  change x s ≠ 0 at hxs
  have le : s ≤ k := h.1 _ hsk
  have hs := (hi.trans his).le
  constructor
  · let y := extend L x s s
    have agree (j : ℕ) (hj : j < s) : y j = x j := by simp [y, extend, hj]
    have hy : y ∈ lStarCollection L := by
      refine extended h (endpoints h hsk).1 le_rfl ?_ ?_
      · simpa [maxLStarBlock] using Nat.pos_of_ne_zero hp.head_ne_zero
      · exact fun e => hxi ((agree i his).symm.trans (congrFun e i))
    have g : Q s ≤ zeckendorfRealEval Q x - zeckendorfRealEval Q y := by
      apply gap hQ hy hx
      · intro j
        by_cases hj : j < s
        · exact (agree j hj).le
        · simp [y, extend, hj]
      · simpa [y, extend] using Nat.pos_of_ne_zero hxs
    obtain ⟨d, e⟩ := compareAt hp hQ hQ' hy hx hr (min_le_right _ _) (hN s hs)
      agree ((hQ.strictAnti.antitone (Nat.le_add_right s L.length)).trans g)
    exact ⟨_, d.trans_le (min_le_left _ _), e⟩
  · obtain ⟨z, hz, agree, g⟩ := raiseBlock hp.two_le_length hp.head_ne_zero hQ hx h hsk
    have lt := sub_pos.mp ((hQ.mem_Ioo _).1.trans_le g)
    have lex := (((existsUnique_lStar_fundamentalSequence L hp.two_le_length
      hp.head_ne_zero).2 Q hQ.strictAnti hQ.mem_Ioo hQ.bijOn).1 x hx z hz).mpr lt
    have gt := orderEval hp.two_le_length' hp.head_ne_zero' hQ' (embed hp hx) (embed hp hz) lex
    obtain ⟨d, e⟩ := compareAt hp hQ hQ' hx hz hr ((min_le_right _ _).trans gt.le)
      (hN k (hs.trans le)) agree g
    exact ⟨_, by rw [dist_comm]; exact d.trans_le (min_le_left _ _), e⟩

end DeltaComparison

open DeltaComparison

/-- **$\delta^*$ has no local extremum at infinite expansions in $E^*$.** Let $L$ and $\tilde L$ be
lists of natural numbers of length at least $2$ with nonzero first entries whose periodic
Zeckendorf collections satisfy $E \subsetneq \tilde E$. Let $Q$ be a fundamental sequence of the
collection $E^*$ determined by $L$, let $\tilde Q$ be a fundamental sequence of the collection
$\tilde E^*$ determined by $\tilde L$, and let $\delta^*$ be the function determined by $L$,
$\tilde L$, $Q$ and $\tilde Q$. If $\varepsilon \in E^*$ has infinitely many nonzero entries, then
$\delta^*$ has neither a local minimum nor a local maximum at $\sum_k \varepsilon_k \tilde Q_k$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Proposition 7 (`integers-2025-A25-prop-7`). -/
public theorem not_isLocalExtr_zeckendorfDeltaStar_of_infinite {L L' : List ℕ}
    (hp : IsPeriodicZeckendorfPair L L') {Q Q' : ℕ → ℝ} (hQ : IsLStarFundamentalSequence L Q)
    (hQ' : IsLStarFundamentalSequence L' Q') {ε : ℕ → ℕ} (hε : ε ∈ lStarCollection L)
    (hinf : ∀ M, ∃ i, M < i ∧ ε i ≠ 0) :
    ¬ IsLocalMin (zeckendorfDeltaStar L L' Q Q') (zeckendorfRealEval Q' ε) ∧
      ¬ IsLocalMax (zeckendorfDeltaStar L L' Q Q') (zeckendorfRealEval Q' ε)
    := by
  constructor
  · intro h
    obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp h
    obtain ⟨b, hb, lt⟩ := (bracket hp hQ hQ' hε hinf hδ).1
    exact lt.not_ge (hd hb)
  · intro h
    obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp h
    obtain ⟨c, hc, lt⟩ := (bracket hp hQ hQ' hε hinf hδ).2
    exact lt.not_ge (hd hc)

end MetaMathlibExt
