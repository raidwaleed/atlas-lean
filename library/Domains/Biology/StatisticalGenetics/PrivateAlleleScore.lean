/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Crypto.Privacy.ExponentialWithoutReplacement
public import Domains.Biology.StatisticalGenetics.GenomicPrediction

/-! **Hamming scores for private selection of associated variants.** With fixed public controls,
the allelic Pearson statistic depends on a case table through a single allele count $x$.
One substitution can move $x$ by one or two. On the way into the insignificant interval a
one-allele final step can be essential, even if a two-allele step is available. The score
assigns $-d^-$ below the threshold and $d^+-1$ at or above it. Sampling without replacement
then uses weights $\exp(\varepsilon h_i/(2K))$ for $K$ draws.

Source: The roadmap account of [F. Yu and Z. Ji, *Scalable privacy-preserving data sharing
methodology for genome-wide association studies: an application to iDASH healthcare privacy
protection challenge*
(Definitions 1–6, Lemma 1, Propositions 2–3 and Corollary 4)][YuJi2014]
(not read; unverified).
-/

@[expose] public section

open MathlibExt.Biology.StatisticalGenetics.GenomicPrediction.ArmitageTrend
open Cslib.Crypto.Privacy MeasureTheory

namespace Domains.Biology.StatisticalGenetics.PrivateAlleleScore

/-- **Allelic association statistic.** For $R$ cases, $S$ controls and $N=R+S$, with major-allele
counts $x$ and $n$ respectively, $Y(x)=2N(xS-nR)^2/[RS(x+n)(2N-x-n)]$. A zero denominator
gives zero, including when a column of the allele table is empty.

Source: The roadmap account of [F. Yu and Z. Ji, *Scalable privacy-preserving data sharing
methodology for genome-wide association studies: an application to iDASH healthcare privacy
protection challenge*
(Lemma 1)][YuJi2014]
(not read; unverified).
-/
noncomputable def allelic (R S n x : ℝ) : ℝ :=
  2 * (R + S) * (x * S - n * R) ^ 2 / (R * S * (x + n) * (2 * (R + S) - x - n))

/-- **Pearson identity.** The table with rows $(x,2R-x)$ and $(n,2S-n)$ has Pearson statistic
$Y(x)$, also when either column is empty.

Source: The roadmap account of [F. Yu and Z. Ji, *Scalable privacy-preserving data sharing
methodology for genome-wide association studies: an application to iDASH healthcare privacy
protection challenge*
(Lemma 1)][YuJi2014]
(not read; unverified).
-/
theorem allelic_eq_pearson (R S n x : ℝ) :
    allelic R S n x = pearson2x2 x (2 * R - x) n (2 * S - n) := by
  unfold allelic pearson2x2
  convert (mul_div_mul_left (2 * (R + S) * (x * S - n * R) ^ 2)
    (R * S * (x + n) * (2 * (R + S) - x - n)) (by norm_num : (4 : ℝ) ≠ 0)).symm using 1
  ring

/-- **Empty allele columns.** With positive cohort sizes and feasible allele counts, the
denominator vanishes exactly at $(x,n)=(0,0)$ and $(2R,2S)$. At either endpoint the statistic
and its numerator vanish. The endpoint convention is checked here.

Source: The roadmap account of [F. Yu and Z. Ji, *Scalable privacy-preserving data sharing
methodology for genome-wide association studies: an application to iDASH healthcare privacy
protection challenge*
(Lemma 1)][YuJi2014]
(not read; unverified).
-/
theorem empty_columns {R S n x : ℝ} (hR : 0 < R) (hS : 0 < S) (hx : 0 ≤ x) (hxR : x ≤ 2 * R)
    (hn : 0 ≤ n) (hnS : n ≤ 2 * S) :
    (R * S * (x + n) * (2 * (R + S) - x - n) = 0 ↔
      (x = 0 ∧ n = 0) ∨ (x = 2 * R ∧ n = 2 * S)) ∧
    ((x = 0 ∧ n = 0) ∨ (x = 2 * R ∧ n = 2 * S) → x * S - n * R = 0 ∧ allelic R S n x = 0) := by
  constructor
  · simp only [mul_eq_zero, hR.ne', hS.ne', false_or]
    constructor
    · rintro (h | h)
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl (by ring)
      · exact Or.inr (by ring)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp [allelic]
    · have hz : 2 * R * S - 2 * S * R = 0 := by ring
      simp [allelic, hz]

/-- **Nonnegative association statistic.** For feasible counts $0\le x\le2R$ and $0\le n\le2S$
with nonnegative cohort sizes, $Y(x)\ge0$. Thus the value assigned to an empty column is a
minimum, not a discontinuous choice of a positive score.

Source: The roadmap account of [F. Yu and Z. Ji, *Scalable privacy-preserving data sharing
methodology for genome-wide association studies: an application to iDASH healthcare privacy
protection challenge*
(Lemma 1)][YuJi2014]
(not read; unverified).
-/
theorem allelic_nonneg {R S n x : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S) (hx : 0 ≤ x) (hxR : x ≤ 2 * R)
    (hn : 0 ≤ n) (hnS : n ≤ 2 * S) : 0 ≤ allelic R S n x := by
  have hb : 0 ≤ 2 * (R + S) - x - n := by linarith
  unfold allelic
  positivity

private theorem flip_alleles (R S n x : ℝ) :
    allelic R S (2 * S - n) (2 * R - x) = allelic R S n x := by
  unfold allelic
  congr 1 <;> ring

private theorem right_columns {R S n x y : ℝ} (hR : 0 < R) (hS : 0 < S) (hn : 0 ≤ n)
    (hxy : x < y) (hside : n * R ≤ x * S) (hax : 0 < x + n)
    (hby : 0 < 2 * (R + S) - y - n) : allelic R S n x < allelic R S n y := by
  have hN : 0 < 2 * (R + S) := by positivity
  have hRS := mul_pos hR hS
  have hdx : 0 ≤ x * S - n * R := sub_nonneg.mpr hside
  have hdy : 0 < y * S - n * R := by linarith [mul_lt_mul_of_pos_right hxy hS]
  have hay : 0 < y + n := by linarith
  have hbx : 0 < 2 * (R + S) - x - n := by linarith
  have ha : (x * S - n * R) * (y + n) ≤ (y * S - n * R) * (x + n) := by
    nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hxy.le) hn) hN.le]
  have hb : (x * S - n * R) * (2 * (R + S) - y - n) <
      (y * S - n * R) * (2 * (R + S) - x - n) := by
    have hbound : 2 * (R + S) - y - n ≤ 2 * (R + S) - x - n := by linarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbound hdx)
      (mul_lt_mul_of_pos_right (by linarith [mul_lt_mul_of_pos_right hxy hS]) hbx)
  have hp := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos ha hb (mul_nonneg hdx hby.le)
    (mul_pos hdy hax)
  unfold allelic
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  convert mul_lt_mul_of_pos_left hp (mul_pos hN hRS) using 1 <;> ring

/-- **Strict monotonicity on the nondegenerate domain.** For positive cohort sizes and
$0\le n\le 2S$, on $0<x+n<2(R+S)$ the statistic is strictly increasing on $xS\ge nR$
and strictly decreasing on $xS\le nR$. This covers real $x$, not just integer tables.

Source: The roadmap account of [F. Yu and Z. Ji, *Scalable privacy-preserving data sharing
methodology for genome-wide association studies: an application to iDASH healthcare privacy
protection challenge*
(Lemma 1)][YuJi2014]
(not read; unverified).
-/
theorem allelic_monotonicity {R S n : ℝ} (hR : 0 < R) (hS : 0 < S) (hn : 0 ≤ n)
    (hnS : n ≤ 2 * S) :
    StrictMonoOn (allelic R S n) {x | 0 < x + n ∧ x + n < 2 * (R + S) ∧ n * R ≤ x * S} ∧
    StrictAntiOn (allelic R S n) {x | 0 < x + n ∧ x + n < 2 * (R + S) ∧ x * S ≤ n * R} := by
  constructor
  · intro x hx y hy hxy
    exact right_columns hR hS hn hxy hx.2.2 hx.1 (by linarith [hy.2.1])
  · intro x hx y hy hxy
    rw [← flip_alleles R S n y, ← flip_alleles R S n x]
    exact right_columns hR hS (by linarith) (by linarith) (by nlinarith only [hy.2.2])
      (by linarith [hy.2.1]) (by linarith [hx.1])

private theorem allelic_lt_right {R S n x y : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hn : 0 ≤ n) (hnS : n ≤ 2 * S) (hx : 0 ≤ x) (hy : y ≤ 2 * R)
    (hxy : x < y) (hside : n * R ≤ x * S) : allelic R S n x < allelic R S n y := by
  have hdy : 0 < y * S - n * R := by linarith [mul_lt_mul_of_pos_right hxy hS]
  have hby : 0 < 2 * (R + S) - y - n := by
    by_contra! hbad
    have heqy : y = 2 * R := by linarith
    have heqn : n = 2 * S := by linarith
    rw [heqy, heqn] at hdy
    linarith only [hdy, mul_comm R S]
  rcases eq_or_lt_of_le (add_nonneg hx hn) with hz | hax
  · have hay : 0 < y + n := by linarith
    unfold allelic
    rw [← hz, mul_zero, zero_mul, div_zero]
    positivity
  · exact right_columns hR hS hn hxy hside hax hby

private theorem allelic_lt_left {R S n x y : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hn : 0 ≤ n) (hnS : n ≤ 2 * S) (hx : 0 ≤ x) (hy : y ≤ 2 * R)
    (hxy : x < y) (hside : y * S ≤ n * R) : allelic R S n y < allelic R S n x := by
  rw [← flip_alleles R S n y, ← flip_alleles R S n x]
  exact allelic_lt_right hR hS (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by nlinarith only [hside])

/-- **Case genotype table.** A pair $(a,b)=(r_0,r_0+r_1)$ with $0\le a\le b\le R$ encodes
exactly the valid histograms $(r_0,r_1,r_2)=(a,b-a,R-b)$ of $R$ cases.

Source: The roadmap account of [F. Yu and Z. Ji, *Scalable privacy-preserving data sharing
methodology for genome-wide association studies: an application to iDASH healthcare privacy
protection challenge*
(Definitions 1–6)][YuJi2014]
(not read; unverified).
-/
abbrev CaseTable (R : ℕ) := {p : ℕ × ℕ // p.1 ≤ p.2 ∧ p.2 ≤ R}

variable {R : ℕ}

/-- **Case major-allele count.** For a table $(a,b)$ the allele count is
$x=a+b=2r_0+r_1$.

Source: The roadmap account of [F. Yu and Z. Ji, *Scalable privacy-preserving data sharing
methodology for genome-wide association studies: an application to iDASH healthcare privacy
protection challenge*
(Lemma 1)][YuJi2014]
(not read; unverified).
-/
def alleles (u : CaseTable R) : ℕ := u.val.1 + u.val.2

private theorem alleles_bound (u : CaseTable R) : alleles u ≤ 2 * R := by
  have hu := u.property
  unfold alleles
  omega

local notation:50 u:51 " ≼₁ " v:51 =>
  (Prod.fst (Subtype.val u) ≤ Prod.fst (Subtype.val v) ∧
    Prod.fst (Subtype.val v) ≤ Prod.fst (Subtype.val u) + 1 ∧
    Prod.snd (Subtype.val u) ≤ Prod.snd (Subtype.val v) ∧
    Prod.snd (Subtype.val v) ≤ Prod.snd (Subtype.val u) + 1)

private abbrev near (u v : CaseTable R) : Prop := u ≼₁ v ∨ v ≼₁ u

/-- **Single-case substitution.** In coordinates $(r_0,r_0+r_1)$ two tables are adjacent when
their difference is one of $\pm(1,0),\pm(0,1),\pm(1,1)$. These are precisely the six changes
of one case's genotype among the three classes.

Source: The roadmap account of [F. Yu and Z. Ji, *Scalable privacy-preserving data sharing
methodology for genome-wide association studies: an application to iDASH healthcare privacy
protection challenge*
(Definitions 1–6)][YuJi2014]
(not read; unverified).
-/
def Change (u v : CaseTable R) : Prop := u ≠ v ∧ (u ≼₁ v ∨ v ≼₁ u)

private theorem change_symm {u v : CaseTable R} (h : Change u v) : Change v u :=
  ⟨Ne.symm h.1, h.2.symm⟩

private theorem near_cases {u v : CaseTable R} (h : near u v) : u = v ∨ Change u v :=
  (eq_or_ne u v).imp id fun hn ↦ ⟨hn, h⟩

/-- **Six-step graph ball.** $B_0(u)=\{u\}$ and $B_{k+1}(u)$ is the union of $B_k(w)$ for
$w=u$ and all six legal neighbors $w$ of $u$. Thus membership counts paths of at most $k$ edits.

Source: The roadmap account of [F. Yu and Z. Ji, *Scalable privacy-preserving data sharing
methodology for genome-wide association studies: an application to iDASH healthcare privacy
protection challenge*
(Definitions 1–6)][YuJi2014]
(not read; unverified).
-/
def Within : ℕ → CaseTable R → CaseTable R → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w, (u = w ∨ Change u w) ∧ Within k w v

private theorem within_self (u : CaseTable R) (k : ℕ) : Within k u u := by
  induction k with
  | zero => rfl
  | succ k ih => exact ⟨u, Or.inl rfl, ih⟩

/-- **Decreasing walk.** After $k$ maximal downward steps (stopping at zero), the table is
$((a-k)_+,(b-k)_+)$: first change a two-copy case to zero copies, then a one-copy case to zero.
Here copies refer to the major allele.

Source: The roadmap account of [F. Yu and Z. Ji, *Scalable privacy-preserving data sharing
methodology for genome-wide association studies: an application to iDASH healthcare privacy
protection challenge*
(Proposition 2)][YuJi2014]
(not read; unverified).
-/
def down (k : ℕ) (u : CaseTable R) : CaseTable R :=
  ⟨(u.val.1 - k, u.val.2 - k), Nat.sub_le_sub_right u.property.1 k,
    (Nat.sub_le _ _).trans u.property.2⟩

/-- **Increasing walk.** After $k$ maximal upward steps (stopping at $2R$), the table is
$(\min(R,a+k),\min(R,b+k))$: change zero-copy cases to two copies before converting heterozygotes.

Source: The roadmap account of [F. Yu and Z. Ji, *Scalable privacy-preserving data sharing
methodology for genome-wide association studies: an application to iDASH healthcare privacy
protection challenge*
(Proposition 2)][YuJi2014]
(not read; unverified).
-/
def up (k : ℕ) (u : CaseTable R) : CaseTable R :=
  ⟨(min R (u.val.1 + k), min R (u.val.2 + k)),
    min_le_min_left _ (Nat.add_le_add_right u.property.1 k), min_le_left _ _⟩

private theorem near_down (u : CaseTable R) : near u (down 1 u) := by
  right
  unfold down
  dsimp only
  omega

private theorem near_up (u : CaseTable R) : near u (up 1 u) := by
  have huv := u.property
  left
  unfold up
  dsimp only
  omega

private theorem down_succ (k : ℕ) (u : CaseTable R) : down (k + 1) u = down k (down 1 u) := by
  apply Subtype.ext
  apply Prod.ext <;> dsimp [down] <;> omega

private theorem up_succ (k : ℕ) (u : CaseTable R) : up (k + 1) u = up k (up 1 u) := by
  apply Subtype.ext
  apply Prod.ext <;> dsimp [up] <;> omega

private theorem within_down (k : ℕ) (u : CaseTable R) : Within k u (down k u) := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih => exact ⟨down 1 u, near_cases (near_down u), down_succ k u ▸ ih (down 1 u)⟩

private theorem within_up (k : ℕ) (u : CaseTable R) : Within k u (up k u) := by
  induction k generalizing u with
  | zero =>
    change u = up 0 u
    apply Subtype.ext
    have hu := u.property
    apply Prod.ext <;> dsimp [up] <;> omega
  | succ k ih => exact ⟨up 1 u, near_cases (near_up u), up_succ k u ▸ ih (up 1 u)⟩

private theorem limits {u v : CaseTable R} {k : ℕ} (h : Within k u v) :
    alleles (down k u) ≤ alleles v ∧ alleles v ≤ alleles (up k u) := by
  have huv := u.property
  have hvv := v.property
  suffices hc : u.val.1 ≤ v.val.1 + k ∧ v.val.1 ≤ u.val.1 + k ∧
      u.val.2 ≤ v.val.2 + k ∧ v.val.2 ≤ u.val.2 + k by
    dsimp [alleles, down, up]
    omega
  clear huv hvv
  induction k generalizing u with
  | zero => obtain rfl := h; omega
  | succ k ih =>
    obtain ⟨w, he, hw⟩ := h
    have hi := ih hw
    rcases he with rfl | he
    · omega
    · rcases he.2 with hp | hp <;> omega

private theorem one_count {u : CaseTable R} {z : ℕ} (hl : alleles (down 1 u) ≤ z)
    (hr : z ≤ alleles (up 1 u)) (hne : z ≠ alleles u) :
    ∃ v, Change u v ∧ alleles v = z := by
  have huv := u.property
  by_cases hd : alleles (down 1 u) = z
  · exact ⟨down 1 u, ⟨fun eq ↦ hne (hd.symm.trans (congrArg alleles eq.symm)), near_down u⟩, hd⟩
  by_cases hu : alleles (up 1 u) = z
  · exact ⟨up 1 u, ⟨fun eq ↦ hne (hu.symm.trans (congrArg alleles eq.symm)), near_up u⟩, hu⟩
  dsimp [alleles, down, up] at *
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨⟨(u.val.1 - 1, u.val.2), by dsimp; omega⟩, ⟨?_, Or.inr ?_⟩, ?_⟩
    · intro eq
      have hc := congrArg (fun t : CaseTable R ↦ t.val.1) eq
      dsimp at hc
      omega
    · dsimp
      omega
    · dsimp [alleles]
      omega
  · refine ⟨⟨(u.val.1, u.val.2 + 1), by dsimp; omega⟩, ⟨?_, Or.inl ?_⟩, ?_⟩
    · intro eq
      have hc := congrArg (fun t : CaseTable R ↦ t.val.2) eq
      dsimp at hc
      omega
    · dsimp
      omega
    · dsimp [alleles]
      omega

private theorem within_mono {i j : ℕ} {u v : CaseTable R} (hij : i ≤ j) (h : Within i u v) :
    Within j u v := by
  induction hij with
  | refl => exact h
  | step _ ih => exact ⟨u, Or.inl rfl, ih⟩

private theorem within_add {i j : ℕ} {u v w : CaseTable R} (h : Within i u v)
    (g : Within j v w) : Within (i + j) u w := by
  induction i generalizing u with
  | zero => obtain rfl := h; simpa using g
  | succ i ih =>
    obtain ⟨t, he, ht⟩ := h
    rw [Nat.succ_add]
    exact ⟨t, he, ih ht⟩

private theorem within_rev {k : ℕ} {u v : CaseTable R} (h : Within k u v) : Within k v u := by
  induction k generalizing u with
  | zero => exact Eq.symm h
  | succ k ih =>
    obtain ⟨w, he, hw⟩ := h
    exact within_add (ih hw) (show Within 1 w u from
      ⟨u, he.imp Eq.symm change_symm, rfl⟩)

private theorem connected (u v : CaseTable R) : Within (R + R) u v := by
  have hz : down R u = down R v := by
    have hu := u.property
    have hv := v.property
    apply Subtype.ext
    apply Prod.ext <;> dsimp [down] <;> omega
  exact within_add (within_down R u) (hz ▸ within_rev (within_down R v))

/-- **First hitting time.** For a predicate $P$ on the nonnegative integers, the hitting time
is $\min\{k:P(k)\}$ if the set is nonempty and $\infty$ otherwise.

Source: The roadmap account of [F. Yu and Z. Ji, *Scalable privacy-preserving data sharing
methodology for genome-wide association studies: an application to iDASH healthcare privacy
protection challenge*
(Propositions 2–3)][YuJi2014]
(not read; unverified).
-/
noncomputable def firstHit (P : ℕ → Prop) : ℕ∞ := by
  classical
  exact if h : ∃ k, P k then ↑(Nat.find h) else ⊤

private theorem firstHit_le {P : ℕ → Prop} {k : ℕ} :
    firstHit P ≤ k ↔ ∃ i ≤ k, P i := by
  classical
  by_cases h : ∃ j, P j
  · rw [firstHit, dite_eq_left h, ENat.natCast_le_natCast, Nat.find_le_iff]
  · simp [firstHit, not_exists.mp h]

private theorem enat_ext {a b : ℕ∞} (h : ∀ k : ℕ, a ≤ k ↔ b ≤ k) : a = b := by
  have hle (x y : ℕ∞) (hy : ∀ k : ℕ, y ≤ k → x ≤ k) : x ≤ y := by
    induction y using ENat.recTopCoe with
    | top => exact le_top
    | coe k => exact hy k le_rfl
  exact le_antisymm (hle _ _ fun k ↦ (h k).2) (hle _ _ fun k ↦ (h k).1)

/-- **Graph distance to a set of tables.** The extended distance is
$\min\{k:\exists v\in B_k(u),\ P(v)\}$, with value $\infty$ for an empty target.

Source: The roadmap account of [F. Yu and Z. Ji, *Scalable privacy-preserving data sharing
methodology for genome-wide association studies: an application to iDASH healthcare privacy
protection challenge*
(Definitions 1–6)][YuJi2014]
(not read; unverified).
-/
noncomputable def graphDistance (P : CaseTable R → Prop) (u : CaseTable R) : ℕ∞ :=
  firstHit fun k ↦ ∃ v, Within k u v ∧ P v

private theorem reached_by {P : CaseTable R → Prop} {u : CaseTable R} {k : ℕ} :
    graphDistance P u ≤ k ↔ ∃ v, Within k u v ∧ P v := by
  rw [graphDistance, firstHit_le]
  exact ⟨fun ⟨i, hik, v, hw, hv⟩ ↦ ⟨v, within_mono hik hw, hv⟩,
    fun ⟨v, hw, hv⟩ ↦ ⟨k, le_rfl, v, hw, hv⟩⟩

/-- **Finiteness of the graph distance.** If $P$ contains a valid table, then
$d(u,P)<\infty$ for every valid table $u$.

Source: The roadmap account of [F. Yu and Z. Ji, *Scalable privacy-preserving data sharing
methodology for genome-wide association studies: an application to iDASH healthcare privacy
protection challenge*
(Definitions 1–6)][YuJi2014]
(not read; unverified).
-/
theorem graphDistance_ne_top (P : CaseTable R → Prop) (hp : ∃ v, P v) (u : CaseTable R) :
    graphDistance P u ≠ ⊤ := by
  obtain ⟨v, hv⟩ := hp
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top (R + R)) (reached_by.mpr ⟨v, connected u v, hv⟩)

/-- **Significant allele table.** For $S$ controls with $n$ major alleles, the table $u$ is
significant at threshold $c$ when $c\le Y(x(u))$; equality is significant.

Source: The roadmap account of [F. Yu and Z. Ji, *Scalable privacy-preserving data sharing
methodology for genome-wide association studies: an application to iDASH healthcare privacy
protection challenge*
(Definitions 1–6)][YuJi2014]
(not read; unverified).
-/
def Significant (S n : ℕ) (c : ℝ) (u : CaseTable R) : Prop := c ≤ allelic R S n (alleles u)

/-- **Distance from an insignificant table.** If significance is attainable, $d^-$ is the
graph distance to $\{v:Y(x(v))\ge c\}$. Otherwise it is $1+\min(d_1,d_2)$, where $d_1,d_2$
are the graph distances to $x=0$ and $x=2R$ respectively.

Source: The roadmap account of [F. Yu and Z. Ji, *Scalable privacy-preserving data sharing
methodology for genome-wide association studies: an application to iDASH healthcare privacy
protection challenge*
(Proposition 2)][YuJi2014]
(not read; unverified).
-/
noncomputable def minusDistance (S n : ℕ) (c : ℝ) (u : CaseTable R) : ℕ∞ := by
  classical
  exact if ∃ v : CaseTable R, Significant S n c v then graphDistance (Significant S n c) u
    else 1 + min (graphDistance (fun v ↦ alleles v = 0) u)
      (graphDistance (fun v ↦ alleles v = 2 * R) u)

private theorem extremes (u : CaseTable R) :
    graphDistance (fun v ↦ alleles v = 0) u = (u.val.2 : ℕ) ∧
    graphDistance (fun v ↦ alleles v = 2 * R) u = ((R - u.val.1 : ℕ) : ℕ∞) := by
  have hu := u.property
  constructor <;> apply enat_ext <;> intro k <;> rw [reached_by, ENat.natCast_le_natCast]
  · constructor
    · rintro ⟨v, hw, he⟩
      have hlim := (limits hw).1
      rw [he] at hlim
      dsimp [alleles, down] at hlim
      omega
    · intro hk
      exact ⟨down k u, within_down k u, by dsimp [alleles, down]; omega⟩
  · constructor
    · rintro ⟨v, hw, he⟩
      have hlim := (limits hw).2
      rw [he] at hlim
      dsimp [alleles, up] at hlim
      omega
    · intro hk
      exact ⟨up k u, within_up k u, by dsimp [alleles, up]; omega⟩

/-- **Fallback at unattainable significance.** If no table reaches $c$, then
$d^-(u)=1+\min(r_0+r_1,R-r_0)$: to reach an extreme, every case not already in its homozygous
class must change once.

Source: The roadmap account of [F. Yu and Z. Ji, *Scalable privacy-preserving data sharing
methodology for genome-wide association studies: an application to iDASH healthcare privacy
protection challenge*
(Proposition 2)][YuJi2014]
(not read; unverified).
-/
theorem minusDistance_of_empty {S n : ℕ} {c : ℝ} (h : ¬ ∃ v : CaseTable R, Significant S n c v)
    (u : CaseTable R) : minusDistance S n c u = ((1 + min u.val.2 (R - u.val.1) : ℕ) : ℕ∞) := by
  rw [minusDistance, ite_eq_right h, (extremes u).1, (extremes u).2, Nat.cast_add, Nat.cast_one]
  rcases le_total u.val.2 (R - u.val.1) with hl | hr
  · rw [min_eq_left hl, min_eq_left (ENat.natCast_le_natCast.mpr hl)]
  · rw [min_eq_right hr, min_eq_right (ENat.natCast_le_natCast.mpr hr)]

private theorem increasing {S n a b : ℕ} (hR : 0 < R) (hS : 0 < S) (hn : n ≤ 2 * S)
    (hab : a ≤ b) (hb : b ≤ 2 * R) (h : n * R ≤ a * S) :
    allelic R S n a ≤ allelic R S n b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · exact (allelic_lt_right (by exact_mod_cast hR) (by exact_mod_cast hS) n.cast_nonneg
      (by exact_mod_cast hn) a.cast_nonneg (by exact_mod_cast hb) (by exact_mod_cast hlt)
      (by exact_mod_cast h)).le

private theorem decreasing {S n a b : ℕ} (hR : 0 < R) (hS : 0 < S) (hn : n ≤ 2 * S)
    (hab : a ≤ b) (hb : b ≤ 2 * R) (h : b * S ≤ n * R) :
    allelic R S n b ≤ allelic R S n a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · exact (allelic_lt_left (by exact_mod_cast hR) (by exact_mod_cast hS) n.cast_nonneg
      (by exact_mod_cast hn) a.cast_nonneg (by exact_mod_cast hb) (by exact_mod_cast hlt)
      (by exact_mod_cast h)).le

/-- **Shortest outward walk.** With both cohorts nonempty and fixed admissible controls, suppose
some table reaches significance. Then $d^-(u)=\min(H_1,H_2)$, where each $H_i$ is the first
significant visit of the downward or upward walk and an unsuccessful direction contributes
$\infty$. This also gives zero when the initial table is already significant.

Source: The roadmap account of [F. Yu and Z. Ji, *Scalable privacy-preserving data sharing
methodology for genome-wide association studies: an application to iDASH healthcare privacy
protection challenge*
(Proposition 2)][YuJi2014]
(not read; unverified).
-/
theorem minusDistance_eq_walks {S n : ℕ} {c : ℝ} (hR : 0 < R) (hS : 0 < S) (hn : n ≤ 2 * S)
    (hs : ∃ v : CaseTable R, Significant S n c v) (u : CaseTable R) :
    minusDistance S n c u = min (firstHit fun k ↦ Significant S n c (down k u))
      (firstHit fun k ↦ Significant S n c (up k u)) := by
  rw [minusDistance, ite_eq_left hs]
  apply enat_ext
  intro k
  rw [reached_by, min_le_iff, firstHit_le, firstHit_le]
  constructor
  · rintro ⟨v, hw, hv⟩
    obtain ⟨hl, hr⟩ := limits hw
    rcases le_total (alleles v * S) (n * R) with h | h
    · exact Or.inl ⟨k, le_rfl, le_trans hv (decreasing hR hS hn hl (alleles_bound v) h)⟩
    · exact Or.inr ⟨k, le_rfl, le_trans hv (increasing hR hS hn hr (alleles_bound _) h)⟩
  · rintro (⟨i, hi, hs⟩ | ⟨i, hi, hs⟩)
    · exact ⟨_, within_mono hi (within_down i u), hs⟩
    · exact ⟨_, within_mono hi (within_up i u), hs⟩

/-- **Guarded inward step.** Write $x=x(u)$, $y=Y(x)$ and $A=\{v:v\sim u,\ Y(x(v))<c\}$.
Here $v\sim u$ means a single-case change. Choose $v_A\in A$ when $A$ is nonempty. Write $U,D$
for the results of the maximal upward and downward one-step walks from $u$, respectively.

$$T(u)=\begin{cases}u & y<c,\\ v_A & y\ge c,\ A\ne\varnothing,\\
U & y\ge c,\ A=\varnothing,\ xS<nR,\\ D & y\ge c,\ A=\varnothing,\ xS\ge nR\end{cases}.$$

The final step may cross the real null point. This convention and its optimality are derived here.

Source: The roadmap account of [F. Yu and Z. Ji, *Scalable privacy-preserving data sharing
methodology for genome-wide association studies: an application to iDASH healthcare privacy
protection challenge*
(Proposition 3)][YuJi2014]
(not read; unverified).
-/
noncomputable def inwardStep (S n : ℕ) (c : ℝ) (u : CaseTable R) : CaseTable R := by
  classical
  exact if Significant S n c u then
    if h : ∃ v, Change u v ∧ ¬Significant S n c v then h.choose
    else if alleles u * S < n * R then up 1 u else down 1 u
  else u

private theorem step_legal (S n : ℕ) (c : ℝ) (u : CaseTable R) :
    u = inwardStep S n c u ∨ Change u (inwardStep S n c u) := by
  classical
  unfold inwardStep
  split_ifs with hsig hh hdir
  · exact Or.inr hh.choose_spec.1
  · exact near_cases (near_up u)
  · exact near_cases (near_down u)
  · exact Or.inl rfl

private theorem walked (S n : ℕ) (c : ℝ) (k : ℕ) (u : CaseTable R) :
    Within k u ((inwardStep S n c)^[k] u) := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih => exact ⟨_, step_legal S n c u, ih _⟩

private theorem stays {S n : ℕ} {c : ℝ} {u : CaseTable R} (hu : ¬Significant S n c u) (k : ℕ) :
    (inwardStep S n c)^[k] u = u :=
  Function.iterate_fixed (by simp [inwardStep, hu]) k

private theorem inward_hits {S n : ℕ} {c : ℝ} (hR : 0 < R) (hS : 0 < S) (hn : n ≤ 2 * S)
    {v : CaseTable R} (hv : ¬Significant S n c v) (k : ℕ) (u : CaseTable R)
    (hl : alleles (down k u) ≤ alleles v) (hr : alleles v ≤ alleles (up k u)) :
    ¬Significant S n c ((inwardStep S n c)^[k] u) := by
  classical
  induction k generalizing u with
  | zero =>
    have hu := u.property
    have hx : alleles u = alleles v := by dsimp [alleles, down, up] at *; omega
    simpa only [Function.iterate_zero_apply, Significant, hx] using hv
  | succ k ih =>
    by_cases hu : Significant S n c u
    · rw [Function.iterate_succ_apply]
      by_cases hh : ∃ w, Change u w ∧ ¬Significant S n c w
      · have hhits : ¬Significant S n c (inwardStep S n c u) := by
          simpa only [inwardStep, ite_eq_left hu, dite_eq_left hh] using hh.choose_spec.2
        rwa [stays hhits k]
      rw [inwardStep, ite_eq_left hu, dite_eq_right hh]
      by_cases hd : alleles u * S < n * R
      · rw [ite_eq_left hd]
        have hlt : alleles u < alleles v := by
          by_contra! hle
          exact hv (hu.trans (decreasing hR hS hn hle (alleles_bound u) hd.le))
        have hfar : alleles (up 1 u) < alleles v := by
          by_contra! hle
          obtain ⟨w, he, hw⟩ := one_count ((limits (within_self u 1)).1.trans hlt.le) hle hlt.ne'
          exact hh ⟨w, he, by simpa only [Significant, hw] using hv⟩
        apply ih _ ((limits (within_self (up 1 u) k)).1.trans hfar.le)
        rwa [← up_succ k u]
      · rw [ite_eq_right hd]
        have hlt : alleles v < alleles u := by
          by_contra! hle
          exact hv (hu.trans (increasing hR hS hn hle (alleles_bound v) (not_lt.mp hd)))
        have hfar : alleles v < alleles (down 1 u) := by
          by_contra! hle
          obtain ⟨w, he, hw⟩ := one_count hle (hlt.le.trans (limits (within_self u 1)).2) hlt.ne
          exact hh ⟨w, he, by simpa only [Significant, hw] using hv⟩
        apply ih _ _ (hfar.le.trans (limits (within_self (down 1 u) k)).2)
        rwa [← down_succ k u]
    · rwa [stays hu (k + 1)]

/-- **Shortest inward walk.** For nonempty cohorts and admissible control counts, the distance
$d^+$ to $Y<c$ equals the first hitting time of the guarded walk toward the null. If no table
is insignificant, both hitting times are infinite, not a finite score. When the start already
satisfies $Y<c$, both times are zero.

Source: The roadmap account of [F. Yu and Z. Ji, *Scalable privacy-preserving data sharing
methodology for genome-wide association studies: an application to iDASH healthcare privacy
protection challenge*
(Proposition 3)][YuJi2014]
(not read; unverified).
-/
theorem plusDistance_eq_walk {S n : ℕ} {c : ℝ} (hR : 0 < R) (hS : 0 < S) (hn : n ≤ 2 * S)
    (u : CaseTable R) : graphDistance (fun v ↦ ¬Significant S n c v) u =
      firstHit fun k ↦ ¬Significant S n c ((inwardStep S n c)^[k] u) := by
  apply enat_ext
  intro k
  rw [reached_by, firstHit_le]
  constructor
  · rintro ⟨v, hw, hv⟩
    exact ⟨k, le_rfl, inward_hits hR hS hn hv k u (limits hw).1 (limits hw).2⟩
  · rintro ⟨i, hik, hi⟩
    exact ⟨_, within_mono hik (walked S n c i u), hi⟩

private theorem finite_value {P : CaseTable R → Prop} (hp : ∃ v, P v) (u : CaseTable R) :
    WithTop.untop (graphDistance P u) (graphDistance_ne_top P hp u) = (graphDistance P u).toNat :=
  (WithTop.untop_eq_iff _).2 (ENat.natCast_toNat (graphDistance_ne_top P hp u)).symm

private theorem distance_step {P : CaseTable R → Prop} (hp : ∃ v, P v) {u v : CaseTable R}
    (he : Change u v) : (graphDistance P u).toNat ≤ (graphDistance P v).toNat + 1 := by
  obtain ⟨w, hw, hP⟩ := reached_by.mp (ENat.natCast_toNat (graphDistance_ne_top P hp v)).ge
  exact ENat.toNat_le_of_le_natCast (reached_by.mpr ⟨w, ⟨v, Or.inr he, hw⟩, hP⟩)

private theorem distance_one {P : CaseTable R → Prop} {u v : CaseTable R}
    (he : Change u v) (hu : ¬P u) (hv : P v) : graphDistance P u = 1 := by
  have hle : graphDistance P u ≤ (1 : ℕ) := reached_by.mpr ⟨v, ⟨v, Or.inr he, rfl⟩, hv⟩
  obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.mp (graphDistance_ne_top P ⟨v, hv⟩ u)
  have hk := ENat.natCast_le_natCast.mp (hj.trans_le hle)
  have hn : j ≠ 0 := by
    rintro rfl
    obtain ⟨w, hw, hP⟩ := reached_by.mp hj.ge
    exact hu (Eq.symm (show u = w from hw) ▸ hP)
  have heq : j = 1 := by omega
  rw [← hj, heq, Nat.cast_one]

/-- **Signed Hamming distance score.** When there is an insignificant case table, the score
$h(u)$ equals $-d^-(u)$ for $Y(x(u))<c$ and $d^+(u)-1$ for $Y(x(u))\ge c$.
The domain witness ensures the positive-side distance is finite; unattainable significance uses
the extreme-table fallback in $d^-$.

Source: The roadmap account of [F. Yu and Z. Ji, *Scalable privacy-preserving data sharing
methodology for genome-wide association studies: an application to iDASH healthcare privacy
protection challenge*
(Definitions 1–6 and Corollary 4)][YuJi2014]
(not read; unverified).
-/
noncomputable def hammingScore (S n : ℕ) (c : ℝ)
    (hi : ∃ v : CaseTable R, ¬Significant S n c v) (u : CaseTable R) : ℤ := by
  classical
  exact if Significant S n c u then
    (WithTop.untop (graphDistance (fun v ↦ ¬Significant S n c v) u)
      (graphDistance_ne_top _ hi u) : ℕ) - (1 : ℤ)
  else -((minusDistance S n c u).toNat : ℤ)

/-- **Boundary scores.** Across a single-case edge from an insignificant table $u$ to a
significant $v$, both crossing distances are one and $h(u)=-1$, $h(v)=0$.

Source: The roadmap account of [F. Yu and Z. Ji, *Scalable privacy-preserving data sharing
methodology for genome-wide association studies: an application to iDASH healthcare privacy
protection challenge*
(Corollary 4)][YuJi2014]
(not read; unverified).
-/
theorem boundary_scores {S n : ℕ} {c : ℝ} (hi : ∃ v : CaseTable R, ¬Significant S n c v)
    {u v : CaseTable R} (he : Change u v) (hu : ¬Significant S n c u) (hv : Significant S n c v) :
    minusDistance S n c u = 1 ∧ graphDistance (fun w ↦ ¬Significant S n c w) v = 1 ∧
      hammingScore S n c hi u = -1 ∧ hammingScore S n c hi v = 0 := by
  have hd : minusDistance S n c u = 1 := by
    rw [minusDistance, ite_eq_left (show ∃ w, Significant S n c w from ⟨v, hv⟩)]
    exact distance_one he hu hv
  have hg : graphDistance (fun w ↦ ¬Significant S n c w) v = 1 :=
    distance_one (change_symm he) (not_not_intro hv) hu
  refine ⟨hd, hg, ?_, ?_⟩
  · simp [hammingScore, hu, hd]
  · rw [hammingScore, ite_eq_left hv, finite_value hi v, hg]
    rfl

/-- **Sensitivity upper bound.** Replacing one case genotype, with the controls fixed, changes
the score by at most one: $|h(u)-h(v)|\le1$. This includes the case where no table is significant.

Source: The roadmap account of [F. Yu and Z. Ji, *Scalable privacy-preserving data sharing
methodology for genome-wide association studies: an application to iDASH healthcare privacy
protection challenge*
(Corollary 4)][YuJi2014]
(not read; unverified).
-/
theorem abs_score_sub_le {S n : ℕ} {c : ℝ} (hi : ∃ v : CaseTable R, ¬Significant S n c v)
    {u v : CaseTable R} (he : Change u v) :
    |hammingScore S n c hi u - hammingScore S n c hi v| ≤ 1 := by
  classical
  by_cases hu : Significant S n c u <;> by_cases hv : Significant S n c v
  · have h₁ := distance_step hi he
    have h₂ := distance_step hi (change_symm he)
    simp only [hammingScore, ite_eq_left hu, ite_eq_left hv, finite_value hi u,
      finite_value hi v, abs_le]
    omega
  · obtain ⟨_, _, h₁, h₂⟩ := boundary_scores hi (change_symm he) hv hu
    rw [h₁, h₂]
    decide
  · obtain ⟨_, _, h₁, h₂⟩ := boundary_scores hi he hu hv
    rw [h₁, h₂]
    decide
  · simp only [hammingScore, ite_eq_right hu, ite_eq_right hv, abs_le]
    by_cases hs : ∃ w : CaseTable R, Significant S n c w
    · have h₁ := distance_step hs he
      have h₂ := distance_step hs (change_symm he)
      simp only [minusDistance, ite_eq_left hs]
      omega
    · rw [minusDistance_of_empty hs, minusDistance_of_empty hs]
      simp only [ENat.toNat_natCast]
      rcases he.2 with hc | hc <;> omega

private theorem crossing {P : CaseTable R → Prop} {u v : CaseTable R} {k : ℕ}
    (hw : Within k u v) (hu : ¬P u) (hv : P v) : ∃ a b, Change a b ∧ ¬P a ∧ P b := by
  induction k generalizing u with
  | zero => exact (hu ((show u = v from hw).symm ▸ hv)).elim
  | succ k ih =>
    obtain ⟨t, he, ht⟩ := hw
    rcases he with rfl | he
    · exact ih ht hu
    · by_cases h : P t
      · exact ⟨u, t, he, hu, h⟩
      · exact ih ht h

/-- **Attainment of sensitivity one.** For $R>0$ and public controls admitting at least one
insignificant table, there are adjacent case tables with $|h(u)-h(v)|=1$. Together with the
uniform bound, this identifies the exact global sensitivity, not only an admissible scale.

Source: The roadmap account of [F. Yu and Z. Ji, *Scalable privacy-preserving data sharing
methodology for genome-wide association studies: an application to iDASH healthcare privacy
protection challenge*
(Corollary 4)][YuJi2014]
(not read; unverified).
-/
theorem sensitivity_attained {S n : ℕ} {c : ℝ} (hR : 0 < R)
    (hi : ∃ v : CaseTable R, ¬Significant S n c v) :
    ∃ u v, Change u v ∧ |hammingScore S n c hi u - hammingScore S n c hi v| = 1 := by
  classical
  by_cases hs : ∃ v : CaseTable R, Significant S n c v
  · obtain ⟨a, ha⟩ := hi
    obtain ⟨b, hb⟩ := hs
    obtain ⟨u, v, he, hu, hv⟩ := crossing (connected a b) ha hb
    obtain ⟨_, _, h₁, h₂⟩ := boundary_scores ⟨a, ha⟩ he hu hv
    exact ⟨u, v, he, by rw [h₁, h₂]; decide⟩
  · have hnone := not_exists.mp hs
    refine ⟨⟨(0, 0), by dsimp; omega⟩, ⟨(0, 1), by dsimp; omega⟩, ?_, ?_⟩
    · exact ⟨by intro he; exact Nat.zero_ne_one (congrArg (fun t : CaseTable R ↦ t.val.2) he),
        Or.inl (by dsimp; omega)⟩
    · simp only [hammingScore, ite_eq_right (hnone _), minusDistance_of_empty hs,
        ENat.toNat_natCast]
      simp [Nat.min_eq_left (show 1 ≤ R from hR)]

/-- **Table of an observed SNP.** A column $g$ assigns a minor-allele dosage in $\{0,1,2\}$
to each case. Its cumulative case counts are $(\#\{j:g_j\le0\},\#\{j:g_j\le1\})$.

Source: The roadmap account of [F. Yu and Z. Ji, *Scalable privacy-preserving data sharing
methodology for genome-wide association studies: an application to iDASH healthcare privacy
protection challenge*
(Definitions 1–6)][YuJi2014]
(not read; unverified).
-/
def caseColumn (g : Fin R → Fin 3) : CaseTable R :=
  ⟨((Finset.univ.filter fun j ↦ g j ≤ 0).card, (Finset.univ.filter fun j ↦ g j ≤ 1).card), by
    dsimp only
    apply Finset.card_le_card
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hj).2.trans (by decide : (0 : Fin 3) ≤ 1)⟩, by
    dsimp only
    exact (Finset.card_le_card (Finset.filter_subset (fun j ↦ g j ≤ 1) Finset.univ)).trans_eq
      (by simp)⟩

private theorem cut_change {f g : Fin R → Fin 3} {j : Fin R} (h : ∀ t, t ≠ j → f t = g t)
    (hle : f j ≤ g j) (z : Fin 3) :
    (Finset.univ.filter fun t ↦ g t ≤ z).card ≤ (Finset.univ.filter fun t ↦ f t ≤ z).card ∧
      (Finset.univ.filter fun t ↦ f t ≤ z).card ≤
        (Finset.univ.filter fun t ↦ g t ≤ z).card + 1 := by
  have hsum : (∑ t ∈ Finset.univ.erase j, if f t ≤ z then 1 else 0 : ℕ) =
      ∑ t ∈ Finset.univ.erase j, if g t ≤ z then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [h t (Finset.ne_of_mem_erase ht)]
  simp only [Finset.card_filter]
  rw [← Finset.sum_erase_add Finset.univ (fun t ↦ if f t ≤ z then 1 else 0) (Finset.mem_univ j),
    ← Finset.sum_erase_add Finset.univ (fun t ↦ if g t ≤ z then 1 else 0) (Finset.mem_univ j), hsum]
  split_ifs <;> omega

private theorem column_adj {f g : Fin R → Fin 3} {j : Fin R} (h : ∀ t, t ≠ j → f t = g t) :
    caseColumn f = caseColumn g ∨ Change (caseColumn f) (caseColumn g) := by
  apply near_cases
  rcases le_total (f j) (g j) with hle | hle
  · exact Or.inr ⟨(cut_change h hle 0).1, (cut_change h hle 0).2,
      (cut_change h hle 1).1, (cut_change h hle 1).2⟩
  · have hr (t : Fin R) (ht : t ≠ j) := (h t ht).symm
    exact Or.inl ⟨(cut_change hr hle 0).1, (cut_change hr hle 0).2,
      (cut_change hr hle 1).1, (cut_change hr hle 1).2⟩

variable {M : ℕ}

/-- **Replacement of a single case.** For two $R\times M$ arrays of genotypes, adjacency
means $\exists j,\ \forall t\ne j,\ D_t=E_t$: only one individual's row can change, at as many
of the $M$ SNPs as necessary. The controls are public parameters, not rows of this array.

Source: The roadmap account of [F. Yu and Z. Ji, *Scalable privacy-preserving data sharing
methodology for genome-wide association studies: an application to iDASH healthcare privacy
protection challenge*
(Definitions 1–6)][YuJi2014]
(not read; unverified).
-/
def ReplaceOne (D E : Fin R → Fin M → Fin 3) : Prop := ∃ j, ∀ t, t ≠ j → D t = E t

/-- **Private draws of associated SNPs.** For $K$ successive draws without replacement, the
weight of each remaining SNP $i$ in each round is $\exp(\varepsilon h_i(D)/(2K))$, normalized
over the remaining indices. Here $h_i$ is the signed distance with $n_i$ public control alleles
at threshold $c$. The output lists the draws in order.

Source: The roadmap account of [F. Yu and Z. Ji, *Scalable privacy-preserving data sharing
methodology for genome-wide association studies: an application to iDASH healthcare privacy
protection challenge*
(Algorithms 1–2 and Corollary 4)][YuJi2014]
(not read; unverified).
-/
noncomputable def topK (S : ℕ) (n : Fin M → ℕ) (c ε : ℝ) (K : ℕ)
    (hi : ∀ i, ∃ v : CaseTable R, ¬Significant S (n i) c v) (D : Fin R → Fin M → Fin 3) :
    Measure (Fin K → Fin M) :=
  expMechWithoutReplacement (ε / K) 1 K
    (fun E i ↦ (hammingScore S (n i) c (hi i) (caseColumn fun j ↦ E j i) : ℝ)) D

/-- **Weight in a release round.** For every remaining SNP $i$, a round with budget
$\varepsilon/K$ and unit sensitivity assigns exactly $\exp(\varepsilon h_i(D)/(2K))$ before
normalization. The weight formula also uses totalized division when $K=0$, when no draw occurs.

Source: The roadmap account of [F. Yu and Z. Ji, *Scalable privacy-preserving data sharing
methodology for genome-wide association studies: an application to iDASH healthcare privacy
protection challenge*
(Algorithms 1–2)][YuJi2014]
(not read; unverified).
-/
theorem topK_weight (S : ℕ) (n : Fin M → ℕ) (c ε : ℝ) (K : ℕ)
    (hi : ∀ i, ∃ v : CaseTable R, ¬Significant S (n i) c v) (D : Fin R → Fin M → Fin 3)
    (i : Fin M) : expMechWeight (ε / K) 1
      (fun E i ↦ (hammingScore S (n i) c (hi i) (caseColumn fun j ↦ E j i) : ℝ)) D i =
      Real.exp (ε * hammingScore S (n i) c (hi i) (caseColumn fun j ↦ D j i) / (2 * K)) := by
  unfold expMechWeight
  congr 1
  ring

/-- **Normalization of the release.** If $K\le M$, the total mass of ordered draws of $K$ SNPs
without replacement from $M$ is one.

Source: The roadmap account of [F. Yu and Z. Ji, *Scalable privacy-preserving data sharing
methodology for genome-wide association studies: an application to iDASH healthcare privacy
protection challenge*
(Algorithms 1–2)][YuJi2014]
(not read; unverified).
-/
theorem topK_probability (S : ℕ) (n : Fin M → ℕ) (c ε : ℝ) {K : ℕ} (hK : K ≤ M)
    (hi : ∀ i, ∃ v : CaseTable R, ¬Significant S (n i) c v) (D : Fin R → Fin M → Fin 3) :
    IsProbabilityMeasure (topK S n c ε K hi D) :=
  isProbabilityMeasure_expMechWithoutReplacement _ _ (by simpa using hK) _ _

/-- **Differential privacy for the entire release.** For $\varepsilon\ge0$, replacing one case's
genotype row changes the probability of each event of ordered outputs by at most a factor
$e^\varepsilon$. Each of the $K$ without-replacement rounds uses budget $\varepsilon/K$ and
unit score sensitivity. For $K\le M$ the release is a probability measure.

Source: The roadmap account of [F. Yu and Z. Ji, *Scalable privacy-preserving data sharing
methodology for genome-wide association studies: an application to iDASH healthcare privacy
protection challenge*
(Algorithms 1–2 and Corollary 4)][YuJi2014]
(not read; unverified).
-/
theorem topK_private (S : ℕ) (n : Fin M → ℕ) (c : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (K : ℕ)
    (hi : ∀ i, ∃ v : CaseTable R, ¬Significant S (n i) c v) :
    DifferentiallyPrivate ReplaceOne (topK S n c ε K hi) ε 0 := by
  apply DifferentiallyPrivate.mono (expMechWithoutReplacement_differentiallyPrivate
    (div_nonneg hε K.cast_nonneg) one_pos (m := K) ?_) _ le_rfl
  · rintro D E ⟨j, hj⟩ i
    rcases column_adj (f := fun t ↦ D t i) (g := fun t ↦ E t i)
      (fun t ht ↦ congrFun (hj t ht) i) with he | he
    · simp [he]
    · exact_mod_cast abs_score_sub_le (hi i) he
  · rcases Nat.eq_zero_or_pos K with rfl | hk
    · simpa using hε
    · rw [mul_div_cancel₀ ε (by exact_mod_cast hk.ne')]

-- The generated unfolding equations have exactly their definitions' mathematical content.
attribute [inherit_doc allelic] allelic.eq_1
attribute [inherit_doc Significant] Significant.eq_1
attribute [inherit_doc firstHit] firstHit.eq_1
attribute [inherit_doc graphDistance] graphDistance.eq_1
attribute [inherit_doc minusDistance] minusDistance.eq_1
attribute [inherit_doc inwardStep] inwardStep.eq_1
attribute [inherit_doc hammingScore] hammingScore.eq_1

end Domains.Biology.StatisticalGenetics.PrivateAlleleScore
