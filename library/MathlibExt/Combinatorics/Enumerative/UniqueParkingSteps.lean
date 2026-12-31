/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.ParkingFunction
import Mathlib.Data.Finset.Max

/-! # Unit steps in uniquely encoded parking functions -/

namespace MetaMathlibExt

set_option quotPrecheck false in
local notation "statEnc" n:max f:max => fun i : Fin (n - 1) =>
  compare (f ⟨i.val, by have := i.isLt; omega⟩) (f ⟨i.val + 1, by have := i.isLt; omega⟩)

private def encEntry {n : ℕ} (f : Fin n → Fin n) (k : ℕ) : ℕ :=
  if h : k < n then (f ⟨k, h⟩).val else 0

private def encWalk (a : ℕ → ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => encWalk a k +
      (if a k < a (k + 1) then 1 else if a (k + 1) < a k then -1 else 0)

private theorem encWalk_step (a : ℕ → ℕ) (k : ℕ) :
    encWalk a (k + 1) ≤ encWalk a k + 1 ∧ encWalk a k ≤ encWalk a (k + 1) + 1 := by
  rw [encWalk]
  split_ifs <;> omega

private theorem encWalk_hits {n : ℕ} (a : ℕ → ℕ) (b i : Fin n) (v : ℤ)
    (hb : encWalk a b.val ≤ v) (hi : v ≤ encWalk a i.val) :
    ∃ j : Fin n, encWalk a j.val = v := by
  by_contra! miss
  have side (k : ℕ) (hk : k < n) : encWalk a k < v ↔ encWalk a 0 < v := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have := encWalk_step a k
      have := miss ⟨k, by omega⟩
      have := miss ⟨k + 1, hk⟩
      have := ih (by omega)
      dsimp only at *
      omega
  have := side b b.isLt
  have := side i i.isLt
  have := miss b
  omega

private theorem encRange_count {n : ℕ} (w : Fin n → ℕ) (s : Finset (Fin n))
    (k : ℕ) (h : ∀ m < k, ∃ j ∈ s, w j = m) : k ≤ s.card := by
  simpa using Finset.card_le_card_of_surjOn (s := s) (t := Finset.range k) w
    fun m hm => h m (by simpa using hm)

private theorem encHeight_park {n : ℕ} (w : Fin n → ℕ)
    (hw : ∀ (i : Fin n) (m : ℕ), m ≤ w i → ∃ j, w j = m) :
    ∃ g : Fin n → Fin n, (∀ i, (g i).val = w i) ∧ IsParkingFunction n g := by
  have low (i : Fin n) (k : ℕ) (hk : k ≤ w i + 1) :
      k ≤ (Finset.univ.filter fun j => ¬ k ≤ w j).card :=
    encRange_count w _ k fun m hm => by
      obtain ⟨j, rfl⟩ := hw i m (by omega)
      exact ⟨j, by simpa using hm, rfl⟩
  have total (k : ℕ) := Finset.card_filter_add_card_filter_not (s := Finset.univ) (k ≤ w ·)
  simp only [Finset.card_univ, Fintype.card_fin] at total
  refine ⟨fun i => ⟨w i, by have := low i _ le_rfl; have := total (w i + 1); omega⟩,
    fun _ => rfl, fun k => ?_⟩
  change (Finset.univ.filter fun i => k.val ≤ w i).card ≤ n - k.val
  obtain he | ⟨i, hi⟩ := (Finset.univ.filter fun i => k.val ≤ w i).eq_empty_or_nonempty
  · simp [he]
  · have := low i k ((Finset.mem_filter.mp hi).2.trans (Nat.le_succ _))
    have := total k
    omega

private theorem encNormalize {n : ℕ} (a : ℕ → ℕ) (b₀ : Fin n) :
    ∃ (g : Fin n → Fin n) (lo : ℤ),
      (∀ i : Fin n, ((g i).val : ℤ) = encWalk a i.val - lo) ∧
      IsParkingFunction n g ∧
      ∀ i q : Fin n, q ≤ g i → ∃ j, g j = q := by
  obtain ⟨b, -, hb⟩ := Finset.exists_min_image Finset.univ (fun i : Fin n => encWalk a i)
    ⟨b₀, Finset.mem_univ _⟩
  have wc (i : Fin n) := Int.toNat_of_nonneg (Int.sub_nonneg_of_le (hb i (Finset.mem_univ _)))
  have full (i : Fin n) (m : ℕ) (hm : m ≤ (encWalk a i - encWalk a b).toNat) :
      ∃ j : Fin n, (encWalk a j - encWalk a b).toNat = m := by
    have := wc i
    obtain ⟨j, hj⟩ := encWalk_hits a b i (encWalk a b + m) (by omega) (by omega)
    exact ⟨j, by omega⟩
  obtain ⟨g, hg, hp⟩ := encHeight_park _ full
  refine ⟨g, encWalk a b, fun i => by rw [hg, wc], hp, fun i q hq => ?_⟩
  obtain ⟨j, hj⟩ := full i q (hg i ▸ hq)
  exact ⟨j, Fin.ext ((hg j).trans hj)⟩

private theorem encRecover {n : ℕ} (f g : Fin n → Fin n) (lo : ℤ)
    (hz : ∀ i : Fin n, ((g i).val : ℤ) = encWalk (encEntry f) i.val - lo) :
    statEnc n g = statEnc n f := by
  funext ⟨k, hk⟩
  have hi := hz ⟨k, by omega⟩
  have hj := hz ⟨k + 1, by omega⟩
  simp only [encWalk, encEntry, show k < n by omega, show k + 1 < n by omega, dite_true] at hi hj
  simp only [LinearOrder.compare_eq_compareOfLessAndEq, compareOfLessAndEq, Fin.lt_def,
    Fin.ext_iff]
  split_ifs at * <;> first | rfl | omega

/-- **Uniquely encoded parking functions have steps of at most one and no gaps.** The statistic
encoding of $f : \{0, \dots, n-1\} \to \{0, \dots, n-1\}$ is the word over $\{A, D, T\}$ whose
letter at each position $0 \le i \le n - 2$ is $A$, $D$ or $T$ according as $f(i) < f(i+1)$,
$f(i) > f(i+1)$ or $f(i) = f(i+1)$. Let $f$ be a parking function of length $n$ such that every
parking function of length $n$ with the same statistic encoding equals $f$. Then
$|f(i+1) - f(i)| \le 1$ for all $0 \le i \le n - 2$, and for all $q < p$ in $\{0, \dots, n-1\}$,
if $p$ is a value of $f$ then so is $q$.

Source: Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton,
Alex Moon, John O. Museus and Eric Redmon, *On Some Discrete Statistics of Parking
Functions*, Journal of Integer Sequences 27 (2024), Article 24.8.6, Lemma 49
(`jis-2024-24.8.6-lem-49`). -/
public theorem unique_statEnc_adjacent_and_downward_closed (n : ℕ)
    (f : Fin n → Fin n) (hf : IsParkingFunction n f)
    (huniq : ∀ g : Fin n → Fin n, IsParkingFunction n g → statEnc n g = statEnc n f → g = f) :
    (∀ i j : Fin n, j.val = i.val + 1 → (f j : ℕ) ≤ f i + 1 ∧ (f i : ℕ) ≤ f j + 1) ∧
    ∀ p q : Fin n, q < p → (∃ i, f i = p) → ∃ i, f i = q := by
  by_cases hn : n = 0
  · subst n
    exact ⟨fun i => Fin.elim0 i, fun p => Fin.elim0 p⟩
  obtain ⟨g, lo, hz, hp, hs⟩ := encNormalize (encEntry f) (⟨0, by omega⟩ : Fin n)
  have same : g = f := huniq g hp (encRecover f g lo hz)
  rw [← same]
  constructor
  · intro i j e
    have hi := hz i
    have hj := hz j
    rw [e] at hj
    have hstep := encWalk_step (encEntry f) i.val
    constructor <;> omega
  · rintro p q hqp ⟨i, rfl⟩
    exact hs i q hqp.le

end MetaMathlibExt
