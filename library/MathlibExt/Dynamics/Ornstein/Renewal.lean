/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Ornstein.Blocks

/-!
# Renewal of coupled blocks

At a free site draw a control pair. A marked input letter leaves the next site free;
otherwise use a fresh coupled block of length `n` before the next free site. The length
choice precedes the fresh sample. The remaining stream has the same marginal law in
both branches, though future control sites need not be independent of the output.
-/

noncomputable section

namespace MathlibExt.Dynamics.Ornstein

open Finset MathlibExt.Probability.FiniteProbability
open SymbolicDynamics.FullShift (shift_add)

universe u v
variable {A : Type u} {B : Type v} {I J : Type*} [Fintype I] [Fintype J] {n l k : ℕ}

private def splice (l : ℕ) (x y : ℕ → A) (i : ℕ) : A := if i < l then x i else y (i-l)

private lemma cut_splice (l : ℕ) (x y : ℕ → A) : cut l (splice l x y) = cut l x :=
  cut_eq.mpr fun i hi => by simp [splice, hi]

private lemma skip_splice (l : ℕ) (x y : ℕ → A) : skip l (splice l x y) = y := by
  ext i; simp [skip, splice]

private lemma cut_add_splice (l k : ℕ) (x y : ℕ → A) :
    cut (l + k) (splice l x y) = Fin.append (cut l x) (cut k y) := by
  rw [cut_skip, cut_splice, skip_splice]

variable [Fintype A] [Fintype B] {p : PMF A} {q : PMF B}

private lemma Iid.concat {w : Weights I} {v : Weights J} {x : I → ℕ → A} {y : J → ℕ → A}
    (hx : Iid p l w x) (hy : Iid p k v y) :
    Iid p (l + k) (w.prod v) (fun z => Ornstein.splice l (x z.1) (y z.2)) := by
  intro f
  simp only [Weights.avg_prod, cut_add_splice, words_add]
  rw [← hx (fun a => (words p k).avg fun b => f (Fin.append a b))]
  exact w.congr fun i _ => hy (fun b => f (Fin.append (cut l (x i)) b))

-- The continuation is allowed to depend on the first draw. Only its law on
-- the next k coordinates has to be independent of that draw.
private lemma Iid.control {w : Weights I} {v : Weights J} {x : I → ℕ → A} {y : I → J → ℕ → A}
    (hx : Iid p 1 w x) (hy : ∀ i, Iid p k v (y i)) :
    Iid p (k+1) (w.prod v) (fun z => splice 1 (x z.1) (y z.1 z.2)) := by
  rw [add_comm k]
  intro f
  rw [Weights.avg_prod, words_add, ← hx]
  refine w.congr fun i _ => ?_
  simp only [cut_add_splice]
  exact hy i (fun b => f (Fin.append (cut 1 (x i)) b))

namespace Table

variable (D : Table A B) (a : A) (n : ℕ)

open Classical in
private def len (i : D.idx) := if D.x i 0 = a then 0 else n

private def step (U : Table A B) : Table A B where
  idx := D.idx × D.idx × U.idx
  w := D.w.prod (D.w.prod U.w)
  x z := splice 1 (D.x z.1) (splice (D.len a n z.1) (D.x z.2.1) (U.x z.2.2))
  y z := splice 1 (D.y z.1) (splice (D.len a n z.1) (D.y z.2.1) (U.y z.2.2))

/-- Draw k pieces, so at least the first k sites have been filled. -/
public def roll : ℕ → Table A B
  | 0 => D
  | k+1 => D.step a n (roll k)

public lemma law_roll (law : D.Law p q n) (hn : 0 < n) (k : ℕ) :
    (D.roll a n k).Law p q k := by
  induction k with
  | zero => exact ⟨law.1.short (Nat.zero_le _), law.2.short (Nat.zero_le _)⟩
  | succ k ih =>
    let U := D.roll a n k
    have hl (i) : D.len a n i ≤ n := by unfold len; split <;> omega
    refine ⟨Iid.control (v := D.w.prod U.w) (y := fun i z =>
      splice (D.len a n i) (D.x z.1) (U.x z.2)) (law.1.short hn) ?_,
      Iid.control (v := D.w.prod U.w) (y := fun i z =>
      splice (D.len a n i) (D.y z.1) (U.y z.2)) (law.2.short hn) ?_⟩
    · exact fun i => ((law.1.short (hl i)).concat ih.1).short (Nat.le_add_left _ _)
    · exact fun i => ((law.2.short (hl i)).concat ih.2).short (Nat.le_add_left _ _)

end Table

@[expose] public section

/-- A charge is assessed at each site using the streams from the initial free site. -/
structure Charge (A B : Type*) where
  val : (ℕ → A) → (ℕ → B) → ℕ → ℝ
  nn : ∀ x y i, 0 ≤ val x y i
  le : ∀ x y i, val x y i ≤ 1

namespace Charge

variable (F : Charge A B)

def total (k : ℕ) (x : ℕ → A) (y : ℕ → B) := ∑ i ∈ range k, F.val x y i

def expected (D : Table A B) (k : ℕ) := D.w.avg fun i => F.total k (D.x i) (D.y i)

-- At a free site the charge process starts anew. For a long piece, G bounds the
-- total on the payload, independently of what follows the piece.
structure Bound (a : A) (n : ℕ) (D : Table A B) (G : D.idx → ℝ) : Prop where
  reset : ∀ (x : ℕ → A) (y : ℕ → B) (l : ℕ), (x 0 = a → l = 0) → (x 0 ≠ a → l = n) →
    ∀ i, F.val x y (1+l+i) = F.val (skip (1+l) x) (skip (1+l) y) i
  payload : ∀ (x : ℕ → A) (y : ℕ → B) (j : D.idx), x 0 ≠ a →
    cut n (skip 1 x) = cut n (D.x j) → cut n (skip 1 y) = cut n (D.y j) →
    ∑ i ∈ range n, F.val x y (1+i) ≤ G j

omit [Fintype A] [Fintype B] in
private lemma split_total (l k : ℕ) (x : ℕ → A) (y : ℕ → B) :
    F.total (k+1) x y ≤ 1 + (∑ i ∈ range l, F.val x y (1+i)) +
      ∑ i ∈ range (k-l), F.val x y (1+l+i) := by
  have he : k+1 ≤ 1+l+(k-l) := by omega
  refine (sum_le_sum_of_subset_of_nonneg (range_mono he) (fun i _ _ => F.nn x y i)).trans ?_
  rw [sum_range_add, sum_range_add, sum_range_one]
  exact add_le_add (add_le_add (F.le _ _ _) le_rfl) le_rfl

variable {F : Charge A B} {a : A} {D : Table A B} {G : D.idx → ℝ}

omit [Fintype A] [Fintype B] in
private lemma Bound.step (h : F.Bound a n D G) (U : Table A B) (i : D.idx)
    (k : ℕ) :
    (D.w.prod U.w).avg (fun z => F.total (k+1) ((D.step a n U).x (i, z))
        ((D.step a n U).y (i, z))) ≤
      1 + (1 - bit (D.x i 0 = a)) * D.w.avg G + F.expected U (k - D.len a n i) := by
  let l := D.len a n i
  have hs (j : D.idx) (u : U.idx) :
      F.total (k+1) ((D.step a n U).x (i, j, u)) ((D.step a n U).y (i, j, u)) ≤
        1 + (1 - bit (D.x i 0 = a)) * G j + F.total (k-l) (U.x u) (U.y u) := by
    let x := (D.step a n U).x (i, j, u)
    let y := (D.step a n U).y (i, j, u)
    have h0 : x 0 = D.x i 0 := by simp [x, Table.step, splice]
    have h1 : skip 1 x = splice l (D.x j) (U.x u) := skip_splice _ _ _
    have h2 : skip 1 y = splice l (D.y j) (U.y u) := skip_splice _ _ _
    have hr := h.reset x y l (by simp [l, Table.len, h0]; grind)
      (by simp [l, Table.len, h0]; grind)
    rw [skip, skip, shift_add 1 l x, shift_add 1 l y] at hr
    change ∀ i, _ = F.val (skip l (skip 1 x)) (skip l (skip 1 y)) i at hr
    rw [h1, h2, skip_splice, skip_splice] at hr
    refine (F.split_total l k x y).trans (add_le_add (add_le_add le_rfl ?_) ?_)
    · by_cases hi : D.x i 0 = a
      · simp [l, Table.len, hi]
      · have hl : l = n := by simp [l, Table.len, hi]
        rw [hl] at h1 h2 ⊢
        rw [bit_no hi, sub_zero, one_mul]
        exact h.payload x y j (h0 ▸ hi) (by rw [h1, cut_splice]) (by rw [h2, cut_splice])
    · exact le_of_eq (sum_congr rfl fun t _ => hr t)
  rw [Weights.avg_prod]
  refine (D.w.mono (g := fun j => U.w.avg (fun u =>
    1 + (1 - bit (D.x i 0 = a)) * G j + F.total (k-l) (U.x u) (U.y u)))
    fun j _ => U.w.mono (fun u _ => hs j u)).trans ?_
  simp only [Weights.avg, expectation_add, expectation_const U.w.total,
    expectation_const D.w.total, expectation_const_mul, expected, l]
  exact le_rfl

omit [Fintype B] in
theorem Bound.renew (h : F.Bound a n D G) (hx : Iid p n D.w D.x) (hn : 0 < n)
    {b c : ℝ} (hb : 0 ≤ b) (hc : 1 ≤ (1 - (p a).toReal) * c)
    (hG : D.w.avg G + c ≤ b * n) (k : ℕ) :
    F.expected (D.roll a n k) k ≤ b * (k + (n : ℝ)) := by
  suffices ∀ t ≤ k, F.expected (D.roll a n k) t ≤ b * (t + (n : ℝ)) from this k le_rfl
  induction k with
  | zero =>
    intro t ht
    have : t = 0 := by omega
    simp [this, expected, total, Weights.avg, expectation, mul_nonneg hb]
  | succ k ih =>
    rintro (_|t) ht
    · simp [expected, total, Weights.avg, expectation, mul_nonneg hb]
    let U := D.roll a n k
    have htail : F.expected U (t-n) ≤ b * t := by
      by_cases hn' : n ≤ t
      · simpa [Nat.cast_sub hn'] using ih (t-n) (by omega)
      · simp [Nat.sub_eq_zero_of_le (le_of_not_ge hn'), expected, total, Weights.avg,
          expectation, mul_nonneg hb]
    let M := b * (t + (n : ℝ))
    have hs (i : D.idx) :
        1 + (1 - bit (D.x i 0 = a)) * D.w.avg G + F.expected U (t - D.len a n i) ≤
        1 + M - c + c * bit (D.x i 0 = a) := by
      by_cases hi : D.x i 0 = a
      · simp only [Table.len, hi, bit_yes, ↓reduceIte, Nat.sub_zero, sub_self, zero_mul, add_zero,
          mul_one, sub_add_cancel]
        exact add_le_add le_rfl (ih t (by omega))
      · rw [bit_no hi]
        simp only [Table.len, hi, ↓reduceIte, sub_zero, one_mul, mul_zero, add_zero]
        unfold M; linarith
    change (D.w.prod (D.w.prod U.w)).avg (fun z =>
      F.total (t+1) ((D.step a n U).x z) ((D.step a n U).y z)) ≤ _
    rw [Weights.avg_prod]
    refine (D.w.mono fun i _ => (h.step U i t).trans (hs i)).trans ?_
    have hfirst := hx.first hn a
    rw [Weights.avg] at hfirst ⊢
    rw [expectation_add, expectation_const D.w.total, expectation_const_mul, hfirst]
    unfold M
    push_cast
    linarith

end Charge

namespace Test

variable (T : Test A B)

def charge : Charge A B where
  val x y i := bit (T.fail (skip i x) (skip i y))
  nn _ _ _ := bit_nn _
  le _ _ _ := bit_le _

omit [Fintype A] [Fintype B] in
lemma bound (a : A) (n : ℕ) (D : Table A B) :
    T.charge.Bound a n D (fun j => T.score n (D.x j) (D.y j) + T.len) where
  reset x y l _ _ i := by simp [charge, skip, shift_add]
  payload x y j _ hx hy := by
    have he := T.compare (n := n) le_rfl hx hy
    simpa [score, charge, skip, shift_add] using he

end Test

end

end MathlibExt.Dynamics.Ornstein
