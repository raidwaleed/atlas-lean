/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Ornstein.Renewal

/-!
# Recovering block positions from the input

Before a site, the counter is the number of payload symbols still to be read. Thus zero
means a control site, and positive `r` means offset `n - r` in the current payload. A run
of `n` marks synchronizes every initial state. The local predictor runs the same counter
on a finite past and uses the whole recovered input block to predict one output symbol.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Dynamics.Ornstein

open Finset Filter MathlibExt.Probability.FiniteProbability
open SymbolicDynamics.FullShift (shift_add)

variable {A B I : Type*} {k l m : ℕ}

/-- An output at a fixed delay, determined by a finite input window. -/
structure Rule (A B : Type*) where
  len : ℕ
  delay : ℕ
  read : (ℕ → A) → B
  dep : ∀ {x x'}, cut len x = cut len x' → read x = read x'

def Rule.test (f : Rule A B) (b : ℝ) (hb : 0 < b) : Test A B where
  len := f.len + f.delay + 1
  fail x y := f.read x ≠ y f.delay
  dep := by
    intro x x' y y' hx hy
    rw [f.dep (cut_eq.mpr fun i hi => cut_eq.mp hx i (by omega)),
      cut_eq.mp hy f.delay (by omega)]
  budget := b
  pos := hb

namespace Clock

variable (a : A) (n : ℕ)

open Classical in
def tick (r : ℕ) (b : A) : ℕ := if r = 0 ∧ b ≠ a then n else r-1

def scan (x : ℕ → A) (r : ℕ) : ℕ → ℕ
  | 0 => r
  | i+1 => tick a n (scan x r i) (x i)

lemma scan_add (x : ℕ → A) (r i j : ℕ) :
    scan a n x r (i+j) = scan a n (skip i x) (scan a n x r i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← add_assoc, scan, ih]; rfl

lemma scan_le (x : ℕ → A) (r : ℕ) (hr : r ≤ n) (i : ℕ) : scan a n x r i ≤ n := by
  induction i with
  | zero => exact hr
  | succ i ih => rw [scan, tick]; split <;> omega

lemma scan_dep {x x' : ℕ → A} (h : cut k x = cut k x') (r : ℕ) :
    scan a n x r k = scan a n x' r k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [scan, scan, cut_eq.mp h k (by omega), ih (cut_eq.mpr fun i hi => cut_eq.mp h i (by omega))]

lemma countdown (x : ℕ → A) (r i : ℕ) (h : i ≤ r) : scan a n x r i = r-i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [scan, ih (by omega), tick]; split <;> omega

lemma offset (x : ℕ → A) (i : ℕ) (h : scan a n x 0 i ≠ 0) : n ≤ i + scan a n x 0 i := by
  induction i with
  | zero => exact (h rfl).elim
  | succ i ih => rw [scan, tick] at h ⊢; split_ifs at h ⊢ <;> omega

lemma reset (x : ℕ → A) (r : ℕ) (hr : r ≤ n) (h : cut n x = fun _ => a) :
    scan a n x r n = 0 := by
  have aux (i : ℕ) (hi : i ≤ n) : scan a n x r i = r-i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hi' : x i = a := congrFun h ⟨i, hi⟩
      rw [scan, ih (by omega), tick, hi']
      simp; omega
  rw [aux n le_rfl]; omega

-- Failure of the window to erase the initial phase.
def miss (k : ℕ) (x : ℕ → A) : Prop := ∃ r ≤ n, scan a n x r k ≠ scan a n x 0 k

lemma miss_dep {x y : ℕ → A} (h : cut k x = cut k y) :
    miss a n k x ↔ miss a n k y := by simp only [miss, scan_dep a n h]

lemma miss_step (x : ℕ → A) (k : ℕ) :
    bit (miss a n (k+n) x) ≤ bit (miss a n k x) * bit (cut n (skip k x) ≠ fun _ => a) := by
  by_cases h : miss a n (k+n) x
  · obtain ⟨r, hr, he⟩ := h
    rw [scan_add, scan_add a n x 0] at he
    have hm : miss a n k x := ⟨r, hr, fun h' => he (by rw [h'])⟩
    have hn : cut n (skip k x) ≠ fun _ => a := fun h' => he
      ((reset a n _ _ (scan_le a n x r hr k) h').trans
        (reset a n _ _ (scan_le a n x 0 (Nat.zero_le _) k) h').symm)
    simpa [hm, hn] using bit_le (miss a n (k+n) x)
  · rw [bit_no h]; exact mul_nonneg (bit_nn _) (bit_nn _)

-- A decoder given the true phase. Use any guess at a control site.
variable {n : ℕ} (g : (Fin n → A) → ℕ → B)

def decode (x : ℕ → A) (t r : ℕ) : B := g (cut n (skip (t + r - n) x)) (n-r)

def loss : Charge A B where
  val x y i := bit (scan a n x 0 i = 0 ∨ decode g x i (scan a n x 0 i) ≠ y i)
  nn _ _ _ := bit_nn _
  le _ _ _ := bit_le _

lemma loss_bound (D : Table A B) (hm : m ≤ n) :
    (loss a g).Bound a n D (fun j =>
      (n : ℝ) * bit (cut m (g (cut n (D.x j))) ≠ cut m (D.y j)) + (n - (m : ℝ))) where
  reset x y l h0 h1 i := by
    have free : scan a n x 0 (1+l) = 0 := by
      rw [scan_add]
      by_cases h : x 0 = a
      · simp [h0 h, scan, tick, h]
      · have hh : scan a n x 0 1 = n := by simp [scan, tick, h]
        rw [hh, h1 h, countdown _ _ _ _ _ le_rfl, Nat.sub_self]
    let z := skip (1+l) x
    let r := scan a n z 0 i
    -- The control site itself is charged in full; no payload is decoded there.
    simp only [loss, scan_add a n x 0 (1+l), free, decode]
    change bit (r = 0 ∨ g (cut n (skip (1+l+i+r-n) x)) (n-r) ≠ _) =
      bit (r = 0 ∨ g (cut n (skip (i+r-n) z)) (n-r) ≠ _)
    by_cases hr : r = 0
    · simp [hr]
    have hle := offset a n z i hr
    change n ≤ i + r at hle
    rw [show 1+l+i+r-n = 1+l+(i+r-n) by omega, skip, shift_add (1+l)]
    rfl
  payload x y j h hx hy := by
    have hh : scan a n x 0 1 = n := by simp [scan, tick, h]
    by_cases he : cut m (g (cut n (D.x j))) = cut m (D.y j)
    · have hz (i) (hi : i < m) : (loss a g).val x y (1+i) = 0 := by
        have hd : scan a n x 0 (1+i) = n-i := by rw [scan_add, hh, countdown _ _ _ _ _ (by omega)]
        have hy' : y (1+i) = D.y j i := cut_eq.mp hy i (by omega)
        simp only [loss, decode, hd, show 1+i+(n-i)-n = 1 by omega,
          show n-(n-i) = i by omega, hx, hy', cut_eq.mp he i hi, ne_eq, not_true_eq_false]
        simp [show n - i ≠ 0 by omega]
      rw [bit_no (not_not.mpr he), mul_zero, zero_add, ← sum_range_add_sum_Ico _ hm,
        sum_eq_zero (fun i hi => hz i (mem_range.mp hi)), zero_add]
      simpa [Nat.cast_sub hm] using sum_le_sum (s := Ico m n) fun i _ => (loss a g).le x y (1+i)
    · rw [bit_yes he, mul_one]
      refine le_trans ?_ (le_add_of_nonneg_right (sub_nonneg.mpr (by exact_mod_cast hm)))
      simpa using sum_le_sum (s := range n) fun i _ => (loss a g).le x y (1+i)

-- A fixed past suffices except where no synchronizing run was found.
def rule (M : ℕ) : Rule A B where
  len := M + n
  delay := M
  read x := decode g x M (scan a n x 0 M)
  dep := by
    intro x y h
    have hr := scan_dep a n (k := M) (x := x) (x' := y)
      (cut_eq.mpr fun i hi => cut_eq.mp h i (by omega)) 0
    rw [hr]
    unfold decode
    have hs := scan_le a n y 0 (Nat.zero_le _) M
    have eq : cut n (skip (M + scan a n y 0 M - n) x) = cut n (skip (M + scan a n y 0 M - n) y) :=
      cut_eq.mpr fun i hi => cut_eq.mp h (M + scan a n y 0 M - n + i) (by omega)
    rw [eq]

lemma local_loss (M : ℕ) (hn : n ≤ M) (x : ℕ → A) (y : ℕ → B) (i : ℕ) :
    bit ((rule a g M).read (skip i x) ≠ skip i y M) ≤
      (loss a g).val x y (i+M) + bit (miss a n M (skip i x)) := by
  by_cases h : miss a n M (skip i x)
  · rw [bit_yes h]; exact (bit_le _).trans (le_add_of_nonneg_left ((loss a g).nn _ _ _))
  have hr : scan a n x 0 (i+M) = scan a n (skip i x) 0 M := by
    rw [scan_add]
    exact Classical.byContradiction fun he => h ⟨_, scan_le a n x 0 (Nat.zero_le _) i, he⟩
  let r := scan a n (skip i x) 0 M
  have hd : (rule a g M).read (skip i x) = decode g x (i+M) (scan a n x 0 (i+M)) := by
    rw [hr]
    change g (cut n (skip (M+r-n) (skip i x))) (n-r) = g (cut n (skip (i+M+r-n) x)) (n-r)
    rw [show i+M+r-n = i+(M+r-n) by omega]
    simp only [skip, shift_add i]
  rw [hd, bit_no h, add_zero]
  by_cases hz : scan a n x 0 (i+M) = 0
  · simpa [loss, hz] using bit_le (decode g x (i+M) 0 ≠ skip i y M)
  · simp only [loss, hz, false_or]; exact le_rfl

private def extend (w : Fin k → A) (i : ℕ) : A := if h : i < k then w ⟨i,h⟩ else a

private lemma cut_extend (w : Fin k → A) : cut k (extend a w) = w := by
  ext i; simp [extend, cut]

variable (n)

private def badWord (w : Fin k → A) := bit (miss a n k (extend a w))

private lemma bad_cut (x : ℕ → A) (k : ℕ) :
    badWord a n (cut k x) = bit (miss a n k x) := by
  rw [badWord, miss_dep a n (cut_extend a (cut k x))]

variable [Fintype A] [Fintype I]

private lemma bad_words (p : PMF A) (h : 0 ≤ 1 - (p a).toReal ^ n) (j : ℕ) :
    (words p (j*n)).avg (badWord a n) ≤ (1 - (p a).toReal ^ n) ^ j := by
  classical
  induction j with
  | zero =>
    rw [pow_zero]
    exact ((words _ _).mono (g := fun _ => 1) fun _ _ => bit_le _).trans
      (expectation_const (words p (0*n)).total 1).le
  | succ j ih =>
    rw [Nat.succ_mul, words_add, pow_succ]
    have hmiss (u : Fin (j*n) → A) (v : Fin n → A) :
        badWord a n (Fin.append u v) ≤ badWord a n u * bit (v ≠ fun _ => a) := by
      let x := extend a (Fin.append u v)
      have he : cut (j*n+n) x = Fin.append u v := cut_extend a _
      rw [cut_skip] at he
      have he' : (cut (j*n) x, cut n (skip (j*n) x)) = (u, v) :=
        (Fin.appendEquiv _ _).injective he
      have hu := congrArg Prod.fst he'
      have hv := congrArg Prod.snd he'
      change cut (j*n) x = u at hu
      change cut n (skip (j*n) x) = v at hv
      have hh := miss_step a n x (j*n)
      rw [← bad_cut, ← bad_cut a n x (j*n), hv, hu] at hh
      rw [show cut (j*n+n) x = Fin.append u v from cut_extend a _] at hh
      exact hh
    have hc : (words p n).avg (fun v => bit (v ≠ fun _ => a)) = 1 - (p a).toReal ^ n := by
      have he (v : Fin n → A) : bit (v ≠ fun _ => a) = 1 - bit (v = fun _ => a) := by
        by_cases h : v = fun _ => a <;> simp [h]
      simp_rw [he]
      rw [Weights.avg, expectation_sub, expectation_const (words p n).total]
      simp [expectation, bit, words, MathlibExt.InformationTheory.RandomCodingBound.blockInputProb]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih h)
    simp only [Weights.avg] at hc ⊢
    rw [mul_comm (expectation _ (badWord a n)), ← expectation_const_mul _ (badWord a n)]
    refine (words p (j*n)).mono fun u _ => ?_
    rw [← hc, mul_comm _ (badWord a n u),
      ← expectation_const_mul _ (fun v => bit (v ≠ fun _ => a))]
    exact (words p n).mono fun v _ => hmiss u v

variable {n}

lemma score (D : Table A B) (p : PMF A) (h : Iid p k D.w D.x)
    {δ b : ℝ} (hb : 0 < b) (j : ℕ) (hj : n ≤ j * n) (hk : j * n ≤ k)
    (h0 : 0 ≤ 1 - (p a).toReal ^ n) (hd : (1 - (p a).toReal ^ n) ^ j ≤ δ) (hδ : 0 ≤ δ) :
    D.cost k ((rule a g (j*n)).test b hb) ≤
      (loss a g).expected D k + δ * k + ((j*n : ℕ) : ℝ) := by
  let M := j*n
  let T := (rule a g M).test b hb
  have hsc (x : ℕ → A) (y : ℕ → B) : T.score k x y ≤
      (loss a g).total k x y + (∑ i ∈ range (k-M), bit (miss a n M (skip i x))) + M := by
    unfold Test.score
    rw [← sum_range_add_sum_Ico _ (Nat.sub_le k M)]
    refine add_le_add ?_ ?_
    · refine (sum_le_sum (s := range (k-M)) (fun i _ => local_loss a g M hj x y i)).trans ?_
      rw [sum_add_distrib]
      refine add_le_add ?_ le_rfl
      have hsplit := sum_range_add (fun i => (loss a g).val x y i) M (k-M)
      rw [Nat.add_sub_of_le hk] at hsplit
      unfold Charge.total
      rw [hsplit]
      exact le_add_of_nonneg_of_le (sum_nonneg fun _ _ => (loss a g).nn _ _ _)
        (le_of_eq (sum_congr rfl fun i _ => by rw [add_comm i M]))
    · simpa [Nat.sub_sub_self (show M ≤ k from hk)] using
        sum_le_sum (s := Ico (k-M) k) fun i _ => bit_le (T.fail (skip i x) (skip i y))
  refine (D.w.mono fun i _ => hsc (D.x i) (D.y i)).trans ?_
  rw [Weights.avg, expectation_add, expectation_const D.w.total, expectation_add,
    expectation_sum D.w.w (range (k-M)) (fun i u => bit (miss a n M (skip i (D.x u))))]
  refine add_le_add (add_le_add le_rfl ?_) le_rfl
  calc
    _ ≤ ∑ _i ∈ range (k-M), δ := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      have hl := h.later (show i + M ≤ k by omega) (badWord a n)
      simp_rw [bad_cut] at hl
      exact hl.le.trans ((bad_words a n p h0 j).trans hd)
    _ ≤ δ * k := by
      rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le k M) hδ

end Clock

end MathlibExt.Dynamics.Ornstein
