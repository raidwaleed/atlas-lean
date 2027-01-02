/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Ornstein.Entropy
public import MathlibExt.Dynamics.Ornstein.Transport
public import Mathlib.Dynamics.SymbolicDynamics.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Coupled blocks and local tests

A finite experiment supplies two streams. Only the specified initial segment has to be iid
on each side. Using streams rather than dependent tuples permits cutting at an arbitrary
site. Scores count all starts, including the few windows which overhang the segment.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Dynamics.Ornstein

open Finset Filter _root_.InformationTheory
open MathlibExt.InformationTheory.RandomCodingBound MathlibExt.Probability.FiniteProbability

universe u v
variable {A : Type u} {B : Type v} {I J : Type*} [Fintype I] [Fintype J]
  {n m l : ℕ}

def cut (n : ℕ) (x : ℕ → A) : Fin n → A := fun i => x i

abbrev skip (i : ℕ) (x : ℕ → A) := SymbolicDynamics.FullShift.shift i x

lemma cut_eq {x y : ℕ → A} : cut n x = cut n y ↔ ∀ i < n, x i = y i := by
  exact ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i i.isLt⟩

lemma cut_skip (m n : ℕ) (x : ℕ → A) :
    cut (m + n) x = Fin.append (cut m x) (cut n (skip m x)) := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]; rfl
  · rw [Fin.append_right]; rfl

variable [Fintype A] [Fintype B]

def words (p : PMF A) (n : ℕ) : Weights (Fin n → A) where
  w := blockInputProb p
  nn _ := prod_nonneg fun _ _ => ENNReal.toReal_nonneg
  total := sum_blockInputProb p n

lemma words_add (p : PMF A) (m n : ℕ) (f : (Fin (m + n) → A) → ℝ) :
    (words p (m + n)).avg f =
      (words p m).avg (fun x => (words p n).avg fun y => f (Fin.append x y)) := by
  unfold Weights.avg expectation
  rw [← (Fin.appendEquiv m n).sum_comp, Fintype.sum_prod_type]
  simp [words, blockInputProb, Fin.prod_univ_add, mul_sum, mul_assoc]
  rfl

/-- Exact iid law up to a fixed horizon. -/
def Iid (p : PMF A) (n : ℕ) (w : Weights I) (x : I → ℕ → A) : Prop :=
  ∀ f, w.avg (fun i => f (cut n (x i))) = (words p n).avg f

namespace Iid

variable {p : PMF A} {w : Weights I} {x : I → ℕ → A}

lemma short (h : Iid p n w x) (hm : m ≤ n) : Iid p m w x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  intro f
  have he := h (fun a => f fun i => a (Fin.castAdd k i))
  rw [words_add] at he
  simp only [Fin.append_left, Weights.avg, expectation_const (words p k).total] at he
  exact he

lemma later (h : Iid p n w x) (hi : l + m ≤ n) : Iid p m w (fun i => skip l (x i)) := by
  intro f
  have he := h.short hi (fun a => f fun i => a (Fin.natAdd l i))
  rw [words_add] at he
  simp only [Fin.append_right, Weights.avg, expectation_const (words p l).total] at he
  exact he

lemma mass (h : Iid p n w x) (a : Fin n → A) :
    w.mass (fun i => cut n (x i)) a = blockInputProb p a := by
  classical
  have he := h (fun b => bit (b = a))
  simpa [Weights.mass, Weights.avg, expectation, words, bit] using he

lemma first (h : Iid p n w x) (hn : 0 < n) (a : A) :
    w.avg (fun i => bit (x i 0 = a)) = (p a).toReal := by
  classical
  have he := (h.short (show 1 ≤ n from hn)).mass (fun _ => a)
  change w.avg (fun i => bit (cut 1 (x i) = (fun _ => a))) = _ at he
  have eq (i : I) : (cut 1 (x i) = (fun _ => a)) = (x i 0 = a) := by
    simp [cut, funext_iff]
  simp_rw [eq] at he
  simpa [blockInputProb] using he

end Iid

/-- A local test with an upper budget on the frequency of failure. -/
structure Test (A B : Type*) where
  len : ℕ
  fail : (ℕ → A) → (ℕ → B) → Prop
  dep : ∀ {x x' y y'}, cut len x = cut len x' → cut len y = cut len y' →
    (fail x y ↔ fail x' y')
  budget : ℝ
  pos : 0 < budget

namespace Test

variable (T : Test A B)

def score (n : ℕ) (x : ℕ → A) (y : ℕ → B) : ℝ :=
  ∑ i ∈ range n, bit (T.fail (skip i x) (skip i y))

def swap : Test B A := ⟨T.len, fun y x => T.fail x y, fun h k => T.dep k h, T.budget, T.pos⟩

omit [Fintype A] [Fintype B] in
section

lemma nonneg (n : ℕ) (x : ℕ → A) (y : ℕ → B) : 0 ≤ T.score n x y :=
  sum_nonneg fun _ _ => bit_nn _

lemma upper (n : ℕ) (x : ℕ → A) (y : ℕ → B) : T.score n x y ≤ n := by
  simpa [score] using sum_le_sum (s := range n) fun i _ => bit_le (T.fail (skip i x) (skip i y))

-- Only the starts that can see beyond the common prefix need to be charged.
lemma compare {x x' : ℕ → A} {y y' : ℕ → B} (hm : m ≤ n) (hx : cut m x = cut m x')
    (hy : cut m y = cut m y') : T.score n x y ≤ T.score n x' y' + (n - (m : ℝ)) + T.len := by
  let k := m - T.len
  have hk : k ≤ n := by omega
  have he : T.score k x y = T.score k x' y' := by
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have h1 : cut T.len (skip i x) = cut T.len (skip i x') :=
      cut_eq.mpr fun j hj => cut_eq.mp hx (i+j) (by omega)
    have h2 : cut T.len (skip i y) = cut T.len (skip i y') :=
      cut_eq.mpr fun j hj => cut_eq.mp hy (i+j) (by omega)
    rw [T.dep h1 h2]
  have hm' : T.score k x' y' ≤ T.score n x' y' :=
    sum_le_sum_of_subset_of_nonneg (range_mono hk) fun _ _ _ => bit_nn _
  have hs : T.score n x y ≤ T.score k x y + (n-k : ℕ) := by
    unfold score
    rw [← sum_range_add_sum_Ico _ hk]
    apply add_le_add le_rfl
    simpa using sum_le_sum (s := Ico k n) fun i _ => bit_le (T.fail (skip i x) (skip i y))
  rw [Nat.cast_sub hk] at hs
  have hmk : (m : ℝ) ≤ k + (T.len : ℝ) := by exact_mod_cast (show m ≤ k + T.len by omega)
  linarith

end

end Test

/-- An experiment on a finite sample space with two marginal streams. -/
structure Table (A : Type u) (B : Type v) where
  idx : Type (max u v)
  [fin : Fintype idx]
  w : Weights idx
  x : idx → ℕ → A
  y : idx → ℕ → B

attribute [instance] Table.fin

def Table.swap (D : Table A B) : Table B A := ⟨D.idx, D.w, D.y, D.x⟩

def Table.cost (D : Table A B) (n : ℕ) (T : Test A B) : ℝ :=
  D.w.avg (fun i => T.score n (D.x i) (D.y i))

def Table.Law (D : Table A B) (p : PMF A) (q : PMF B) (n : ℕ) : Prop :=
  Iid p n D.w D.x ∧ Iid q n D.w D.y

namespace Table

variable {p : PMF A} {q : PMF B}

-- The unused output suffix can be sampled afresh: all constraints see at most a
-- small boundary strip there. The output classes consist of the typical prefixes
-- and one catch-all class for the other prefixes.
theorem predictive (D : Table A B) (law : D.Law p q n) (Ts : Finset (Test A B))
    (hm : m ≤ n) {δ d : ℝ} (hgap : (n : ℝ) - m ≤ δ * n)
    (R : Finset (Fin n → A)) (C : Finset (Fin m → B))
    (hR : 1 - δ ≤ ∑ x ∈ R, blockInputProb p x) (hC : 1 - δ ≤ ∑ y ∈ C, blockInputProb q y)
    (hd : 0 ≤ d) (hr : ∀ x ∈ R, blockInputProb p x ≤ d)
    (hsize : (C.card + ((Ts.card + 1 : ℕ) : ℝ)) * d ≤ δ) :
    ∃ (U : Table A B) (g : (Fin n → A) → ℕ → B), U.Law p q n ∧
      (∀ T ∈ Ts, U.cost n T ≤ D.cost n T + 2 * δ * n + T.len) ∧
      U.w.avg (fun i => bit (cut m (g (cut n (U.x i))) ≠ cut m (U.y i))) ≤ 3 * δ := by
  classical
  let r (i : D.idx) := cut n (D.x i)
  let b (i : D.idx) := cut m (D.y i)
  let s (i : D.idx) : Option C := if h : b i ∈ C then some ⟨b i, h⟩ else none
  obtain ⟨J, v, g, E, vr, vs, vk, hE, hg⟩ := D.w.sparse r s
    (fun (T : Ts) i => T.val.score n (D.x i) (D.y i))
  obtain ⟨u, hu, left, right⟩ := v.glue D.w (fun j => s j) s vs
  let U : Table A B := ⟨J × D.idx, u, fun z => D.x z.1, fun z => D.y z.2⟩
  have same (z : J × D.idx) (hz : 0 < u.w z) (ht : b z.2 ∈ C) : b z.1 = b z.2 := by
    have he := hu z hz
    change s z.1 = s z.2 at he
    by_cases h : b z.1 ∈ C
    · simpa [s, h, ht, Subtype.ext_iff] using he
    · simp [s, h, ht] at he
  have hrow := v.transport D.w (fun j => r j) r vr
  have hr' (a) : v.mass (fun j => r j) a = blockInputProb p a := (vr a).trans (law.1.mass a)
  have badR : v.avg (fun j => bit (r j ∉ R)) ≤ δ := by
    rw [v.bad (fun j => r j) R]; simp_rw [hr']; linarith
  have badC : D.w.avg (fun i => bit (b i ∉ C)) ≤ δ := by
    rw [D.w.bad b C]
    have hc (a) : D.w.mass b a = blockInputProb q a := (law.2.short hm).mass a
    simp_rw [hc]; linarith
  have badE : v.avg (fun j => bit (j ∈ E ∧ r j ∈ R)) ≤ δ := by
    refine (v.small E _ hd fun j hj => ⟨hj.1, (v.le_mass (fun j => r j) j).trans
      ((hr' _).le.trans (hr _ hj.2))⟩).trans ?_
    simp only [Fintype.card_option, Fintype.card_coe] at hE
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hd) hsize
    exact_mod_cast (show E.card ≤ C.card + (Ts.card + 1) by omega)
  refine ⟨U, fun a => D.y (g a), ⟨fun f => ?_, fun f => ?_⟩, fun T hT => ?_, ?_⟩
  · exact (left (fun j => f (r j))).trans ((hrow f).trans (law.1 f))
  · exact (right (fun i => f (cut n (D.y i)))).trans (law.2 f)
  · let F (j : J) := T.score n (D.x j) (D.y j)
    have hv : v.avg F = D.cost n T := vk ⟨T, hT⟩
    have h : U.cost n T ≤ u.avg (fun z => F z.1 + (n - (m : ℝ)) + T.len +
        (n : ℝ) * bit (b z.2 ∉ C)) := by
      refine u.mono fun z hz => ?_
      change T.score n (D.x z.1) (D.y z.2) ≤ _
      by_cases ht : b z.2 ∈ C
      · simpa [ht, F] using T.compare (x := D.x z.1) hm rfl (same z hz ht).symm
      · rw [bit_yes ht, mul_one]
        exact (T.upper _ _ _).trans (le_add_of_nonneg_left (add_nonneg
          (add_nonneg (T.nonneg _ _ _) (sub_nonneg.mpr (by exact_mod_cast hm))) (by positivity)))
    simp only [Weights.avg] at left right hv badC h
    rw [expectation_add, expectation_add, expectation_add, expectation_const_mul,
      left F, right (fun i => bit (b i ∉ C)), hv, expectation_const u.total,
      expectation_const u.total] at h
    linarith [mul_le_mul_of_nonneg_right badC (Nat.cast_nonneg (α := ℝ) n)]
  · have h : u.avg (fun z => bit (cut m (D.y (g (r z.1))) ≠ b z.2)) ≤
        u.avg (fun z => bit (r z.1 ∉ R) + bit (z.1 ∈ E ∧ r z.1 ∈ R) + bit (b z.2 ∉ C)) := by
      refine u.mono fun z hz => ?_
      by_cases ht : b z.2 ∈ C
      · by_cases hx : r z.1 ∈ R
        · by_cases hj : z.1 ∈ E
          · simpa [ht, hx, hj] using bit_le (cut m (D.y (g (r z.1))) ≠ b z.2)
          · have hh : cut m (D.y (g (r z.1))) = b z.2 := by rw [hg _ hj]; exact same z hz ht
            simp [hh, ht, hx, hj]
        · simpa [ht, hx] using bit_le (cut m (D.y (g (r z.1))) ≠ b z.2)
      · rw [bit_yes ht]
        exact (bit_le _).trans (le_add_of_nonneg_left (add_nonneg (bit_nn _) (bit_nn _)))
    simp only [Weights.avg] at left right badR badE badC h
    rw [expectation_add, expectation_add, left (fun j => bit (r j ∉ R)),
      left (fun j => bit (j ∈ E ∧ r j ∈ R)),
      right (fun i => bit (b i ∉ C))] at h
    exact h.trans (by linarith)

end Table

end MathlibExt.Dynamics.Ornstein
