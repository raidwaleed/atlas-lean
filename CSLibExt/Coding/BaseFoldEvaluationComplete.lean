/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.FoldableLinearCode
public import CSLibExt.Complexity.KeyTheorems.MultilinearExtension
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Folding a foldable encoding computes a multilinear evaluation

This module proves the BaseFold folding-evaluation identity for foldable linear codes
(Zeilberger, Chen, and Fisch, CRYPTO 2024, §4):

* One fold of a level-$(i + 1)$ encoding with challenge $r$ equals the level-$i$ encoding of
  $m_0 + r \cdot m_1$, where $m_0$ and $m_1$ are the contiguous halves of the message.
* When $k_0 = 1$, folding a level-$d$ encoding down to level $0$ with challenges
  $r_0, \dots, r_{d - 1}$ terminates at the base encoding of the scalar
  $v = \mathrm{coefficientPolynomial}(d, m)(r_{d - 1}, \dots, r_0)$, and checking the terminal
  word against the base encoding of $s$ is equivalent to $v = s$.
* The monomial-coefficient polynomial agrees at every point $x \in F^d$ with the
  $m$-weighted sum of the multilinear extensions of the upward-closed Boolean indicators
  $\mathbf{1}[\forall i,\, a_i \Rightarrow b_i]$.
-/

@[expose] public section

namespace Cslib.CodingTheory.BaseFold

open Matrix LinearCode
open scoped BigOperators
open MetaMathlibExt.Complexity.KeyTheorems.Algebrization

/-- Contiguous-half indexing, using the block order of `FoldableLinearCode.blocks`. -/
def halfIndex (k i : ℕ) :
    Fin (k * 2 ^ i) ⊕ Fin (k * 2 ^ i) ≃ Fin (k * 2 ^ (i + 1)) :=
  finSumFinEquiv.trans (finCongr (by rw [pow_succ, ← Nat.mul_assoc, Nat.mul_two]))

/-- At position `j`, evaluate at `r` the affine polynomial through `(t, a)` and `(t′, b)`,
where `a = w[j]`, `b = w[j + n]` and `t ≠ t′` are the two scales. -/
def foldWord {F : Type*} [Field F] {c k₀ d : ℕ}
    (C : FoldableLinearCode F c k₀ d) (i : Fin d) (r : F)
    (w : Fin ((c * k₀) * 2 ^ i.succ.val) → F) :
    Fin ((c * k₀) * 2 ^ i.val) → F := fun j =>
  let a := w (halfIndex (c * k₀) i.val (Sum.inl j))
  let b := w (halfIndex (c * k₀) i.val (Sum.inr j))
  a + (a - b) / (C.leftScale i j - C.rightScale i j) * (r - C.leftScale i j)

/-- Index the coefficient of the squarefree monomial with support `a`.
Variable `n` selects the right half at depth `n + 1`; variable zero is the least
significant bit. This is the recursive contiguous-half order. -/
def coefficientIndex : (n : ℕ) → (Fin n → Bool) → Fin (1 * 2 ^ n)
  | 0, _ => 0
  | n + 1, a => halfIndex 1 n
      (if a (Fin.last n) then Sum.inr (coefficientIndex n (a ∘ Fin.castSucc))
        else Sum.inl (coefficientIndex n (a ∘ Fin.castSucc)))

/-- The multilinear polynomial whose monomial coefficients are the message entries. -/
noncomputable def coefficientPolynomial {F : Type*} [Field F] (n : ℕ)
    (m : Fin (1 * 2 ^ n) → F) : MvPolynomial (Fin n) F :=
  ∑ a : Fin n → Bool, MvPolynomial.C (m (coefficientIndex n a)) *
    ∏ i : Fin n, if a i then MvPolynomial.X i else 1

section Helpers

/-- One-step fold identity for any foldable linear code. -/
private lemma foldWord_encode {F : Type*} [Field F] {c k₀ d : ℕ}
    (C : FoldableLinearCode F c k₀ d) (i : Fin d)
    (m : Fin (k₀ * 2 ^ i.succ.val) → F) (r : F) :
    foldWord C i r (encode (C.generator i.succ) m) =
      encode (C.generator i.castSucc)
        (fun j => m (halfIndex k₀ i.val (Sum.inl j)) +
          r * m (halfIndex k₀ i.val (Sum.inr j))) := by
  funext j
  unfold foldWord
  obtain ⟨ha, hb⟩ := Prod.mk.inj (C.encode_pair i m j)
  have ha' : encode (C.generator i.succ) m (halfIndex (c * k₀) i.val (Sum.inl j)) =
      encode (C.generator i.castSucc) (m ∘ halfIndex k₀ i.val ∘ Sum.inl) j +
      encode (C.generator i.castSucc) (m ∘ halfIndex k₀ i.val ∘ Sum.inr) j * C.leftScale i j := ha
  have hb' : encode (C.generator i.succ) m (halfIndex (c * k₀) i.val (Sum.inr j)) =
      encode (C.generator i.castSucc) (m ∘ halfIndex k₀ i.val ∘ Sum.inl) j +
      encode (C.generator i.castSucc) (m ∘ halfIndex k₀ i.val ∘ Sum.inr) j * C.rightScale i j := hb
  dsimp only
  rw [ha', hb']
  have hne : C.leftScale i j - C.rightScale i j ≠ 0 := sub_ne_zero.mpr (C.scale_ne i j)
  have hfold :
      encode (C.generator i.castSucc) (m ∘ halfIndex k₀ i.val ∘ Sum.inl) j +
        encode (C.generator i.castSucc) (m ∘ halfIndex k₀ i.val ∘ Sum.inr) j * C.leftScale i j +
        (encode (C.generator i.castSucc) (m ∘ halfIndex k₀ i.val ∘ Sum.inl) j +
          encode (C.generator i.castSucc) (m ∘ halfIndex k₀ i.val ∘ Sum.inr) j * C.leftScale i j -
          (encode (C.generator i.castSucc) (m ∘ halfIndex k₀ i.val ∘ Sum.inl) j +
            encode (C.generator i.castSucc) (m ∘ halfIndex k₀ i.val ∘ Sum.inr) j *
              C.rightScale i j)) /
          (C.leftScale i j - C.rightScale i j) * (r - C.leftScale i j) =
      encode (C.generator i.castSucc) (m ∘ halfIndex k₀ i.val ∘ Sum.inl) j +
        r * encode (C.generator i.castSucc) (m ∘ halfIndex k₀ i.val ∘ Sum.inr) j := by
    field_simp [hne]
    ring
  rw [hfold]
  have hlin :
      encode (C.generator i.castSucc)
          (fun k => m (halfIndex k₀ i.val (Sum.inl k)) +
            r * m (halfIndex k₀ i.val (Sum.inr k))) j =
        encode (C.generator i.castSucc) (m ∘ halfIndex k₀ i.val ∘ Sum.inl) j +
          r * encode (C.generator i.castSucc) (m ∘ halfIndex k₀ i.val ∘ Sum.inr) j := by
    change ((m ∘ halfIndex k₀ i.val ∘ Sum.inl +
        r • (m ∘ halfIndex k₀ i.val ∘ Sum.inr)) ᵥ* C.generator i.castSucc) j = _
    rw [Matrix.add_vecMul, Matrix.smul_vecMul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  exact hlin.symm

/-- Evaluation of `coefficientPolynomial` at a point $x \in F^n$. -/
private lemma eval_coefficientPolynomial {F : Type*} [Field F] (n : ℕ)
    (m : Fin (1 * 2 ^ n) → F) (x : Fin n → F) :
    MvPolynomial.eval x (coefficientPolynomial n m) =
      ∑ a : Fin n → Bool, m (coefficientIndex n a) *
        ∏ i : Fin n, if a i then x i else 1 := by
  unfold coefficientPolynomial
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, MvPolynomial.eval_C, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  cases a i <;> simp

/-- One-step recursion for `coefficientPolynomial` under message folding. -/
private lemma eval_coefficientPolynomial_succ {F : Type*} [Field F] (n : ℕ)
    (m : Fin (1 * 2 ^ (n + 1)) → F) (x : Fin (n + 1) → F) :
    MvPolynomial.eval x (coefficientPolynomial (n + 1) m) =
      MvPolynomial.eval (x ∘ Fin.castSucc)
        (coefficientPolynomial n fun j =>
          m (halfIndex 1 n (Sum.inl j)) +
            x (Fin.last n) * m (halfIndex 1 n (Sum.inr j))) := by
  rw [eval_coefficientPolynomial, eval_coefficientPolynomial]
  let e : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
    { toFun := fun a => (a (Fin.last n), a ∘ Fin.castSucc)
      invFun := fun p => Fin.snoc p.2 p.1
      left_inv := fun a => by
        funext k
        refine Fin.lastCases ?_ ?_ k
        · simp
        · intro i; simp
      right_inv := fun ⟨b, a'⟩ => by
        ext
        · simp
        · rename_i i; simp }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_bool]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a' _ => ?_
  have hsnocT : (Fin.snoc a' true : Fin (n + 1) → Bool) ∘ Fin.castSucc = a' := by
    funext i; simp
  have hsnocF : (Fin.snoc a' false : Fin (n + 1) → Bool) ∘ Fin.castSucc = a' := by
    funext i; simp
  have hidxT : coefficientIndex (n + 1) (Fin.snoc a' true) =
      halfIndex 1 n (Sum.inr (coefficientIndex n a')) := by
    simp [coefficientIndex, hsnocT]
  have hidxF : coefficientIndex (n + 1) (Fin.snoc a' false) =
      halfIndex 1 n (Sum.inl (coefficientIndex n a')) := by
    simp [coefficientIndex, hsnocF]
  have hprodT : (∏ i : Fin (n + 1),
      if (Fin.snoc a' true : Fin (n + 1) → Bool) i then x i else 1) =
      (∏ i : Fin n, if a' i then x i.castSucc else 1) * x (Fin.last n) := by
    rw [Fin.prod_univ_castSucc]
    simp
  have hprodF : (∏ i : Fin (n + 1),
      if (Fin.snoc a' false : Fin (n + 1) → Bool) i then x i else 1) =
      ∏ i : Fin n, if a' i then x i.castSucc else 1 := by
    rw [Fin.prod_univ_castSucc]
    simp
  simp only [e, Equiv.coe_fn_symm_mk, hidxT, hidxF, hprodT, hprodF, Function.comp_apply]
  ring

/-- The multilinear extension of the upward-closed Boolean indicator
$\mathbf{1}[\forall i,\, a_i \Rightarrow b_i]$ is the squarefree monomial $\prod_{a_i} x_i$. -/
private lemma multilinearExt_upward_indicator {F : Type*} [Field F] (d : ℕ)
    (a : Fin d → Bool) (x : Fin d → F) :
    multilinearExt (fun b => decide (∀ i, a i = true → b i = true)) x =
      ∏ i : Fin d, if a i then x i else 1 := by
  unfold multilinearExt
  have hfactor : ∀ b : Fin d → Bool,
      (if decide (∀ i, a i = true → b i = true) then (1 : F) else 0) *
        ∏ i : Fin d, (if b i then x i else 1 - x i) =
      ∏ i : Fin d, (if a i = true → b i = true then (if b i then x i else 1 - x i) else 0) := by
    intro b
    by_cases h : ∀ i, a i = true → b i = true
    · have hdec : decide (∀ i, a i = true → b i = true) = true := decide_eq_true h
      rw [hdec]
      simp only [↓reduceIte, one_mul]
      refine Finset.prod_congr rfl fun i _ => ?_
      symm
      rw [ite_eq_left_iff]
      exact fun h' => False.elim (h' (h i))
    · have hdec : decide (∀ i, a i = true → b i = true) = false := decide_eq_false h
      rw [hdec]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_mul]
      push Not at h
      obtain ⟨i, hai, hbi⟩ := h
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      split_ifs with h
      · exact False.elim (hbi (h hai))
      · rfl
  simp_rw [hfactor]
  rw [← Fintype.prod_sum (fun (i : Fin d) (bi : Bool) =>
    if a i = true → bi = true then (if bi then x i else 1 - x i) else 0)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  cases a i <;> simp

end Helpers

/-- **Fold-step identity and terminal multilinear evaluation for foldable codes.** Over any field,
one fold of an encoded message is the lower-level encoding of `m₀ + r m₁`, with contiguous halves.
The divisor in `foldWord` is nonzero by `C.scale_ne`.

When `k₀ = 1`, a trajectory starting at the level-`d` encoding and folding with
challenges `r₁, …, r_d` ends at the base encoding of the scalar
`coefficientPolynomial d m` evaluated at `(r_d, …, r₁)`. Thus checking its terminal
word against the base encoding of a claimed scalar is equivalent to checking this
evaluation. This is the algebraic compatibility used by lockstep folding and sum-check;
it does not assert the soundness of a complete commitment protocol.

The coefficient representation is related to Boolean interpolation explicitly:
the monomial supported on `a` is the multilinear extension of the Boolean function
testing that every variable in `a` is true. Arbitrary field coefficients weight
these extensions; message entries are not interpreted as a Boolean truth table.
At depth zero the trajectory consists only of its initial word. The base generator
is unrestricted apart from the existing foldable-code hypotheses, so the terminal
codeword need not have every coordinate equal to the evaluation scalar.

Source: Hadas Zeilberger, Binyi Chen, and Ben Fisch, *BaseFold: Efficient Field-Agnostic
Polynomial Commitment Schemes from Foldable Codes*, CRYPTO 2024, §4,
IACR ePrint 2023/1705, https://eprint.iacr.org/2023/1705. -/
theorem folding_evaluation {F : Type*} [Field F] {c k₀ d : ℕ}
    (C : FoldableLinearCode F c k₀ d) :
    (∀ (i : Fin d) (m : Fin (k₀ * 2 ^ i.succ.val) → F) (r : F),
      foldWord C i r (encode (C.generator i.succ) m) =
        encode (C.generator i.castSucc)
          (fun j => m (halfIndex k₀ i.val (Sum.inl j)) +
            r * m (halfIndex k₀ i.val (Sum.inr j)))) ∧
    ∀ hbase : k₀ = 1,
      let C₁ : FoldableLinearCode F c 1 d := hbase ▸ C
      ∀ (m : Fin (1 * 2 ^ d) → F) (r : Fin d → F)
        (w : (i : Fin (d + 1)) → Fin ((c * 1) * 2 ^ i.val) → F),
        w (Fin.last d) = encode (C₁.generator (Fin.last d)) m →
        (∀ i : Fin d, w i.castSucc = foldWord C₁ i (r i.rev) (w i.succ)) →
        let v := MvPolynomial.eval (fun i => r i.rev) (coefficientPolynomial d m)
        w 0 = encode (C₁.generator 0) (fun _ => v) ∧
        (∀ s : F, w 0 = encode (C₁.generator 0) (fun _ => s) ↔ v = s) ∧
        ∀ x : Fin d → F,
          MvPolynomial.eval x (coefficientPolynomial d m) =
            ∑ a : Fin d → Bool, m (coefficientIndex d a) *
              multilinearExt (fun b => decide (∀ i, a i = true → b i = true)) x := by
  refine ⟨fun i m r => foldWord_encode C i m r, ?_⟩
  intro hbase
  subst hbase
  dsimp only
  intro m r w hw_init hw_step
  set v := MvPolynomial.eval (fun i => r i.rev) (coefficientPolynomial d m)
  -- Downward induction on `i : Fin (d + 1)`: at each level `i`, `w i` encodes a message `mi`
  -- whose `coefficientPolynomial` evaluated on the first `i` coordinates of `r ∘ Fin.rev` is `v`.
  have hinv : ∀ i : Fin (d + 1),
      ∃ mi : Fin (1 * 2 ^ i.val) → F,
        w i = encode (C.generator i) mi ∧
        MvPolynomial.eval (fun j : Fin i.val => r (Fin.rev ⟨j.val, by omega⟩))
          (coefficientPolynomial i.val mi) = v := by
    intro i
    induction i using Fin.reverseInduction with
    | last =>
      refine ⟨m, hw_init, ?_⟩
      rfl
    | cast i ih =>
      obtain ⟨msucc, hwsucc, hvsucc⟩ := ih
      let mcast : Fin (1 * 2 ^ i.val) → F := fun j =>
        msucc (halfIndex 1 i.val (Sum.inl j)) +
          r i.rev * msucc (halfIndex 1 i.val (Sum.inr j))
      refine ⟨mcast, ?_, ?_⟩
      · rw [hw_step i, hwsucc, foldWord_encode]
        rfl
      · have hsucc := eval_coefficientPolynomial_succ i.val msucc
          (fun j : Fin (i.val + 1) => r (Fin.rev ⟨j.val, by omega⟩))
        rw [← hvsucc]
        exact hsucc.symm
  obtain ⟨m0, hw0, hv0⟩ := hinv 0
  have hm0_eq : m0 = fun _ => v := by
    funext j
    have hj : j.val < 1 := by simpa using j.2
    have hj0 : j = (0 : Fin (1 * 2 ^ 0)) := Fin.ext (by simp; omega)
    rw [eval_coefficientPolynomial] at hv0
    change (∑ a : Fin 0 → Bool, m0 (coefficientIndex 0 a) *
      ∏ i : Fin 0, if a i then r (Fin.rev ⟨i.val, by omega⟩) else 1) = v at hv0
    have hv0' : m0 (0 : Fin (1 * 2 ^ 0)) = v := by simpa [coefficientIndex] using hv0
    rw [hj0, hv0']
  have hw0_eq : w 0 = encode (C.generator 0) (fun _ => v) := by
    rw [hw0, hm0_eq]
  refine ⟨hw0_eq, ?_, ?_⟩
  · intro s
    rw [hw0_eq]
    constructor
    · intro h
      have hfun := C.encode_injective 0 h
      exact congr_fun hfun 0
    · intro h
      rw [h]
  · intro x
    rw [eval_coefficientPolynomial]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [multilinearExt_upward_indicator]

end Cslib.CodingTheory.BaseFold

end
