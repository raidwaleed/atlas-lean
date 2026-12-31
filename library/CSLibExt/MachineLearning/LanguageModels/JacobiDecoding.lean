/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Function.Iterate
import Mathlib.Data.List.TakeDrop

/-!
# Jacobi decoding reaches the greedy answer after at most T rounds, and may need all of them

A greedy rule $g$ gives, after every prefix, the token that a model decodes greedily after it, so
that the greedy answer of $T$ tokens satisfies $y^*_t = g(y^*_0 \cdots y^*_{t-1})$ for every
$t < T$. Jacobi decoding starts from any guess $y$ of $T$ tokens and, in one round, replaces every
token in parallel by the greedy token after the current guess of its prefix:
$(Jy)_t = g(y_0 \cdots y_{t-1})$. After $k$ rounds the first $k$ tokens are those of the greedy
answer, whatever the start, so that $T$ rounds give the greedy answer; for a nonempty set of tokens,
every rule $g$ and every length $T$, it is the unique fixed point of a round. But for every
$T \ge 1$ and any two different tokens, some rule and some start are still wrong after $T - 1$
rounds.

* `jacobiStep`: one round of Jacobi decoding.
* `jacobiStep_iterate_apply`: after $k$ rounds the first $k$ tokens are those of the greedy answer,
  whatever the start.
* `existsUnique_jacobiStep_eq`: for a nonempty set of tokens, every rule $g$ and every length $T$,
  the greedy answer exists and is the unique fixed point of a round.
* `exists_jacobiStep_iterate_ne`: for every $T \ge 1$ and any two different tokens, some rule and
  some start are still wrong after $T - 1$ rounds.

**Reading.** For an answer of $100$ tokens, $100$ rounds of Jacobi decoding give the greedy answer
from every start, and for some rules $99$ rounds do not (tests): in the worst case, decoding all
positions in parallel saves no round.

## References

* Y. Song et al., *Accelerating Feedforward Computation via Parallel Nonlinear Equation Solving*,
  ICML, 2021.
* A. Santilli et al., *Accelerating Transformer Inference for Translation via Parallel Decoding*,
  ACL, 2023.
-/

@[expose] public section

namespace Cslib.MachineLearning.LanguageModels.JacobiDecoding

variable {V : Type*} {T : ℕ}

/-- **One round of Jacobi decoding.** For a set $V$ of tokens, a greedy rule $g$, which gives after
every finite sequence of tokens the token that a model decodes greedily after it, and a guess
$y = y_0 \cdots y_{T-1}$ of $T$ tokens, one round replaces every token $y_t$ by
$g(y_0 \cdots y_{t-1})$, the greedy token after the current guess of its prefix; all positions are
replaced at once. A guess $y^*$ is the greedy answer of $g$ if and only if one round leaves it
unchanged.

Source: introduced here, as notation, for the Jacobi iteration of Y. Song et al., *Accelerating
Feedforward Computation via Parallel Nonlinear Equation Solving*, ICML, 2021, in substance, and A.
Santilli et al., *Accelerating Transformer Inference for Translation via Parallel Decoding*, ACL,
2023, in substance, for language models. -/
def jacobiStep (g : List V → V) (y : Fin T → V) : Fin T → V :=
  fun t => g ((List.ofFn y).take t)

-- the prefix of length `t` only depends on the first `t` tokens
private theorem take_ofFn_congr {y z : Fin T → V} (t : ℕ)
    (h : ∀ i : Fin T, (i : ℕ) < t → y i = z i) :
    (List.ofFn y).take t = (List.ofFn z).take t := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_take, List.getElem_ofFn]
    simp only [List.length_take, List.length_ofFn, lt_min_iff] at h1
    exact h ⟨n, h1.2⟩ h1.1

-- a token occurs in the prefix of length `t` when it is one of the first `t` tokens
private theorem mem_take_ofFn {z : Fin T → V} {b : V} (t : ℕ) :
    b ∈ (List.ofFn z).take t ↔ ∃ i : Fin T, (i : ℕ) < t ∧ z i = b := by
  simp only [List.mem_iff_getElem, List.length_take, List.length_ofFn, lt_min_iff,
    List.getElem_take, List.getElem_ofFn, Fin.exists_iff]
  exact ⟨fun ⟨n, ⟨ht, hn⟩, h⟩ => ⟨n, hn, ht, h⟩,
    fun ⟨n, hn, ht, h⟩ => ⟨n, ⟨ht, hn⟩, h⟩⟩

-- For the same rule, any two starts agree at positions below `k` after `k` rounds.
private theorem iterate_agree (g : List V → V) (y z : Fin T → V) (k : ℕ)
    (t : Fin T) (ht : (t : ℕ) < k) : (jacobiStep g)^[k] y t = (jacobiStep g)^[k] z t := by
  induction k generalizing t with
  | zero => exact absurd ht (Nat.not_lt_zero _)
  | succ k ih =>
    simp only [Function.iterate_succ_apply', jacobiStep]
    exact congrArg g (take_ofFn_congr t fun i hi => ih i (hi.trans_le (Nat.le_of_lt_succ ht)))

/-- **After $k$ rounds the first $k$ tokens are those of the greedy answer, whatever the start.**
For a greedy rule $g$, its greedy answer $y^*$ of $T$ tokens, which one round leaves unchanged, any
start $y$, any number $k$ of rounds and any position $t < k$, the token at position $t$ after $k$
rounds from $y$ is $y^*_t$.

Source: derived here, with its proof; the statement is that of Y. Song et al., *Accelerating
Feedforward Computation via Parallel Nonlinear Equation Solving*, ICML, 2021, in substance, and A.
Santilli et al., *Accelerating Transformer Inference for Translation via Parallel Decoding*, ACL,
2023, in substance, for language models. -/
theorem jacobiStep_iterate_apply (g : List V → V) {ystar : Fin T → V}
    (hstar : jacobiStep g ystar = ystar) (y : Fin T → V) (k : ℕ) (t : Fin T) (ht : (t : ℕ) < k) :
    (jacobiStep g)^[k] y t = ystar t := by
  simpa only [Function.iterate_fixed hstar] using iterate_agree g y ystar k t ht

/-- **For a nonempty set of tokens, every rule $g$ and every length $T$, the greedy answer exists
and is the unique fixed point of a round.** For a nonempty set of tokens, every greedy rule $g$ and
every length $T$, exactly one sequence of $T$ tokens is left unchanged by one round of Jacobi
decoding: the greedy answer, which $T$ rounds reach from every start. The set of tokens must be
nonempty for $T \ge 1$.

Source: derived here, with its proof. -/
theorem existsUnique_jacobiStep_eq [Inhabited V] (g : List V → V) :
    ∃! ystar : Fin T → V, jacobiStep g ystar = ystar := by
  have agree (y z : Fin T → V) : (jacobiStep g)^[T] y = (jacobiStep g)^[T] z :=
    funext fun t => iterate_agree g y z T t t.isLt
  refine ⟨(jacobiStep g)^[T] default, ?_, fun y hy => ?_⟩
  · exact (Function.Commute.self_iterate (jacobiStep g) T default).trans (agree _ _)
  · exact (Function.iterate_fixed hy T).symm.trans (agree _ _)

/-- **For every $T \ge 1$ and any two different tokens, some rule and some start are still wrong
after $T - 1$ rounds.** For $T \ge 1$ and tokens $a \ne b$, there are a greedy rule $g$, a start $y$
and the greedy answer $y^*$ of $g$, left unchanged by one round, such that $T - 1$ rounds from $y$
do not give $y^*$.

Source: derived here, with its proof. -/
theorem exists_jacobiStep_iterate_ne (hT : 1 ≤ T) {a b : V} (hab : a ≠ b) :
    ∃ (g : List V → V) (y ystar : Fin T → V), jacobiStep g ystar = ystar ∧
      (jacobiStep g)^[T - 1] y ≠ ystar := by
  classical
  -- the rule: `b` as soon as `b` occurs in the prefix, `a` otherwise
  obtain ⟨g, hg⟩ : ∃ g : List V → V, ∀ h, g h = if b ∈ h then b else a := ⟨_, fun _ => rfl⟩
  have hround : ∀ (k : ℕ) (t : Fin T),
      (jacobiStep g)^[k] (fun _ => b) t = if (t : ℕ) < k then a else b := by
    intro k
    induction k with
    | zero => intro t; simp
    | succ k ih =>
      intro t
      rw [Function.iterate_succ_apply']
      simp only [jacobiStep, hg, mem_take_ofFn, ih]
      -- The prefix contains `b` at position `k` if `k < t`; otherwise it contains only `a`.
      rcases lt_or_ge k (t : ℕ) with hk | hk
      · rw [ite_eq_left ⟨⟨k, hk.trans t.isLt⟩, hk, by simp⟩, ite_eq_right (Nat.not_lt_of_ge hk)]
      · rw [ite_eq_right, ite_eq_left (Nat.lt_succ_of_le hk)]
        rintro ⟨i, hi, he⟩
        rw [ite_eq_left (hi.trans_le hk)] at he
        exact hab he
  refine ⟨g, fun _ => b, fun _ => a, ?_, fun h => ?_⟩
  · funext t
    simp only [jacobiStep, hg, mem_take_ofFn, hab, and_false, exists_false, ite_false]
  · exact hab (by simpa [hround] using (congrFun h ⟨T - 1, by omega⟩).symm)

end Cslib.MachineLearning.LanguageModels.JacobiDecoding
