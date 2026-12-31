/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.FormalSeries
public import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.BigOperators

/-!
# Weighted automata over a semiring

Let $S$ be a semiring and $\Sigma$ an alphabet. A weighted automaton has weights in $S$ for
entering a state, for every transition and for leaving a state. The weight of a path is the product
of its weights in the order of the path. The behavior of the automaton is the series that gives
each word the sum of the weights of the paths with this label. A series is recognizable if it is
the behavior of a weighted automaton with finitely many states.

## Main definitions

* `WeightedAutomaton S Sig Q`: a weighted automaton with the set `Q` of states;
* `WeightedAutomaton.pathWeight`: the weight of a path;
* `WeightedAutomaton.behavior`: the behavior, a `FormalSeries S Sig`;
* `FormalSeries.IsRecognizable`: recognizable series.

## Main results

* `WeightedAutomaton.isRecognizable_behavior`: behaviors are recognizable, in whatever universe the
  states lie;
* `FormalSeries.isRecognizable_iff_isRegular_support`: over the Boolean semiring, a series is
  recognizable if and only if its support is a regular language.

## Implementation notes

The multiplication of `S` need not be commutative and the alphabet need not be finite. The states
of a path with the label `w` form a map `Fin (w.length + 1) → Q`. Every triple of a state, a letter
and a state has a weight, so a missing transition is one of weight `0`.

`Cslib.Automata.FunctionalWeighted.WeightedAutomaton` is another model, for words that end with a
terminal symbol. There the value of a word is the largest sum, average or ratio of the weights along
an accepting run.

## References

* Manfred Droste and Dietrich Kuske, *Weighted automata*, in J.-É. Pin (ed.), *Handbook of
  Automata Theory*, vol. I, EMS Press (2021), Chapter 4: Definitions 2.1, 2.3 and 2.4 and the
  remark after Definition 2.4 on the Boolean semiring.
-/

@[expose] public section

namespace Cslib.Automata

/-- **Weighted automaton over a semiring.** For weights in $S$ and letters in $\Sigma$, a quadruple
$(Q, \mathrm{in}, \mathrm{wt}, \mathrm{out})$ of a set $Q$ of states, weight functions
$\mathrm{in}, \mathrm{out} : Q \to S$ for entering and leaving a state, and a transition weight
function $\mathrm{wt} : Q \times \Sigma \times Q \to S$
(Droste and Kuske, Definitions 2.1, 2.3 and 2.4). The weight of a path needs a semiring $S$, and the
behavior also needs a finite set $Q$. -/
structure WeightedAutomaton (S Sig Q : Type*) where
  /-- The weight $\mathrm{in}(q)$ for entering the state $q$. -/
  inWeight : Q → S
  /-- The weight $\mathrm{wt}(p, a, q)$ of the transition from $p$ to $q$ with the letter $a$. -/
  transWeight : Q → Sig → Q → S
  /-- The weight $\mathrm{out}(q)$ for leaving the state $q$. -/
  outWeight : Q → S

variable {S : Type*} [Semiring S] {Sig Q : Type*}

namespace WeightedAutomaton

/-- **Weight of a path.** In a weighted automaton over a semiring, the path
$q_0 a_1 q_1 \cdots a_n q_n$ with the label $w = a_1 \cdots a_n$ has the weight
$\mathrm{in}(q_0) \cdot \prod_{0 \le i < n} \mathrm{wt}(q_i, a_{i+1}, q_{i+1}) \cdot
\mathrm{out}(q_n)$, the products taken in order
(Droste and Kuske, Definitions 2.1, 2.3 and 2.4). -/
def pathWeight (A : WeightedAutomaton S Sig Q) (w : List Sig) (q : Fin (w.length + 1) → Q) : S :=
  A.inWeight (q 0) *
    (List.ofFn fun i : Fin w.length => A.transWeight (q i.castSucc) (w.get i) (q i.succ)).prod *
    A.outWeight (q (Fin.last w.length))

/-- **Behavior of a weighted automaton.** For a weighted automaton with finitely many states over a
semiring, the series whose value at a word $w$ is the sum of the weights of the paths with the label
$w$ (Droste and Kuske, Definitions 2.1, 2.3 and 2.4). -/
def behavior [Fintype Q] (A : WeightedAutomaton S Sig Q) : FormalSeries S Sig :=
  .ofCoeff fun w => ∑ q : Fin (w.toList.length + 1) → Q, A.pathWeight w.toList q

end WeightedAutomaton

/-- **Recognizable series.** For a semiring $S$, a series $r : \Sigma^* \to S$ is recognizable if it
is the behavior of some weighted automaton over $S$ and $\Sigma$ with finitely many states
(Droste and Kuske, Definitions 2.1, 2.3 and 2.4). -/
def FormalSeries.IsRecognizable (r : FormalSeries S Sig) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (A : WeightedAutomaton S Sig Q), A.behavior = r

namespace WeightedAutomaton

variable [Fintype Q] (A : WeightedAutomaton S Sig Q)

/-- **Behaviors are recognizable.** The behavior of a weighted automaton with finitely many states
over a semiring is a recognizable series, in whatever universe the states lie. -/
theorem isRecognizable_behavior : A.behavior.IsRecognizable := by
  let e := Fintype.equivFin Q
  refine ⟨Fin (Fintype.card Q), inferInstance,
    ⟨A.inWeight ∘ e.symm, fun p a q => A.transWeight (e.symm p) a (e.symm q),
      A.outWeight ∘ e.symm⟩, congrArg TotalMonoidAlgebra.ofCoeff (funext fun w => ?_)⟩
  exact Fintype.sum_equiv ((Equiv.refl _).arrowCongr e.symm) _ _ fun q => rfl

-- One letter of the evaluation from left to right: a row vector times the matrix of the letter.
private def step (v : Q → S) (a : Sig) : Q → S :=
  fun q => ∑ p, v p * A.transWeight p a q

-- The sum over the paths, evaluated letter by letter, with any weights `v` for entering the states.
private theorem sum_eq_foldl_step (w : List Sig) (v : Q → S) :
    ∑ q : Fin (w.length + 1) → Q, v (q 0) *
        (List.ofFn fun i : Fin w.length =>
          A.transWeight (q i.castSucc) (w.get i) (q i.succ)).prod *
        A.outWeight (q (Fin.last w.length)) =
      ∑ q, w.foldl A.step v q * A.outWeight q := by
  induction w generalizing v with
  | nil => exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) Q) _ _ fun q => by simp
  | cons a w ih =>
    rw [List.foldl_cons, ← ih, ← (Fin.consEquiv fun _ => Q).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [step, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [List.ofFn_succ, mul_assoc]

private theorem coeff_behavior (w : FreeMonoid Sig) :
    A.behavior.coeff w = ∑ q, w.toList.foldl A.step A.inWeight q * A.outWeight q :=
  A.sum_eq_foldl_step w.toList A.inWeight

end WeightedAutomaton

/-- **Recognizable series over the Boolean semiring.** Over the Boolean semiring, and over every
semiring whose elements are all $0$ or $1$, a series is recognizable if and only if its support is
a regular language (Droste and Kuske, the remark after Definition 2.4, for the Boolean
semiring). -/
theorem FormalSeries.isRecognizable_iff_isRegular_support (h : ∀ s : S, s = 0 ∨ s = 1)
    (r : FormalSeries S Sig) :
    r.IsRecognizable ↔ Language.IsRegular {x : List Sig | FreeMonoid.ofList x ∈ r.support} := by
  classical
  constructor
  · -- The finitely many row vectors are the states of a deterministic automaton for the support.
    rintro ⟨Q, _, A, rfl⟩
    have : Finite S := .of_surjective (fun b : Bool => if b then (1 : S) else 0) fun s =>
      (h s).elim (fun hs => ⟨false, by simp [hs]⟩) fun hs => ⟨true, by simp [hs]⟩
    have := Fintype.ofFinite S
    refine Language.isRegular_iff.2 ⟨Q → S, inferInstance,
      ⟨A.step, A.inWeight, {v | ∑ q, v q * A.outWeight q ≠ 0}⟩, ?_⟩
    ext x
    change _ ↔ A.behavior.coeff (.ofList x) ≠ 0
    rw [A.coeff_behavior]
    rfl
  · -- A deterministic automaton for the support gets the weights `0` and `1`.
    rintro ⟨Q, _, M, hM⟩
    let A : WeightedAutomaton S Sig Q :=
      ⟨Pi.single M.start 1, fun p a => Pi.single (M.step p a) 1, M.accept.indicator 1⟩
    have hA (s : Q) (w : List Sig) :
        w.foldl A.step (Pi.single s 1) = Pi.single (M.evalFrom s w) 1 := by
      induction w generalizing s with
      | nil => rfl
      | cons a w ih =>
        rw [List.foldl_cons, DFA.evalFrom_cons, ← ih]
        congr 1
        ext q
        exact (Fintype.sum_eq_single s fun p hp => by simp [hp]).trans (by simp [A])
    refine ⟨Q, inferInstance, A, TotalMonoidAlgebra.ext (funext fun w => ?_)⟩
    have hw : M.evalFrom M.start w.toList ∈ M.accept ↔ r.coeff w ≠ 0 :=
      Set.ext_iff.1 hM w.toList
    rw [A.coeff_behavior, hA, Fintype.sum_eq_single (M.evalFrom M.start w.toList) fun q hq => by
      rw [Pi.single_eq_of_ne hq, zero_mul], Pi.single_eq_same, one_mul]
    by_cases hm : M.evalFrom M.start w.toList ∈ M.accept
    · exact (Set.indicator_of_mem hm 1).trans ((h _).resolve_left (hw.1 hm)).symm
    · exact (Set.indicator_of_notMem hm 1).trans (not_not.1 (mt hw.2 hm)).symm

end Cslib.Automata
