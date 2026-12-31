/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.Basic
public import CSLibExt.Computability.Machines.CellularAutomaton

/-!
# Word reachability for a cellular automaton with eighteen symbols on a blank background

A one-dimensional cellular automaton of radius one rewrites all cells of `ℤ` at the same time, each
from its old symbol and those of its left and right neighbours. The target concerns an alphabet of
eighteen symbols, one of them the blank. It states that there are a local rule, which gives the
blank on three blanks, and a word of two symbols, not both blank, such that no algorithm solves the
following problem: given a finite input word, decide whether the automaton, started from the input
word with blanks at all other cells, has the two-symbol word in two neighbouring cells after some
number of steps, zero included.

## Definitions

* `ofRule`: the one-dimensional cellular automaton with neighbourhood `(-1, 0, 1)` and a given local
  rule.
* `blankPadded`: the configuration that places a finite word at the cells `0, 1, …` and the blank
  symbol at all other cells.

## References

* S. Lê Cong, S. Pinchinat and F. Schwarzentruber, *Small Undecidable Problems in Epistemic
  Planning*, IJCAI 2018, pp. 4780–4786, <https://ijcai.org/proceedings/2018/0664.pdf>, §3.1,
  Definitions 5–6, Theorem 1 and footnote 5, p. 4782 (not read; unverified).
-/

@[expose] public section

namespace WantedExt.ComputerScience.BlankBackgroundCellularReachability

open Cslib.Computability (CellularAutomaton)
open Cslib.Decidability (TM2Decidable)

/-- **Cellular automaton of a rule on three neighbouring cells.** For a finite set `S` of symbols
and a local rule `f : S → S → S → S`, this is the one-dimensional cellular automaton with
neighbourhood `(-1, 0, 1)` and local rule `f`. One synchronous step sends a configuration `c` to the
configuration whose symbol at the cell `k` is `f (c (k - 1)) (c k) (c (k + 1))`, for every `k : ℤ`.
A cell is a point `x : Fin 1 → ℤ`, with integer coordinate `x 0`. -/
def ofRule {S : Type*} [Finite S] (f : S → S → S → S) : CellularAutomaton 1 S where
  n := 3
  offsets j _ := (j.val : ℤ) - 1
  offsets_injective a b h := by
    have e : (a.val : ℤ) - 1 = (b.val : ℤ) - 1 := congrFun h 0
    exact Fin.ext (by omega)
  localRule v := f (v 0) (v 1) (v 2)

/-- **Finite word on a blank background.** For a word `α` of length `n`, the configuration whose
symbol at the cell `k` is the `k`-th letter of `α`, counted from `0`, for `0 ≤ k < n`, and the
symbol `blank` at every other cell. A cell is a point `x : Fin 1 → ℤ`, with integer coordinate
`x 0`. The word may be empty and may contain the symbol `blank`. -/
def blankPadded {S : Type*} (blank : S) (α : List S) : CellularAutomaton.Configuration 1 S :=
  fun x => if 0 ≤ x 0 then α.getD (x 0).toNat blank else blank

/-- **Undecidable word reachability for a cellular automaton with eighteen symbols.** Take the
alphabet `Fin 18` of eighteen symbols, with the symbol `0` as blank. There are a local rule `f` on
three neighbouring cells with `f 0 0 0 = 0` and a word `h₀ h₁` of two symbols, not both blank, such
that the following problem has no algorithm. Given a finite word `α` over the alphabet, place `α` at
the cells `0, 1, …` of `ℤ` with blank symbols at all other cells (`blankPadded`), and repeat the
synchronous step that replaces the symbol at each cell `k` by the value of `f` at the old symbols of
the cells `k - 1`, `k`, `k + 1`, in that order (`ofRule`); decide whether after some number `t ≥ 0`
of steps there are neighbouring cells `k`, `k + 1` with the symbols `h₀`, `h₁`. The initial
configuration counts, as the case `t = 0`.

The rule and the word `h₀ h₁` are fixed and are not part of the input. Undecidability means that the
predicate on words `α` is not decidable by a multi-stack machine
(`Cslib.Decidability.TM2Decidable`), for the standard primitive recursive coding of lists over
`Fin 18` by natural numbers.

Source: S. Lê Cong, S. Pinchinat and F. Schwarzentruber, *Small Undecidable Problems in Epistemic
Planning*, IJCAI 2018, pp. 4780–4786, <https://ijcai.org/proceedings/2018/0664.pdf>, §3.1,
Definitions 5–6, Theorem 1 and footnote 5, p. 4782 (not read; unverified). -/
public theorem_wanted exists_rule_not_tm2Decidable_exists_iterate_contains :
    ∃ (f : Fin 18 → Fin 18 → Fin 18 → Fin 18) (h₀ h₁ : Fin 18),
      f 0 0 0 = 0 ∧ (h₀ ≠ 0 ∨ h₁ ≠ 0) ∧
      ¬ TM2Decidable fun α : List (Fin 18) => ∃ (t : ℕ) (k : ℤ),
        (ofRule f).globalTrans^[t] (blankPadded 0 α) (fun _ => k) = h₀ ∧
        (ofRule f).globalTrans^[t] (blankPadded 0 α) (fun _ => k + 1) = h₁

end WantedExt.ComputerScience.BlankBackgroundCellularReachability
