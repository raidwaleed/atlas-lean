/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.PCP
public import CSLibExt.ComputerScience.PS20RelaxedInstructions

@[expose] public section

set_option autoImplicit false

namespace WantedExt.ComputerScience.PS20GenerationBranchWanted

open Cslib.Decidability.Post (Domino NonemptyWords)
open Cslib.ComputerScience.PS20RelaxedInstructions

/-- **Generation branch of the PS 2.0 PCP program.** Let $(u_i,v_i)$, for $1 \le i \le n$,
be dominoes over a finite alphabet $\Sigma$, with $n \ge 1$ and all words nonempty. The
letters and the numbers $0,\ldots,n$ are identified with their respective images in the
value set $D$. The only remaining values are two distinct markers $\#$ and $e$.

The branch is specified by an external guard, an entry vertex, and a finite graph of relaxed
instructions. The guard selects the graph exactly when it reads $0$ from $\mathit{validate}$.
The entry reads $\mathit{term}$. On $0$ it starts a chain with one vertex per write: for each
$i$ in increasing order, write $i$ to $\mathit{index}$, write each letter of $u_i$ to $x$ in
order with a write of $\#$ to $x$ immediately after it, then write $\#$ to $\mathit{index}$.
The last write returns to the entry. On any other value the entry goes to a write of $e$ to
$\mathit{index}$, followed by an exit with no instruction or successor.
The finiteness of the alphabet restricts the input class, not the construction.

Source: Parosh Aziz Abdulla, Mohamed Faouzi Atig, Adwait Godbole, Shankara Narayanan Krishna,
and Viktor Vafeiadis, “The Decidability of Verification under PS 2.0,” ESOP (2021), §3,
Figure 5, doi:10.1007/978-3-030-72019-3_1. -/
def_wanted generationBranch {α : Type*} [_hα : Finite α] (P : List (Domino α))
    (_hn : 1 ≤ P.length) (_hwords : NonemptyWords P)
    {D : Type*} (letter : α ↪ D) (numeral : Fin (P.length + 1) ↪ D)
    (sep e : D) (_hne : sep ≠ e)
    (_hsep : sep ∉ (Set.range letter ∪ Set.range numeral))
    (_he : e ∉ (Set.range letter ∪ Set.range numeral))
    (_hcover : ∀ d : D, d ∈ (Set.range letter ∪ Set.range numeral) ∨ d = sep ∨ d = e) :
    let writes : List (Location × D) :=
      (List.ofFn (fun i : Fin P.length ↦
        [(Location.index, numeral i.succ)] ++
          ((P.get i).1.flatMap (fun a ↦ [(Location.x, letter a), (Location.x, sep)])) ++
          [(Location.index, sep)])).flatten
    let V := Fin (writes.length + 1) ⊕ Bool
    let entry : V := .inl (Fin.last writes.length)
    let firstWrite : V := .inl 0
    let finalWrite : V := .inr false
    let exitVertex : V := .inr true
    { g : Instruction D Bool × V × (V → Option (Instruction D V)) //
      let (guardInstr, start, node) := g
      (∃ test : D → Bool, guardInstr = .readRlx .validate test ∧
        ∀ d : D, test d = true ↔ d = numeral 0) ∧
      start = entry ∧
      (∃ k : D → V, node entry = some (.readRlx .term k) ∧
        k (numeral 0) = firstWrite ∧
        ∀ d : D, d ≠ numeral 0 → k d = finalWrite) ∧
      (∀ j : Fin writes.length,
        node (.inl j.castSucc) =
          some (.writeRlx (writes.get j).1 (writes.get j).2 (.inl j.succ))) ∧
      node finalWrite = some (.writeRlx .index e exitVertex) ∧
      node exitVertex = none }

end WantedExt.ComputerScience.PS20GenerationBranchWanted
