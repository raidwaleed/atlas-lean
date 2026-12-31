/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Logic.TermRewritingSystems
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Flat term rewriting systems

The height of a first-order term is `0` for a variable and for a constant, and one more than the
largest height of its arguments for a term whose function symbol has arity at least `1`. A term is
*flat* when its height is at most `1`, and a finite term rewriting system over a finite signature is
*flat* when both sides of each of its rules are flat terms.

## Main definitions

* `FirstOrder.Language.Term.height`: the height of a term.
* `FirstOrder.Language.Term.IsFlat`: a term of height at most `1`.
* `FirstOrder.Language.TermRewritingWanted.IsFlatSystem`: a finite term rewriting system both sides
  of whose rules are flat.

## References

* L. Barguñó, G. Godoy, E. Huntingford and A. Tiwari, *Termination of Rewriting with Right-Flat
  Rules Modulo Permutative Theories*, Logical Methods in Computer Science 6(3:8), 2010, Section 2,
  pp. 3–4.
-/

@[expose] public section

namespace FirstOrder.Language

universe u v w

namespace Term

variable {L : Language.{u, v}} {V : Type w}

/-- The height of a term. A variable has height `0`, a constant, that is a function symbol of arity
`0`, has height `0`, and a term `f(s₁, …, sₘ)` whose symbol `f` has arity `m ≥ 1` has height
`1 + max (height s₁, …, height sₘ)`. -/
def height : L.Term V → ℕ
  | var _ => 0
  | func (l := 0) _ _ => 0
  | func (l := _ + 1) _ ts => 1 + Finset.univ.sup fun i => (ts i).height

/-- A term is flat when its height, `FirstOrder.Language.Term.height`, is at most `1`. -/
def IsFlat (t : L.Term V) : Prop :=
  t.height ≤ 1

end Term

namespace TermRewritingWanted

/-- **Flat term rewriting system.** Let `L` be a first-order language with finitely many function
symbols and `V` a type of variables. A set `R` of rules, pairs `(l, r)` of terms of `L.Term V`, is a
flat term rewriting system when it is a term rewriting system (no left side `l` is a variable, and
every variable of `r` occurs in `l`), it is finite, and both sides of each of its rules are flat
terms (`FirstOrder.Language.Term.IsFlat`): their height is at most `1`, where variables and
constants have height `0` and a term `f(s₁, …, sₘ)` with `m ≥ 1` has height
`1 + max (height s₁, …, height sₘ)` (`FirstOrder.Language.Term.height`). The finiteness of the
signature belongs to the setting of this definition; no field uses it.

Source: L. Barguñó, G. Godoy, E. Huntingford and A. Tiwari, *Termination of Rewriting with
Right-Flat Rules Modulo Permutative Theories*, Logical Methods in Computer Science 6(3:8), 2010,
Section 2, pp. 3–4. -/
structure IsFlatSystem {L : Language.{u, v}} {V : Type w}
    [Finite ((n : ℕ) × L.Functions n)] (R : Set (L.Term V × L.Term V)) : Prop where
  /-- No left side is a variable, and every variable of a right side occurs in its left side. -/
  isSystem : (termRewritingSemantics L V).isSystem R
  /-- There are finitely many rules. -/
  finite : R.Finite
  /-- Both sides of each rule are flat. -/
  flat : ∀ ⦃l r : L.Term V⦄, (l, r) ∈ R → l.IsFlat ∧ r.IsFlat

end TermRewritingWanted

end FirstOrder.Language
