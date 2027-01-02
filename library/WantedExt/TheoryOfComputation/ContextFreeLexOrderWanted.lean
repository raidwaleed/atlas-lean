/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.Basic
public import CSLibExt.Computability.Languages.ContextFree.Encoded
public import CSLibExt.Computability.Languages.ContextFree.PrefixGrammar
public import CSLibExt.Computability.Languages.LexOrder
public import CSLibExt.TheoryOfComputation.ContextFreeLexOrderNotTm2DecidableLexIsomorphic
public import CSLibExt.TheoryOfComputation.ContextFreeLexOrderNotTm2DecidableLexIsomorphicRightLinearPrefixGrammar
public import CSLibExt.TheoryOfComputation.ContextFreeLexOrderNotTm2DecidableHasLexOrderTypeEta
public import CSLibExt.TheoryOfComputation.ContextFreeLexOrderNotTm2DecidableIsLexDensePrefixGrammar
public import CSLibExt.TheoryOfComputation.ContextFreeLexOrderNotTm2DecidableIsPrefixGrammar
public import CSLibExt.TheoryOfComputation.ContextFreeLexOrderNotTm2DecidableHasLexOrderTypeEtaPrefixGrammar
public import CSLibExt.TheoryOfComputation.ContextFreeLexOrderNotTm2DecidableLexIsomorphicRightLinear
public import CSLibExt.TheoryOfComputation.ContextFreeLexOrderNotTm2DecidableIsLexDense

set_option autoImplicit false

/-!
# Decision problems for lexicographic orders of context-free languages

Words over $\{0,1\}$ are lists of booleans, $0$ being `false` and $1$ being `true`, and $<_\ell$
is their lexicographic order (`Cslib.Language.lex_lt_iff`): $u <_\ell v$ if $u$ is a proper
prefix of $v$, or $u = x0y$ and $v = x1z$ for some words $x, y, z$. A context-free grammar over
$\{0,1\}$ is given to a machine as an encoded grammar (`Cslib.Language.EncodedCFG Bool`), and "no
algorithm decides" is stated with `Cslib.Decidability.TM2Decidable`. A promise problem, which
asks for correct answers only on the inputs satisfying a promise, is undecidable when no
predicate that a multi-stack Turing machine decides agrees with the property on all of those
inputs.

## Main statements

* `Cslib.Decidability.not_tm2Decidable_hasLexOrderTypeEta`: it is undecidable whether the order
  type of $(L(G), <_\ell)$ is $\eta$ (Theorem 3.3 of the source).
* `Cslib.Decidability.not_tm2Decidable_isLexDense_prefixGrammar`,
  `Cslib.Decidability.not_tm2Decidable_hasLexOrderTypeEta_prefixGrammar`: whether
  $(L(G), <_\ell)$ is dense, and whether its order type is $\eta$, stay undecidable as promise
  problems restricted to prefix grammars.
* `Cslib.Decidability.not_tm2Decidable_isPrefixGrammar`: whether a grammar is a prefix grammar
  is undecidable (Remark 2.1 of the source, credited to Boasson).
* `Cslib.Decidability.not_tm2Decidable_lexIsomorphic_rightLinear_prefixGrammar`: for a
  context-free prefix grammar $G$ and a right-linear prefix grammar $G'$, it is undecidable whether
  $(L(G), <_\ell)$ and $(L(G'), <_\ell)$ are isomorphic (Theorem 3.4 of the source). Without the
  restriction to prefix grammars this is proved, as
  `Cslib.Decidability.not_tm2Decidable_lexIsomorphic_rightLinear`.
* `Cslib.Decidability.not_tm2Decidable_lexIsomorphic`: it is undecidable whether the
  lexicographic orders of the languages of two context-free grammars have the same order type.
* `Cslib.Decidability.tm2Decidable_lexIsomorphic_rightLinear`: for right-linear grammars,
  isomorphism of the lexicographic orders is decidable (a result of Thomas that the source
  recalls).

Proved and moved to
`CSLibExt.TheoryOfComputation.ContextFreeLexOrderNotTm2DecidableIsLexDense`:
`Cslib.Decidability.not_tm2Decidable_isLexDense`, the undecidability of whether
$(L(G), <_\ell)$ is dense.

## References

* Z. Ésik, *An undecidable property of context-free linear orders*, *Information Processing
  Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018; read as arXiv:1004.1736v1
  (*An undecidable property of context-free languages*), <https://arxiv.org/abs/1004.1736v1>:
  Theorems 3.3 and 3.4, Remark 2.1 and the definitions of Section 2, in the numbering of that
  version.
-/

@[expose] public section

namespace Cslib.Decidability

open Cslib.Language

/-- **Isomorphism of regular lexicographic orders is decidable.** Let words over $\{0,1\}$ be lists
of booleans, $0$ being false and $1$ being true, ordered lexicographically ($<_\ell$, with $0 < 1$).
Some predicate $q$ of pairs of encoded grammars is decided by a multi-stack Turing machine and
satisfies $q(G, G') \iff (L(G), <_\ell) \cong (L(G'), <_\ell)$ for every pair of right-linear
encoded grammars $G, G'$ over $\{0,1\}$ (that is, in the right-hand side of each production, every
symbol except possibly the last one is a terminal), where $L(G)$ and $L(G')$ are the languages that
$G$ and $G'$ generate from their start nonterminals, and $\cong$ means isomorphic; its answers on
other pairs are unconstrained. Regular languages are given here by right-linear grammars.

Source: Z. Ésik, *An undecidable property of context-free linear orders*, *Information
Processing Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018; read as
arXiv:1004.1736v1 (*An undecidable property of context-free languages*),
<https://arxiv.org/abs/1004.1736v1>: Section 1, p. 2, in the numbering of that version, which
recalls the result for lexicographic orders of regular languages from W. Thomas, *On frontiers
of regular trees*, *RAIRO Theoretical Informatics and Applications* 20 (1986), pp. 371–381. The
source does not prove it. -/
public theorem_wanted tm2Decidable_lexIsomorphic_rightLinear :
    ∃ q : EncodedCFG Bool × EncodedCFG Bool → Prop, TM2Decidable q ∧
      ∀ g g' : EncodedCFG Bool, IsRightLinear g.toCFG → IsRightLinear g'.toCFG →
        (q (g, g') ↔ LexIsomorphic g.language g'.language)

end Cslib.Decidability
