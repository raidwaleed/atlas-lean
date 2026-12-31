/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MATRIX COVER with a positive definite matrix belongs to NP

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), p. 282, problem [MS13] MATRIX COVER (comment:
"NP-complete in the strong sense and remains so if A is required to be positive definite.";
credited there to Garey and Johnson, unpublished; transformation from MAX CUT), with the
comparison `≤ K` of the parent module `MatrixCoverWanted` (see its docstring).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MatrixCoverPositiveDefiniteDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MatrixCoverPositiveDefinite

open MetaMathlibExt.Complexity.NPComplete.MatrixCover (MatrixCoverInstance MatrixCoverFeasible)

/-!
# MATRIX COVER with a positive definite matrix belongs to NP

MATRIX COVER ([MS13], `MatrixCoverWanted`) restricted to positive definite matrices.
INSTANCE: an `n × n` matrix `A = (a i j)` with nonnegative integer entries that is positive
definite, and an integer `K`. QUESTION: is there a function `f : {1, ..., n} → {-1, +1}` such
that `∑_{1 ≤ i, j ≤ n} a i j * f i * f j ≤ K`?

The instance and the question (with the comparison `≤`, as in `MatrixCoverWanted`) are those of
the parent; only the restriction is new, in `WellFormed`: `A`, read as a real matrix, is
positive definite in Mathlib's sense (`Matrix.PosDef`), i.e. symmetric with `xᵀ A x > 0` for
every nonzero real vector `x`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states membership in `Cslib.Complexity.NP`. The other half of NP-completeness, a
polynomial-time many-one reduction from SAT, is proved in
`CSLibExt.Complexity.NPComplete.MatrixCoverPositiveDefiniteHardness`.
-/

/-- **MATRIX COVER with a positive definite matrix belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted matrixCoverPositiveDefinite_mem_NP :
    matrixCoverPositiveDefiniteDec ∈ Cslib.Complexity.NP

end MetaMathlibExt.Complexity.NPComplete.MatrixCoverPositiveDefinite
