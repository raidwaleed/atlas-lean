/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Span.Basic

noncomputable section

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure

-- Indices of nontrivial p-th roots for prime p.
public abbrev Idx (p : ℕ) := (ZMod p)ˣ

-- Record whether addition of the two least representatives carries.
@[expose] public def signWord {p : ℕ} (a b i : Idx p) : ℤ :=
  if ((a / i : Idx p) : ZMod p).val + ((b / i : Idx p) : ZMod p).val < p then 1 else -1

@[expose] public def code (p l : ℕ) : Submodule (ZMod l) (Idx p → ZMod l) :=
  Submodule.span (ZMod l) {w | ∃ a b : Idx p, (a : ZMod p) + b ≠ 0 ∧
    w = fun i => (signWord a b i : ZMod l)}

-- The residue used as an interpolation point in characteristic l.
@[expose] public def fourier {p l : ℕ} [NeZero p] {k : Type*} [Field k]
    [Algebra (ZMod l) k] (ξ : k) (e : code p l) : k :=
  ∑ i : Idx p, algebraMap (ZMod l) k (e.val i) * ξ ^ (i : ZMod p).val

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure
