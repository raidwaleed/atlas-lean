/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Init

/-!
# Rational preference relations

A rational preference relation on a set of alternatives is a complete and transitive relation
$x \succsim y$, which says that $x$ is at least as good as $y$.

* `MathlibExt.Economics.Preference`: the structure of a rational preference relation, with the
  relation and its completeness and transitivity.

## References

* J. Levin and P. Milgrom, Introduction to Choice Theory, Stanford Econ 202 notes (2004).
-/

@[expose] public section

namespace MathlibExt.Economics

/-- **A rational preference relation on a set $\alpha$ of alternatives is a relation $x \succsim y$,
which says that $x$ is at least as good as $y$, that is complete, $x \succsim y$ or $y \succsim x$
for all $x, y$, and transitive: $x \succsim y$ and $y \succsim z$ imply $x \succsim z$.**

Source: J. Levin and P. Milgrom, Introduction to Choice Theory, Stanford Econ 202 notes (2004),
Section 2, Definitions 1 and 2. -/
structure Preference (α : Type*) where
  /-- The relation $x \succsim y$: the alternative $x$ is at least as good as $y$. -/
  R : α → α → Prop
  /-- Completeness: $x \succsim y$ or $y \succsim x$ for all alternatives $x, y$. -/
  complete : ∀ x y, R x y ∨ R y x
  /-- Transitivity: $x \succsim y$ and $y \succsim z$ imply $x \succsim z$. -/
  trans : ∀ {x y z}, R x y → R y z → R x z

end MathlibExt.Economics
