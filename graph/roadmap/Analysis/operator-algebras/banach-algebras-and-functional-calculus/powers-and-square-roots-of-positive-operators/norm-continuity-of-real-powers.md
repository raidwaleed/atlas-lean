# Real powers of positive invertible elements are norm-continuous

Let $A$ be a complete normed ring with unit that is also a normed real algebra, with a norm-continuous involution
$a \mapsto a^*$, ordered so that $a \le b$ exactly when $b - a$ is a finite sum of elements of the form $c^* c$. Suppose
that every self-adjoint element of $A$ has a continuous functional calculus by the continuous real functions on its real
spectrum, that this calculus preserves norms, the norm of a function being its sup norm on the spectrum (zero if the
spectrum is empty), and that the real spectrum of every nonnegative element lies in $[0, \infty)$. Unital C⋆-algebras
satisfy these hypotheses.

If $a \in A$ is [strictly positive](../../../../Algebra/ordered-algebraic-structures/ordered-rings-and-fields/strict-positivity-as-a-nonnegative-unit/statement.md),
that is, $0 \le a$ and $a$ is invertible, then its real spectrum lies in $(0, \infty)$, and for a real number $r$ the
power $a^r$ is the element that this calculus assigns to $a$ and the function $t \mapsto t^r$. For every real number
$r$, the map $a \mapsto a^r$ is norm-continuous on the set of strictly positive elements of $A$. The case $r = -1/2$ is
the norm continuity of $a \mapsto a^{-1/2}$ on this set.

## Sources

- The Mathlib Community, *Mathlib*, [`CFC.continuousOn_rpow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/ContinuousFunctionalCalculus/Rpow/Isometric.lean#L88 "CFC.continuousOn_rpow").
