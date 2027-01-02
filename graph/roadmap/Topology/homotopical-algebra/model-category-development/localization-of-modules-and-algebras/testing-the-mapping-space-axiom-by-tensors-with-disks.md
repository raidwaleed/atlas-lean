# Testing the mapping space axiom by tensors with disks

Let $\mathcal C$ be a space-enriched category with a model structure
on its underlying category. Write $\mathcal C(B,X)$ for a mapping
space. Suppose there are tensors by the spaces in the maps

$$
b_n:\partial D^n\hookrightarrow D^n,\qquad
j_n:\{0\}\times D^n\hookrightarrow [0,1]\times D^n
\qquad(n\ge0),
$$

including the empty boundary for $n=0$. Thus maps $K\otimes B\to X$
correspond naturally to continuous maps $K\to\mathcal C(B,X)$.
For $k:K\to L$ among these maps and $i:A\to B$, put

$$
k\mathbin{\square} i:
(L\otimes A)\amalg_{K\otimes A}(K\otimes B)\longrightarrow L\otimes B,
$$

using the pushout of the two induced maps from $K\otimes A$.
Call a model cofibration or fibration trivial if it is also a model
weak equivalence. The following conditions are equivalent.

1. For each cofibration $i$ and fibration $p:X\to Y$, the map
   $h\mapsto(hi,ph)$ from $\mathcal C(B,X)$ to
   $\mathcal C(A,X)\times_{\mathcal C(A,Y)}\mathcal C(B,Y)$ is a Serre
   fibration, and is a weak homotopy equivalence if either $i$ or $p$
   is trivial.
2. For every cofibration $i$ and every $n\ge0$, $j_n\mathbin{\square}i$
   is a trivial cofibration and $b_n\mathbin{\square}i$ is a cofibration.
   The latter is trivial whenever $i$ is trivial.

No tensor by a general space is required for this equivalence.

## Depends on

- [Lifting and factorization for three map classes](../model-category-structures/lifting-and-factorization-for-three-map-classes.md)
- [Categories enriched in a monoidal category: definition](../../../../CategoryTheory/enriched-categories/categories-enriched-in-a-monoidal-category/statement.md)
- [Underlying ordinary category of an enriched category](../../../../CategoryTheory/enriched-categories/development-route/underlying-category.md)
- [The disk and its boundary as a pair](../../../not-yet-classified/disk-boundary/disk-boundary-pair.md)
- [Continuous map between topological spaces](../../../topological-spaces/continuous-map.md)
- [Serre fibrations](../../../algebraic-topology/homotopy-theory/serre-fibration.md)
- [Weak homotopy equivalence: a map f: X → Y inducing isomorphisms π_n(X, x_0) → π_n(Y, f(x_0)) for all n ≥ 0 and all basepoints x_0](../../../algebraic-topology/homotopy-theory/higher-homotopy-groups/weak-homotopy-equivalence.md)
- [Existence of a pullback](../../../../CategoryTheory/limits-and-colimits/shapes-of-limits/pullbacks-pushouts-and-cartesian-squares/pullbacks-of-cospans/existence-of-a-pullback.md): for the mapping space and, in the opposite category, the pushout.

## Proof depends on

- [Disk boundary tests for the fibers of a Serre fibration](disk-boundary-tests-for-the-fibers-of-a-serre-fibration.md)
- [A diagonal in every commutative square](../../../../CategoryTheory/morphism-and-object-properties/lifting-properties-and-factorization-systems/the-lifting-property-for-two-arrows/definition.md)
- [A lift makes an arrow a retract of its first factor](../../../../CategoryTheory/morphism-and-object-properties/lifting-properties-and-factorization-systems/weak-factorization-systems-and-the-retract-argum/retract-of-the-first-factor.md)

## Expansion

The two families of disks play different roles. The cylinder tests
alone detect the Serre lifting condition. The boundary tests handle
the two ways the mapping space map must also be a weak equivalence.

## Sources

The argument is derived here.
