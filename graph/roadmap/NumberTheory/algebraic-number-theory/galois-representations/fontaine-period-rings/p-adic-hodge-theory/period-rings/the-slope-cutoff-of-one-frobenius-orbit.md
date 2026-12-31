# The slope cutoff of one Frobenius orbit

Let $k$ be a perfect field of characteristic $p$, $W=W(k)$ and $K_0=W[1/p]$. Write $v$ for the additive valuation on $K_0$ with $v(p)=1$. Let $D$ be a finite-dimensional $K_0$-vector space with bijective Witt-Frobenius-semilinear map $\varphi$ and slope subspaces $D^\mu$.

For $0\ne x\in D$, put $e_i=\varphi^i x$ and let $r$ be the first positive integer with $e_r$ in the span of $e_0,\ldots,e_{r-1}$. Write $e_r=\sum_{i=0}^{r-1} c_i e_i$. Then $c_0\ne0$, and for every rational $\mu$,

$$
x\in D^\mu\quad\Longleftrightarrow\quad
\mu\le a_x:=\min_{0\le i<r,\ c_i\ne0}\frac{v(c_i)}{r-i}.
$$

In particular the denominator of $a_x$ in lowest terms is at most $r\le\dim_{K_0}D$. The orbit need not span $D$.

## Depends on

- [Perfect field](../../../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/perfect-field.md)
- [Teichmüller expansion of Witt vectors over a perfect ring](ring-r-and-b-dr/witt-vectors-of-a-perfect-ring.md)
- [A φ-module as a (φ, N)-module with zero monodromy](../of-phi.md)
- [Semilinear equivalences](../../../../../../Algebra/modules/semilinear-equivalences/statement.md)
- [Finite-dimensional vector space](../../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [The subspaces D^μ of a φ-module over K_0](slope-filtration-of-phi-modules.md)
- [The additive valuation of the fraction field of the Witt ring](../../frobenius-isocrystals-of-rank-one/add-valuation.md)
- [Span of a set of vectors](../../../../../../LinearAlgebra/bases-and-dimension/span.md)
- [Linearly independent family](../../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Natural number rank of a module](../../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/module-finrank.md)

## Proof depends on

- [Frobenius on a perfect field is bijective](../../../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/perfect-implies-bijective-frobenius.md)
- The Witt ring of a perfect field is a discrete valuation ring with uniformizer $p$ (Mathlib, `WittVector.isDiscreteValuationRing` and `WittVector.irreducible`).
- The Witt Frobenius and its extension to the fraction field are automorphisms (Mathlib, `WittVector.frobeniusEquiv` and `WittVector.FractionRing.frobenius`).
- [Discrete valuation rings](../../../../../../RingTheory/valuation-rings/discrete-valuation-rings/discrete-valuation-ring.md)
- [Ideals of a DVR ordered by their exponents](../../../../../../RingTheory/valuation-rings/discrete-valuation-rings/ideals-as-powers.md)
- [A linearly independent family is no larger than a finite spanning set](../../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/linear-independent-le-span.md)
- [Every vector space has a basis](../../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/existence-of-bases/exists-basis.md)
- [An additive valuation on a division ring attains infinity if and only if the argument is zero](../../frobenius-isocrystals-of-rank-one/add-valuation-eq-top-iff.md)
- [Frobenius preserves the additive valuation](../../frobenius-isocrystals-of-rank-one/add-valuation-frobenius.md)
- [Valuation of an integer power of p](../../frobenius-isocrystals-of-rank-one/add-valuation-p-zpow.md)

## Expansion

Give the coordinate at $e_i$ weight $i a_x$. In a sum of coordinates take the minimum of coefficient valuation plus weight. To prove equality of the growth rate, not just a lower bound, track the least index attaining the minimum in the formula for $a_x$. Once only indices at or above that index have minimum weight, reducing a leading $e_r$ term cannot cancel the contribution at that index.

## Sources

- The statement and argument are derived here.
