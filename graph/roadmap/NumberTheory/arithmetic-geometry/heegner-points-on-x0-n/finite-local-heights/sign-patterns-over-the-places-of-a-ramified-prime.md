# Sign patterns over the places of a ramified prime

Let $K$ be imaginary quadratic of odd discriminant $D$, $C$ its ideal class group, $H$ its Hilbert class field and $R$ the primes dividing $D$. Fix $p\in R$, put $P=[\mathfrak p]$ for the prime over $p$ and let $f$ be its order in $C$. Label the places $v$ of $H$ over $p$ by classes $x_v\bmod\langle P\rangle$ using a fixed reference place. For $T\subseteq R$ put $d(T)=\prod_{\ell\in T}[\mathfrak l]$, where $\mathfrak l$ lies over $\ell$.

Fix $y\in C^2$, choose $x_0\in C$ with $x_0^2=y$, and let $p\in S\subseteq R$. Prescribe membership in $T$ at every prime in $R\setminus S$. For a representative $x_v$ let $m_v$ count the subsets $T$ obeying these prescriptions and satisfying $x_v=x_0d(T)$. This count is independent of the representative. It is zero unless $x_v^2=y$, and

$$f\sum_{v\mid p}m_v=2^{|S|}.$$

For a representative with $x_v^2=y$, the two candidates before imposing the prescriptions are complementary, corresponding to the two choices of overall sign when membership is recorded by a minus sign.

## Depends on

- [Ramified prime classes and complementary subsets](ramified-prime-classes-and-complementary-subsets.md)
- [Places over a ramified prime in the Hilbert class field](places-over-a-ramified-prime-in-the-hilbert-class-field.md)
- [Quotient group by a normal subgroup](../../../../GroupTheory/group-basics/quotient-group.md)
- [Cyclic subgroup](../../../../GroupTheory/group-basics/cyclic-subgroup.md)
- [Order of an element of a group](../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Galois group of a ring class field](../../../algebraic-number-theory/adeles-class-field-theory/ring-class-fields/ring-class-field-galois-group.md): use the ideal class group for $\mathcal O=\mathcal O_K$.
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)

## Proof depends on

- [Number of functions agreeing with a given one on a set](../../../../Combinatorics/elementary-enumeration/functions-with-prescribed-values/card-filter-univ-eq-on.md)
- [Counting a finite set by its fibers](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/card-eq-sum-card-fiberwise.md)
- [Equality criterion for left cosets of a subgroup](../../../../GroupTheory/group-basics/left-coset-equality-criterion.md)
- [Lagrange's theorem: the order of a group is the number of cosets of a subgroup times its order](../../../../GroupTheory/group-basics/lagrange-theorem.md)

## Expansion

All classes with square $y$ are $x_0$ times the classes of square one. Each such class has exactly the two complementary labels from the ramified prime classes. Toggling membership of $p$ takes a label for $x_v$ to one for $Px_v$ and preserves all prescriptions. It is its own inverse. These are all the possible representatives since $P^2=1$, also when $P=1$.

Count the admissible subsets first without fixing a representative: the $|S|$ free membership bits give $2^{|S|}$ choices. Group them by their exact image $x_0d(T)$ and then by its coset modulo $\langle P\rangle$. In the coset of $v$ each of the $f$ distinct representatives contributes $m_v$. This also handles $S=R$, when neither of the complementary labels is ruled out.

## Sources

- The argument is derived here.
