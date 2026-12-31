# Pushing out an acyclic algebra subcomplex inclusion

Let $R$ be a $q$-cofibrant commutative algebra over the sphere spectrum
and $E$ a cell $R$-module. In associative $R$-algebras let
$i:A\hookrightarrow B$ be a subcomplex inclusion in a cell algebra
which is an $E$-equivalence on underlying modules. Let $C$ be a cell
$R$-algebra and $f:A\to C$ an algebra map. Then the pushout map
$C\to B\amalg_A C$ is an $E$-equivalence. The same assertion holds
with all the algebras, cells and the pushout taken in commutative
$R$-algebras.

## Depends on

- [Equivalences, local objects and localization at a module](module-locality.md)
- [Topological models for algebras over a commutative sphere algebra](algebra-models.md)

## Proof depends on

- [Testing an algebra pushout on a free simplicial resolution](testing-an-algebra-pushout-on-a-free-simplicial-resolution.md): a reduction to tensor factors and realization for both kinds of algebras.
- [Diagram model structures and realization](../diagram-models-realization.md)
- [Relative tensor, Hom and change of scalars](../relative-modules-scalars.md)

## Expansion

Resolve $C$ under $A$ by iterating the free-under-$A$ and underlying
module adjunction. In each degree the pushout changes only the
coefficient algebra in the free extension. Apply the resolution test
with the class of module maps detected as weak equivalences by
$E\wedge_R -$.

Verify the point-set hypotheses for the cell objects: cofibrancy of
the spans and realized source as required in the test, the augmentation
equivalence, preservation under wedges and the specified smash factors,
and compatibility and homotopy invariance of realization after smashing
with $E$. In the commutative case the factor to check is the free
commutative algebra on a fixed module, not the result of applying a
symmetric power to the original equivalence.

## Sources

- A. D. Elmendorf, I. Kriz, M. A. Mandell and J. P. May,
  [*Rings, Modules, and Algebras in Stable Homotopy Theory*](https://math.uchicago.edu/~may/BOOKS/EKMM.pdf#page=175),
  Mathematical Surveys and Monographs **47**, American Mathematical Society, 1997,
  VIII, Lemma 2.8 and proof, pp. 162–163; §2 hypotheses, p. 159.
