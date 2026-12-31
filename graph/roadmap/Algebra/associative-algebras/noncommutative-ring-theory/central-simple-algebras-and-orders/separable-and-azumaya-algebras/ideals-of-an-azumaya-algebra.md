# Two-sided ideals of an Azumaya algebra over a commutative ring

Let $R$ be a commutative ring and let $A$ be an Azumaya algebra over $R$: an associative $R$-algebra with identity that is a [finitely generated](../../../../../RingTheory/modules/finitely-generated-module.md) [projective](../../../../modules/finite-presentations-of-modules/projective-modules-and-the-canonical-free-cover.md) $R$-module, on which only $0 \in R$ acts as zero, and for which the homomorphism

$$A \otimes_R A^{\mathrm{op}} \to \operatorname{End}_R(A), \qquad a \otimes b \mapsto (x \mapsto axb),$$

is an isomorphism. Then the map $R \to A$, $r \mapsto r \cdot 1_A$, is injective, and its image, with which $R$ is identified, is the centre of $A$. The maps

$$I \mapsto IA, \qquad J \mapsto J \cap R$$

are inclusion-preserving bijections, inverse to each other, between the ideals $I$ of $R$ and the two-sided ideals $J$ of $A$.

## Expansion

Since $A$ is finitely generated and projective, there are $x_1, \dots, x_n \in A$ and $R$-linear maps $f_1, \dots, f_n : A \to R$ with $x = \sum_i f_i(x) x_i$ for all $x \in A$. A two-sided ideal $J$ is mapped into itself by every $R$-linear endomorphism of $A$, because every such endomorphism is a sum of maps $x \mapsto axb$. For $j \in J$ this applies to $x \mapsto f_i(x) 1_A$, so $f_i(j) \in J \cap R$ and $j = \sum_i f_i(j) x_i \in (J \cap R) A$. The trace ideal of a finitely generated projective module on which only $0$ acts as zero is $R$, so there are $y_l \in A$ and $R$-linear maps $g_l : A \to R$ with $\sum_l g_l(y_l) = 1$. If $r \in IA \cap R$, then $r y_l \in IA$ and $r = \sum_l g_l(r y_l) \in I$. A central element $z$ of $A$ commutes, by multiplication, with all $R$-linear endomorphisms of $A$, and the same elements $y_l$ and maps $g_l$ show that $z = \sum_l g_l(z y_l)$ lies in $R$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Auslander and Goldman for the correspondence between the two-sided ideals of a central separable algebra and the ideals of its centre, compare the statement and the definition with it and give the place.

## Depends on

- [Finitely generated module](../../../../../RingTheory/modules/finitely-generated-module.md)
- [Projectivity via a section of the canonical free cover](../../../../modules/finite-presentations-of-modules/projective-modules-and-the-canonical-free-cover.md)

## Proof depends on

- [Trace ideal of a module](../../../../../RingTheory/modules/nakayama-and-finite-modules/trace-ideals-and-central-endomorphisms/trace-ideal-of-a-module.md)
- [Cayley–Hamilton with coefficients in powers of an ideal](../../../../../RingTheory/modules/nakayama-and-finite-modules/ideal-controlled-annihilating-polynomial.md)

## Sources

- M. Auslander and O. Goldman, The Brauer group of a commutative ring, *Transactions of the American Mathematical Society* 97 (1960), 367–409 (not read; unverified).
- F. DeMeyer and E. Ingraham, *Separable Algebras over Commutative Rings*, Lecture Notes in Mathematics 181, Springer, 1971 (not read; unverified).
