# Fleischer's lemma on subdirect products of two algebras

Let $\mathcal V$ be a [variety](../../../algebraic-identities/undecidable-properties-of-finite-algebras/varieties-of-algebras.md) of algebras of a finite type that is congruence-permutable: for every $E \in \mathcal V$ and any two [congruences](../../../algebraic-identities/undecidable-properties-of-finite-algebras/congruences-of-an-algebra.md) $\theta, \psi$ of $E$ one has $\theta \circ \psi = \psi \circ \theta$, where $\theta \circ \psi$ is the set of all pairs $(x, z)$ for which there is a $y \in E$ with $(x, y) \in \theta$ and $(y, z) \in \psi$.

Let $A, B \in \mathcal V$, and let $C \subseteq A \times B$ be a [subdirect product](../../../algebraic-identities/undecidable-properties-of-finite-algebras/subdirect-products-of-algebras.md) of $A$ and $B$: a subalgebra of $A \times B$ that the two projections map onto $A$ and onto $B$. Then there are an algebra $D \in \mathcal V$ and surjective homomorphisms $\alpha \colon A \to D$ and $\beta \colon B \to D$ with

$$C = \{ (a, b) \in A \times B : \alpha(a) = \beta(b) \}.$$

## Expansion

Let $\theta$ and $\psi$ be the kernels of the projections of $C$ to $A$ and to $B$, so $(a, b)$ and $(a', b')$ are related by $\theta$ if $a = a'$, and by $\psi$ if $b = b'$. Since $\theta$ and $\psi$ permute, $\rho = \theta \circ \psi$ is a congruence of $C$, and it contains $\theta$ and $\psi$. Put $D = C / \rho$. The natural map from $C$ to $D$ factors through the projections, and this gives the surjective homomorphisms $\alpha$ and $\beta$, with $\alpha(a) = (a, b) / \rho = \beta(b)$ for $(a, b) \in C$. Conversely, let $a \in A$ and $b \in B$ with $\alpha(a) = \beta(b)$. There are $b_1 \in B$ and $a_1 \in A$ with $(a, b_1), (a_1, b) \in C$, and these two pairs are related by $\rho$. So some element of $C$ has the first coordinate $a$ and the second coordinate $b$, that is, $(a, b) \in C$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Fleischer's note for the description of the subdirect products of two algebras, compare the statement and its assumption on the congruences with it and give the place.

## Depends on

- [Varieties of algebras](../../../algebraic-identities/undecidable-properties-of-finite-algebras/varieties-of-algebras.md)
- [Congruences of an algebra](../../../algebraic-identities/undecidable-properties-of-finite-algebras/congruences-of-an-algebra.md)
- [Subdirect products of algebras](../../../algebraic-identities/undecidable-properties-of-finite-algebras/subdirect-products-of-algebras.md)
- [Direct products of algebras](../../../algebraic-identities/undecidable-properties-of-finite-algebras/direct-products-of-algebras.md)

## Proof depends on

- [Quotient algebras](../../../algebraic-identities/undecidable-properties-of-finite-algebras/quotient-algebras.md)
- [Identities are preserved by isomorphic copies, subalgebras, homomorphic images and direct products](../../../algebraic-identities/undecidable-properties-of-finite-algebras/identities-are-preserved-by-class-operators.md)

## Sources

- I. Fleischer, A note on subdirect products, *Acta Mathematica Academiae Scientiarum Hungaricae* 6 (1955), 463–465 (not read; unverified).
- S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in Mathematics 78, Springer, 1981 (not read; unverified).
