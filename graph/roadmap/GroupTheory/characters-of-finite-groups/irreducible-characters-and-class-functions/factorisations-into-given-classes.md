# Character formula for the number of factorisations into elements of given conjugacy classes

Let $G$ be a finite group, let $r \ge 1$ be an integer, and let $C_1, \dots, C_r$ be [conjugacy classes](../burnside-s-p-a-q-b-theorem/conj-class.md) of $G$, which need not be different. Let $z \in G$. Let $\operatorname{Irr}(G)$ be the set of the [characters](../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md) of the irreducible finite-dimensional complex representations of $G$, and write $\chi(C_i)$ for the value of a character $\chi$ at the elements of $C_i$.

Then the number of tuples $(x_1, \dots, x_r)$ with $x_i \in C_i$ for all $i$ and $x_1 x_2 \cdots x_r = z$ is equal to

$$\frac{|C_1| \cdots |C_r|}{|G|} \sum_{\chi \in \operatorname{Irr}(G)} \frac{\chi(C_1) \cdots \chi(C_r) \, \overline{\chi(z)}}{\chi(1)^{r-1}}.$$

## Expansion

In the group algebra $\mathbb{C}[G]$ let $a$ be the product of the class sums of $C_1, \dots, C_r$, in this order. The number $N$ of the tuples is the coefficient of $z$ in $a$, that is, the coefficient of $1$ in $az^{-1}$. An element of $\mathbb{C}[G]$ acts on $\mathbb{C}[G]$ by left multiplication with a trace that is $|G|$ times its coefficient of $1$. So the trace of $az^{-1}$ is $|G| N$. On the other hand, $\mathbb{C}[G]$ is the direct sum of the irreducible representations, each with a multiplicity equal to its degree. On an irreducible representation with character $\chi$ the class sum of $C_i$ acts as the number $|C_i| \chi(C_i) / \chi(1)$, by Schur's lemma, and the trace of $z^{-1}$ is $\overline{\chi(z)}$. The comparison of the two values of the trace gives the formula. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Isaacs's book for the number of solutions of a product equation in given conjugacy classes, compare the statement with it and give the place.

## Depends on

- [Conjugacy class](../burnside-s-p-a-q-b-theorem/conj-class.md)
- [Character of a representation](../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md)
- [Characters are class functions](character-is-class-function.md), for the values $\chi(C_i)$

## Proof depends on

- [Class sum of a finite subset](../burnside-s-p-a-q-b-theorem/class-sum.md)
- [Class sums of conjugacy classes are central](../burnside-s-p-a-q-b-theorem/class-sum-carrier-central.md)
- [Schur's lemma for central elements of the group algebra](../burnside-s-p-a-q-b-theorem/exists-scalar-of-central.md)
- [Trace formula for central scalars](../burnside-s-p-a-q-b-theorem/central-scalar-trace.md)
- [Decomposition of the regular representation of a finite group](../../../RepresentationTheory/finite-group-representations/schur-s-lemma-and-multiplicities/regular-representation-decomposition.md)
- [Character values at inverses are complex conjugates](../../../RepresentationTheory/finite-group-representations/characters-of-representations/char-inv-eq-conj.md)

## Related topics

- [Burnside–Frobenius character formula for simple and double Hurwitz numbers](../../../AlgebraicGeometry/algebraic-curves/stable-curves-and-their-moduli/moduli-of-curves/hurwitz-and-topological-recursion/burnside-frobenius-character-formula-for-hurwitz-numbers.md)

## Sources

- W. Burnside, *Theory of Groups of Finite Order*, second edition, Cambridge University Press, 1911 (not read; unverified).
- I. Martin Isaacs, *Character Theory of Finite Groups*, Pure and Applied Mathematics 69, Academic Press, 1976 (not read; unverified).
