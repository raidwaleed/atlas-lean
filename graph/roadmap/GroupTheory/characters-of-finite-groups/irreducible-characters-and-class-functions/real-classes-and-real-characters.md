# Real conjugacy classes and real-valued irreducible characters of a finite group

Let $G$ be a finite group. A [conjugacy class](../burnside-s-p-a-q-b-theorem/conj-class.md) $C$ of $G$ is called *real* if $g^{-1} \in C$ for every $g \in C$. An irreducible character of $G$ is the [character](../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md) of an irreducible finite-dimensional complex representation of $G$, and it is called real-valued if all its values are real numbers.

The number of real conjugacy classes of $G$ is equal to the number of irreducible characters of $G$ that are real-valued.

## Expansion

Let $\chi_1, \dots, \chi_k$ be the irreducible characters of $G$ and let $g_1, \dots, g_k$ be representatives of the conjugacy classes. The matrix $X = (\chi_i(g_j))$ is square, and it is invertible because the irreducible characters are linearly independent. Complex conjugation permutes the irreducible characters, so the complex conjugate matrix $\overline{X}$ is $PX$ with a permutation matrix $P$. Since $\overline{\chi(g)} = \chi(g^{-1})$, and inversion permutes the conjugacy classes, $\overline{X}$ is also $XQ$ with a permutation matrix $Q$. So $P = XQX^{-1}$, and $P$ and $Q$ have the same trace. The trace of $P$ is the number of the characters $\chi_i$ with $\overline{\chi_i} = \chi_i$, and the trace of $Q$ is the number of real classes. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Isaacs's book for the number of real classes and of real-valued irreducible characters, compare the statement with it and give the place.

## Depends on

- [Conjugacy class](../burnside-s-p-a-q-b-theorem/conj-class.md)
- [Character of a representation](../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md)

## Proof depends on

- [Number of irreducible characters](card-irr-characters-eq-card-conj-classes.md)
- [Irreducible characters are linearly independent](linear-independent-irr-characters.md)
- [Characters are class functions](character-is-class-function.md)
- [Character values at inverses are complex conjugates](../../../RepresentationTheory/finite-group-representations/characters-of-representations/char-inv-eq-conj.md)
- [Character of the dual representation](../../../RepresentationTheory/finite-group-representations/characters-of-representations/char-dual-eq-conj.md)
- [Character criterion for irreducibility](../../../RepresentationTheory/finite-group-representations/characters-of-representations/irreducible-iff-class-inner-product-self.md)

## Related topics

- [A complex representation is self-dual exactly when its character is real](../../../RepresentationTheory/finite-group-representations/characters-of-representations/self-dual-iff-real-character.md)

## Sources

- I. Martin Isaacs, *Character Theory of Finite Groups*, Pure and Applied Mathematics 69, Academic Press, 1976 (not read; unverified).
