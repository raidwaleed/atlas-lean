# Completion of unimodular rows over a commutative ring

Let $R$ be a nonzero commutative ring, let $n \ge 1$ and let $(a_1, \dots, a_n) \in R^n$ be a unimodular row, that is, there are $b_1, \dots, b_n \in R$ with $a_1 b_1 + \dots + a_n b_n = 1$. Let

$$P = \{(x_1, \dots, x_n) \in R^n : a_1 x_1 + \dots + a_n x_n = 0\}.$$

Then $P \oplus R \cong R^n$, so $P$ is [stably free](../../stably-free-modules/adding-a-finite-free-summand-to-obtain-a-free-mo.md). Moreover, $P$ is a [free](../../../../LinearAlgebra/bases-and-dimension/free-module.md) $R$-module if and only if there is an invertible $n \times n$ matrix over $R$ with first row $(a_1, \dots, a_n)$.

## Expansion

Let $a : R^n \to R$ be the linear map $x \mapsto a_1 x_1 + \dots + a_n x_n$. It takes the value $1$ at $b = (b_1, \dots, b_n)$, so $R^n = P \oplus R b$. If $M$ is an invertible matrix with first row $(a_1, \dots, a_n)$, then $M$ maps $P$ onto the set of vectors with first coordinate $0$, which is free. Conversely, suppose that $P$ is free. Then it has a basis with $n - 1$ elements. The matrix $N$ with the columns $b$ and the elements of this basis is invertible, and $(a_1, \dots, a_n) N = (1, 0, \dots, 0)$. So $(a_1, \dots, a_n)$ is the first row of $N^{-1}$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Lam's book for the criterion that a unimodular row is completable to an invertible matrix, compare the statement with it and give the place.

## Depends on

- [Adding a finite free summand to obtain a free module](../../stably-free-modules/adding-a-finite-free-summand-to-obtain-a-free-mo.md)
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)

## Proof depends on

- [Nonzero commutative rings have invariant basis number](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/invariant-basis-number-of-nontrivial-of.md)

## Sources

- T. Y. Lam, *Serre's Problem on Projective Modules*, Springer Monographs in Mathematics, Springer, 2006 (not read; unverified).
