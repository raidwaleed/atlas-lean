# Friedman–Washington theorem on the cokernel of a Haar-random p-adic integer matrix

Let $p$ be a prime, $n \ge 1$ an integer and $\mathbb Z_p$ the ring of $p$-adic integers. Let $M$ be a random $n \times n$ matrix whose entries are independent, each distributed according to the Haar probability measure of the additive group $\mathbb Z_p$. Its cokernel is the $\mathbb Z_p$-module $\operatorname{cok} M = \mathbb Z_p^n / M \mathbb Z_p^n$.

Let $G$ be a finite abelian $p$-group, let $r$ be the dimension of $G/pG$ over $\mathbb F_p$, and let $\operatorname{Aut}(G)$ be the automorphism group of $G$. If $r \le n$, then

$$
P(\operatorname{cok} M \cong G) = \frac{1}{\lvert \operatorname{Aut}(G) \rvert} \prod_{i=1}^{n} (1 - p^{-i}) \prod_{i=n-r+1}^{n} (1 - p^{-i}),
$$

where the second product is $1$ for $r = 0$. If $r > n$, this probability is $0$.

In particular, for a fixed $G$ this probability tends to $\lvert \operatorname{Aut}(G) \rvert^{-1} \prod_{i=1}^{\infty} (1 - p^{-i})$ as $n \to \infty$.

## Expansion

The cokernel is isomorphic to $G$ exactly if the columns of $M$ generate a submodule $N$ of $\mathbb Z_p^n$ with $\mathbb Z_p^n / N \cong G$. The number of these submodules is the number of surjective homomorphisms $\mathbb Z_p^n \to G$ divided by $\lvert \operatorname{Aut}(G) \rvert$. A homomorphism is surjective exactly if it is so modulo $p$, so for $r \le n$ there are $\lvert G \rvert^n \prod_{i=n-r+1}^{n} (1 - p^{-i})$ surjective ones, and none for $r > n$. For one such $N$, of index $\lvert G \rvert$, the $n$ columns all lie in $N$ with probability $\lvert G \rvert^{-n}$. Given this, they are independent and Haar distributed in $N \cong \mathbb Z_p^n$, and by Nakayama's lemma they generate $N$ exactly if they are a basis modulo $p$, which has probability $\prod_{i=1}^{n} (1 - p^{-i})$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Friedman and Washington for the distribution of the cokernel of a random matrix over the $p$-adic integers, compare the statement with it and give the place.

## Depends on

- [The ring of p-adic integers](../../../../NumberTheory/p-adic-numbers/p-adic-integers-perfections-and-tilts/p-adic-integers.md)
- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Automorphism group](../../../../GroupTheory/automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphism-group.md)

## Proof depends on

- [Order of the general linear group over a finite field](../../../../GroupTheory/linear-groups/card-general-linear-group-finite-field.md)
- [Lifting generators from the residue vector space](../../../../RingTheory/modules/nakayama-and-finite-modules/lifting-generators.md)
- [Smith normal form with a divisibility chain](../../../eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/smith-normal-form/exists-smith-normal-form-dvd-chain.md), for the freeness of a submodule of finite index
- [Uniqueness of regular left-invariant measures up to a scalar](../../../../MeasureTheory/haar-measure/existence-and-uniqueness-of-haar-measure/is-mul-left-invariant-eq-smul-of-regular.md), for the measure of a submodule of finite index and the law of a column in it

## Sources

- E. Friedman and L. C. Washington, "On the distribution of divisor class groups of curves over a finite field", in *Théorie des nombres (Quebec, PQ, 1987)*, de Gruyter, 1989, 227–239 (not read; unverified).
