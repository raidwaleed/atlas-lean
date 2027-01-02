# Terms form the free algebra of a signature

Let $\Sigma$ be a set of operators, each operator $\sigma$ with an arity $\mathrm{ar}(\sigma) \in \mathbb{N}$. A
$\Sigma$-algebra is a set $Z$ with a function $\sigma^Z \colon Z^{\mathrm{ar}(\sigma)} \to Z$ for each operator
$\sigma$. A homomorphism from a $\Sigma$-algebra $Z$ to a $\Sigma$-algebra $Z'$ is a function $\varphi \colon Z \to Z'$
with $\varphi(\sigma^Z(z_1, \dots, z_n)) = \sigma^{Z'}(\varphi(z_1), \dots, \varphi(z_n))$ for every operator $\sigma$ of
arity $n$ and all $z_1, \dots, z_n \in Z$.

Let $X$ be a set, and let $TX$ be the set of
[terms](../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md)
over $X$ of the language whose function symbols are the operators and which has no relation symbols. It is a
$\Sigma$-algebra by formation of terms: $\sigma^{TX}(t_1, \dots, t_n)$ is the term $\sigma(t_1, \dots, t_n)$.

Then $TX$ is the **free $\Sigma$-algebra** on $X$: for every $\Sigma$-algebra $Z$ and every function
$g \colon X \to Z$ there is exactly one homomorphism $g^* \colon TX \to Z$ with $g^*(x) = g(x)$ for every $x \in X$. It
sends a term $t$ to the
[value](../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/evaluation-of-first-order-terms.md)
of $t$ in $Z$ when each variable $x$ has the value $g(x)$.

## Depends on

- [Terms of a first-order language](../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md)
- [Evaluation of terms in a structure](../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/evaluation-of-first-order-terms.md)

## Proof depends on

- [Homomorphisms commute with the values of terms](../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/homomorphisms-commute-with-term-values.md)

## Sources

- D. Turi and G. Plotkin, "Towards a mathematical operational semantics", LICS 1997, 280–291,
  [doi:10.1109/LICS.1997.614955](https://doi.org/10.1109/LICS.1997.614955), read in G. Plotkin's copy on
  30 December 2026: Section 2, (7) and the paragraph after it (the free monad of a signature on sets, whose value at
  $X$ is the set of terms), and Section 1, (1) ($\Sigma$-algebras).
