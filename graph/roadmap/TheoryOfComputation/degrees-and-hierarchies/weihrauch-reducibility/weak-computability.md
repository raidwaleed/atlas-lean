# Weak computability and the path problem for binary trees

Write $\{0,1\}^{<\mathbb N}$ for the finite binary strings. A binary tree $T$ is a
prefix-closed subset of this set. Give $T$ by its characteristic function in a
fixed computable enumeration of the strings, and give an infinite binary sequence
by its bits.

The problem $\mathrm{WKL}$ takes a tree with strings of every length and returns
any path through it, that is, any $p\in\{0,1\}^{\mathbb N}$ whose prefix of length
$n$ belongs to $T$ for every $n\in\mathbb N$.

A problem $f$ between represented spaces is *weakly computable* if
$f\le_W\mathrm{WKL}$, using ordinary Weihrauch reducibility.

## Depends on

- [Solving a multivalued problem](solving-a-multivalued-problem.md)
- [Represented space](represented-space.md)
- [Weihrauch reducibility](weihrauch-reducibility-of-problems.md)

## Proof depends on

- [Kőnig's lemma for inverse systems](../../../ComputerScience/process-calculi/csp-semantic-models/konig-s-lemma-for-inverse-systems.md)

## Sources

- [V. Brattka and G. Gherardi, *Effective choice and boundedness principles in computable analysis*][brattka2011effectivechoice], *Bull. Symbolic Logic* 17(1) (2011), 73–117. In arXiv:0905.4685v4: the WKL item on p. 6 and the discussion around Proposition 2.8 (pp. 10–11). The paper leaves the coding of trees implicit; the characteristic-function convention is fixed here.

[brattka2011effectivechoice]: https://arxiv.org/abs/0905.4685v4
