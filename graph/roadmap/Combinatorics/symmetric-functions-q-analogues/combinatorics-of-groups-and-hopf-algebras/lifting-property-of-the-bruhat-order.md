# Lifting property of the Bruhat order

Let $(W, S)$ be a [Coxeter system](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/coxeter-system.md), where $S$ is the set of simple reflections, let $\ell$ be the [length](../../../GroupTheory/presentations-and-decision-problems/products-extensions-and-words-in-presented-group/coxeter-length/minimum-word-length.md) on $W$, and let $T = \{w s w^{-1} : w \in W, s \in S\}$ be the set of reflections. The Bruhat order on $W$ is defined by: $u \le w$ if there are an integer $m \ge 0$ and elements $u = u_0, u_1, \dots, u_m = w$ of $W$ such that, for $1 \le i \le m$, $u_i = u_{i-1} t_i$ for some $t_i \in T$ and $\ell(u_{i-1}) < \ell(u_i)$.

Let $u, w \in W$ with $u \le w$, and let $s \in S$ with $\ell(ws) < \ell(w)$ and $\ell(us) > \ell(u)$. Then

$$u \le ws \quad\text{and}\quad us \le w.$$

By taking inverses, $u \le w$, $\ell(sw) < \ell(w)$ and $\ell(su) > \ell(u)$ imply $u \le sw$ and $su \le w$.

## Expansion

Since $\ell(ws) < \ell(w)$, there is a reduced expression $w = s_1 \cdots s_q$ with $s_q = s$. By the subword property, $u$ has a reduced expression that is a subexpression of it. This subexpression does not use the last letter, because $\ell(us) > \ell(u)$. So it is a subexpression of the reduced expression $s_1 \cdots s_{q-1}$ of $ws$, which gives $u \le ws$, and adding the last letter to it gives a reduced expression of $us$ inside that of $w$, which gives $us \le w$. For the last sentence, note that $u \le w$ implies $u^{-1} \le w^{-1}$, because $(ut)^{-1} = u^{-1}(u t u^{-1})$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Björner and Brenti's book for the lifting property of the Bruhat order, compare the statement with it, the side on which $s$ is multiplied included, and give the place.

## Depends on

- [Coxeter matrix, Coxeter group and Coxeter system](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/coxeter-system.md)
- [Minimum word length in the simple reflections](../../../GroupTheory/presentations-and-decision-problems/products-extensions-and-words-in-presented-group/coxeter-length/minimum-word-length.md)

## Proof depends on

- [Subword property of the Bruhat order](subword-property-of-the-bruhat-order.md)
- [Length after multiplying by a simple reflection](../../../GroupTheory/presentations-and-decision-problems/products-extensions-and-words-in-presented-group/coxeter-length/one-step-length-change.md)

## Sources

- A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Graduate Texts in Mathematics 231, Springer, 2005 (not read; unverified).
