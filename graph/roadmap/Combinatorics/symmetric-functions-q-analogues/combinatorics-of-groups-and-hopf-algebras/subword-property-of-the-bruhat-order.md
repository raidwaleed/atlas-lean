# Subword property of the Bruhat order

Let $(W, S)$ be a [Coxeter system](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/coxeter-system.md), where $S$ is the set of simple reflections, let $\ell$ be the [length](../../../GroupTheory/presentations-and-decision-problems/products-extensions-and-words-in-presented-group/coxeter-length/minimum-word-length.md) on $W$, and let $T = \{w s w^{-1} : w \in W, s \in S\}$ be the set of reflections. The Bruhat order on $W$ is defined by: $u \le w$ if there are an integer $m \ge 0$ and elements $u = u_0, u_1, \dots, u_m = w$ of $W$ such that, for $1 \le i \le m$, $u_i = u_{i-1} t_i$ for some $t_i \in T$ and $\ell(u_{i-1}) < \ell(u_i)$.

Let $w \in W$, and let $w = s_1 s_2 \cdots s_q$ with $s_i \in S$ and $q = \ell(w)$ be a reduced expression of $w$. For every $u \in W$, $u \le w$ if and only if there are indices $1 \le i_1 < i_2 < \cdots < i_r \le q$ with $r = \ell(u)$ and

$$u = s_{i_1} s_{i_2} \cdots s_{i_r},$$

where the empty product, for $r = 0$, is the identity. In particular, whether $w$ has such a subexpression for $u$ does not depend on the chosen reduced expression of $w$.

## Expansion

If $\ell(wt) < \ell(w)$ for a reflection $t$, the strong exchange condition gives an expression of $wt$ by leaving out one letter of $s_1 \cdots s_q$, and the deletion condition makes it reduced by leaving out more. Repeating this along a chain from $w$ down to $u$ gives a reduced subexpression for $u$. For the converse one shows first, again with strong exchange, that $x \le y$ and $s \in S$ imply $xs \le y$ or $xs \le ys$. Then induction on $q$ shows that every element that is a product of a subexpression of $s_1 \cdots s_q$ lies below $w$: a subexpression that does not use $s_q$ is one of $w s_q \le w$, and for one that uses it the remark is applied with $s = s_q$ and $y = w s_q$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Björner and Brenti's book for the subword property of the Bruhat order, compare the statement and the definition of the order with it and give the place.

## Depends on

- [Coxeter matrix, Coxeter group and Coxeter system](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/coxeter-system.md)
- [Minimum word length in the simple reflections](../../../GroupTheory/presentations-and-decision-problems/products-extensions-and-words-in-presented-group/coxeter-length/minimum-word-length.md)

## Proof depends on

- [Strong exchange and deletion conditions for Coxeter groups](../../../Geometry/geometric-group-theory/cat-0-groups/coxeter-groups-and-buildings/coxeter-strong-exchange-and-deletion-conditions.md)
- [Length after multiplying by a simple reflection](../../../GroupTheory/presentations-and-decision-problems/products-extensions-and-words-in-presented-group/coxeter-length/one-step-length-change.md)

## Sources

- A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Graduate Texts in Mathematics 231, Springer, 2005 (not read; unverified).
