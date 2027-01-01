# Total mass of the point atoms

Let $\mu$ be a finite positive measure on a measurable space $X$ in which every
singleton is measurable. Write $m_x=\mu(\{x\})$ and $A=\{x\in X:m_x>0\}$.
Then $A$ is at most countable and

$$
\sum_{x\in A}m_x=\mu(A)\le\mu(X),\qquad
\sum_{x\in A}m_x^2\le\mu(X)^2.
$$

If $A$ is empty, both sums are $0$.

See [Measure](measure.md) for the definition of a measure.

## Remarks

The source's claims beyond the statement above. Only atoms
consisting of a single point are counted here. These remarks are not part of the formal
statement.

## Proof sketch

Let $n\ge1$ be an integer. By [finite additivity](measure-bi-union-finset.md) and
[monotonicity](measure-mono.md), a finite set of points of mass at least $1/n$ has at most
$n\mu(X)$ elements, so the set of all such points is finite. The set $A$ is the union of these
sets over $n\ge1$, hence at most countable. Countable additivity, applied to the singletons
$\{x\}$ with $x\in A$, gives $\sum_{x\in A}m_x=\mu(A)$, also when $A$ is empty, and monotonicity
gives $\mu(A)\le\mu(X)$ and $m_x\le\mu(X)$. Therefore

$$
\sum_{x\in A}m_x^2\le\mu(X)\sum_{x\in A}m_x=\mu(X)\mu(A)\le\mu(X)^2.
$$

## Sources

Derived from finite and countable additivity and monotonicity of a measure.
