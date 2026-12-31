# For a family of bounded linear operators on a normed space with unbounded operator norms, each set where the pointwise supremum exceeds a given level is open and dense

Let $X$ be a normed space over $\mathbb R$ or $\mathbb C$, let $Y$ be a normed space over the same field, and let $\mathcal T$ be a family of [bounded linear operators](../bounded-linear-operator.md) $X\to Y$ whose operator norms $\|T\|$, $T\in\mathcal T$, have no finite upper bound. For a real number $k\ge0$ put

$$
U_k=\Bigl\{x\in X:\ \sup_{T\in\mathcal T}\|Tx\|>k\Bigr\},
$$

where the supremum is taken in $[0,+\infty]$. A vector $x$ lies in $U_k$ exactly when $\|Tx\|>k$ for some $T\in\mathcal T$.

**Lemma.** Each $U_k$ is open and dense in $X$.

The hypothesis forces $\mathcal T$ to be nonempty and $X\neq\{0\}$. Completeness of $X$ is not needed.

## Proof sketch

Each $T\in\mathcal T$ is continuous, so $U_k$ is a union of open sets $\{x:\|Tx\|>k\}$. For density, let $a\in X$ and $r>0$, and suppose that $a\notin U_k$. Choose $T\in\mathcal T$ with $\|T\|>2k/r$ and then $u\in X$ with $\|u\|<1$ and $\|Tu\|>2k/r$. The point $a+ru$ lies in the open ball of radius $r$ about $a$, and $\|T(a+ru)\|\ge r\|Tu\|-\|Ta\|>2k-k=k$.

## Sources

- Derived here.
