# An existential ring formula for the valuation ring in Dittmann’s construction

Let $p$ be a prime and $M$ a [field](../../../../Algebra/rings-and-fields/field.md) of characteristic zero with an additive valuation $v$ taking the nonzero elements of $M$ onto $\tfrac12\mathbb Z$, with $v(p)=1$. Thus $v(xy)=v(x)+v(y)$, $v(x+y)\ge\min(v(x),v(y))$, and $v(0)=+\infty$. Assume that $M$ is complete for $d(x,y)=2^{-v(x-y)}$, and write $\mathcal O_M=\{x\in M:v(x)\ge0\}$ for its valuation ring. For each integer $n>2$ with $p\nmid n$ and each $x\in M$, one has

$$
x\in\mathcal O_M\quad\Longleftrightarrow\quad\exists y\in M\;\bigl(y^n=1+px^n\bigr).
$$

For each such $n$ the right-hand side is a parameter-free formula in the ring language $\{+,-,\cdot,0,1\}$: $p$ is the sum of $p$ copies of $1$, and the powers are repeated products.

## Proof sketch

*From left to right.* If $v(x) \ge 0$, then $v(px^n) \ge 1$. An element $1 + u$ with $v(u) > 0$ is an $n$-th power, as shown for the [formula for the maximal ideal](existential-formula-for-maximal-ideal.md).

*From right to left.* Let $y^n = 1 + px^n$ and suppose $v(x) < 0$. Then $v(x) \le -\tfrac12$, so $v(px^n) \le 1 - \tfrac n2 < 0 = v(1)$ and $v(y^n) = v(px^n)$. Hence $n\,v(y) = 1 + n\,v(x)$, that is, $n \cdot 2(v(y) - v(x)) = 2$ with an integer $2(v(y) - v(x))$, which is impossible for $n > 2$.

## Sources

- Philip Dittmann, "Two examples concerning existential undecidability in fields", The Journal of Symbolic Logic 90(2):552–563 (2025), doi:10.1017/jsl.2023.87; arXiv:2211.01775v1, §5, proof of Theorem 5.1, p. 8, Hensel formula for the valuation ring (not read; unverified).
