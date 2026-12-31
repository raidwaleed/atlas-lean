# An existential ring formula for the maximal ideal in Dittmann’s construction

Let $p$ be a prime and $M$ a [field](../../../../Algebra/rings-and-fields/field.md) of characteristic zero with an additive valuation $v$ taking the nonzero elements of $M$ onto $\tfrac12\mathbb Z$, with $v(p)=1$. Thus $v(xy)=v(x)+v(y)$, $v(x+y)\ge\min(v(x),v(y))$, and $v(0)=+\infty$. Assume that $M$ is complete for $d(x,y)=2^{-v(x-y)}$. Write $\mathfrak m_M=\{x\in M:v(x)>0\}$ for the maximal ideal of the valuation ring $\{x\in M:v(x)\ge0\}$. For each integer $n>2$ with $p\nmid n$ and each $x\in M$, one has

$$
x\in\mathfrak m_M\quad\Longleftrightarrow\quad\exists y\in M\;\bigl(py^n=p+x^n\bigr).
$$

For each such $n$ the right-hand side is a parameter-free formula in the ring language $\{+,-,\cdot,0,1\}$: $p$ is the sum of $p$ copies of $1$, and the powers are repeated products.

## Proof sketch

*Roots.* If $v(u) > 0$, then $1 + u$ is an $n$-th power. Indeed $v(n) = 0$, because $p \nmid n$ and $v(p) > 0$. For $v(z), v(w) \ge \tfrac12$ one has $(1+z)^n - (1+w)^n = (z - w)(n + r)$ with $v(r) \ge \tfrac12$. So the map $f(z) = z - \bigl((1+z)^n - (1+u)\bigr)/n$ sends the elements of value at least $\tfrac12$ to such elements, and $v(f(z) - f(w)) \ge v(z - w) + \tfrac12$. The iterates $f^k(0)$ converge because $M$ is complete, and their limit $z$ satisfies $(1 + z)^n = 1 + u$.

*From left to right.* If $v(x) > 0$, then $v(x) \ge \tfrac12$, so $v(x^n/p) \ge \tfrac n2 - 1 \ge \tfrac12$, and $1 + x^n/p$ is an $n$-th power.

*From right to left.* Let $py^n = p + x^n$ and suppose $v(x) \le 0$. Then $v(x^n) \le 0 < v(p)$, so $v(py^n) = v(x^n)$. Hence $y \ne 0$ and $1 + n\,v(y) = n\,v(x)$, that is, $n \cdot 2(v(x) - v(y)) = 2$ with an integer $2(v(x) - v(y))$, which is impossible for $n > 2$.

## Sources

- Philip Dittmann, "Two examples concerning existential undecidability in fields", The Journal of Symbolic Logic 90(2):552–563 (2025), doi:10.1017/jsl.2023.87; arXiv:2211.01775v1, §5, proof of Theorem 5.1, p. 8, Hensel formula for the maximal ideal (not read; unverified).
