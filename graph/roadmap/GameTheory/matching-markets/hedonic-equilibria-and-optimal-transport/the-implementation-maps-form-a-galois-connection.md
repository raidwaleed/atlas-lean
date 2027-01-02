# The implementation maps form a Galois connection

Let $X$ and $Y$ be topological spaces and let $\varphi$ be a [generating function](generating-function.md) on $X \times Y \times \mathbb R$. Write $\psi$ for its [inverse](inverse-generating-function.md), so that $\psi(y,x,u)$ solves $\varphi(x,y,v)=u$ for $v$. Consider the implementation maps [$\Phi$](implementation-map-x.md) and [$\Psi$](implementation-map-y.md), which take suprema over $Y$ and $X$, respectively. For all functions $u:X\to\mathbb R$ and $v:Y\to\mathbb R$,

$$\big(\forall x\in X,\ \Phi v(x)\le u(x)\big)\iff\big(\forall y\in Y,\ \Psi u(y)\le v(y)\big).$$

The comparisons are in the extended real line. If either space is empty, both sides hold: quantification over the empty space is vacuous and its supremum is $-\infty$.

## Proof sketch

By the definition of $\Phi v$ as a supremum, $u \ge \Phi v$ means that $u(x) \ge \varphi(x, y, v(y))$ for all $x \in X$ and $y \in Y$. Fix $x$ and $y$. As $\psi(y, x, \cdot)$ is strictly decreasing and $\psi(y, x, \varphi(x, y, v(y))) = v(y)$,

$$u(x) \ge \varphi\big(x, y, v(y)\big) \iff \psi\big(y, x, u(x)\big) \le v(y).$$

So $u \ge \Phi v$ holds exactly when $\psi(y, x, u(x)) \le v(y)$ for all $x$ and $y$, which by the definition of $\Psi u$ means $v \ge \Psi u$.

## Sources

Source: Georg Nöldeke and Larry Samuelson, *The implementation duality*, Econometrica 86 (2018), 1283–1324, Section 3.1, equation (10) and the first part of Proposition 1 (not read; unverified). <https://doi.org/10.3982/ECTA13307>
