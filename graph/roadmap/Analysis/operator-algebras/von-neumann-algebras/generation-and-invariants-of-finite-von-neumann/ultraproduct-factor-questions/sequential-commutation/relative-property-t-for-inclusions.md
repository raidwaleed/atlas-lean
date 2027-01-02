# Relative property (T) for an inclusion in a II$_1$ factor

Let $(N,\tau)$ be a II$_1$ factor with its normalized trace and $B\subseteq N$ a unital von Neumann subalgebra. Put $\|x\|_2=\tau(x^*x)^{1/2}$ and write $\|x\|$ for the operator norm.

The inclusion $B\subseteq N$ has **relative property (T)**, or is **rigid**, if for every $\varepsilon>0$ there are a finite set $F\subseteq N$ and a number $\delta>0$ with the following property. Every normal unital completely positive map $\Phi:N\to N$ preserving $\tau$ satisfies

$$
\bigl(\forall x\in F,\ \|\Phi(x)-x\|_2\le\delta\bigr)
\quad\Longrightarrow\quad
\bigl(\forall b\in B,\ \|b\|\le 1\ \Longrightarrow\ \|\Phi(b)-b\|_2\le\varepsilon\bigr).
$$

Here normality means preservation of suprema of bounded increasing nets of positive elements. The maps act on the ambient factor; it is the operator-norm unit ball of $B$ on which the conclusion is uniform.

## Depends on

- [Conventions for tracial ultraproduct questions](../tracial-ultraproduct-conventions.md)
- [Concrete von Neumann algebras](../../../concrete-von-neumann-algebras/a-star-subalgebra-equal-to-its-double-commutant.md)
- [Completely positive maps in spectral order](../../../../completely-positive-maps-and-kraus-families/canonical.md)

## Proof depends on

None.

## Sources

- A. Ioana, J. Peterson and S. Popa, [Amalgamated free products of weakly rigid factors and calculation of their symmetry groups](https://arxiv.org/abs/math/0505589v6), *Acta Mathematica* **200** (2008), 85–153. Version read: arXiv:math/0505589v6, §0, p. 3 (terminology), and Theorem 3.1(i)–(iii), p. 17 (finite-set characterization with a fixed faithful normal tracial state).
