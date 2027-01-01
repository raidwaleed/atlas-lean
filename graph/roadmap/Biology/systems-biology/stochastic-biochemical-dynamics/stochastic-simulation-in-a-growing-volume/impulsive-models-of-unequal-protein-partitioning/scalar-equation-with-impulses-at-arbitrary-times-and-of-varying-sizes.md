# Scalar differential equation with impulses at arbitrary times and of varying sizes

Let $U\subseteq\mathbb R$, $g:U\to\mathbb R$ and $X_0\in U$. Let $0<\tau_1<\tau_2<\dots$ be real numbers with $\tau_k\to\infty$, and let $\alpha_1,\alpha_2,\dots$ be real numbers with $\alpha_k>-1$. Put $\tau_0=0$. A *solution* of the equation

$$
X'(t)=g(X(t))\quad(\text{for almost every } t>0),\qquad X(\tau_k^+)=(1+\alpha_k)\,X(\tau_k^-)\quad(k\ge1),\qquad X(0)=X_0,
$$

is a function $X:[0,\infty)\to U$ with the following properties.

- $X(0)=X_0$.
- For every $k\ge0$, $X$ is absolutely continuous on every interval $[\tau_k,t]$ with $\tau_k<t<\tau_{k+1}$, and $X'(t)=g(X(t))$ for almost every $t\in(\tau_k,\tau_{k+1})$.
- For every $k\ge1$ the left limit $X(\tau_k^-)$ exists, and $X(\tau_k)=(1+\alpha_k)\,X(\tau_k^-)$.

The impulses are periodic of constant size when $\tau_k=k\omega$ and $\alpha_k=\alpha$ for every $k\ge1$, with some $\omega>0$.

See [Solutions of a scalar differential equation with periodic impulses](solutions-of-a-scalar-differential-equation-with-periodic-impulses.md) for the equation with periodic impulses, and [Periodic solutions of a scalar impulsive differential equation](periodic-solutions-of-a-scalar-impulsive-differential-equation.md) for its periodic solutions.

## Depends on

- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)

## Sources

- Simon Girel and Fabien Crauste, "Existence and stability of periodic solutions of an impulsive differential equation and application to CD8 T-cell differentiation", arXiv:1803.01674 (2018), Section 2 (Definition 1), <https://doi.org/10.48550/arXiv.1803.01674>. Published version: Journal of Mathematical Biology, Springer Verlag (Germany), 2018, pp.1-32.
