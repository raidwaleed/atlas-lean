# Periodic solutions of a scalar impulsive differential equation

Let $g:\mathbb R\to\mathbb R$ be Lipschitz continuous on $U$, where either $U=\mathbb R$, or $g(0)=0$ and $U$ is $[0,\infty)$ or $(-\infty,0]$. Let $\varphi$ be the flow of $x'=g(x)$ on $U$: for $x\in U$, $\varphi_0(x)=x$, and for every real $t$ the value $\varphi_t(x)$ lies in $U$ and $\frac{d}{dt}\varphi_t(x)=g(\varphi_t(x))$. Let $\omega>0$ and $\alpha>-1$, and put $F(x)=(1+\alpha)\,\varphi_\omega(x)$, which maps $U$ into itself; $F^k$ is its $k$-th iterate. For $x_0\in U$ let

$$
X(t;x_0)=\varphi_{t-k\omega}\big(F^k(x_0)\big)\qquad\text{for } k\omega\le t<(k+1)\omega,\quad k=0,1,2,\dots
$$

By [Existence of solutions of a scalar impulsive equation with a global flow](existence-of-solutions-of-a-scalar-impulsive-equation.md), this function solves the impulsive equation

$$
X'=g(X)\quad(t>0,\ t\ne k\omega),\qquad X(k\omega^+)=(1+\alpha)\,X(k\omega^-)\quad(k\ge1),\qquad X(0)=x_0,
$$

and its value $X(k\omega;x_0)=F^k(x_0)$ at an impulse time is the value after the impulse. It is called *periodic* when there is $P>0$ with $X(t+P;x_0)=X(t;x_0)$ for every $t\ge0$. For $x\in U$ with $\varphi_\omega(x)\ne0$ put

$$
\Gamma_\omega(x)=\frac{x}{\varphi_\omega(x)}-1 .
$$

Let $X_0\in U$.

1. If $\varphi_\omega(X_0)\ne0$, then $X(\cdot\,;X_0)$ is periodic if and only if $\alpha=\Gamma_\omega(X_0)$, that is, $(1+\alpha)\,\varphi_\omega(X_0)=X_0$. That is, the impulse undoes the drift over one period.
2. If $\varphi_\omega(X_0)=0$ and $g(0)=0$, then $X(t;X_0)=0$ for every $t\ge0$.
3. If $\varphi_\omega(X_0)=0$ and $g(0)\ne0$, then $X(\cdot\,;X_0)$ is not periodic.

See [Solutions of a scalar differential equation with periodic impulses](solutions-of-a-scalar-differential-equation-with-periodic-impulses.md) for the definition of a solution. See [Scalar differential equation with impulses at arbitrary times and of varying sizes](scalar-equation-with-impulses-at-arbitrary-times-and-of-varying-sizes.md) for a more general equation. See [Bijectivity of the time maps of a scalar flow with a Lipschitz vector field](time-maps-of-a-scalar-flow-are-bijections.md) and [Strict monotonicity of the time maps of a scalar flow with a Lipschitz vector field](time-maps-of-a-scalar-flow-are-strictly-increasing.md) for the map $\varphi_\omega$. See [Absolute continuity between the impulses of a scalar impulsive equation with a Lipschitz vector field](absolute-continuity-between-the-impulses-of-a-scalar-impulsive-equation.md) and [Uniqueness of solutions of a scalar impulsive equation with a Lipschitz vector field](uniqueness-of-solutions-of-a-scalar-impulsive-equation.md) for the function $X(\cdot\,;x_0)$. See [Bounded solutions and periodic solutions of a scalar impulsive equation](bounded-solutions-of-a-scalar-impulsive-equation-converge-to-periodic-solutions.md) and [Smallest period of a nonconstant periodic solution of a scalar impulsive equation](smallest-period-of-a-periodic-solution-of-a-scalar-impulsive-equation.md) for bounded and for periodic solutions. See [Long-time behavior of upward-moving solutions of a scalar impulsive equation](long-time-behavior-of-upward-moving-solutions-of-a-scalar-impulsive-equation.md) and [Long-time behavior of downward-moving solutions of a scalar impulsive equation](long-time-behavior-of-downward-moving-solutions-of-a-scalar-impulsive-equation.md) for the cases $X_0<(1+\alpha)\,\varphi_\omega(X_0)$ and $(1+\alpha)\,\varphi_\omega(X_0)<X_0$. See [Attraction at the impulse times of a scalar impulsive equation](attraction-at-the-impulse-times-of-a-scalar-impulsive-equation.md) and [Repulsion at the impulse times of a scalar impulsive equation](repulsion-at-the-impulse-times-of-a-scalar-impulsive-equation.md) for the distance to a point $X_*$ at the impulse times. See [Attraction at the impulse times from the ratio of a point to its image under a positive time map](attraction-at-the-impulse-times-from-the-function-gamma.md) and [Repulsion at the impulse times from the ratio of a point to its image under a positive time map](repulsion-at-the-impulse-times-from-the-function-gamma.md) for conditions on $\Gamma_\omega$. See [Local convexity of the time map of a scalar autonomous equation](local-convexity-of-the-time-map-of-a-scalar-autonomous-equation.md) and [Local concavity of the time map of a scalar autonomous equation](local-concavity-of-the-time-map-of-a-scalar-autonomous-equation.md) for the time maps of an autonomous equation.

## Remarks

The source's claims beyond the statement above. By item 1, the initial values with $\varphi_\omega\ne0$ from which a periodic solution starts form the level set $\{\Gamma_\omega=\alpha\}$. The behaviour near such a point at the impulse times is read from the sign of $\Gamma_\omega-\alpha$ together with the sign of $\varphi_\omega$, since $F(x)-x=\varphi_\omega(x)\,(\alpha-\Gamma_\omega(x))$. The source uses the convexity of $\varphi_\omega$ to describe the shape of $\Gamma_\omega$.

## Sources

- Simon Girel and Fabien Crauste, "Existence and stability of periodic solutions of an impulsive differential equation and application to CD8 T-cell differentiation", arXiv:1803.01674 (2018), Section 2 (Definition 1, Propositions 1–3, Lemma 2), Section 3 (Proposition 4, Lemma 3, Definition 3) and Section 4 (Lemmas 4–7, Propositions 5–6, Theorem 1), <https://doi.org/10.48550/arXiv.1803.01674>. Published version: Journal of Mathematical Biology, Springer Verlag (Germany), 2018, pp.1-32.
