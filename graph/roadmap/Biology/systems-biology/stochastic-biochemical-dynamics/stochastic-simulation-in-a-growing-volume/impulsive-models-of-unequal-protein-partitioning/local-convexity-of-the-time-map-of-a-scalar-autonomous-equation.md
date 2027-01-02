# Local convexity of the time map of a scalar autonomous equation

Let $a<b$ be real numbers, and let $h$ be a real function that is continuously differentiable on $[a,b]$, positive on $(a,b)$, with $h(b)=0$. Let $\varphi$ be the forward flow of $x'=h(x)$ on $[a,b]$: for $x\in[a,b]$, $\varphi_0(x)=x$, and for every $t\ge0$ the value $\varphi_t(x)$ lies in $[a,b]$ and $\frac{d}{dt}\varphi_t(x)=h(\varphi_t(x))$, with the right derivative at $t=0$.

Let $t\ge0$ and $X_0\in(a,b)$. If

$$
h'(X_0)<h'(\varphi_t(X_0)),
$$

then there is $\varepsilon>0$ such that the time map $x\mapsto\varphi_t(x)$ is strictly convex on $[X_0-\varepsilon,X_0+\varepsilon]$.

See [Local concavity of the time map of a scalar autonomous equation](local-concavity-of-the-time-map-of-a-scalar-autonomous-equation.md) for the opposite inequality. See [Periodic solutions of a scalar impulsive differential equation](periodic-solutions-of-a-scalar-impulsive-differential-equation.md) for the use of the time map in an equation with impulses.

## Remarks

The source's claims beyond the statement above. The source proves the convexity by approximating the vector field with piecewise-affine functions, for which the flow is explicit (exponential in time on pieces of nonzero slope and linear in time on pieces of slope $0$), and by comparing the exponential rates at the start and at the end of the trajectory.

## Proof sketch

For $x\in(a,b)$ the value $\varphi_t(x)$ lies in $(a,b)$ again, and the first two derivatives of the time map at $x$ (see [Derivative of the time map of a scalar autonomous equation with respect to the initial value](derivative-of-the-time-map-in-the-initial-value.md) and [Second derivative of the time map of a scalar autonomous equation with respect to the initial value](second-derivative-of-the-time-map-in-the-initial-value.md)) are

$$
\varphi_t'(x)=\frac{h(\varphi_t(x))}{h(x)},\qquad
\varphi_t''(x)=\frac{h(\varphi_t(x))\,\big(h'(\varphi_t(x))-h'(x)\big)}{h(x)^2} .
$$

The difference $h'(\varphi_t(x))-h'(x)$ is continuous in $x$ and positive at $X_0$, hence $\varphi_t''>0$ on a neighborhood of $X_0$.

## Sources

- Simon Girel and Fabien Crauste, "Existence and stability of periodic solutions of an impulsive differential equation and application to CD8 T-cell differentiation", arXiv:1803.01674 (2018), Section 4 (Theorem 1), <https://doi.org/10.48550/arXiv.1803.01674>. Published version: Journal of Mathematical Biology, Springer Verlag (Germany), 2018, pp.1-32.
