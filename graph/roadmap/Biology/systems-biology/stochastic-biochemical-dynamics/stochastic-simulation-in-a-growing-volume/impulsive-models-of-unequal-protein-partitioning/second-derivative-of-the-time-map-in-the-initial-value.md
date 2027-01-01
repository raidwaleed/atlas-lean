# Second derivative of the time map of a scalar autonomous equation with respect to the initial value

Let $a<b$ be real numbers, and let $h$ be a real function that is continuously differentiable on $[a,b]$, positive on $(a,b)$, with $h(b)=0$. Let $\varphi$ be the forward flow of $x'=h(x)$ on $[a,b]$: for $x\in[a,b]$, $\varphi_0(x)=x$, and for every $t\ge0$ the value $\varphi_t(x)$ lies in $[a,b]$ and $\frac{d}{dt}\varphi_t(x)=h(\varphi_t(x))$, with the right derivative at $t=0$.

For a real function $f$ let $Df(y)$ be its derivative at $y$ if it exists, and $0$ otherwise. Let $t\ge0$ and $x\in(a,b)$. Then for the time map $y\mapsto\varphi_t(y)$

$$
D(D\varphi_t)(x)=\frac{h(\varphi_t(x))\,\big(h'(\varphi_t(x))-h'(x)\big)}{h(x)^2} .
$$

The proof sketch shows that both derivatives exist at $x$, so this is the second derivative $\varphi_t''(x)$. This last point is not part of the formal statement. Since $h(\varphi_t(x))>0$, the value has the sign of $h'(\varphi_t(x))-h'(x)$.

See [Derivative of the time map of a scalar autonomous equation with respect to the initial value](derivative-of-the-time-map-in-the-initial-value.md) for the first derivative. See [Local convexity of the time map of a scalar autonomous equation](local-convexity-of-the-time-map-of-a-scalar-autonomous-equation.md) and [Local concavity of the time map of a scalar autonomous equation](local-concavity-of-the-time-map-of-a-scalar-autonomous-equation.md) for the shape of the time map.

## Proof sketch

By the formula for the first derivative, $\varphi_t'(y)=h(\varphi_t(y))/h(y)$ for every $y\in(a,b)$. The right side is differentiable in $y$, since $h$ and $\varphi_t$ are and $h(y)\ne0$. The quotient rule gives

$$
\varphi_t''(y)=\frac{h'(\varphi_t(y))\,\varphi_t'(y)\,h(y)-h(\varphi_t(y))\,h'(y)}{h(y)^2},
$$

and $\varphi_t'(y)\,h(y)=h(\varphi_t(y))$.

## Sources

- Simon Girel and Fabien Crauste, "Existence and stability of periodic solutions of an impulsive differential equation and application to CD8 T-cell differentiation", arXiv:1803.01674 (2018), Section 4 (Theorem 1), <https://doi.org/10.48550/arXiv.1803.01674>. Published version: Journal of Mathematical Biology, Springer Verlag (Germany), 2018, pp.1-32.
