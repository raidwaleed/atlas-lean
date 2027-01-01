# Derivative of the time map of a scalar autonomous equation with respect to the initial value

Let $a<b$ be real numbers, and let $h$ be a real function that is continuously differentiable on $[a,b]$, positive on $(a,b)$, with $h(b)=0$. Let $\varphi$ be the forward flow of $x'=h(x)$ on $[a,b]$: for $x\in[a,b]$, $\varphi_0(x)=x$, and for every $t\ge0$ the value $\varphi_t(x)$ lies in $[a,b]$ and $\frac{d}{dt}\varphi_t(x)=h(\varphi_t(x))$, with the right derivative at $t=0$.

Let $t\ge0$ and $x\in(a,b)$. Then the time map $y\mapsto\varphi_t(y)$ is differentiable at $x$, with derivative

$$
\varphi_t'(x)=\frac{h(\varphi_t(x))}{h(x)} .
$$

See [Second derivative of the time map of a scalar autonomous equation with respect to the initial value](second-derivative-of-the-time-map-in-the-initial-value.md) for the second derivative.

## Proof sketch

Let $H$ be a primitive of $1/h$ on $(a,b)$. Since $h>0$ on $(a,b)$ and $h(b)=0$ with $h$ Lipschitz continuous on $[a,b]$, a solution that starts in $(a,b)$ stays in $(a,b)$, and $H(\varphi_t(y))=H(y)+t$ for every $y\in(a,b)$. The function $H$ has a differentiable inverse, since $H'=1/h>0$; so $\varphi_t$ is differentiable, and the derivative in $y$ gives $\varphi_t'(y)/h(\varphi_t(y))=1/h(y)$.

## Sources

- Simon Girel and Fabien Crauste, "Existence and stability of periodic solutions of an impulsive differential equation and application to CD8 T-cell differentiation", arXiv:1803.01674 (2018), Section 4 (Theorem 1), <https://doi.org/10.48550/arXiv.1803.01674>. Published version: Journal of Mathematical Biology, Springer Verlag (Germany), 2018, pp.1-32.
