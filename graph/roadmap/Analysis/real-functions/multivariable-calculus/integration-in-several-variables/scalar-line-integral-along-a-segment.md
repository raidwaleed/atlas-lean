# Scalar line integral along a straight segment

Let $E$ be a real normed space, let $x,y\in E$, let $w:E\to\mathbb R$ be any function, and let $\gamma(t)=(1-t)x+ty$ for $t\in\mathbb R$. The [scalar line integral](scalar-line-integral.md) of $w$ along $\gamma$ from $0$ to $1$ is

$$
\int_0^1 w(\gamma(t))\,\|\gamma'(t)\|\,dt=\|y-x\|\int_0^1 w\big((1-t)x+ty\big)\,dt.
$$

Both integrals are Lebesgue integrals and are given the value $0$ when the integrand is not integrable. The case $x=y$ is allowed.

## Remarks

For $w=1$ the value is $\|y-x\|$, the length of the segment. This is not part of the formal statement.

## Sources

- Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §9.2, Definition 9.2.14, p. 78, for the integral.
