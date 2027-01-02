# Brownian transition density killed at a barrier

Brownian motion started below a level $b$ and killed when it first reaches $b$ has an explicit density for the paths that survive: the free Gaussian density minus its mirror image through $b$. This is the method of images. The killed densities form a sub-Markov kernel that satisfies Chapman-Kolmogorov.

## Statement

Let $(B_s)_{s \ge 0}$ be a standard one-dimensional Brownian motion started at $0$ with every path continuous, and for $x \in \mathbb{R}$ write $W_s = x + B_s$ for the process started at $x$. For $t > 0$ let

$$
\varphi_t(z) = \frac{1}{\sqrt{2\pi t}}\, e^{-z^2/(2t)}, \qquad z \in \mathbb{R},
$$

be the $N(0,t)$ density, and let $M_t = \max_{0 \le s \le t} W_s$ be the running maximum, which exists because the paths are continuous on the compact interval $[0,t]$. Fix a level $b \in \mathbb{R}$, and for $t > 0$ and $x, y \in \mathbb{R}$ let

$$
p^b_t(x,y) = \varphi_t(y - x) - \varphi_t(2b - x - y).
$$

**Theorem.** For all $s, t > 0$:

1. **Density.** For $x < b$ and every Borel set $A \subseteq (-\infty, b)$,

$$
P\bigl(W_t \in A,\ M_t < b\bigr) = \int_A p^b_t(x,y)\, dy.
$$

2. **Positivity.** $p^b_t(x,y) > 0$ for all $x, y < b$.
3. **Continuity and boundary values.** The map $(x,y) \mapsto p^b_t(x,y)$ is continuous on $\mathbb{R} \times \mathbb{R}$, $p^b_t(x,b) = 0$ for every $x \in \mathbb{R}$, $p^b_t(b,y) = 0$ for every $y \in \mathbb{R}$, and $p^b_t(x,y) \to 0$ as $(x,y) \to (b,b)$.
4. **Sub-Markov mass.** For $x < b$, the function $y \mapsto p^b_t(x,y)$ is integrable on $(-\infty, b)$ and

$$
P(M_t < b) = \int_{-\infty}^{b} p^b_t(x,y)\, dy = 2\Phi\!\left(\frac{b - x}{\sqrt{t}}\right) - 1 < 1,
$$

where $\Phi$ is the standard normal distribution function.

5. **Chapman-Kolmogorov.** For $x, y < b$, the function $z \mapsto p^b_s(x,z)\, p^b_t(z,y)$ is integrable on $(-\infty, b)$ and

$$
\int_{-\infty}^{b} p^b_s(x,z)\, p^b_t(z,y)\, dz = p^b_{s+t}(x,y).
$$

6. **Kernel.** There are kernels $(K_r)_{r \ge 0}$ from $(-\infty, b)$ to itself such that for each $x < b$ the measure $K_t(x)$, viewed on $\mathbb{R}$, has density $y \mapsto p^b_t(x,y)$ with respect to Lebesgue measure on $(-\infty, b)$; $K_t(x)$ has total mass at most $1$; and $K_{s+t} = K_t \circ K_s$.

## Proof sketch

*Density.* Put $a = b - x > 0$. Write $P_x$ for probability with starting point $x$. The process $W - x$ is a standard Brownian motion from $0$, and $\{M_t \ge b\}$ is the event that it reaches level $a$ by time $t$. The [Reflection principle](../reflection-principle.md), applied at the hitting time of $a$ and translated back by $x$, gives for every $c \le b$

$$
P_x\bigl(W_t \le c,\ M_t \ge b\bigr) = P_x\bigl(W_t \ge 2b - c\bigr).
$$

Hence for $c \le b$

$$
P_x\bigl(W_t \le c,\ M_t < b\bigr) = P_x(W_t \le c) - P_x(W_t \ge 2b - c) = \int_{-\infty}^{c} \varphi_t(y - x)\, dy - \int_{-\infty}^{c} \varphi_t(2b - y - x)\, dy,
$$

using the substitution $u = 2b - y$ in the second term. The sets $(-\infty, c]$ with $c < b$ form a $\pi$-system generating the Borel sets of $(-\infty, b)$, so the two finite measures $A \mapsto P_x(W_t \in A, M_t < b)$ and $A \mapsto \int_A p^b_t(x,y)\,dy$ agree on all Borel $A \subseteq (-\infty, b)$.

*Positivity.* For $x, y < b$,

$$
(2b - x - y)^2 - (y - x)^2 = 4(b - x)(b - y) > 0 \quad (x,y<b),
$$

so $|2b - x - y| > |y - x|$, and $\varphi_t$ is strictly decreasing in $|z|$. Therefore $\varphi_t(y - x) > \varphi_t(2b - x - y)$.

*Boundary condition.* At $y=b$ the two arguments coincide; at $x=b$ they are negatives of each other. The Gaussian density is even and continuous.

*Mass.* Integrating the density over $(-\infty, b)$ gives $\Phi\bigl((b - x)/\sqrt{t}\bigr) - \bigl(1 - \Phi\bigl((b - x)/\sqrt{t}\bigr)\bigr)$, which is strictly less than $1$ because $b - x < \infty$.

*Chapman-Kolmogorov.* Write $f(z) = p^b_s(x,z)$ and $g(z) = p^b_t(z,y)$, extended to all $z \in \mathbb{R}$ by the same formulas. Since the Gaussian densities $\varphi_s$ and $\varphi_t$ are even, $f(2b - z) = -f(z)$ and $g(2b - z) = -g(z)$, so $fg$ is invariant under the reflection $z \mapsto 2b - z$, and

$$
\int_{-\infty}^{b} f g\, dz = \frac{1}{2} \int_{\mathbb{R}} f g\, dz.
$$

Expanding $fg$ into four Gaussian products and using $\int_{\mathbb{R}} \varphi_s(z - u)\, \varphi_t(v - z)\, dz = \varphi_{s+t}(v - u)$, with the substitution $z \mapsto 2b - z$ in the terms containing $2b$, gives

$$
\int_{\mathbb{R}} f g\, dz = 2\bigl[\varphi_{s+t}(y - x) - \varphi_{s+t}(2b - x - y)\bigr] = 2\, p^b_{s+t}(x,y).
$$

The proof uses [Existence of Brownian motion](../../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md) and [Reflection principle](../reflection-principle.md).

## Remarks

The event $\{M_t < b\}$ may be replaced by $\{M_t \le b\}$ without changing any probability, since $P(M_t = b) = 0$ for $t > 0$. The starting point must satisfy $x < b$ strictly; for $x \ge b$ the event $\{M_t < b\}$ is empty.

- **Method of images.** For fixed $x < b$, the function $(t,y) \mapsto p^b_t(x,y)$ solves the heat equation $\partial_t p = \tfrac12 \partial_y^2 p$ on $t > 0$, $y < b$. It satisfies the absorbing boundary condition $p = 0$ at $y = b$ and converges to the point mass at $x$ as $t \downarrow 0$. The subtracted term is the free density of a source at the mirror point $2b - x$.
- A lower barrier $a$ with $x, y > a$ is handled by the symmetry $W \mapsto -W$: the density is $\varphi_t(y - x) - \varphi_t(x + y - 2a)$.

The statement uses [Existence of Brownian motion](../../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md).

## Sources

- K. Siegrist, [Standard Brownian Motion](https://www.randomservices.org/random/brown/Standard.html), “The Reflection Principle” (path reflection after the first hit) and “Maximums and Hitting Times” (maximum law).
- I. Karatzas and S. E. Shreve, [*Brownian Motion and Stochastic Calculus*](https://doi.org/10.1007/978-1-4612-0949-2), second edition, §2.8.A, “Brownian motion and its running maximum” (pp. 95–96), and §2.8.B, “Brownian motion on a half-line” (p. 97).
