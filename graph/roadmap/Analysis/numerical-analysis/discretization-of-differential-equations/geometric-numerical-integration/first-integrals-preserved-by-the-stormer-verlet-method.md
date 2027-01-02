# First integrals preserved by the Störmer–Verlet method

Let $h \in \mathbb{R}$ be a step, zero and negative steps included. For $d \ge 0$ and any map $f : \mathbb{R}^d \to \mathbb{R}^d$, let $\Phi_h$ be the [Störmer–Verlet method](stormer-verlet-method.md) for $\dot q = v$, $\dot v = f(q)$, and write $(\hat q, \hat v) = \Phi_h(q, v)$. With $v_{1/2} = v + \tfrac h2 f(q)$ this means

$$
\hat q = q + h\, v_{1/2}, \qquad \hat v = v_{1/2} + \tfrac h2 f(\hat q).
$$

1. **Linear first integrals.** Let $b, c \in \mathbb{R}^d$ satisfy $b^{\mathsf T} v + c^{\mathsf T} f(q) = 0$ for all $q, v \in \mathbb{R}^d$, and put $I(q, v) = b^{\mathsf T} q + c^{\mathsf T} v$. Then $b = 0$ and $c^{\mathsf T} f(q) = 0$ for all $q$, and for all $q, v$ the first half of the step satisfies $c^{\mathsf T} v_{1/2} = c^{\mathsf T} v$ and the whole step satisfies $I(\hat q, \hat v) = I(q, v)$.
2. **Quadratic first integrals of mixed type.** Let a real $d \times d$ matrix $C$ and a vector $c \in \mathbb{R}^d$ satisfy $f(q)^{\mathsf T}(Cq + c) + v^{\mathsf T} C v = 0$ for all $q, v \in \mathbb{R}^d$, and put $I(q, v) = v^{\mathsf T}(Cq + c)$. Then $I(\hat q, \hat v) = I(q, v)$ for all $q, v$.
3. **The harmonic oscillator.** Let $\omega > 0$ and apply the method on $\mathbb{R}$ to $f(q) = -\omega^2 q$. Write $p = v$, $\hat p = \hat v$, $H(p, q) = \tfrac12 p^2 + \tfrac12 \omega^2 q^2$ and $s = h\omega$. Then $(\hat p, \omega \hat q)^{\mathsf T} = A\,(p, \omega q)^{\mathsf T}$ for all $p, q$, with the matrix $A = \begin{pmatrix} 1 - s^2/2 & -s(1 - s^2/4) \\ s & 1 - s^2/2 \end{pmatrix}$. If $h \ne 0$, then $A$ is not orthogonal, and $H(\hat p, \hat q) \ne H(p, q)$ for some $p, q$, so the energy $H$ is not conserved. For every $h$, all complex eigenvalues of $A$ have modulus one if and only if $|h\omega| \le 2$.

See [Total angular momentum under the Störmer–Verlet method](total-angular-momentum-under-the-stormer-verlet-method.md) and [Noether integrals of configuration symmetries under the Störmer–Verlet method](noether-integrals-under-the-stormer-verlet-method.md) for two families of first integrals.

## Remarks

- The left-hand side of the hypothesis in parts 1 and 2 is the derivative of $I$ along the solutions of $\dot q = v$, $\dot v = f(q)$. The hypothesis therefore makes $I$ constant along every solution, that is, a first integral.
- In part 3, $H$ is a quadratic first integral of the harmonic oscillator, equal to half the squared Euclidean norm of $(p, \omega q)$. So a step $h \ne 0$ of the method does not preserve every quadratic first integral.
- Eigenvalues of modulus one do not by themselves bound the powers of $A$: a direct computation with that matrix, not stated in the source, shows the following. For $0 < |h\omega| < 2$ the two eigenvalues are distinct and all iterates stay bounded. At $|h\omega| = 2$ the double eigenvalue $-1$ is defective and $\|A^n\|$ grows linearly in $n$. For $|h\omega| > 2$ it grows exponentially. In these last two cases the iterates are unbounded for every initial value except those on one line, on which they stay bounded: the eigenvector line at $|h\omega| = 2$, and the eigenvector line of the eigenvalue of modulus less than one for $|h\omega| > 2$.

These remarks are not part of the formal statement.

## Sources

- E. Hairer, C. Lubich and G. Wanner, Geometric numerical integration illustrated by the Störmer–Verlet method, *Acta Numerica* 12 (2003) 399–450, author version in the HAL open archive (hal-04957214v1), Section 3, the definition (3.1) of a first integral, Theorem 3.3 and its proof (linear first integrals), Example 3.4 (the harmonic oscillator), and Theorem 3.5 and its proof (first integrals $v^{\mathsf T}(Cq + c)$). <https://hal.science/hal-04957214>
