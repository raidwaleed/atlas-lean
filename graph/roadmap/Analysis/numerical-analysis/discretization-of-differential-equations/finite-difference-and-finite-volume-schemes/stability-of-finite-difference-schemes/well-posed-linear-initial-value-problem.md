# Well-posed linear initial value problem

Let $\mathcal B$ be a real or complex Banach space and let $T > 0$. A well-posed linear initial value problem on $[0, T]$ is given here by its solution operators: bounded linear operators $E(t) : \mathcal B \to \mathcal B$, $0 \le t \le T$, with the following properties.

1. $E(0) = I$, the identity.
2. $E(t + t') = E(t)E(t')$ whenever $t$, $t'$ and $t + t'$ lie in $[0, T]$.
3. For every $u_0 \in \mathcal B$, the map $t \mapsto E(t)u_0$ is continuous on $[0, T]$.
4. $\sup_{0 \le t \le T} \|E(t)\| < \infty$.

The solution with initial data $u_0 \in \mathcal B$ is $u(t) = E(t)u_0$.

See [Linear one-step scheme on a Banach space](linear-one-step-scheme-on-a-banach-space.md) for the schemes that approximate such a problem.

## Sources

- L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential Equations*, unpublished text, 1996, available from the author's web page, Section 4.2: the abstract initial value problem (4.2.1) and its well-posedness. This page states the notion through the solution operators $E(t)$. <https://people.maths.ox.ac.uk/trefethen/pdetext.html>
