# Basins of attraction of the two-input Oja rule with crosstalk

**Setting.** The averaged Oja rule with synaptic crosstalk for the weights $\mathbf w = (w_1, w_2) \in \mathbb R^2$ is the equation

$$\dot{\mathbf w} = \mathbf{EC}\,\mathbf w - (\mathbf w^{T}\mathbf C\,\mathbf w)\,\mathbf w,$$

where the input covariance and the crosstalk matrix are

$$\mathbf C = \begin{pmatrix} v + \delta & c \\ c & v \end{pmatrix}, \qquad \mathbf E = \begin{pmatrix} q & 1-q \\ 1-q & q \end{pmatrix},$$

with update quality $q \in (1/2, 1]$, $v > 0$, input correlation $c < 0$, $|c| < v$, input bias $\delta$ with $|\delta| < v$, and $\det \mathbf C = v(v+\delta) - c^2 > 0$. Put $q^* = v/(v - c)$ and

$$\mu_{1,2} = \tfrac12\Big(2(1-q)c + q(2v + \delta) \pm \sqrt{\Delta}\Big), \qquad \Delta = \big[2qc + (1-q)(2v+\delta)\big]^2 + (2q-1)\delta^2 .$$

Suppose that $\delta \ne 0$ or $q \ne q^*$. Then $0 < \mu_2 < \mu_1$. Let $\pm\mathbf w_1$ and $\pm\mathbf w_2$ be the nonzero [equilibria](equilibria-of-the-two-input-oja-rule-with-crosstalk.md), eigenvectors of $\mathbf{EC}$ for $\mu_1$ and $\mu_2$. The line $\mathbb R\mathbf w_2$ divides the plane into two open half-planes, $H$ with $\mathbf w_1 \in H$, and $-H$.

**Theorem.** Every solution with $\mathbf w(0) \in H$ converges to $\mathbf w_1$ as $t \to \infty$, and every solution with $\mathbf w(0) \in -H$ converges to $-\mathbf w_1$. No solution with $\mathbf w(0) \in \mathbb R\mathbf w_2$ converges to $\mathbf w_1$ or to $-\mathbf w_1$. So the basin of attraction of $\mathbf w_1$, the set of initial values whose solution converges to $\mathbf w_1$, is $H$, and that of $-\mathbf w_1$ is $-H$. The equation has no nonconstant periodic solution.

## Depends on

- [Equilibria of the two-input Oja rule with crosstalk](equilibria-of-the-two-input-oja-rule-with-crosstalk.md)

## Proof depends on

- [Eigenvalues and eigenlines of the two-input Oja rule with crosstalk](eigenvalues-and-eigenlines-of-the-two-input-oja-rule-with-crosstalk.md)

## Proof sketch

A periodic orbit in the plane encloses an equilibrium. Each equilibrium lies on an eigenline, which is invariant, and an invariant line through a point enclosed by the orbit would cross the orbit, against the uniqueness of solutions.

## Sources

- Anca Raˇdulescu and Paul Adams, "Hebbian crosstalk and input segregation", *Journal of Theoretical Biology* 337 (2013), 133–149, <https://doi.org/10.1016/j.jtbi.2013.08.004>. Preprint version: arXiv:1207.7257 (2012), Section 1.3, Lemmas 2.1 and 2.2, Section 2.1, Proposition 2.5 and Corollary 2.6, <https://doi.org/10.48550/arXiv.1207.7257>.

## Related topics

- [Crosstalk-induced bifurcation in the two-input Oja rule](crosstalk-induced-bifurcation-in-the-two-input-oja-rule.md)
