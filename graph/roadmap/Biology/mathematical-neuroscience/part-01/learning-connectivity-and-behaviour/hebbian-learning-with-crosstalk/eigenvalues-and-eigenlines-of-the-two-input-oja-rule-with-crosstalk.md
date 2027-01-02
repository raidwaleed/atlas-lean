# Eigenvalues and eigenlines of the two-input Oja rule with crosstalk

**Setting.** The averaged Oja rule with synaptic crosstalk for the weights $\mathbf w = (w_1, w_2) \in \mathbb R^2$ is the equation

$$\dot{\mathbf w} = \mathbf{EC}\,\mathbf w - (\mathbf w^{T}\mathbf C\,\mathbf w)\,\mathbf w,$$

where the input covariance and the crosstalk matrix are

$$\mathbf C = \begin{pmatrix} v + \delta & c \\ c & v \end{pmatrix}, \qquad \mathbf E = \begin{pmatrix} q & 1-q \\ 1-q & q \end{pmatrix},$$

with update quality $q \in (1/2, 1]$, $v > 0$, input correlation $c < 0$, $|c| < v$, input bias $\delta$ with $|\delta| < v$, and $\det \mathbf C = v(v+\delta) - c^2 > 0$. Put $q^* = v/(v - c)$ and

$$\mu_{1,2} = \tfrac12\Big(2(1-q)c + q(2v + \delta) \pm \sqrt{\Delta}\Big), \qquad \Delta = \big[2qc + (1-q)(2v+\delta)\big]^2 + (2q-1)\delta^2 .$$

**Theorem.** Put $\beta = qc + (1-q)v$.

1. $\Delta \ge 0$, the eigenvalues of $\mathbf{EC}$ are $\mu_1$ and $\mu_2$, and $0 < \mu_2 \le \mu_1$.
2. $1/2 < q^* < 1$, and $\mu_1 = \mu_2$ if and only if $\delta = 0$ and $q = q^*$.
3. If $q \ne q^*$, then $\beta \ne 0$, and with the slopes

    $$z_{1,2} = \frac{-q\delta \pm \sqrt\Delta}{2\beta}$$

    the vectors $(1, z_1)$ and $(1, z_2)$ are eigenvectors of $\mathbf{EC}$ for $\mu_1$ and $\mu_2$.
4. If $\mathbf{EC}\,\mathbf u = \mu\mathbf u$ with $\mu \in \mathbb R$ and $\mathbf u \in \mathbb R^2$, then for every $t \in \mathbb R$ the right-hand side of the equation at $t\mathbf u$ is $(t\mu - t^3\,\mathbf u^{T}\mathbf C\,\mathbf u)\,\mathbf u$.

In particular, $\mu_1 \ne \mu_2$ if $\delta \ne 0$, and by part 4 the right-hand side is tangent to each eigenline $\mathbb R\mathbf u$.

## Proof sketch

The eigenvalues are the roots of $X^2 - \operatorname{tr}(\mathbf{EC})X + \det(\mathbf{EC})$ with $\det(\mathbf{EC}) = (2q-1)\det\mathbf C > 0$. The discriminant is $\Delta$, which is nonnegative as a sum of a square and $(2q-1)\delta^2$.

## Sources

- Anca Raˇdulescu and Paul Adams, "Hebbian crosstalk and input segregation", *Journal of Theoretical Biology* 337 (2013), 133–149, <https://doi.org/10.1016/j.jtbi.2013.08.004>. Preprint version: arXiv:1207.7257 (2012), Section 1.3, Lemmas 2.1 and 2.2, Section 2.1, Proposition 2.5 and Corollary 2.6, <https://doi.org/10.48550/arXiv.1207.7257>.

## Related topics

- [Crosstalk-induced bifurcation in the two-input Oja rule](crosstalk-induced-bifurcation-in-the-two-input-oja-rule.md)
- [Equilibria of the two-input Oja rule with crosstalk](equilibria-of-the-two-input-oja-rule-with-crosstalk.md)
- [Basins of attraction of the two-input Oja rule with crosstalk](basins-of-attraction-of-the-two-input-oja-rule-with-crosstalk.md)
