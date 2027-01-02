# Equilibria of the two-input Oja rule with crosstalk

**Setting.** The averaged Oja rule with synaptic crosstalk for the weights $\mathbf w = (w_1, w_2) \in \mathbb R^2$ is the equation

$$\dot{\mathbf w} = \mathbf{EC}\,\mathbf w - (\mathbf w^{T}\mathbf C\,\mathbf w)\,\mathbf w,$$

where the input covariance and the crosstalk matrix are

$$\mathbf C = \begin{pmatrix} v + \delta & c \\ c & v \end{pmatrix}, \qquad \mathbf E = \begin{pmatrix} q & 1-q \\ 1-q & q \end{pmatrix},$$

with update quality $q \in (1/2, 1]$, $v > 0$, input correlation $c < 0$, $|c| < v$, input bias $\delta$ with $|\delta| < v$, and $\det \mathbf C = v(v+\delta) - c^2 > 0$. Put $q^* = v/(v - c)$ and

$$\mu_{1,2} = \tfrac12\Big(2(1-q)c + q(2v + \delta) \pm \sqrt{\Delta}\Big), \qquad \Delta = \big[2qc + (1-q)(2v+\delta)\big]^2 + (2q-1)\delta^2 .$$

Suppose that $\delta \ne 0$ or $q \ne q^*$. Then $0 < \mu_2 < \mu_1$, see [Eigenvalues and eigenlines of the two-input Oja rule with crosstalk](eigenvalues-and-eigenlines-of-the-two-input-oja-rule-with-crosstalk.md).

**Theorem.**

1. There are eigenvectors $\mathbf w_1$ and $\mathbf w_2$ of $\mathbf{EC}$ for $\mu_1$ and $\mu_2$ with $\mathbf w_1^{T}\mathbf C\,\mathbf w_1 = \mu_1$ and $\mathbf w_2^{T}\mathbf C\,\mathbf w_2 = \mu_2$. The equilibria are $\mathbf 0$, $\pm\mathbf w_1$ and $\pm\mathbf w_2$.
2. At $\mathbf 0$ the Jacobian matrix has the eigenvalues $\mu_1$ and $\mu_2$; the origin is an unstable node.
3. At $\mathbf w_1$ and at $-\mathbf w_1$ the Jacobian matrix has the eigenvalues $-2\mu_1$ and $\mu_2 - \mu_1$. Both equilibria are stable nodes and locally exponentially stable.
4. At $\mathbf w_2$ and at $-\mathbf w_2$ the Jacobian matrix has the eigenvalues $-2\mu_2$ and $\mu_1 - \mu_2$. Both equilibria are saddles.
5. The equilibria $\mathbf 0$, $\mathbf w_2$ and $-\mathbf w_2$ are unstable.

An equilibrium $\mathbf e$ is called *locally exponentially stable* if there are $\varepsilon, K, \alpha > 0$ such that every solution $\mathbf w$ on $[0, \infty)$ with $\|\mathbf w(0) - \mathbf e\| < \varepsilon$ satisfies $\|\mathbf w(t) - \mathbf e\| \le Ke^{-\alpha t}\|\mathbf w(0) - \mathbf e\|$ for every $t \ge 0$. It is called *unstable* here if there is $\varepsilon > 0$ such that for every $r > 0$ some solution $\mathbf w$ on an interval $[0, T]$ has $\|\mathbf w(0) - \mathbf e\| < r$ and $\|\mathbf w(T) - \mathbf e\| \ge \varepsilon$. The norm is the maximum norm. The words node and saddle are those of the [types of a planar linearization](../../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/linear-type.md).

## Proof sketch

At an equilibrium $\mathbf{EC}\,\mathbf w = (\mathbf w^{T}\mathbf C\,\mathbf w)\,\mathbf w$, so a nonzero equilibrium is an eigenvector of $\mathbf{EC}$ scaled so that $\mathbf w^{T}\mathbf C\,\mathbf w$ equals its eigenvalue.

## Sources

- Anca Raˇdulescu and Paul Adams, "Hebbian crosstalk and input segregation", *Journal of Theoretical Biology* 337 (2013), 133–149, <https://doi.org/10.1016/j.jtbi.2013.08.004>. Preprint version: arXiv:1207.7257 (2012), Section 1.3, Lemmas 2.1 and 2.2, Section 2.1, Proposition 2.5 and Corollary 2.6, <https://doi.org/10.48550/arXiv.1207.7257>.

## Related topics

- [Crosstalk-induced bifurcation in the two-input Oja rule](crosstalk-induced-bifurcation-in-the-two-input-oja-rule.md)
- [Eigenvalues and eigenlines of the two-input Oja rule with crosstalk](eigenvalues-and-eigenlines-of-the-two-input-oja-rule-with-crosstalk.md)
- [Basins of attraction of the two-input Oja rule with crosstalk](basins-of-attraction-of-the-two-input-oja-rule-with-crosstalk.md)
