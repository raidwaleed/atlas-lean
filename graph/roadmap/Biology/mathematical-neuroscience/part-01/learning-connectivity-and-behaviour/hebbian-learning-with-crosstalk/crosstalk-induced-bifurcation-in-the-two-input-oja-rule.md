# Crosstalk-induced bifurcation in the two-input Oja rule

**Setting.** The averaged Oja rule with synaptic crosstalk for the weights $\mathbf w = (w_1, w_2) \in \mathbb R^2$ is the equation

$$\dot{\mathbf w} = \mathbf{EC}\,\mathbf w - (\mathbf w^{T}\mathbf C\,\mathbf w)\,\mathbf w,$$

where, for the input bias $0$, the input covariance and the crosstalk matrix are

$$\mathbf C = \begin{pmatrix} v & c \\ c & v \end{pmatrix}, \qquad \mathbf E = \begin{pmatrix} q & 1-q \\ 1-q & q \end{pmatrix},$$

with update quality $q \in (1/2, 1]$, $v > 0$, input correlation $c < 0$ and $|c| < v$. Put $q^* = v/(v - c)$ and

$$\mathbf s = \sqrt{\frac{2q-1}{2}}\,(1, -1), \qquad \mathbf u = \frac{1}{\sqrt2}\,(1, 1),$$

of Euclidean norm $\sqrt{2q-1}$ and $1$.

**Theorem.**

1. $\mathbf s$ and $\mathbf u$ are eigenvectors of $\mathbf{EC}$ for the eigenvalues $(2q-1)(v-c)$ and $v + c$, and $\pm\mathbf s$ and $\pm\mathbf u$ are equilibria. The Jacobian matrix has the eigenvalues $-2(2q-1)(v-c)$ and $v + c - (2q-1)(v-c)$ at $\pm\mathbf s$, and the eigenvalues $-2(v+c)$ and $(2q-1)(v-c) - (v+c)$ at $\pm\mathbf u$.
2. If $q > q^*$, then $(2q-1)(v-c) > v + c$. The equilibria $\pm\mathbf s$, on the line $w_2 = -w_1$, are stable nodes and locally exponentially stable, and $\pm\mathbf u$ are saddles and unstable.
3. If $q < q^*$, then $(2q-1)(v-c) < v + c$. The equilibria $\pm\mathbf u$, on the line $w_2 = w_1$, are stable nodes and locally exponentially stable, and $\pm\mathbf s$ are saddles and unstable.
4. If $q = q^*$, then $\mathbf{EC} = (v + c)\,\mathbf I$, and at $t\mathbf w$ the right-hand side of the equation is $\bigl(t(v + c) - t^3\,\mathbf w^{T}\mathbf C\,\mathbf w\bigr)\,\mathbf w$ for all $\mathbf w \in \mathbb R^2$ and $t \in \mathbb R$. The equilibria are $\mathbf 0$ and the points of the ellipse $\mathbf w^{T}\mathbf C\,\mathbf w = v + c$. For $\mathbf w \ne \mathbf 0$ and $t \ne 0$ the point $t\mathbf w$ is an equilibrium if and only if $t^2 = (v + c)/(\mathbf w^{T}\mathbf C\,\mathbf w)$. At each point of the ellipse the Jacobian matrix has the eigenvalues $-2(v+c)$ and $0$.

An equilibrium $\mathbf e$ is called *locally exponentially stable* if there are $\varepsilon, K, \alpha > 0$ such that every solution $\mathbf w$ on $[0, \infty)$ with $\|\mathbf w(0) - \mathbf e\| < \varepsilon$ satisfies $\|\mathbf w(t) - \mathbf e\| \le Ke^{-\alpha t}\|\mathbf w(0) - \mathbf e\|$ for every $t \ge 0$. It is called *unstable* here if there is $\varepsilon > 0$ such that for every $r > 0$ some solution $\mathbf w$ on an interval $[0, T]$ has $\|\mathbf w(0) - \mathbf e\| < r$ and $\|\mathbf w(T) - \mathbf e\| \ge \varepsilon$. The norm is the maximum norm. The words node and saddle are those of the [types of a planar linearization](../../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/linear-type.md).

See [Eigenvalues and eigenlines of the two-input Oja rule with crosstalk](eigenvalues-and-eigenlines-of-the-two-input-oja-rule-with-crosstalk.md), [Equilibria of the two-input Oja rule with crosstalk](equilibria-of-the-two-input-oja-rule-with-crosstalk.md) and [Basins of attraction of the two-input Oja rule with crosstalk](basins-of-attraction-of-the-two-input-oja-rule-with-crosstalk.md).

## Remarks

The source's claims beyond the statement above. The source calls the attracting equilibria on the line $w_2 = -w_1$ segregated and those on the line $w_2 = w_1$ unsegregated.

So with unbiased, negatively correlated inputs, crosstalk above the critical level $1 - q^*$ abolishes ocular-dominance-like segregation through an exchange of stability between the two eigendirections: the attracting equilibria are segregated for $1 - q < 1 - q^*$ and unsegregated for $1 - q > 1 - q^*$.

For an input bias $\delta \ne 0$, as on the page on the [equilibria](equilibria-of-the-two-input-oja-rule-with-crosstalk.md), the eigenvalues never cross and no bifurcation occurs as $q$ varies: for every $q \in (1/2, 1]$ there are five equilibria, an unstable node at the origin, two stable nodes and two saddles. The last two paragraphs are not part of the formal statement.

## Proof sketch

On the line $w_2 = -w_1$, $\mathbf w^{T}\mathbf C\,\mathbf w = (v - c)|\mathbf w|^2$ with the Euclidean norm, and the eigenvalue is $(2q-1)(v-c)$, so the nonzero equilibria have $|\mathbf w|^2 = 2q - 1$. On $w_2 = w_1$, $\mathbf w^{T}\mathbf C\,\mathbf w = (v + c)|\mathbf w|^2$ and the eigenvalue is $v + c$, so $|\mathbf w| = 1$. Where $w_1 \ne 0$, the slope $z = w_2/w_1$ obeys $\dot z = -\beta(z^2 - 1)$ with $\beta = qc + (1-q)v$, and $\beta$ is positive for $q < q^*$, zero for $q = q^*$ and negative for $q > q^*$. So $z = 1$ attracts and $z = -1$ repels for $q < q^*$, the reverse holds for $q > q^*$, and $\dot z = 0$ for $q = q^*$.

## Sources

- Anca Raˇdulescu and Paul Adams, "Hebbian crosstalk and input segregation", *Journal of Theoretical Biology* 337 (2013), 133–149, <https://doi.org/10.1016/j.jtbi.2013.08.004>. Preprint version: arXiv:1207.7257 (2012), Section 1.3, Lemmas 2.1 and 2.2, Section 2.1, Proposition 2.5 and Corollary 2.6, <https://doi.org/10.48550/arXiv.1207.7257>.

## Related topics

- [Eigenvalues and eigenlines of the two-input Oja rule with crosstalk](eigenvalues-and-eigenlines-of-the-two-input-oja-rule-with-crosstalk.md)
- [Equilibria of the two-input Oja rule with crosstalk](equilibria-of-the-two-input-oja-rule-with-crosstalk.md)
- [Basins of attraction of the two-input Oja rule with crosstalk](basins-of-attraction-of-the-two-input-oja-rule-with-crosstalk.md)
