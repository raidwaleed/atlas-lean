# Maximum likelihood estimation of log-affine models by detailed-balanced reaction networks

**Model.** Let $A = (A_{ij}) \in \mathbb{Z}^{d \times m}$ be a matrix whose real row span $\operatorname{row}(A) \subseteq \mathbb{R}^m$ contains $\mathbb{1} = (1,\dots,1)$, let $\ker(A) \subseteq \mathbb{R}^m$ be its real kernel, and let $c \in \mathbb{R}^m_{>0}$. The *log-affine model* is

$$\mathcal{M}_{A,c} = \{p \in \mathbb{R}^m_{>0} : p_1 + \dots + p_m = 1,\ \log p - \log c \in \operatorname{row}(A)\},$$

with the logarithm taken in each coordinate, and the *scaled positive toric variety* is

$$\mathcal{X}_{A,c} = \{(c_1 t^{a_1}, \dots, c_m t^{a_m}) : t \in \mathbb{R}^d_{>0}\}, \qquad t^{a_j} = \prod_{i=1}^d t_i^{A_{ij}}.$$

A *maximum likelihood estimate* (MLE) of $u \in \mathbb{R}^m$ in $\mathcal{M}_{A,c}$ is a $p \in \mathcal{M}_{A,c}$ with $\prod_j q_j^{u_j} \le \prod_j p_j^{u_j}$ for every $q \in \mathcal{M}_{A,c}$.

**Construction.** Let $\Lambda \subseteq \mathbb{Z}^m$ be a finite set with $A\gamma = 0$ for every $\gamma \in \Lambda$ whose real span is $\ker(A)$. Write $\gamma = \gamma^+ - \gamma^-$ with $\gamma^+_j = \max(\gamma_j, 0)$ and $\gamma^-_j = \max(-\gamma_j, 0)$, and let $G_{\Lambda,c}$ be the mass-action system on species $X_1,\dots,X_m$ with the reversible reactions

$$\gamma^-_1 X_1 + \dots + \gamma^-_m X_m \;\underset{c^{\gamma^-}}{\overset{c^{\gamma^+}}{\rightleftharpoons}}\; \gamma^+_1 X_1 + \dots + \gamma^+_m X_m, \qquad \gamma \in \Lambda,$$

where the reaction from $\gamma^-$ to $\gamma^+$ has the rate constant $c^{\gamma^+} = \prod_j c_j^{\gamma^+_j}$, the reaction from $\gamma^+$ to $\gamma^-$ has the rate constant $c^{\gamma^-}$, and the reactions of different elements of $\Lambda$ are counted separately. So

$$\dot x = \sum_{\gamma \in \Lambda} \big(c^{\gamma^+} x^{\gamma^-} - c^{\gamma^-} x^{\gamma^+}\big)\, \gamma.$$

The *stoichiometric subspace* is the real span of the differences of the product and the reactant of each reaction. The *deficiency* is the number of complexes, minus the number of connected components of the undirected reaction graph, minus the dimension of the stoichiometric subspace; here the vertices of the undirected reaction graph are the complexes, and two different complexes are joined when one reacts to the other.

**Theorem.**

1. $G_{\Lambda,c}$ is detailed-balanced: some $x \in \mathbb{R}^m_{>0}$ satisfies $c^{\gamma^+} x^{\gamma^-} = c^{\gamma^-} x^{\gamma^+}$ for every $\gamma \in \Lambda$.
2. The set of steady states of $G_{\Lambda,c}$ in $\mathbb{R}^m_{>0}$ is exactly $\mathcal{X}_{A,c}$.
3. The stoichiometric subspace of $G_{\Lambda,c}$ is $\ker(A)$, and $\operatorname{row}(A)$ is its orthogonal complement. Every solution $x$ on $[0, \infty)$ satisfies $A\,x(t) = A\,x(0)$ for all $t \ge 0$.
4. Let $u \in \mathbb{R}^m_{\ge 0} \setminus \{0\}$, let $\bar u = u/(u_1 + \dots + u_m)$, and suppose that $(\bar u + \ker A)_{>0}$, the set of points of $\bar u + \ker(A)$ with positive coordinates, is not empty. Then $u$ has exactly one MLE $\hat p$ in $\mathcal{M}_{A,c}$, and $\hat p$ is the unique steady state of $G_{\Lambda,c}$ in $(\bar u + \ker A)_{>0}$. It is asymptotically stable relative to $\hat p + \ker(A)$: from every point of $\hat p + \ker(A)$ close enough to $\hat p$ starts a solution on $[0, \infty)$; the solutions on $[0,\infty)$ that start in $\hat p + \ker(A)$ close enough to $\hat p$ stay within any prescribed distance of $\hat p$, and for some $\eta > 0$ every solution on $[0,\infty)$ that starts in $\hat p + \ker(A)$ at distance less than $\eta$ from $\hat p$ converges to $\hat p$.
5. If $-\gamma \notin \Lambda$ for every $\gamma \in \Lambda$ (so in particular $0 \notin \Lambda$), the deficiency of $G_{\Lambda,c}$ is $|\Lambda| - r - \dim \ker(A)$, with $r$ the cycle rank of the undirected reaction graph (its number of edges, plus its number of connected components, minus its number of vertices).
6. If $\Lambda$ is linearly independent over $\mathbb{R}$, and so a vector-space basis of $\ker(A)$, then $r = 0$ and the deficiency is zero.

See [Birch's theorem for log-affine models](birch-s-theorem-for-log-affine-models.md) for $\hat p$ as the only point $p$ of the closure of $\mathcal{X}_{A,c}$ with $A p = A \bar u$, [Maximum likelihood estimate of a log-affine model](maximum-likelihood-estimate-of-a-log-affine-model.md) for the points of $\mathcal{M}_{A,c}$ that maximise the likelihood, [Birch's theorem, existence](../../reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/exists-pos-sub-mem-log-orthogonal.md) and [Birch's theorem, uniqueness](../../reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/eq-of-sub-mem-log-orthogonal.md) for the points of an affine space whose logarithms satisfy an orthogonality condition, and [Horn-Jackson: the positive equilibria](../../reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/positive-equilibria-eq.md) for the positive equilibria of complex-balanced networks.

## Remarks

The source's claims beyond the statement above.

- The rows of $A$, which are conservation laws by item 3, are called the sufficient statistics.
- The model is log-linear when $c = \mathbb{1}$.
- The Hardy-Weinberg model is the case $A = \begin{pmatrix} 0 & 1 & 2 \\ 2 & 1 & 0 \end{pmatrix}$, $c = (1,2,1)$.

## Proof sketch

For $x \in \mathbb{R}^m_{>0}$ put $L = \log x - \log c$. The condition $c^{\gamma^+} x^{\gamma^-} = c^{\gamma^-} x^{\gamma^+}$ says that $\gamma \cdot L = 0$. Since $\Lambda$ spans $\ker(A)$, it holds for all $\gamma \in \Lambda$ exactly when $L$ is orthogonal to $\ker(A)$, that is, when $L \in \operatorname{row}(A)$, or $x \in \mathcal{X}_{A,c}$. For the vector field one has

$$\dot x \cdot L = \sum_{\gamma \in \Lambda} c^{\gamma^+} c^{\gamma^-} \bigl(e^{\gamma^- \cdot L} - e^{\gamma^+ \cdot L}\bigr)\,(\gamma^+ - \gamma^-) \cdot L \le 0,$$

with equality only if $\gamma \cdot L = 0$ for every $\gamma \in \Lambda$. So every positive steady state is detailed-balanced. For every $b \in \mathbb{R}^m_{>0}$ the class $(b + \ker A)_{>0}$ contains exactly one positive steady state $x^*$, by Birch's theorem. The free energy $\sum_j x_j(\log x_j - \log x^*_j - 1)$ is a Lyapunov function for it: its derivative along positive solutions in the class is $\dot x \cdot L$, because $\log x^* - \log c$ is orthogonal to $\dot x \in \ker(A)$. So $x^*$ is asymptotically stable relative to its class. More generally, in every detailed-balanced mass-action system all positive steady states are detailed-balanced, each compatibility class that meets the positive orthant contains exactly one of them, and it is asymptotically stable relative to its class, with the free energy as a Lyapunov function. See [Horn–Jackson: one equilibrium per compatibility class](../../reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/exists-unique-equilibrium-of-is-complex.md) for the one positive steady state in each class that meets the positive orthant, and [The pseudo-Helmholtz function does not increase along solutions](../../reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/antitone-on-pseudo-helmholtz.md) for the free energy. Under the hypothesis of item 4 the class of $\bar u$ has the positive steady state $\hat p$. A solution that starts at $\bar u$ keeps $A x = A \bar u$, so if it converges to a positive point, this point is $\hat p$.

## Sources

- Oskar Henriksson, Carlos Améndola, Jose Israel Rodriguez, Polly Y. Yu, "Maximum likelihood estimation of log-affine models using detailed-balanced reaction networks", *Journal of Mathematical Biology* 91(4) (2025), 34, Definition 2.1, Theorem 2.5 (Birch's theorem), Construction 4.1, Theorem 4.2, Remark 4.3, Theorem 4.6 and Theorem 5.5, <https://doi.org/10.1007/s00285-025-02262-5> (preprint arXiv:2411.07986).
